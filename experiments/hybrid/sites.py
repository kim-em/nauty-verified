"""Emit a Lean layout for the direct CALL instructions and the verified leaf."""
import json
from pathlib import Path
import re
import subprocess
import sys

from build import section, symbol
from extract import extract


def calls(binary):
    start, _ = symbol(binary)
    base, text = section(binary, ".text")
    dis = subprocess.check_output(["objdump", "-d", "-j", ".text", binary], text=True)
    sites = []
    for line in dis.splitlines():
        header = re.fullmatch(r"[0-9a-f]+ <([^>]+)>:", line)
        if header:
            caller = header[1]
        if not re.search(r"\bcallq?\s+[a-f0-9]+ <nextelement>$", line):
            continue
        address = int(line.split(":")[0], 16)
        raw = text[address-base:address-base+5]
        if len(raw) != 5 or raw[0] != 0xe8 or address+5+int.from_bytes(raw[1:], "little", signed=True) != start:
            raise ValueError(f"unexpected call encoding at {address:#x}")
        sites.append((address, caller))
    if not sites:
        raise ValueError("no direct calls to nextelement")
    return sites


def compiled_sites(asm, names):
    program = json.loads(asm.read_text())["program"]
    symbols = dict(json.loads(names.read_text()))
    target, = [key for key, name in symbols.items() if name == "nextelement"]
    for key, fd in program[1]:
        if fd[0] == "Gfun" and fd[1][0] == "Internal":
            for index, op in enumerate(fd[1][1][2]):
                if op[:2] == ["Pcall_s", target]:
                    yield symbols[key], int(key), index


def render(binary, asm, names):
    entry, length = symbol(binary)
    _, _, lengths, addresses = extract(binary)
    decoded = calls(binary)
    abstract = list(compiled_sites(asm, names))
    if [name for _, name in decoded] != [name for name, _, _ in abstract]:
        raise ValueError("symbol/ordering mismatch between CompCert and linked calls")
    sites = [addr for addr, _ in decoded]
    pairs = [(caller_id, offset) for _, caller_id, offset in abstract]
    chunks = sorted([(addr, 5, "call") for addr in sites]+[(entry, length, "leaf")])
    sizes, pcs, indices, prefix, suffix = [], [], [], [], []
    directives = prefix
    cursor = chunks[0][0]
    for address, size, kind in chunks:
        if address < cursor:
            raise ValueError("overlapping fragments")
        if address != cursor:
            directives.append(f".word {address-cursor} (.int64 0)")
            pcs.append(cursor)
            sizes.append(1)
        if kind == "call":
            indices.append(len(pcs))
            directives.append("directCall")
            pcs.append(address)
            sizes.append(5)
        else:
            directives = suffix
            pcs.extend(addresses)
            sizes.extend(lengths)
        cursor = address+size
    # Check every directive start, plus the continuation of the final call.
    pcs.append(cursor)
    print("import Coupled\nimport ExternalTarget\nnamespace NautyVerified.Hybrid")
    print(f"private def prefixCode : _root_.Program := [{', '.join(prefix)}]")
    print(f"private def suffixCode : _root_.Program := [{', '.join(suffix)}]")
    print("private abbrev code := (prefixCode ++ KrakenPilot.leaf) ++ suffixCode")
    print(f"private def sizes : Array Nat := #{sizes}")
    print(f"""
private instance linked : Kraken.WellFormedLayout code where
  start := {pcs[0]}
  instrSize i := max 1 (sizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range (code.length+1)).map code.toExecutable.addrOf =
    {pcs} := by decide +kernel

private def sites : Array Nat := #{indices}

-- This enumeration reduces the actual kernel-certified compiler output.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem compiled_direct_calls : callsToLeaf Build.denseAsm.program =
    {pairs} := by decide +kernel

private def abstractSites : Array (Nat × Nat) := #{pairs}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem fetches : ∀ i : Fin {len(indices)}, checkedCall denseEnv
    abstractSites[i.val]!.1 abstractSites[i.val]!.2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem externalFetches : ∀ i : Fin {len(indices)}, checkedCall targetEnv
    abstractSites[i.val]!.1 abstractSites[i.val]!.2 = true := by decide +kernel

/-- CompCert executes CALL and return for the Kraken external at each listed site. -/
abbrev external_calls_return (i : Fin {len(indices)}) (oracle : MachineState → UInt64) :=
  @target_returns_source_result oracle abstractSites[i.val]!.1 abstractSites[i.val]!.2 (externalFetches i)

private theorem atSite : ∀ i : Fin {len(indices)}, code[sites[i.val]!]?
    = some directCall := by decide +kernel

private theorem closedPrefix : (prefixCode ++ KrakenPilot.leaf).usedLabels ⊆
    Kraken.Program.labels (prefixCode ++ KrakenPilot.leaf) := by decide +kernel

/-- Each linked direct call, from CALL through RET, realizes the original Clight call
    under the source contract and the memory/ABI representation at that site. -/
abbrev linked_calls_match_clight (i : Fin {len(indices)}) :=
  @coupled_call abstractSites[i.val]!.1 abstractSites[i.val]!.2 (fetches i) prefixCode suffixCode linked closedPrefix
    sites[i.val]! (atSite i)

end NautyVerified.Hybrid
""")


if __name__ == "__main__":
    render(*(Path(arg) for arg in sys.argv[1:]))
