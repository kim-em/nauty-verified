"""Objdump's view of an ELF's .text, one instruction per line: `addr<TAB>len<TAB>text`.

Usage: python3 -I objdump_boundaries.py ELF > out.tsv

`addr` is hexadecimal, `len` the instruction's byte count, and `text` objdump's AT&T rendering,
normalised for comparison with the decoder's rendering (DecoderCheck.lean):
  * `# ...` comments and ` <symbol+off>` annotations are dropped, and whitespace collapsed;
  * `$1` (objdump's spelling of the implicit count of the D0-D3 shifts) becomes `$0x1`;
  * a zero displacement `0x0(` becomes `(` (Kraken's AddrExpr has no "explicit zero").
objdump is untrusted; it is only the reference the decoder is tested against.
"""
import re, subprocess, sys

elf = sys.argv[1]
out = subprocess.check_output(
    ["objdump", "-d", "-j", ".text", "--insn-width=16", "-w", elf], text=True)
line_re = re.compile(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} )+)\s*(.*)$")
for line in out.splitlines():
    m = line_re.match(line)
    if not m:
        continue
    addr, raw, text = m[1], m[2].split(), m[3]
    text = text.split("#")[0]
    text = re.sub(r"\s*<[^>]*>", "", text)
    text = " ".join(text.split())
    text = re.sub(r"\$1(?=,)", "$0x1", text)
    text = re.sub(r"(?<![0-9a-fx-])0x0\(", "(", text)
    print(f"{addr}\t{len(raw)}\t{text}")
