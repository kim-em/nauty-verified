"""Write Lean arrays for the CompCert-offset to native instruction/byte boundaries."""


def array(values):
    return "#[" + ", ".join(map(str, values)) + "]"


def write_module(path, entries):
    lines = ["import PcAlignment", "namespace NautyVerified.Hybrid.PcAlignment",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 32000000"]
    ids = []
    for entry in entries:
        name = f"pc{entry['id']}"
        ids.append(name)
        cuts = [0]
        addresses = []
        for row in entry["slices"]:
            addresses.extend(ins["pc"] for ins in row["instructions"])
            cuts.append(len(addresses))
        addresses.append(entry["end"])
        lines.extend([
            f"def {name} : FunctionMap := ⟨{entry['id']}, {entry['start']}, {entry['end']},",
            f"  {array(cuts)},",
            f"  {array(addresses)}⟩",
            f"private theorem {name}_ok : {name}.wellFormed = true := by decide +kernel",
        ])
    lines.extend([
        "def linked : List FunctionMap := [" + ", ".join(ids) + "]",
        "theorem linked_domain : linked.map FunctionMap.domain = targetDomain := by decide +kernel",
        "theorem linked_wellFormed : ∀ f ∈ linked, f.wellFormed = true := by",
        "  intro f hf",
        "  simp only [linked, List.mem_cons, List.not_mem_nil, or_false] at hf",
        "  rcases hf with " + " | ".join("rfl" for _ in ids),
        *[f"  · exact {name}_ok" for name in ids],
        "theorem linked_total {id n : Nat} (h : (id, n) ∈ targetDomain) :",
        "    ∃ f ∈ linked, f.id = id ∧ ∀ i < n, ∃ a b, f.slice i = some (a, b) := by",
        "  rw [← linked_domain, List.mem_map] at h",
        "  obtain ⟨f, hf, hd⟩ := h",
        "  obtain ⟨hid, hn⟩ := Prod.mk.inj (show (f.id, f.cuts.size - 1) = (id,n) from hd)",
        "  exact ⟨f, hf, hid, fun i hi => f.total (linked_wellFormed f hf) i (hn ▸ hi)⟩",
        "end NautyVerified.Hybrid.PcAlignment",
    ])
    path.write_text("\n".join(lines) + "\n")
