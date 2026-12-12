import Track4.Elf

/-!
# Generic lemmas for loading a large ELF compositionally

The kernel cannot evaluate `load` on a whole ELF (the code alone is tens of thousands of bytes
and thousands of directives), so the dense ELF is assembled from pieces with `catAll`, and the
facts `load` needs are proved per piece and combined by the lemmas here. Nothing in this file is
specific to one ELF.
-/

namespace Track4.Dense

/-! ## Concatenating pieces -/

/-- `catAll [a, b, …, z] = a ++ (b ++ (… ++ z))`: the concatenation of the pieces, without the
trailing `++ []` of `List.flatten`, so that it unfolds to exactly the nested append. -/
def catAll {α : Type} : List (List α) → List α
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ catAll (b :: l)

variable {α β : Type}

theorem catAll_cons_cons (a b : List α) (l : List (List α)) :
    catAll (a :: b :: l) = a ++ catAll (b :: l) := rfl

theorem catAll_singleton (a : List α) : catAll [a] = a := rfl

theorem catAll_eq_flatten : ∀ L : List (List α), catAll L = L.flatten
  | [] => rfl
  | [a] => by simp [catAll]
  | a :: b :: l => by rw [catAll_cons_cons, catAll_eq_flatten (b :: l)]; simp

theorem length_catAll (L : List (List α)) : (catAll L).length = (L.map List.length).sum := by
  simp [catAll_eq_flatten, List.length_flatten]

theorem map_catAll (f : α → β) (L : List (List α)) :
    (catAll L).map f = catAll (L.map (List.map f)) := by
  simp [catAll_eq_flatten, List.map_flatten]

theorem all_catAll (f : α → Bool) (L : List (List α)) :
    (catAll L).all f = L.all (·.all f) := by
  simp [catAll_eq_flatten, List.all_flatten]

theorem sum_catAll (L : List (List Nat)) : (catAll L).sum = (L.map List.sum).sum := by
  rw [catAll_eq_flatten]
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatten_cons, List.sum_append, ih]

theorem drop_flatten_take : ∀ (L : List (List α)) (k : Nat),
    L.flatten.drop ((L.take k).map List.length).sum = (L.drop k).flatten
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: L, k + 1 => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.drop_succ_cons]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show a.length + ((L.take k).map List.length).sum - a.length =
        ((L.take k).map List.length).sum by omega, drop_flatten_take L k]

theorem take_flatten_take : ∀ (L : List (List α)) (k : Nat),
    L.flatten.take ((L.take k).map List.length).sum = (L.take k).flatten
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: L, k + 1 => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
    rw [List.take_append, List.take_of_length_le (by omega),
      show a.length + ((L.take k).map List.length).sum - a.length =
        ((L.take k).map List.length).sum by omega, take_flatten_take L k]

/-- A prefix sum of `f` over `L`, computed from the list of values `L.map f`. -/
theorem sum_map_take_eq {L : List α} {f : α → Nat} {M : List Nat} (h : L.map f = M) (i : Nat) :
    ((L.take i).map f).sum = (M.take i).sum := by
  rw [← h, List.map_take]

/-- A sum of `f` over a middle part of `L`, computed from the list of values `L.map f`. -/
theorem sum_map_drop_take_eq {L : List α} {f : α → Nat} {M : List Nat} (h : L.map f = M)
    (k n : Nat) : (((L.drop k).take n).map f).sum = ((M.drop k).take n).sum := by
  rw [← h, List.map_take, List.map_drop]

/-- The bytes `[off, off + len)` of a concatenation, when both ends are piece boundaries: the
first `k` pieces have `off` bytes and the next `n` pieces have `len` bytes. -/
theorem drop_take_catAll (L : List (List α)) (k n off len : Nat)
    (hoff : ((L.take k).map List.length).sum = off)
    (hlen : (((L.drop k).take n).map List.length).sum = len) :
    ((catAll L).drop off).take len = catAll ((L.drop k).take n) := by
  subst hoff hlen
  rw [catAll_eq_flatten, catAll_eq_flatten, drop_flatten_take, take_flatten_take]

/-- The first `n` elements of a concatenation, when `n` is a piece boundary. -/
theorem take_catAll (L : List (List α)) (k : Nat) :
    (catAll L).take ((L.take k).map List.length).sum = catAll (L.take k) := by
  rw [catAll_eq_flatten, catAll_eq_flatten, take_flatten_take]

/-! ## Decoding the code in pieces -/

theorem Except.eq_ok_of_toOption {ε γ : Type} {e : Except ε γ} {a : γ}
    (h : e.toOption = some a) : e = .ok a := by
  cases e <;> simp_all [Except.toOption]

theorem decodePieces_cons {a rest : List UInt8} {base s : Nat} {ss : List Nat}
    {da dr : List (Directive × Nat)}
    (ha : decodeText a base = .ok da) (hlen : a.length = s - base) (hlt : base < s)
    (hne : rest ≠ []) (hr : decodePieces rest s ss = .ok dr) :
    decodePieces (a ++ rest) base (s :: ss) = .ok (da ++ dr) := by
  have h1 : (a ++ rest).take (s - base) = a := List.take_left' hlen
  have h2 : (a ++ rest).drop (s - base) = rest := List.drop_left' hlen
  have h3 : s - base < (a ++ rest).length := by
    have := List.length_pos_iff.mpr hne
    simp only [List.length_append]; omega
  simp only [decodePieces, hlt, h3, and_self, ite_true, h1, h2, ha, hr]
  rfl

/-- `decodePieces_cons` for pieces given as `catAll` of a list. -/
theorem decodePieces_catAll_cons {a b : List UInt8} {l : List (List UInt8)} {base s : Nat}
    {ss : List Nat} {da db : List (Directive × Nat)} {dl : List (List (Directive × Nat))}
    (ha : decodeText a base = .ok da) (hlen : a.length = s - base) (hlt : base < s)
    (hne : b ≠ []) (hr : decodePieces (catAll (b :: l)) s ss = .ok (catAll (db :: dl))) :
    decodePieces (catAll (a :: b :: l)) base (s :: ss) = .ok (catAll (da :: db :: dl)) := by
  have hne' : catAll (b :: l) ≠ [] := by
    cases l with
    | nil => exact hne
    | cons c l => exact List.append_ne_nil_of_left_ne_nil hne _
  exact decodePieces_cons ha hlen hlt hne' hr

theorem decodePieces_catAll_one {a : List UInt8} {base : Nat} {da : List (Directive × Nat)}
    (ha : decodeText a base = .ok da) : decodePieces (catAll [a]) base [] = .ok (catAll [da]) := ha

/-! ## The loader -/

deriving instance DecidableEq for Phdr

/-- What `load` returns, given the facts about the ELF that it checks. The hypotheses mention
only header fields, the file length and the decoded code, so each can be established on its
own. -/
theorem load_eq_ok {elf : List UInt8} {splits : List Nat} {code : Phdr} {dataSegs : List Phdr}
    {prog : List (Directive × Nat)}
    (hmag : elf.take 4 = [0x7f, 0x45, 0x4c, 0x46])
    (hcls : leNat elf 4 1 = 2 ∧ leNat elf 5 1 = 1)
    (htype : leNat elf 16 2 = 2 ∧ leNat elf 18 2 = 0x3e)
    (hphent : leNat elf 54 2 = 56)
    (hpart : (((List.range (leNat elf 56 2)).map fun i => phdrAt elf (leNat elf 32 8 + i * 56)).filter
      (·.type = 1)).partition (fun h => h.flags % 2 = 1) = ([code], dataSegs))
    (hcode : code.flags = 5 ∧ code.memsz = code.filesz ∧ code.offset + code.filesz ≤ elf.length)
    (hdata : (dataSegs.all fun h => decide (h.flags % 2 = 0 ∧ h.filesz ≤ h.memsz ∧
      h.offset + h.filesz ≤ elf.length)) = true)
    (hdec : decodePieces (code.bytes elf) code.vaddr splits = .ok prog)
    (hranges : (((code.vaddr, code.vaddr + code.memsz) ::
          dataSegs.map fun h => (h.vaddr, h.vaddr + h.memsz)).all
        fun r => decide (r.2 ≤ userTop)) = true ∧
      ((code.vaddr, code.vaddr + code.memsz) ::
          dataSegs.map fun h => (h.vaddr, h.vaddr + h.memsz)).Pairwise
        (fun r r' => r.2 ≤ r'.1 ∨ r'.2 ≤ r.1)) :
    load elf splits = .ok
      { exe := { startAddr := Int64.ofNat code.vaddr, program := prog.map fun (d, n) => ⟨d, n⟩ }
        codeEnd := code.vaddr + code.memsz
        segments := (dataSegs.filter (fun h => h.flags / 2 % 2 = 1)).map (contents elf)
        romSegments := (dataSegs.filter (fun h => h.flags / 2 % 2 = 0)).map (contents elf)
        entry := Int64.ofNat (leNat elf 24 8) } := by
  simp only [load, hmag, hcls, htype, hphent, hpart, eq_true hcode, hdata, hdec, eq_true hranges,
    ite_true, and_self]
  rfl

/-- A segment whose file bytes are pieces `k, …, k + n - 1` of the file. -/
theorem contents_catAll {L : List (List UInt8)} {h : Phdr} (k n : Nat)
    (hoff : ((L.take k).map List.length).sum = h.offset)
    (hlen : (((L.drop k).take n).map List.length).sum = h.filesz) :
    contents (catAll L) h =
      (h.vaddr, catAll ((L.drop k).take n) ++ List.replicate (h.memsz - h.filesz) 0) := by
  simp only [contents, Phdr.bytes, drop_take_catAll L k n _ _ hoff hlen]

/-- `contents_catAll` for a segment without zero fill. -/
theorem contents_catAll_of_eq {L : List (List UInt8)} {h : Phdr} (k n : Nat)
    (hoff : ((L.take k).map List.length).sum = h.offset)
    (hlen : (((L.drop k).take n).map List.length).sum = h.filesz) (hm : h.memsz = h.filesz) :
    contents (catAll L) h = (h.vaddr, catAll ((L.drop k).take n)) := by
  rw [contents_catAll k n hoff hlen, hm, Nat.sub_self, List.replicate_zero, List.append_nil]

end Track4.Dense
