import Track4.Decode
/-! Encodings the decoder must reject (run with `lake env lean check/Rejects.lean`). -/
open Track4

def rejects (bs : List UInt8) : Bool := (decodeText bs 0x401000).toBool == false
def accepts (bs : List UInt8) : Bool := (decodeText bs 0x401000).toBool

#guard rejects [0x41, 0x90]                 -- xchg %eax,%r8d, not a nop
#guard rejects [0xf3, 0x90]                 -- pause
#guard rejects [0x2e, 0x89, 0xc0]           -- cs on a mov
#guard rejects [0x66, 0x48, 0x89, 0xc0]     -- 66 with REX.W
#guard rejects [0x0f, 0x0b]                 -- ud2
#guard rejects [0x67, 0x8b, 0x00]           -- address-size prefix
#guard rejects [0xf0, 0x01, 0x00]           -- lock
#guard rejects [0x48, 0x41, 0x89, 0xc0]     -- two REX bytes
#guard rejects [0x63, 0xc0]                 -- movsxd without REX.W
#guard rejects [0x8d, 0xc0]                 -- lea with a register operand
#guard rejects [0xc1, 0xf0, 0x01]           -- shift /6
#guard rejects [0xff, 0xd8]                 -- far call
#guard rejects [0x0f, 0x1f, 0xc8]           -- 0F 1F /1
#guard rejects [0x0f, 0x94, 0xc8]           -- setcc with reg field 1
#guard rejects [0x66, 0x0f, 0xd6, 0xc0]     -- movq xmm,xmm (zeroing form, not modelled)
#guard rejects [0xf3, 0x0f, 0x7e, 0xc0]     -- movq xmm,xmm
#guard rejects [0x66, 0x0f, 0x3a, 0x22, 0xc0, 0x01] -- pinsrd
#guard rejects [0xf2, 0x66, 0x0f, 0x58, 0xc1] -- two mandatory prefixes
#guard rejects [0x66, 0x0f, 0xef]           -- truncated
#guard rejects [0x75, 0x01, 0x90]           -- jne into the middle of nothing (target = end)
#guard rejects [0x74, 0x01, 0x48, 0x89, 0xc0] -- je into the middle of an instruction
#guard rejects [0x74, 0x10, 0xc3]           -- je outside the region
#guard rejects [0xeb, 0x01, 0x48, 0x89, 0xc0] -- jmp into the middle of an instruction
#guard rejects ((List.replicate 15 0x66) ++ [0x90]) -- 16 bytes
#guard accepts ((List.replicate 14 0x66) ++ [0x90])
#guard accepts [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]
#guard (decodeText [0x74, 0x00, 0xc3] 0x10).toOption ==
  some [(.instr (.regular .W64 .W64 (.jcc .z "L12")), 2), (.label "L12", 0),
       (.instr (.regular .W64 .W64 .ret), 1)]
#guard (decodeText [0xeb, 0xfe] 0x10).toOption ==
  some [(.label "L10", 0),
       (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "L10") .after_current_instruction)))), 2)]
-- a jmp leaving the region and a call keep their machine displacements
#guard (decodeText [0xeb, 0x10, 0xe8, 0xf0, 0xff, 0xff, 0xff] 0x10).toOption ==
  some [(.instr (.regular .W64 .W64 (.jmp (.rel (.int64 16)))), 2),
       (.instr (.regular .W64 .W64 (.call (.rel (.int64 (-16))))), 5)]
