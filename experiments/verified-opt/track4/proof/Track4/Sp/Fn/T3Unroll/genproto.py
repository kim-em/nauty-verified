# Generate an xU variant of Proto.lean (same proofs, U copies). Usage: genproto.py SRC U OUT
import sys,re
src,U,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]
s=open(src).read()
MOV=lambda d:f'  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem {{ base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 {d} }}))),'
lines=s.split('\n')
# program literal
a=s.index('def synProg : Program := [')
b=s.index('Kraken.Directive.word 5 (ConstExpr.int64 0)]')
body=['def synProg : Program := [','  Kraken.Directive.label "E",']
cmp=[l for l in lines if 'Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13)' in l][1]
add=[l for l in lines if 'Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))' in l][1]
for c in range(U):
    body+= [f'  Kraken.Directive.label "S{c}",',MOV(4*c),cmp,
            f'  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S{c+1}")),',add]
tail_start=s.index(f'  Kraken.Directive.label "S4",\n  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx)')
tail=s[tail_start:b].replace('"S4"',f'"S{U}"').replace('ConstExpr.int64 16',f'ConstExpr.int64 {4*U}')
s=s[:a]+'\n'.join(body)+'\n'+tail+s[b:]
# label table
s=re.sub(r'def sL : Nat → String\n  \| 0 => .*\n', 'def sL : Nat → String\n'+''.join(f'  | {c} => "S{c}"\n' for c in range(U))+f'  | _ => "S{U}"\n', s)
reps=[('∀ c : Fin 4, ∀ i : Fin 5',f'∀ c : Fin {U}, ∀ i : Fin 5'),('(hc : c < 4) (hi : i < 5)',f'(hc : c < {U}) (hi : i < 5)'),
 ('theorem synProg_lbl_all : ∀ c : Fin 5,',f'theorem synProg_lbl_all : ∀ c : Fin {U+1},'),('(c : Nat) (hc : c ≤ 4) :',f'(c : Nat) (hc : c ≤ {U}) :'),
 ('theorem disp_c (c : Nat) (hc : c < 4) :','theorem disp_c_all : ∀ c : Fin '+str(U)+',\n    BitVec.ofInt 64 (Int64.ofNat (4 * c)).toInt = BitVec.ofNat 64 (4 * c) := by decide +kernel\n\ntheorem disp_c (c : Nat) (hc : c < '+str(U)+') :'),
 ('  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl','  exact disp_c_all ⟨c, hc⟩'),
 ('(b c : Nat) (hc : c < 4) :',f'(b c : Nat) (hc : c < {U}) :'),('(c : Nat) (hc : c < 4) (hj',f'(c : Nat) (hc : c < {U}) (hj'),
 ('c + n = 4 →',f'c + n = {U} →'),('addrOf (sI 4)',f'addrOf (sI {U})'),('obtain rfl : c = 4',f'obtain rfl : c = {U}'),
 ('(hb : b + 4 ≤ N)',f'(hb : b + {U} ≤ N)'),('16#64',f'{4*U}#64'),('b + 4',f'b + {U}'),('addrOf 25',f'addrOf {1+5*U+4}'),('addrOf 21)',f'addrOf {1+5*U})'),
 ('c0 < 4',f'c0 < {U}'),('b + 4 * (k + 1)',f'b + {U} * (k + 1)'),('(4 - c0)',f'({U} - c0)'),('= 4 - c0',f'= {U} - c0'),
 ('(hbE : b + 4 ≤ E)',f'(hbE : b + {U} ≤ E)')]
for x,y in reps:
    if x not in s: print('MISSING',x)
    s=s.replace(x,y)
open(out,'w').write(s)
