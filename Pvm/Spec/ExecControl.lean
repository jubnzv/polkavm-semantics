/-
Spec model — control-flow & trap instructions: sjump (GP pvm.tex:248-254), branch (GP pvm.tex:256-263), djump (GP pvm.tex:265-274).

Per Ψ₁ (GP pvm.tex:185-191) a register posterior (`load_imm_jump`'s reg'_A) is applied even when the control
verdict is panic/halt.
-/
import Pvm.Common.Isa

namespace Pvm.Spec
open Pvm

/-! ## Control-flow primitives -/

/-- `sjump` (GP pvm.tex:248-254). -/
def sjump (d : Isa) (p : Program) (s : State) (b : Nat) : Exit × State :=
  if d.isBlockStart p b then (.cont, { s with pc := BitVec.ofNat 32 b }) else (.panic, s)

/-- Both `b` and the fallthrough `ft` must be in ϖ, taken or not (GP pvm.tex:256-263). -/
def branch (d : Isa) (p : Program) (s : State) (b : Nat) (c : Bool) : Exit × State :=
  let ft := (d.nextPc p s.pc).toNat
  if !(d.isBlockStart p b) || !(d.isBlockStart p ft) then (.panic, s)
  else if c then (.cont, { s with pc := BitVec.ofNat 32 b })
  else (.cont, { s with pc := BitVec.ofNat 32 ft })

/-- `djump`: the address is (index + 1)·`Z_A` (GP pvm.tex:265-274). -/
def djump (d : Isa) (p : Program) (s : State) (a : Nat) : Exit × State :=
  if a == haltAddr.toNat then (.halt, s)
  else if a == 0 || a > p.jumpTable.len * dynAlign || a % dynAlign != 0 then (.panic, s)
  else
    match p.jumpTable.get? (a / dynAlign - 1) with
    | some tgt => sjump d p s tgt.toNat
    | none     => (.panic, s)

/-! ## No arguments -/

/-- `trap` (GP pvm.tex:291-292). -/
def execTrap (s : State) : Exit × State := (.panic, s)
/-- `fallthrough` (GP pvm.tex:293-294). -/
def execFallthrough (d : Isa) (p : Program) (s : State) : Exit × State :=
  sjump d p s (d.nextPc p s.pc).toNat
/-- `unlikely` (GP pvm.tex:295-296). -/
def execUnlikely (d : Isa) (p : Program) (s : State) : Exit × State :=
  (.cont, { s with pc := d.nextPc p s.pc })

/-! ## One immediate -/

-- Ψ₁ moves past it (GP pvm.tex:202-204); Ψ returns the ecalli's ı (GP pvm.tex:42).
/-- `ecalli` (GP pvm.tex:313-314). -/
def execEcalli (d : Isa) (p : Program) (s : State) (x : Val) : Exit × State :=
  (.host x, { s with pc := d.nextPc p s.pc })

/-! ## One offset -/

/-- `jump` (GP pvm.tex:371-372). -/
def execJump (d : Isa) (p : Program) (s : State) (target : Val) : Exit × State :=
  sjump d p s target.toNat

/-! ## One register & one immediate -/

-- djump((reg_A + immed_X) mod 2^32)
/-- `jump_ind` (GP pvm.tex:392). -/
def execJumpInd (d : Isa) (p : Program) (s : State) (a : Reg) (x : Val) : Exit × State :=
  djump d p s ((s.reg a + x).setWidth 32).toNat

/-! ## One register, one immediate & one offset -/

/-- `load_imm_jump` (GP pvm.tex:453). -/
def execLoadImmJump (d : Isa) (p : Program) (s : State) (a : Reg) (x target : Val) : Exit × State :=
  sjump d p (s.setReg a x) target.toNat

private def doBranch (d : Isa) (p : Program) (s : State) (c : Bool) (t : Val) : Exit × State :=
  branch d p s t.toNat c

/-- `branch_eq_imm` (GP pvm.tex:454). -/
def execBranchEqImm  (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (s.reg a == x) t
/-- `branch_ne_imm` (GP pvm.tex:455). -/
def execBranchNeImm  (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (s.reg a != x) t
/-- `branch_lt_u_imm` (GP pvm.tex:456). -/
def execBranchLtUImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s ((s.reg a).ult x) t
/-- `branch_le_u_imm` (GP pvm.tex:457). -/
def execBranchLeUImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s ((s.reg a).ule x) t
/-- `branch_ge_u_imm` (GP pvm.tex:458). -/
def execBranchGeUImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (x.ule (s.reg a)) t
/-- `branch_gt_u_imm` (GP pvm.tex:459). -/
def execBranchGtUImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (x.ult (s.reg a)) t
/-- `branch_lt_s_imm` (GP pvm.tex:460). -/
def execBranchLtSImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s ((s.reg a).slt x) t
/-- `branch_le_s_imm` (GP pvm.tex:461). -/
def execBranchLeSImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s ((s.reg a).sle x) t
/-- `branch_ge_s_imm` (GP pvm.tex:462). -/
def execBranchGeSImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (x.sle (s.reg a)) t
/-- `branch_gt_s_imm` (GP pvm.tex:463-464). -/
def execBranchGtSImm (d : Isa) (p : Program) (s : State) (a : Reg) (x t : Val) : Exit × State := doBranch d p s (x.slt (s.reg a)) t

/-! ## Two registers & one offset -/

/-- `branch_eq` (GP pvm.tex:592). -/
def execBranchEq  (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s (s.reg a == s.reg b) t
/-- `branch_ne` (GP pvm.tex:593). -/
def execBranchNe  (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s (s.reg a != s.reg b) t
/-- `branch_lt_u` (GP pvm.tex:594). -/
def execBranchLtU (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s ((s.reg a).ult (s.reg b)) t
/-- `branch_lt_s` (GP pvm.tex:595). -/
def execBranchLtS (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s ((s.reg a).slt (s.reg b)) t
/-- `branch_ge_u` (GP pvm.tex:596). -/
def execBranchGeU (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s ((s.reg b).ule (s.reg a)) t
/-- `branch_ge_s` (GP pvm.tex:597-598). -/
def execBranchGeS (d : Isa) (p : Program) (s : State) (a b : Reg) (t : Val) : Exit × State := doBranch d p s ((s.reg b).sle (s.reg a)) t

/-! ## Two registers & two immediates -/

-- djump((reg_B + immed_Y) mod 2^32) on the PRIOR reg_B; reg'_A = immed_X persists.
/-- `load_imm_jump_ind` (GP pvm.tex:624-628). -/
def execLoadImmJumpInd (d : Isa) (p : Program) (s : State) (a b : Reg) (x target : Val) : Exit × State :=
  djump d p (s.setReg a x) ((s.reg b + target).setWidth 32).toNat

end Pvm.Spec
