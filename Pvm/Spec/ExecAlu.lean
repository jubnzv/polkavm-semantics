/-
Spec model — ALU & bit instruction register mutators: the "Mutations" cells of the
"Instruction Tables" (GP pvm.tex:276); smod (GP pvm.tex:732-741), rtz (GP pvm.tex:743-752). The Model sets the posterior pc.
GP `mod 2^n` ↔ `setWidth`; `sext_4` ↔ `(·).signExtend 64` on a 32-bit word.
-/
import Pvm.Common.Ast

namespace Pvm.Spec
open Pvm

/-! ## Helpers -/

/-- `signed_4(x mod 2^32)` (`\signedn{4}`, GP pvm.tex:209-215): signed interpretation of the low 32 bits. -/
@[inline] def s32 (x : Val) : Int := (x.setWidth 32).toInt

/-- Boolean → register (GP comparison results yield `0`/`1`). -/
@[inline] def b2v (c : Bool) : Val := if c then 1 else 0

/-- 64-bit all-ones `= 2^64 - 1` (GP div-by-zero result). -/
@[inline] def ones64 : Val := -1

/-- `smod` (GP pvm.tex:732-741): `b=0 ⇒ a`; else `sgn(a)·(|a| mod |b|)`. -/
def smodI (a b : Int) : Int :=
  if b == 0 then a else (Int.sign a) * ((a.natAbs % b.natAbs : Nat) : Int)

/-- `rtz` (GP pvm.tex:743-752): round toward zero ↔ `Int.tdiv`. -/
@[inline] def rtzDiv (a b : Int) : Int := Int.tdiv a b

/-! ## One register & one (extended) immediate -/

-- load_imm_64 — reg'_A = immed_X
/-- `load_imm_64` (GP pvm.tex:330-331). -/
def execLoadImm64 (s : State) (a : Reg) (x : Val) : State := s.setReg a x
-- load_imm — reg'_A = immed_X
/-- `load_imm` (GP pvm.tex:393). -/
def execLoadImm (s : State) (a : Reg) (x : Val) : State := s.setReg a x

/-! ## Two registers — dest = r_D, src = r_A -/

-- move_reg — reg'_D = reg_A
/-- `move_reg` (GP pvm.tex:485). -/
def execMoveReg (s : State) (d a : Reg) : State := s.setReg d (s.reg a)

private def popcount (x : Val) (w : Nat) : Nat :=
  (List.range w).foldl (fun acc i => acc + (if x.getLsbD i then 1 else 0)) 0
private def leadingZeros (x : Val) (w : Nat) : Nat :=
  ((List.range w).reverse.takeWhile (fun i => !x.getLsbD i)).length
private def trailingZeros (x : Val) (w : Nat) : Nat :=
  ((List.range w).takeWhile (fun i => !x.getLsbD i)).length

-- count_set_bits_64 — Σ_{i<64} bits_8(reg_A)_i
/-- `count_set_bits_64` (GP pvm.tex:486). -/
def execCountSetBits64 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (popcount (s.reg a) 64))
-- count_set_bits_32 — Σ_{i<32} bits_4(reg_A mod 2^32)_i
/-- `count_set_bits_32` (GP pvm.tex:487). -/
def execCountSetBits32 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (popcount (s.reg a) 32))
-- leading_zero_bits_64 — max n : top n bits (MSB-first) are zero
/-- `leading_zero_bits_64` (GP pvm.tex:488). -/
def execLeadingZeroBits64 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (leadingZeros (s.reg a) 64))
/-- `leading_zero_bits_32` (GP pvm.tex:489). -/
def execLeadingZeroBits32 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (leadingZeros (s.reg a) 32))
-- trailing_zero_bits_64 — max n : low n bits are zero
/-- `trailing_zero_bits_64` (GP pvm.tex:490). -/
def execTrailingZeroBits64 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (trailingZeros (s.reg a) 64))
/-- `trailing_zero_bits_32` (GP pvm.tex:491). -/
def execTrailingZeroBits32 (s : State) (d a : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 (trailingZeros (s.reg a) 32))
-- sign_extend_8 — unsigned(signed_1(reg_A mod 2^8))
/-- `sign_extend_8` (GP pvm.tex:492). -/
def execSignExtend8 (s : State) (d a : Reg) : State :=
  s.setReg d (((s.reg a).setWidth 8).signExtend 64)
/-- `sign_extend_16` (GP pvm.tex:493). -/
def execSignExtend16 (s : State) (d a : Reg) : State :=
  s.setReg d (((s.reg a).setWidth 16).signExtend 64)
-- zero_extend_16 — reg_A mod 2^16
/-- `zero_extend_16` (GP pvm.tex:494). -/
def execZeroExtend16 (s : State) (d a : Reg) : State :=
  s.setReg d ((s.reg a) &&& 0xFFFF)
-- reverse_bytes — encode_8(reg'_D)_i = encode_8(reg_A)_{7-i}
/-- `reverse_bytes` (GP pvm.tex:495). -/
def execReverseBytes (s : State) (d a : Reg) : State :=
  let x := s.reg a
  s.setReg d ((List.range 8).foldl
    (fun acc i => acc ||| (((x >>> (8 * (7 - i))) &&& 0xFF) <<< (8 * i))) 0)

/-! ## Two registers & one immediate, ALU rows — dest = r_A, src = r_B -/

-- add_imm_32 — reg'_A = sext_4((reg_B + immed_X) mod 2^32)
/-- `add_imm_32` (GP pvm.tex:531). -/
def execAddImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((s.reg b + x).setWidth 32).signExtend 64)
/-- `and_imm` (GP pvm.tex:532). -/
def execAndImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (s.reg b &&& x)
/-- `xor_imm` (GP pvm.tex:533). -/
def execXorImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (s.reg b ^^^ x)
/-- `or_imm` (GP pvm.tex:534). -/
def execOrImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (s.reg b ||| x)
-- mul_imm_32 — sext_4((reg_B · immed_X) mod 2^32)
/-- `mul_imm_32` (GP pvm.tex:535). -/
def execMulImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((s.reg b * x).setWidth 32).signExtend 64)
-- set_lt_u_imm — reg_B < immed_X
/-- `set_lt_u_imm` (GP pvm.tex:536). -/
def execSetLtUImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (b2v ((s.reg b).ult x))
-- set_lt_s_imm — signed(reg_B) < signed(immed_X)
/-- `set_lt_s_imm` (GP pvm.tex:537). -/
def execSetLtSImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (b2v ((s.reg b).slt x))
-- shlo_l_imm_32 — sext_4((reg_B · 2^(immed_X mod 32)) mod 2^32)
/-- `shlo_l_imm_32` (GP pvm.tex:538). -/
def execShloLImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((((s.reg b) <<< (x.toNat % 32)).setWidth 32).signExtend 64)
-- shlo_r_imm_32 — sext_4(⌊(reg_B mod 2^32) / 2^(immed_X mod 32)⌋)
/-- `shlo_r_imm_32` (GP pvm.tex:539). -/
def execShloRImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((s.reg b).setWidth 32 >>> (x.toNat % 32)).signExtend 64)
-- shar_r_imm_32 — unsigned(⌊signed_4(reg_B mod 2^32) / 2^(immed_X mod 32)⌋)
/-- `shar_r_imm_32` (GP pvm.tex:540). -/
def execSharRImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((s.reg b).setWidth 32 |>.sshiftRight (x.toNat % 32)).signExtend 64)
-- neg_add_imm_32 — sext_4((immed_X + 2^32 - reg_B) mod 2^32)
/-- `neg_add_imm_32` (GP pvm.tex:541). -/
def execNegAddImm32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((x - s.reg b).setWidth 32).signExtend 64)
-- set_gt_u_imm — reg_B > immed_X
/-- `set_gt_u_imm` (GP pvm.tex:542). -/
def execSetGtUImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (b2v (x.ult (s.reg b)))
-- set_gt_s_imm — signed(reg_B) > signed(immed_X)
/-- `set_gt_s_imm` (GP pvm.tex:543). -/
def execSetGtSImm (s : State) (a b : Reg) (x : Val) : State := s.setReg a (b2v (x.slt (s.reg b)))
-- shlo_l_imm_alt_32 — sext_4((immed_X · 2^(reg_B mod 32)) mod 2^32)
/-- `shlo_l_imm_alt_32` (GP pvm.tex:544). -/
def execShloLImmAlt32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((x <<< ((s.reg b).toNat % 32)).setWidth 32).signExtend 64)
-- shlo_r_imm_alt_32 — sext_4(⌊(immed_X mod 2^32) / 2^(reg_B mod 32)⌋)
/-- `shlo_r_imm_alt_32` (GP pvm.tex:545). -/
def execShloRImmAlt32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((x.setWidth 32 >>> ((s.reg b).toNat % 32)).signExtend 64)
-- shar_r_imm_alt_32 — unsigned(⌊signed_4(immed_X mod 2^32) / 2^(reg_B mod 32)⌋)
/-- `shar_r_imm_alt_32` (GP pvm.tex:546). -/
def execSharRImmAlt32 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((x.setWidth 32 |>.sshiftRight ((s.reg b).toNat % 32)).signExtend 64)
-- cmov_iz_imm — immed_X if reg_B=0 else reg_A
/-- `cmov_iz_imm` (GP pvm.tex:547-550). -/
def execCmovIzImm (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (if s.reg b == 0 then x else s.reg a)
-- cmov_nz_imm — immed_X if reg_B≠0 else reg_A
/-- `cmov_nz_imm` (GP pvm.tex:551-554). -/
def execCmovNzImm (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (if s.reg b != 0 then x else s.reg a)
-- add_imm_64 — (reg_B + immed_X) mod 2^64
/-- `add_imm_64` (GP pvm.tex:555). -/
def execAddImm64 (s : State) (a b : Reg) (x : Val) : State := s.setReg a (s.reg b + x)
-- mul_imm_64 — (reg_B · immed_X) mod 2^64
/-- `mul_imm_64` (GP pvm.tex:556). -/
def execMulImm64 (s : State) (a b : Reg) (x : Val) : State := s.setReg a (s.reg b * x)
-- shlo_l_imm_64 — sext_8((reg_B · 2^(immed_X mod 64)) mod 2^64)  [sext_8 = id]
/-- `shlo_l_imm_64` (GP pvm.tex:558). -/
def execShloLImm64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (s.reg b <<< (x.toNat % 64))
-- shlo_r_imm_64 — sext_8(⌊reg_B / 2^(immed_X mod 64)⌋)
/-- `shlo_r_imm_64` (GP pvm.tex:559). -/
def execShloRImm64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (s.reg b >>> (x.toNat % 64))
-- shar_r_imm_64 — unsigned(⌊signed(reg_B) / 2^(immed_X mod 64)⌋)
/-- `shar_r_imm_64` (GP pvm.tex:560). -/
def execSharRImm64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((s.reg b).sshiftRight (x.toNat % 64))
-- neg_add_imm_64 — (immed_X + 2^64 - reg_B) mod 2^64
/-- `neg_add_imm_64` (GP pvm.tex:561). -/
def execNegAddImm64 (s : State) (a b : Reg) (x : Val) : State := s.setReg a (x - s.reg b)
-- shlo_l_imm_alt_64 — (immed_X · 2^(reg_B mod 64)) mod 2^64
/-- `shlo_l_imm_alt_64` (GP pvm.tex:562). -/
def execShloLImmAlt64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (x <<< ((s.reg b).toNat % 64))
-- shlo_r_imm_alt_64 — ⌊immed_X / 2^(reg_B mod 64)⌋
/-- `shlo_r_imm_alt_64` (GP pvm.tex:563). -/
def execShloRImmAlt64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (x >>> ((s.reg b).toNat % 64))
-- shar_r_imm_alt_64 — unsigned(⌊signed(immed_X) / 2^(reg_B mod 64)⌋)
/-- `shar_r_imm_alt_64` (GP pvm.tex:564). -/
def execSharRImmAlt64 (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (x.sshiftRight ((s.reg b).toNat % 64))
-- rot_r_64_imm — bits_8(reg'_A)_i = bits_8(reg_B)_{(i+immed_X) mod 64}
/-- `rot_r_64_imm` (GP pvm.tex:565). -/
def execRotR64Imm (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((s.reg b).rotateRight (x.toNat % 64))
-- rot_r_64_imm_alt — rotate immed_X right by reg_B
/-- `rot_r_64_imm_alt` (GP pvm.tex:566). -/
def execRotR64ImmAlt (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (x.rotateRight ((s.reg b).toNat % 64))
-- rot_r_32_imm — sext_4(rotate low-32 of reg_B right by immed_X)
/-- `rot_r_32_imm` (GP pvm.tex:567). -/
def execRotR32Imm (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a ((((s.reg b).setWidth 32).rotateRight (x.toNat % 32)).signExtend 64)
-- rot_r_32_imm_alt — sext_4(rotate low-32 of immed_X right by reg_B)
/-- `rot_r_32_imm_alt` (GP pvm.tex:568-569). -/
def execRotR32ImmAlt (s : State) (a b : Reg) (x : Val) : State :=
  s.setReg a (((x.setWidth 32).rotateRight ((s.reg b).toNat % 32)).signExtend 64)

/-! ## Three registers — dest = r_D, src = r_A, r_B -/

-- add_32 — sext_4((reg_A + reg_B) mod 2^32)
/-- `add_32` (GP pvm.tex:652). -/
def execAdd32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a + s.reg b).setWidth 32).signExtend 64)
-- sub_32 — sext_4((reg_A + 2^32 - (reg_B mod 2^32)) mod 2^32)
/-- `sub_32` (GP pvm.tex:653). -/
def execSub32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a - s.reg b).setWidth 32).signExtend 64)
-- mul_32 — sext_4((reg_A · reg_B) mod 2^32)
/-- `mul_32` (GP pvm.tex:654). -/
def execMul32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a * s.reg b).setWidth 32).signExtend 64)
-- div_u_32 — 2^64-1 if (reg_B mod 2^32)=0 else sext_4(⌊(reg_A mod 2^32)/(reg_B mod 2^32)⌋)
/-- `div_u_32` (GP pvm.tex:655-658). -/
def execDivU32 (s : State) (a b d : Reg) : State :=
  let bb := (s.reg b).setWidth 32
  s.setReg d (if bb == 0 then ones64 else (((s.reg a).setWidth 32 / bb).signExtend 64))
-- div_s_32 — corners ÷0 ⇒ 2^64-1, MIN/−1 ⇒ unsigned(a); else unsigned(rtz(a÷b))
/-- `div_s_32` (GP pvm.tex:659-664). -/
def execDivS32 (s : State) (a b d : Reg) : State :=
  let av := s32 (s.reg a); let bv := s32 (s.reg b)
  s.setReg d (if bv == 0 then ones64
              else if av == -(2^31) && bv == -1 then unsigned av
              else unsigned (rtzDiv av bv))
-- rem_u_32 — reg_A mod 2^32 if (reg_B mod 2^32)=0 else (reg_A mod 2^32) mod (reg_B mod 2^32)
/-- `rem_u_32` (GP pvm.tex:665-668). -/
def execRemU32 (s : State) (a b d : Reg) : State :=
  let aa := (s.reg a).setWidth 32; let bb := (s.reg b).setWidth 32
  s.setReg d (if bb == 0 then aa.signExtend 64 else (aa % bb).signExtend 64)
-- rem_s_32 — 0 if MIN/−1 else unsigned(smod(a,b))
/-- `rem_s_32` (GP pvm.tex:669-673). -/
def execRemS32 (s : State) (a b d : Reg) : State :=
  let av := s32 (s.reg a); let bv := s32 (s.reg b)
  s.setReg d (if av == -(2^31) && bv == -1 then 0 else unsigned (smodI av bv))
-- shlo_l_32 — sext_4((reg_A · 2^(reg_B mod 32)) mod 2^32)
/-- `shlo_l_32` (GP pvm.tex:674). -/
def execShloL32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a <<< ((s.reg b).toNat % 32)).setWidth 32).signExtend 64)
-- shlo_r_32 — sext_4(⌊(reg_A mod 2^32)/2^(reg_B mod 32)⌋)
/-- `shlo_r_32` (GP pvm.tex:675). -/
def execShloR32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a).setWidth 32 >>> ((s.reg b).toNat % 32)).signExtend 64)
-- shar_r_32 — unsigned(⌊signed_4(reg_A mod 2^32)/2^(reg_B mod 32)⌋)
/-- `shar_r_32` (GP pvm.tex:676). -/
def execSharR32 (s : State) (a b d : Reg) : State :=
  s.setReg d (((s.reg a).setWidth 32 |>.sshiftRight ((s.reg b).toNat % 32)).signExtend 64)
/-- `add_64` (GP pvm.tex:678). -/
def execAdd64 (s : State) (a b d : Reg) : State := s.setReg d (s.reg a + s.reg b)
/-- `sub_64` (GP pvm.tex:679). -/
def execSub64 (s : State) (a b d : Reg) : State := s.setReg d (s.reg a - s.reg b)
/-- `mul_64` (GP pvm.tex:680). -/
def execMul64 (s : State) (a b d : Reg) : State := s.setReg d (s.reg a * s.reg b)
-- div_u_64 — 2^64-1 if reg_B=0 else ⌊reg_A/reg_B⌋
/-- `div_u_64` (GP pvm.tex:681-684). -/
def execDivU64 (s : State) (a b d : Reg) : State :=
  s.setReg d (if s.reg b == 0 then ones64 else s.reg a / s.reg b)
-- div_s_64 — corners ÷0, MIN/−1; else unsigned(rtz(signed÷signed))
/-- `div_s_64` (GP pvm.tex:685-689). -/
def execDivS64 (s : State) (a b d : Reg) : State :=
  s.setReg d (if s.reg b == 0 then ones64
              else if (s.reg a).toInt == -(2^63) && (s.reg b).toInt == -1 then s.reg a
              else unsigned (rtzDiv (s.reg a).toInt (s.reg b).toInt))
-- rem_u_64 — reg_A if reg_B=0 else reg_A mod reg_B
/-- `rem_u_64` (GP pvm.tex:690-693). -/
def execRemU64 (s : State) (a b d : Reg) : State :=
  s.setReg d (if s.reg b == 0 then s.reg a else s.reg a % s.reg b)
-- rem_s_64 — 0 if MIN/−1 else unsigned(smod(signed,signed))
/-- `rem_s_64` (GP pvm.tex:694-697). -/
def execRemS64 (s : State) (a b d : Reg) : State :=
  s.setReg d (if (s.reg a).toInt == -(2^63) && (s.reg b).toInt == -1 then 0
              else unsigned (smodI (s.reg a).toInt (s.reg b).toInt))
/-- `shlo_l_64` (GP pvm.tex:698). -/
def execShloL64 (s : State) (a b d : Reg) : State :=
  s.setReg d (s.reg a <<< ((s.reg b).toNat % 64))
/-- `shlo_r_64` (GP pvm.tex:699). -/
def execShloR64 (s : State) (a b d : Reg) : State :=
  s.setReg d (s.reg a >>> ((s.reg b).toNat % 64))
/-- `shar_r_64` (GP pvm.tex:700). -/
def execSharR64 (s : State) (a b d : Reg) : State :=
  s.setReg d ((s.reg a).sshiftRight ((s.reg b).toNat % 64))
/-- `and` (GP pvm.tex:702). -/
def execAnd (s : State) (a b d : Reg) : State := s.setReg d (s.reg a &&& s.reg b)
/-- `xor` (GP pvm.tex:703). -/
def execXor (s : State) (a b d : Reg) : State := s.setReg d (s.reg a ^^^ s.reg b)
/-- `or` (GP pvm.tex:704). -/
def execOr (s : State) (a b d : Reg) : State := s.setReg d (s.reg a ||| s.reg b)
-- mul_upper_s_s — unsigned(⌊(signed·signed)/2^64⌋)
/-- `mul_upper_s_s` (GP pvm.tex:705). -/
def execMulUpperSS (s : State) (a b d : Reg) : State :=
  s.setReg d (unsigned (Int.fdiv ((s.reg a).toInt * (s.reg b).toInt) (2^64)))
-- mul_upper_u_u — ⌊(reg_A·reg_B)/2^64⌋
/-- `mul_upper_u_u` (GP pvm.tex:706). -/
def execMulUpperUU (s : State) (a b d : Reg) : State :=
  s.setReg d (BitVec.ofNat 64 ((s.reg a).toNat * (s.reg b).toNat / 2^64))
-- mul_upper_s_u — unsigned(⌊(signed·reg_B)/2^64⌋)
/-- `mul_upper_s_u` (GP pvm.tex:707). -/
def execMulUpperSU (s : State) (a b d : Reg) : State :=
  s.setReg d (unsigned (Int.fdiv ((s.reg a).toInt * ((s.reg b).toNat : Int)) (2^64)))
/-- `set_lt_u` (GP pvm.tex:708). -/
def execSetLtU (s : State) (a b d : Reg) : State := s.setReg d (b2v ((s.reg a).ult (s.reg b)))
/-- `set_lt_s` (GP pvm.tex:709). -/
def execSetLtS (s : State) (a b d : Reg) : State := s.setReg d (b2v ((s.reg a).slt (s.reg b)))
-- cmov_iz — reg_A if reg_B=0 else reg_D
/-- `cmov_iz` (GP pvm.tex:710-713). -/
def execCmovIz (s : State) (a b d : Reg) : State :=
  s.setReg d (if s.reg b == 0 then s.reg a else s.reg d)
-- cmov_nz — reg_A if reg_B≠0 else reg_D
/-- `cmov_nz` (GP pvm.tex:714-717). -/
def execCmovNz (s : State) (a b d : Reg) : State :=
  s.setReg d (if s.reg b != 0 then s.reg a else s.reg d)
-- rot_l_64 — bits_8(reg'_D)_{(i+reg_B) mod 64} = bits_8(reg_A)_i
/-- `rot_l_64` (GP pvm.tex:718). -/
def execRotL64 (s : State) (a b d : Reg) : State :=
  s.setReg d ((s.reg a).rotateLeft ((s.reg b).toNat % 64))
-- rot_l_32 — sext_4(rotate low-32 of reg_A left by reg_B)
/-- `rot_l_32` (GP pvm.tex:719). -/
def execRotL32 (s : State) (a b d : Reg) : State :=
  s.setReg d ((((s.reg a).setWidth 32).rotateLeft ((s.reg b).toNat % 32)).signExtend 64)
/-- `rot_r_64` (GP pvm.tex:720). -/
def execRotR64 (s : State) (a b d : Reg) : State :=
  s.setReg d ((s.reg a).rotateRight ((s.reg b).toNat % 64))
-- rot_r_32 — sext_4(rotate low-32 of reg_A right by reg_B)
/-- `rot_r_32` (GP pvm.tex:721). -/
def execRotR32 (s : State) (a b d : Reg) : State :=
  s.setReg d ((((s.reg a).setWidth 32).rotateRight ((s.reg b).toNat % 32)).signExtend 64)
-- and_inv — reg_A ∧ ¬reg_B
/-- `and_inv` (GP pvm.tex:722). -/
def execAndInv (s : State) (a b d : Reg) : State := s.setReg d (s.reg a &&& ~~~(s.reg b))
-- or_inv — reg_A ∨ ¬reg_B
/-- `or_inv` (GP pvm.tex:723). -/
def execOrInv (s : State) (a b d : Reg) : State := s.setReg d (s.reg a ||| ~~~(s.reg b))
-- xnor — ¬(reg_A ⊕ reg_B)
/-- `xnor` (GP pvm.tex:724). -/
def execXnor (s : State) (a b d : Reg) : State := s.setReg d (~~~(s.reg a ^^^ s.reg b))
-- max — unsigned(max(signed reg_A, signed reg_B))
/-- `max` (GP pvm.tex:725). -/
def execMax (s : State) (a b d : Reg) : State :=
  s.setReg d (if (s.reg a).slt (s.reg b) then s.reg b else s.reg a)
/-- `max_u` (GP pvm.tex:726). -/
def execMaxU (s : State) (a b d : Reg) : State :=
  s.setReg d (if (s.reg a).ult (s.reg b) then s.reg b else s.reg a)
-- min — unsigned(min(signed reg_A, signed reg_B))
/-- `min` (GP pvm.tex:727). -/
def execMin (s : State) (a b d : Reg) : State :=
  s.setReg d (if (s.reg a).slt (s.reg b) then s.reg a else s.reg b)
/-- `min_u` (GP pvm.tex:728-729). -/
def execMinU (s : State) (a b d : Reg) : State :=
  s.setReg d (if (s.reg a).ult (s.reg b) then s.reg a else s.reg b)

end Pvm.Spec
