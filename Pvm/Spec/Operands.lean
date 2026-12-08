/-
Operand decoding, the "Instruction Tables" preambles (GP pvm.tex:276-281). GP's `ζ_{ı+1+k}` is `arg p x k` here.
-/
import Pvm.Common.Ast

namespace Pvm.Spec
open Pvm

/-- ζ (eq:instructions, GP pvm.tex:104-106). -/
def codeByte (p : Program) (i : Nat) : UInt8 := p.code[i]?.getD 0

/-- `E_l⁻¹` over ζ (GP serialization.tex:106-114). -/
def decodeBytes (p : Program) (start len : Nat) : Nat :=
  (List.range len).foldl (fun acc i => acc + (codeByte p (start + i)).toNat * 256 ^ i) 0

/-- `sext_l`: immediates are little-endian with elided high octets copying the sign bit (eq:signedextension, GP pvm.tex:240-246). -/
def sextVal (l raw : Nat) : Val := (BitVec.ofNat (8 * l) raw).signExtend 64

/-- `E_8⁻¹` (GP pvm.tex:321). -/
def zextVal (raw : Nat) : Val := BitVec.ofNat 64 raw

/-- `min(12, ζ mod 16)` (GP pvm.tex:319). -/
def regLo (b : UInt8) : Reg := ⟨min 12 (b.toNat % 16), by omega⟩
/-- `min(12, ⌊ζ / 16⌋)` (GP pvm.tex:473). -/
def regHi (b : UInt8) : Reg := ⟨min 12 (b.toNat / 16), by omega⟩

/-- Opcode at `i` (ı), first argument octet at `a`, `l` argument octets (ℓ) (GP pvm.tex:279-281). -/
structure Site where
  i : Nat
  a : Nat
  l : Nat

/-- `ζ_{ı+1+k}` (GP pvm.tex:104-106). -/
def arg (p : Program) (x : Site) (k : Nat) : UInt8 := codeByte p (x.a + k)

/-- `sext_l(E_l⁻¹(ζ_{ı+1+k..+l}))` (GP pvm.tex:303). -/
def imm (p : Program) (x : Site) (k l : Nat) : Val := sextVal l (decodeBytes p (x.a + k) l)

/-- `ı + 𝒵_l(E_l⁻¹(ζ_{ı+1+k..+l}))` (GP pvm.tex:361). -/
def off (p : Program) (x : Site) (k l : Nat) : Val :=
  BitVec.ofNat 64 x.i + sextVal l (decodeBytes p (x.a + k) l)

/-- `ν_X` (GP pvm.tex:300-305). -/
def oneImm (p : Program) (x : Site) : Val := imm p x 0 (min 4 x.l)

/-- `(r_A, ν_X)` (GP pvm.tex:318-322). -/
def regExtImm (p : Program) (x : Site) : Reg × Val :=
  (regLo (arg p x 0), zextVal (decodeBytes p (x.a + 1) 8))

/-- `(ν_X, ν_Y)` (GP pvm.tex:335-342). -/
def twoImm (p : Program) (x : Site) : Val × Val :=
  let lX := min 4 ((arg p x 0).toNat % 8)
  (imm p x 1 lX, imm p x (1 + lX) (min 4 (x.l - lX - 1)))

/-- `ν_X` (GP pvm.tex:358-363). -/
def oneOffset (p : Program) (x : Site) : Val := off p x 0 (min 4 x.l)

/-- `(r_A, ν_X)` (GP pvm.tex:376-384). -/
def regImm (p : Program) (x : Site) : Reg × Val :=
  (regLo (arg p x 0), imm p x 1 (min 4 (x.l - 1)))

/-- `(r_A, ν_X, ν_Y)` (GP pvm.tex:409-419). -/
def regTwoImm (p : Program) (x : Site) : Reg × Val × Val :=
  let lX := min 4 ((arg p x 0).toNat / 16 % 8)
  (regLo (arg p x 0), imm p x 1 lX, imm p x (1 + lX) (min 4 (x.l - lX - 1)))

/-- `(r_A, ν_X, ν_Y)` (GP pvm.tex:435-445). -/
def regImmOffset (p : Program) (x : Site) : Reg × Val × Val :=
  let lX := min 4 ((arg p x 0).toNat / 16 % 8)
  (regLo (arg p x 0), imm p x 1 lX, off p x (1 + lX) (min 4 (x.l - lX - 1)))

/-- `(r_D, r_A)` (GP pvm.tex:468-477). -/
def twoReg (p : Program) (x : Site) : Reg × Reg := (regLo (arg p x 0), regHi (arg p x 0))

/-- `(r_A, r_B, ν_X)` (GP pvm.tex:501-512). -/
def twoRegImm (p : Program) (x : Site) : Reg × Reg × Val :=
  (regLo (arg p x 0), regHi (arg p x 0), imm p x 1 (min 4 (x.l - 1)))

/-- `(r_A, r_B, ν_X)` (GP pvm.tex:573-584). -/
def twoRegOffset (p : Program) (x : Site) : Reg × Reg × Val :=
  (regLo (arg p x 0), regHi (arg p x 0), off p x 1 (min 4 (x.l - 1)))

/-- `(r_A, r_B, ν_X, ν_Y)` (GP pvm.tex:603-616). -/
def twoRegTwoImm (p : Program) (x : Site) : Reg × Reg × Val × Val :=
  let lX := min 4 ((arg p x 1).toNat % 8)
  (regLo (arg p x 0), regHi (arg p x 0), imm p x 2 lX, imm p x (2 + lX) (min 4 (x.l - lX - 2)))

/-- `(r_A, r_B, r_D)` (GP pvm.tex:632-644). -/
def threeReg (p : Program) (x : Site) : Reg × Reg × Reg :=
  (regLo (arg p x 0), regHi (arg p x 0), regLo (arg p x 1))

/-- An operand group bound to the mnemonic it builds. -/
abbrev Op := Option (Program → Site → Instr)
/-- Instructions without arguments (GP pvm.tex:283). -/
def g0 (c : Instr) : Op := some fun _ _ => c
/-- One immediate (GP pvm.tex:299). -/
def gI (f : Val → Instr) : Op := some fun p x => f (oneImm p x)
/-- One register and one extended width immediate (GP pvm.tex:317). -/
def gRE (f : Reg → Val → Instr) : Op := some fun p x => let (a, v) := regExtImm p x; f a v
/-- Two immediates (GP pvm.tex:334). -/
def gII (f : Val → Val → Instr) : Op := some fun p x => let (u, v) := twoImm p x; f u v
/-- One offset (GP pvm.tex:357). -/
def gO (f : Val → Instr) : Op := some fun p x => f (oneOffset p x)
/-- One register & one immediate (GP pvm.tex:375). -/
def gRI (f : Reg → Val → Instr) : Op := some fun p x => let (a, v) := regImm p x; f a v
/-- One register & two immediates (GP pvm.tex:408). -/
def gRII (f : Reg → Val → Val → Instr) : Op :=
  some fun p x => let (a, u, v) := regTwoImm p x; f a u v
/-- One register, one immediate and one offset (GP pvm.tex:434). -/
def gRIO (f : Reg → Val → Val → Instr) : Op :=
  some fun p x => let (a, u, v) := regImmOffset p x; f a u v
/-- Two registers (GP pvm.tex:467). -/
def gRR (f : Reg → Reg → Instr) : Op := some fun p x => let (d, a) := twoReg p x; f d a
/-- Two registers & one immediate (GP pvm.tex:500). -/
def gRRI (f : Reg → Reg → Val → Instr) : Op :=
  some fun p x => let (a, b, v) := twoRegImm p x; f a b v
/-- Two registers & one offset (GP pvm.tex:572). -/
def gRRO (f : Reg → Reg → Val → Instr) : Op :=
  some fun p x => let (a, b, v) := twoRegOffset p x; f a b v
/-- Two registers and two immediates (GP pvm.tex:601). -/
def gRRII (f : Reg → Reg → Val → Val → Instr) : Op :=
  some fun p x => let (a, b, u, v) := twoRegTwoImm p x; f a b u v
/-- Three registers (GP pvm.tex:631). -/
def gRRR (f : Reg → Reg → Reg → Instr) : Op :=
  some fun p x => let (a, b, d) := threeReg p x; f a b d

end Pvm.Spec
