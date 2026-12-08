/-
Bit-width helpers.
Sign/unsigned conversions `𝒵` (GP pvm.tex:206; eq:signedfunc, GP pvm.tex:207-219) and sign extension `sext` (eq:signedextension, GP pvm.tex:241-246).
-/
namespace Pvm

/-- A 64-bit register value (`pvmreg`, eq:gasregentry, GP overview.tex:167-170; GP overview.tex:174). -/
abbrev Val  := BitVec 64
/-- A 32-bit address / instruction counter (the PVM address space is `mod 2^32`, GP overview.tex:175-181). -/
abbrev Addr := BitVec 32

/-- Sign-extend a `w`-bit word to a 64-bit register value (`sext`, GP pvm.tex:241-246). -/
@[inline] def sext {w : Nat} (x : BitVec w) : Val := x.signExtend 64

/-- Zero-extend / truncate a `w`-bit word to a 64-bit register value. -/
@[inline] def zext {w : Nat} (x : BitVec w) : Val := x.setWidth 64

/-- Signed (two's-complement) interpretation of a register (`𝒵`, GP pvm.tex:209-215), in `[-2^63, 2^63)`. -/
@[inline] def signed (x : Val) : Int := x.toInt

/-- Unsigned re-encoding of an `Int` into a 64-bit register (`𝒵⁻¹`, GP pvm.tex:216-219). -/
@[inline] def unsigned (a : Int) : Val := BitVec.ofInt 64 a

end Pvm
