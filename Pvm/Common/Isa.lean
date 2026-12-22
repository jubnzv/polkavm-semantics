/-
The ISA. Semantics, Ψ and gas see the encoding only through these six functions.
-/
import Pvm.Common.Ast

namespace Pvm

structure Isa where
  /-- v_blob(c, k, 0) (GP pvm.tex:59-67); `false` ⇒ Ψ panics on its first step. -/
  valid           : Program → Bool
  /-- The instruction at `ı`; `none` ⇒ Ψ₁ panics. -/
  decode          : Program → Addr → Option Instr
  /-- The default successor ı' (GP pvm.tex:202-204). -/
  nextPc          : Program → Addr → Addr
  /-- `j ∈ ϖ` (GP pvm.tex:137-139). -/
  isBlockStart    : Program → Nat → Bool
  /-- 𝔏 (GP pvm.tex:143-148). -/
  basicBlockStart : Program → Addr → Addr
  /-- The octet is this ISA's opcode for `trap` or `unlikely`, as 𝔟 tests it (GP pvm.tex:1182). -/
  trapOrUnlikely  : UInt8 → Bool

end Pvm
