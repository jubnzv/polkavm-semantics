/-
Core PVM state types.

Registers and RAM are modelled as total functions: this keeps the spec free of external
dependencies, and reads are computable. `State` is deliberately not `DecidableEq`; compare
specific registers and bytes instead.

Reference: "Basic Definition" (GP pvm.tex:5) and RAM (eq:pvmmemory, GP overview.tex:175-183).
-/
import Pvm.Common.Bits

namespace Pvm

/-- Register index. RA=0, SP=1, T0..T2, S0..S1, A0=7, A1=8, A2..A5. There is no `x0` (GP overview.tex:174). -/
abbrev Reg := Fin 13

/-! ## Constants (GP definitions.tex:298-303) -/

def pageShift : Nat  := 12
def pageSize  : Nat  := 4096          -- Z_P (GP definitions.tex:302)
def zoneSize  : Nat  := 65536         -- Z_Z = 2^16 (GP definitions.tex:303)
def inputSize : Nat  := 16777216      -- Z_I = 2^24 (GP definitions.tex:300)
def maxCode   : Nat  := 33554432      -- Z_C = 2^25 (GP definitions.tex:299)
def maxJumps  : Nat  := 16777216      -- Z_J = 2^24 (GP definitions.tex:301)
def haltAddr  : Addr := 0xFFFF0000    -- 2^32 - 2^16 (a djump here ⇒ halt, GP pvm.tex:270)
def dynAlign  : Nat  := 2             -- dynamic-jump alignment factor (GP definitions.tex:298)

example : maxCode = 2 ^ 25 := by decide
example : maxJumps = 2 ^ 24 := by decide

/-- Per-page access permission `{W, R, ∅}`: mutable, immutable or inaccessible (GP overview.tex:175-183). Absence of `r`/`w` ⇒ the page is unmapped. -/
inductive Access | inaccessible | r | w
  deriving DecidableEq, Repr, Inhabited

/-- PVM exit reason `ε` (GP pvm.tex:77, GP overview.tex:191-198). `cont` is Ψ₁'s internal "keep going" marker. -/
inductive Exit
  | cont
  | halt
  | panic
  | oog
  | fault (page : Addr)
  | host  (id : Val)
  deriving DecidableEq, Repr, Inhabited

/-- RAM `μ` (eq:pvmmemory, GP overview.tex:175-183): a byte per 32-bit address, and a permission per page (keyed by `addr >>> pageShift`). -/
structure Mem where
  value  : Addr → UInt8
  access : Addr → Access
  deriving Inhabited

@[inline] def Mem.readByte (m : Mem) (a : Addr) : UInt8 := m.value a
@[inline] def Mem.accessAt (m : Mem) (a : Addr) : Access := m.access (a >>> pageShift)
@[inline] def Mem.writeByte (m : Mem) (a : Addr) (b : UInt8) : Mem :=
  { m with value := fun a' => if a' = a then b else m.value a' }

/-- `ℕ_{a..+n} ⊆ V_μ` (GP pvm.tex:875; `V_μ`, GP overview.tex:184-187); no index from 2^32 up has a page. -/
def Mem.readable (m : Mem) (a n : Nat) : Bool :=
  n == 0 || a + n ≤ 2 ^ 32 &&
    (List.range' (a / pageSize) ((a + n - 1) / pageSize + 1 - a / pageSize)).all
      fun q => m.access (BitVec.ofNat 32 q) != .inaccessible

/-- `μ_{a..+n}`. -/
def Mem.read (m : Mem) (a n : Nat) : Array UInt8 :=
  (Array.range n).map fun k => m.value (BitVec.ofNat 32 (a + k))

/-- The Ψ machine configuration. The program blob is threaded separately (see `Program`). -/
structure State where
  pc      : Addr        -- ı, an octet offset into the instruction data
  gas     : Int         -- ξ (GP overview.tex:166-170), wider than ℕ_G; a charge that would take it below 0 is oog
  charged : Bool        -- whether the current basic block's gas has been charged
  regs    : Reg → Val   -- ω
  mem     : Mem         -- μ
  deriving Inhabited

@[inline] def State.reg (s : State) (r : Reg) : Val := s.regs r
@[inline] def State.setReg (s : State) (r : Reg) (v : Val) : State :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- The dynamic jump table `j` (GP pvm.tex:53-54): `len` entries, `entries` then zeros. With `z = 0` every
    entry is `E₀ = []`, so only `Z_J` bounds `len`. -/
structure JumpTable where
  len     : Nat
  entries : Array Val
  deriving Inhabited, Repr

def JumpTable.ofArray (a : Array Val) : JumpTable := { len := a.size, entries := a }

/-- `j_i`. -/
def JumpTable.get? (t : JumpTable) (i : Nat) : Option Val :=
  if i < t.len then some (t.entries[i]?.getD 0) else none

/-- A decoded PVM program blob: instruction data `c`, opcode bitmask `k`, jump table `j`.
    `bitmask` is empty for an ISA that does not use one. -/
structure Program where
  code      : Array UInt8
  bitmask   : Array Bool
  jumpTable : JumpTable
  deriving Inhabited, Repr

end Pvm
