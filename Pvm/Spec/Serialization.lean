/-
The codec `E` ("Serialization Codec", GP serialization.tex:1) and its inverse on the terms program blobs use.
Exactly one value is encoded into any octet sequence (GP serialization.tex:5): each decoder re-encodes what it read
and rejects octets `E` would not have produced.
-/
import Pvm.Common.Types

namespace Pvm.Spec
open Pvm

/-- `E_l` (GP serialization.tex:105-114). -/
def encFixed (l x : Nat) : List UInt8 := (List.range l).map fun t => (x / 256 ^ t % 256).toUInt8

/-- `E` on naturals below 2^64 (GP serialization.tex:33-43). -/
def encNat (x : Nat) : List UInt8 :=
  if x = 0 then [0]
  else match (List.range 8).find? fun l => 2 ^ (7 * l) ≤ x && x < 2 ^ (7 * (l + 1)) with
    | some l => (2 ^ 8 - 2 ^ (8 - l) + x / 2 ^ (8 * l)).toUInt8 :: encFixed l (x % 2 ^ (8 * l))
    | none   => 255 :: encFixed 8 x

/-- `E` on bit sequences (GP serialization.tex:70-79). -/
def encBits (k : List Bool) : List UInt8 :=
  (List.range ((k.length + 7) / 8)).map fun o =>
    ((List.range 8).foldl (fun a t => a + if k.getD (8 * o + t) false then 2 ^ t else 0) 0).toUInt8

/-- The natural `E_|o|` encodes as `o` (GP serialization.tex:106-114). -/
def ofLE (o : Array UInt8) : Nat := o.foldr (fun v a => v.toNat + 256 * a) 0

/-- `n` octets at `i`, and the index past them (GP serialization.tex:13-16). -/
def octetsAt (b : Array UInt8) (i n : Nat) : Option (Array UInt8 × Nat) :=
  if i + n ≤ b.size then some (b.extract i (i + n), i + n) else none

/-- `E_l⁻¹` at `i` (GP serialization.tex:106-114). -/
def fixedAt (b : Array UInt8) (i l : Nat) : Option (Nat × Nat) := do
  let (o, n) ← octetsAt b i l
  pure (ofLE o, n)

/-- `E⁻¹` on naturals at `i`: the leading ones of the first octet give the length (GP serialization.tex:33-43). -/
def natAt (b : Array UInt8) (i : Nat) : Option (Nat × Nat) := do
  let h := (← b[i]?).toNat
  let l := ((List.range 8).takeWhile fun t => h.testBit (7 - t)).length
  let (lo, n) ← fixedAt b (i + 1) l
  let x := h % 2 ^ (7 - l) * 2 ^ (8 * l) + lo
  guard ((b.extract i n).toList == encNat x)
  pure (x, n)

/-- `E⁻¹` on a bit sequence of length `n` at `i` (GP serialization.tex:70-79). -/
def bitsAt (b : Array UInt8) (i n : Nat) : Option (Array Bool × Nat) := do
  let (o, m) ← octetsAt b i ((n + 7) / 8)
  let k := (List.range n).map fun t => (o[t / 8]?.getD 0).toNat.testBit (t % 8)
  guard (encBits k == o.toList)
  pure (k.toArray, m)

theorem octetsAt_size {b o : Array UInt8} {i l n : Nat} (h : octetsAt b i l = some (o, n)) :
    o.size = l := by
  simp only [octetsAt] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, Array.size_extract]; omega
  · simp at h

end Pvm.Spec
