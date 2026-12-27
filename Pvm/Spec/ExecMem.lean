/-
Spec model — loads/stores and ε^μ (GP pvm.tex:172-182), an index below 2^16 being always inaccessible (GP pvm.tex:170).
On fault/panic the PRIOR state is returned. On `cont` the Model advances the pc.
-/
import Pvm.Common.Ast
import Pvm.Spec.Operands

namespace Pvm.Spec
open Pvm

/-! ## ε^μ — memory-access exception (GP pvm.tex:170, GP pvm.tex:172-182) -/

-- GP access per page is W, R or ∅: readable(μ) = {R, W}, writable(μ) = {W} (GP overview.tex:184-189).
def isReadable : Access → Bool | .r => true | .w => true | .inaccessible => false
def isWritable : Access → Bool | .w => true | _ => false

-- GP pvm.tex:170 (and the TODO #446 at GP pvm.tex:3): an index below 2^16 is ALWAYS inaccessible,
-- regardless of the page tag. It panics only if it is min(𝐱), taken before mod 2^32 (graypaper#603).
-- GP pvm.tex:180: μ is CYCLIC (μ^↺), so the constituent indices 𝐫/𝐰 are RAW (unwrapped) naturals
-- {A, A+1, …} (A+i may reach 2^32). Accessibility is looked up at the cyclic address (x mod 2^32),
-- but the index kept in 𝐱 is the RAW x — `min(𝐱)` is over raw indices, reduced mod 2^32 only at the
-- panic/fault test (GP pvm.tex:177-180).
def addrBadRead (m : Mem) (x : Nat) : Bool :=
  x % 2 ^ 32 < zoneSize || !(isReadable (m.accessAt (BitVec.ofNat 32 x)))
def addrBadWrite (m : Mem) (x : Nat) : Bool :=
  x % 2 ^ 32 < zoneSize || !(isWritable (m.accessAt (BitVec.ofNat 32 x)))

/-- ε^μ (GP pvm.tex:172-182). `reads`/`writes` are the RAW constituent byte indices (GP 𝐫/𝐰; cyclic μ, so
    an index may be ≥ 2^32). The lowest bad index decides panic-vs-fault, reduced mod 2^32 only at
    the test — NOT per byte. `.cont` ⇒ access permitted; otherwise the panic/fault to surface. -/
def emu (m : Mem) (reads writes : List Nat) : Exit :=
  let bad := (reads.filter (addrBadRead m)) ++ (writes.filter (addrBadWrite m))
  match bad with
  | []      => .cont
  | x0 :: _ =>
    let mn := (bad.foldl (fun acc x => min acc x) x0) % 2 ^ 32
    if mn < zoneSize then .panic
    else .fault (BitVec.ofNat 32 (pageSize * (mn / pageSize)))

/-! ## Little-endian byte access (`E_l`, GP serialization.tex:106-114, and its inverse; multi-byte straddles wrap mod 2^32, GP pvm.tex:180) -/

def readBytesLE (m : Mem) (addr : Addr) (n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc i => acc + (m.readByte (addr + BitVec.ofNat 32 i)).toNat * 256 ^ i) 0

def writeBytesLE (m : Mem) (addr : Addr) (n : Nat) (v : Nat) : Mem :=
  (List.range n).foldl
    (fun mm i => mm.writeByte (addr + BitVec.ofNat 32 i) (UInt8.ofNat ((v >>> (8 * i)) % 256))) m

/-- RAW constituent byte indices of an `n`-byte access at `addr` (GP 𝐫/𝐰; cyclic μ ⇒ a forward
    access keeps raw `addr.toNat + i`, which may reach 2^32 and is reduced mod 2^32 only at use). -/
def accessAddrs (addr : Addr) (n : Nat) : List Nat :=
  (List.range n).map (fun i => addr.toNat + i)

/-! ## Generic load / store (apply ε^μ before any mutation) -/

/-- Load `n` little-endian bytes into `a`; `signed ⇒ sext_n`, else zero-extend. -/
def doLoad (s : State) (a : Reg) (addr : Addr) (n : Nat) (signed : Bool) : Exit × State :=
  match emu s.mem (accessAddrs addr n) [] with
  | .cont =>
    let raw := readBytesLE s.mem addr n
    (.cont, s.setReg a (if signed then sextVal n raw else zextVal raw))
  | e => (e, s)

/-- Store the low `n` little-endian bytes of `v` at `addr`. -/
def doStore (s : State) (addr : Addr) (n : Nat) (v : Nat) : Exit × State :=
  match emu s.mem [] (accessAddrs addr n) with
  | .cont => (.cont, { s with mem := writeBytesLE s.mem addr n v })
  | e => (e, s)

/-! ## Two immediates — stores: addr = ν_X, value = ν_Y -/

/-- `store_imm_u8` (GP pvm.tex:350). -/
def execStoreImmU8  (s : State) (addr val : Val) : Exit × State := doStore s (addr.setWidth 32) 1 val.toNat
/-- `store_imm_u16` (GP pvm.tex:351). -/
def execStoreImmU16 (s : State) (addr val : Val) : Exit × State := doStore s (addr.setWidth 32) 2 val.toNat
/-- `store_imm_u32` (GP pvm.tex:352). -/
def execStoreImmU32 (s : State) (addr val : Val) : Exit × State := doStore s (addr.setWidth 32) 4 val.toNat
/-- `store_imm_u64` (GP pvm.tex:353-354). -/
def execStoreImmU64 (s : State) (addr val : Val) : Exit × State := doStore s (addr.setWidth 32) 8 val.toNat

/-! ## One register & one immediate — loads/stores: addr = immed_X -/

/-- `load_u8` (GP pvm.tex:394). -/
def execLoadU8  (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 1 false
/-- `load_i8` (GP pvm.tex:395). -/
def execLoadI8  (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 1 true
/-- `load_u16` (GP pvm.tex:396). -/
def execLoadU16 (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 2 false
/-- `load_i16` (GP pvm.tex:397). -/
def execLoadI16 (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 2 true
/-- `load_u32` (GP pvm.tex:398). -/
def execLoadU32 (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 4 false
/-- `load_i32` (GP pvm.tex:399). -/
def execLoadI32 (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 4 true
/-- `load_u64` (GP pvm.tex:400). -/
def execLoadU64 (s : State) (a : Reg) (x : Val) : Exit × State := doLoad s a (x.setWidth 32) 8 false
/-- `store_u8` (GP pvm.tex:401). -/
def execStoreU8  (s : State) (a : Reg) (x : Val) : Exit × State := doStore s (x.setWidth 32) 1 (s.reg a).toNat
/-- `store_u16` (GP pvm.tex:402). -/
def execStoreU16 (s : State) (a : Reg) (x : Val) : Exit × State := doStore s (x.setWidth 32) 2 (s.reg a).toNat
/-- `store_u32` (GP pvm.tex:403). -/
def execStoreU32 (s : State) (a : Reg) (x : Val) : Exit × State := doStore s (x.setWidth 32) 4 (s.reg a).toNat
/-- `store_u64` (GP pvm.tex:404-405). -/
def execStoreU64 (s : State) (a : Reg) (x : Val) : Exit × State := doStore s (x.setWidth 32) 8 (s.reg a).toNat

/-! ## One register & two immediates — stores: addr = reg_A + ν_X, value = ν_Y -/

/-- `store_imm_ind_u8` (GP pvm.tex:427). -/
def execStoreImmIndU8  (s : State) (a : Reg) (x val : Val) : Exit × State :=
  doStore s ((s.reg a + x).setWidth 32) 1 val.toNat
/-- `store_imm_ind_u16` (GP pvm.tex:428). -/
def execStoreImmIndU16 (s : State) (a : Reg) (x val : Val) : Exit × State :=
  doStore s ((s.reg a + x).setWidth 32) 2 val.toNat
/-- `store_imm_ind_u32` (GP pvm.tex:429). -/
def execStoreImmIndU32 (s : State) (a : Reg) (x val : Val) : Exit × State :=
  doStore s ((s.reg a + x).setWidth 32) 4 val.toNat
/-- `store_imm_ind_u64` (GP pvm.tex:430-431). -/
def execStoreImmIndU64 (s : State) (a : Reg) (x val : Val) : Exit × State :=
  doStore s ((s.reg a + x).setWidth 32) 8 val.toNat

/-! ## Two registers & one immediate — loads/stores: addr = reg_B + ν_X -/

-- stores: value source = reg_A
/-- `store_ind_u8` (GP pvm.tex:520). -/
def execStoreIndU8  (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doStore s ((s.reg b + x).setWidth 32) 1 (s.reg a).toNat
/-- `store_ind_u16` (GP pvm.tex:521). -/
def execStoreIndU16 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doStore s ((s.reg b + x).setWidth 32) 2 (s.reg a).toNat
/-- `store_ind_u32` (GP pvm.tex:522). -/
def execStoreIndU32 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doStore s ((s.reg b + x).setWidth 32) 4 (s.reg a).toNat
/-- `store_ind_u64` (GP pvm.tex:523). -/
def execStoreIndU64 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doStore s ((s.reg b + x).setWidth 32) 8 (s.reg a).toNat
-- loads: dest = reg_A. Signed forms are unsigned(signed_n(decode_n)) = sext_n.
/-- `load_ind_u8` (GP pvm.tex:524). -/
def execLoadIndU8  (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 1 false
/-- `load_ind_i8` (GP pvm.tex:525). -/
def execLoadIndI8  (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 1 true
/-- `load_ind_u16` (GP pvm.tex:526). -/
def execLoadIndU16 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 2 false
/-- `load_ind_i16` (GP pvm.tex:527). -/
def execLoadIndI16 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 2 true
/-- `load_ind_u32` (GP pvm.tex:528). -/
def execLoadIndU32 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 4 false
/-- `load_ind_i32` (GP pvm.tex:529). -/
def execLoadIndI32 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 4 true
/-- `load_ind_u64` (GP pvm.tex:530). -/
def execLoadIndU64 (s : State) (a b : Reg) (x : Val) : Exit × State :=
  doLoad s a ((s.reg b + x).setWidth 32) 8 false

end Pvm.Spec
