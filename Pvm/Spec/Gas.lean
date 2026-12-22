/-
Spec model — gasCost, a simulated CPU pipeline (GP pvm.tex:939): ϱ^Δ (GP pvm.tex:1000-1010), the 𝔛 simulation (GP pvm.tex:1012-1025) over the cost tables (GP pvm.tex:1138).

The GP tests `move_reg` (GP pvm.tex:1033) and T (GP pvm.tex:1068) on raw octets in its own numbering. These test the
decoded instruction; an ı without one counts as `trap`. `𝔟` (GP pvm.tex:1182) tests raw octets as the GP does, against the ISA's own opcodes for `trap` and `unlikely`.
-/
import Pvm.Common.Isa

namespace Pvm.Spec
open Pvm

/-- š (GP pvm.tex:996): the registers read unprimed in the mutation (GP pvm.tex:276); `ecalli` reads none. -/
def srcRegs : Instr → List Reg
  | .trap | .fallthrough | .unlikely | .ecalli _ | .loadImm64 .. | .jump _ | .loadImm .. => []
  | .storeImmU8 .. | .storeImmU16 .. | .storeImmU32 .. | .storeImmU64 .. => []
  | .loadU8 .. | .loadI8 .. | .loadU16 .. | .loadI16 .. | .loadU32 .. | .loadI32 ..
  | .loadU64 .. | .loadImmJump .. => []
  | .jumpInd a _ | .storeU8 a _ | .storeU16 a _ | .storeU32 a _ | .storeU64 a _ => [a]
  | .storeImmIndU8 a .. | .storeImmIndU16 a .. | .storeImmIndU32 a .. | .storeImmIndU64 a .. => [a]
  | .branchEqImm a .. | .branchNeImm a .. | .branchLtUImm a .. | .branchLeUImm a ..
  | .branchGeUImm a .. | .branchGtUImm a .. | .branchLtSImm a .. | .branchLeSImm a ..
  | .branchGeSImm a .. | .branchGtSImm a .. => [a]
  | .moveReg _ a | .countSetBits64 _ a | .countSetBits32 _ a | .leadingZeroBits64 _ a
  | .leadingZeroBits32 _ a | .trailingZeroBits64 _ a | .trailingZeroBits32 _ a
  | .signExtend8 _ a | .signExtend16 _ a | .zeroExtend16 _ a | .reverseBytes _ a => [a]
  | .storeIndU8 a b _ | .storeIndU16 a b _ | .storeIndU32 a b _ | .storeIndU64 a b _ => [a, b]
  | .loadIndU8 _ b _ | .loadIndI8 _ b _ | .loadIndU16 _ b _ | .loadIndI16 _ b _
  | .loadIndU32 _ b _ | .loadIndI32 _ b _ | .loadIndU64 _ b _ => [b]
  | .addImm32 _ b _ | .andImm _ b _ | .xorImm _ b _ | .orImm _ b _ | .mulImm32 _ b _
  | .setLtUImm _ b _ | .setLtSImm _ b _ | .shloLImm32 _ b _ | .shloRImm32 _ b _
  | .sharRImm32 _ b _ | .negAddImm32 _ b _ | .setGtUImm _ b _ | .setGtSImm _ b _
  | .shloLImmAlt32 _ b _ | .shloRImmAlt32 _ b _ | .sharRImmAlt32 _ b _ | .addImm64 _ b _
  | .mulImm64 _ b _ | .shloLImm64 _ b _ | .shloRImm64 _ b _ | .sharRImm64 _ b _
  | .negAddImm64 _ b _ | .shloLImmAlt64 _ b _ | .shloRImmAlt64 _ b _ | .sharRImmAlt64 _ b _
  | .rotR64Imm _ b _ | .rotR64ImmAlt _ b _ | .rotR32Imm _ b _ | .rotR32ImmAlt _ b _ => [b]
  | .cmovIzImm a b _ | .cmovNzImm a b _ => [a, b]
  | .branchEq a b _ | .branchNe a b _ | .branchLtU a b _ | .branchLtS a b _
  | .branchGeU a b _ | .branchGeS a b _ => [a, b]
  | .loadImmJumpInd _ b .. => [b]
  | .add32 a b _ | .sub32 a b _ | .mul32 a b _ | .divU32 a b _ | .divS32 a b _ | .remU32 a b _
  | .remS32 a b _ | .shloL32 a b _ | .shloR32 a b _ | .sharR32 a b _ | .add64 a b _
  | .sub64 a b _ | .mul64 a b _ | .divU64 a b _ | .divS64 a b _ | .remU64 a b _ | .remS64 a b _
  | .shloL64 a b _ | .shloR64 a b _ | .sharR64 a b _ | .and a b _ | .xor a b _ | .or a b _
  | .mulUpperSS a b _ | .mulUpperUU a b _ | .mulUpperSU a b _ | .setLtU a b _ | .setLtS a b _
  | .rotL64 a b _ | .rotL32 a b _ | .rotR64 a b _ | .rotR32 a b _ | .andInv a b _
  | .orInv a b _ | .xnor a b _ | .max a b _ | .maxU a b _ | .min a b _ | .minU a b _ => [a, b]
  | .cmovIz a b r | .cmovNz a b r => [a, b, r]

/-- ř (GP pvm.tex:996): the registers primed in the mutation (GP pvm.tex:276), written or not. -/
def dstRegs : Instr → List Reg
  | .trap | .fallthrough | .unlikely | .ecalli _ | .jump _ | .jumpInd .. => []
  | .storeImmU8 .. | .storeImmU16 .. | .storeImmU32 .. | .storeImmU64 .. => []
  | .storeU8 .. | .storeU16 .. | .storeU32 .. | .storeU64 .. => []
  | .storeImmIndU8 .. | .storeImmIndU16 .. | .storeImmIndU32 .. | .storeImmIndU64 .. => []
  | .storeIndU8 .. | .storeIndU16 .. | .storeIndU32 .. | .storeIndU64 .. => []
  | .branchEqImm .. | .branchNeImm .. | .branchLtUImm .. | .branchLeUImm .. | .branchGeUImm ..
  | .branchGtUImm .. | .branchLtSImm .. | .branchLeSImm .. | .branchGeSImm .. | .branchGtSImm ..
  | .branchEq .. | .branchNe .. | .branchLtU .. | .branchLtS .. | .branchGeU .. | .branchGeS .. => []
  | .loadImm64 a _ | .loadImm a _ | .loadU8 a _ | .loadI8 a _ | .loadU16 a _ | .loadI16 a _
  | .loadU32 a _ | .loadI32 a _ | .loadU64 a _ | .loadImmJump a .. => [a]
  | .moveReg r _ | .countSetBits64 r _ | .countSetBits32 r _ | .leadingZeroBits64 r _
  | .leadingZeroBits32 r _ | .trailingZeroBits64 r _ | .trailingZeroBits32 r _
  | .signExtend8 r _ | .signExtend16 r _ | .zeroExtend16 r _ | .reverseBytes r _ => [r]
  | .loadIndU8 a .. | .loadIndI8 a .. | .loadIndU16 a .. | .loadIndI16 a .. | .loadIndU32 a ..
  | .loadIndI32 a .. | .loadIndU64 a .. => [a]
  | .addImm32 a .. | .andImm a .. | .xorImm a .. | .orImm a .. | .mulImm32 a .. | .setLtUImm a ..
  | .setLtSImm a .. | .shloLImm32 a .. | .shloRImm32 a .. | .sharRImm32 a .. | .negAddImm32 a ..
  | .setGtUImm a .. | .setGtSImm a .. | .shloLImmAlt32 a .. | .shloRImmAlt32 a ..
  | .sharRImmAlt32 a .. | .cmovIzImm a .. | .cmovNzImm a .. | .addImm64 a .. | .mulImm64 a ..
  | .shloLImm64 a .. | .shloRImm64 a .. | .sharRImm64 a .. | .negAddImm64 a ..
  | .shloLImmAlt64 a .. | .shloRImmAlt64 a .. | .sharRImmAlt64 a .. | .rotR64Imm a ..
  | .rotR64ImmAlt a .. | .rotR32Imm a .. | .rotR32ImmAlt a .. | .loadImmJumpInd a .. => [a]
  | .add32 _ _ r | .sub32 _ _ r | .mul32 _ _ r | .divU32 _ _ r | .divS32 _ _ r | .remU32 _ _ r
  | .remS32 _ _ r | .shloL32 _ _ r | .shloR32 _ _ r | .sharR32 _ _ r | .add64 _ _ r
  | .sub64 _ _ r | .mul64 _ _ r | .divU64 _ _ r | .divS64 _ _ r | .remU64 _ _ r | .remS64 _ _ r
  | .shloL64 _ _ r | .shloR64 _ _ r | .sharR64 _ _ r | .and _ _ r | .xor _ _ r | .or _ _ r
  | .mulUpperSS _ _ r | .mulUpperUU _ _ r | .mulUpperSU _ _ r | .setLtU _ _ r | .setLtS _ _ r
  | .cmovIz _ _ r | .cmovNz _ _ r | .rotL64 _ _ r | .rotL32 _ _ r | .rotR64 _ _ r
  | .rotR32 _ _ r | .andInv _ _ r | .orInv _ _ r | .xnor _ _ r | .max _ _ r | .maxU _ _ r
  | .min _ _ r | .minU _ _ r => [r]

/-- 𝔼 (GP pvm.tex:966-976): units of kind A, L, S, M, D. -/
structure Units where
  a : Nat
  l : Nat
  s : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Memberwise `+` and `-` (GP pvm.tex:978-985). -/
instance : Add Units := ⟨fun x y => ⟨x.a + y.a, x.l + y.l, x.s + y.s, x.m + y.m, x.d + y.d⟩⟩
instance : Sub Units := ⟨fun x y => ⟨x.a - y.a, x.l - y.l, x.s - y.s, x.m - y.m, x.d - y.d⟩⟩

/-- Memberwise `≤` (GP pvm.tex:987-994). -/
def Units.le (x y : Units) : Bool := x.a ≤ y.a && x.l ≤ y.l && x.s ≤ y.s && x.m ≤ y.m && x.d ≤ y.d

def uN : Units := ⟨0, 0, 0, 0, 0⟩
def uA : Units := ⟨1, 0, 0, 0, 0⟩
def uL : Units := ⟨1, 1, 0, 0, 0⟩
def uS : Units := ⟨1, 0, 1, 0, 0⟩
def uM : Units := ⟨1, 0, 0, 1, 0⟩
def uD : Units := ⟨1, 0, 0, 0, 1⟩

/-- ζ_j ∈ {trap, unlikely} (GP pvm.tex:1182); ζ ≡ c ⌢ [0, 0, …] (GP pvm.tex:104-106). -/
def trapOrUnlikelyAt (d : Isa) (p : Program) (j : Nat) : Bool :=
  d.trapOrUnlikely (p.code[j]?.getD 0)

/-- 𝔟 (GP pvm.tex:1176-1190). GP 0.8.1 leaves ζ undefined at a target below 0; such a target costs 1,
    as graypaper#602 defines. `t` is ı plus a sign-extended offset of at most 4 octets, so it is below 0
    exactly when it is negative as a 64-bit integer. -/
def bcost (d : Isa) (p : Program) (pc : Addr) (t : Val) : Nat :=
  if t.toInt < 0 || trapOrUnlikelyAt d p (d.nextPc p pc).toNat || trapOrUnlikelyAt d p t.toNat then 1
  else 20

/-- A row of the cost table (GP pvm.tex:1224-1231): č, ď and x̌ (GP pvm.tex:998). -/
structure Row where
  c : Nat
  d : Nat
  x : Units

/-- (č, ď, x̌) (GP pvm.tex:1227-1231), ď by 𝔓 (GP pvm.tex:1140-1150) and 𝔓_S (GP pvm.tex:1152-1165); `𝔪 = 25` (GP pvm.tex:1170-1174). -/
def row (d : Isa) (p : Program) (pc : Addr) (i : Instr) : Row :=
  let P (a b : Nat) := if (srcRegs i).any (dstRegs i).contains then a else b
  match i with
  | .moveReg .. => ⟨0, 1, uN⟩  -- GP pvm.tex:1232
  | .and .. | .xor .. | .or .. | .add64 .. | .sub64 .. => ⟨1, P 1 2, uA⟩  -- GP pvm.tex:1234-1238
  | .add32 .. | .sub32 .. => ⟨2, P 2 3, uA⟩  -- GP pvm.tex:1240-1241
  | .andImm .. | .xorImm .. | .orImm .. | .addImm64 .. | .shloRImm64 .. | .sharRImm64 ..
  | .shloLImm64 .. | .rotR64Imm .. | .reverseBytes .. => ⟨1, P 1 2, uA⟩  -- GP pvm.tex:1243-1251
  | .addImm32 .. | .shloRImm32 .. | .sharRImm32 .. | .shloLImm32 .. | .rotR32Imm .. =>  -- GP pvm.tex:1253-1257
    ⟨2, P 2 3, uA⟩
  | .countSetBits64 .. | .countSetBits32 .. | .leadingZeroBits64 .. | .leadingZeroBits32 ..
  | .signExtend8 .. | .signExtend16 .. | .zeroExtend16 .. => ⟨1, 1, uA⟩  -- GP pvm.tex:1259-1265
  | .trailingZeroBits64 .. | .trailingZeroBits32 .. => ⟨2, 1, ⟨2, 0, 0, 0, 0⟩⟩  -- GP pvm.tex:1267-1268
  | .shloL64 a _ r | .shloR64 a _ r | .sharR64 a _ r | .rotL64 a _ r | .rotR64 a _ r =>  -- GP pvm.tex:1270-1274
    ⟨1, if a = r then 2 else 3, uA⟩
  | .shloL32 a _ r | .shloR32 a _ r | .sharR32 a _ r | .rotL32 a _ r | .rotR32 a _ r =>  -- GP pvm.tex:1276-1280
    ⟨2, if a = r then 3 else 4, uA⟩
  | .shloLImmAlt64 .. | .shloRImmAlt64 .. | .sharRImmAlt64 .. | .rotR64ImmAlt .. => ⟨1, 3, uA⟩  -- GP pvm.tex:1282-1285
  | .shloLImmAlt32 .. | .shloRImmAlt32 .. | .sharRImmAlt32 .. | .rotR32ImmAlt .. => ⟨2, 4, uA⟩  -- GP pvm.tex:1287-1290
  | .setLtU .. | .setLtS .. | .setLtUImm .. | .setLtSImm .. | .setGtUImm .. | .setGtSImm .. =>  -- GP pvm.tex:1292-1298
    ⟨3, 3, uA⟩
  | .cmovIz .. | .cmovNz .. => ⟨2, 2, uA⟩  -- GP pvm.tex:1300-1301
  | .cmovIzImm .. | .cmovNzImm .. => ⟨2, 3, uA⟩  -- GP pvm.tex:1302-1303
  | .max .. | .maxU .. | .min .. | .minU .. => ⟨3, P 2 3, uA⟩  -- GP pvm.tex:1305-1308
  | .loadIndU8 .. | .loadIndI8 .. | .loadIndU16 .. | .loadIndI16 .. | .loadIndU32 ..
  | .loadIndI32 .. | .loadIndU64 ..
  | .loadU8 .. | .loadI8 .. | .loadU16 .. | .loadI16 .. | .loadU32 .. | .loadI32 .. | .loadU64 .. =>  -- GP pvm.tex:1310-1324
    ⟨25, 1, uL⟩
  | .storeImmIndU8 .. | .storeImmIndU16 .. | .storeImmIndU32 .. | .storeImmIndU64 ..
  | .storeIndU8 .. | .storeIndU16 .. | .storeIndU32 .. | .storeIndU64 ..
  | .storeImmU8 .. | .storeImmU16 .. | .storeImmU32 .. | .storeImmU64 ..
  | .storeU8 .. | .storeU16 .. | .storeU32 .. | .storeU64 .. => ⟨25, 1, uS⟩  -- GP pvm.tex:1326-1344
  | .branchEq _ _ t | .branchNe _ _ t | .branchLtU _ _ t | .branchLtS _ _ t
  | .branchGeU _ _ t | .branchGeS _ _ t
  | .branchEqImm _ _ t | .branchNeImm _ _ t | .branchLtUImm _ _ t | .branchLeUImm _ _ t
  | .branchGeUImm _ _ t | .branchGtUImm _ _ t | .branchLtSImm _ _ t | .branchLeSImm _ _ t
  | .branchGeSImm _ _ t | .branchGtSImm _ _ t => ⟨bcost d p pc t, 1, uA⟩  -- GP pvm.tex:1346-1362
  | .divU32 .. | .divS32 .. | .remU32 .. | .remS32 ..
  | .divU64 .. | .divS64 .. | .remU64 .. | .remS64 .. => ⟨60, 4, uD⟩  -- GP pvm.tex:1364-1371
  | .andInv .. | .orInv .. | .negAddImm64 .. => ⟨2, 3, uA⟩  -- GP pvm.tex:1373-1374, GP pvm.tex:1376
  | .xnor .. => ⟨2, P 2 3, uA⟩  -- GP pvm.tex:1375
  | .negAddImm32 .. => ⟨3, 4, uA⟩  -- GP pvm.tex:1377
  | .loadImm .. => ⟨1, 1, uN⟩  -- GP pvm.tex:1378
  | .loadImm64 .. => ⟨1, 2, uN⟩  -- GP pvm.tex:1379
  | .mul64 .. | .mulImm64 .. => ⟨3, P 1 2, uM⟩  -- GP pvm.tex:1381, GP pvm.tex:1383
  | .mul32 .. | .mulImm32 .. => ⟨4, P 2 3, uM⟩  -- GP pvm.tex:1382, GP pvm.tex:1384
  | .mulUpperSS .. | .mulUpperUU .. => ⟨4, 4, uM⟩  -- GP pvm.tex:1385-1386
  | .mulUpperSU .. => ⟨6, 4, uM⟩  -- GP pvm.tex:1387
  | .trap | .fallthrough => ⟨2, 1, uN⟩  -- GP pvm.tex:1389-1390
  | .unlikely => ⟨40, 1, uN⟩  -- GP pvm.tex:1391
  | .jump .. | .loadImmJump .. => ⟨15, 1, uN⟩  -- GP pvm.tex:1392-1393
  | .jumpInd .. | .loadImmJumpInd .. => ⟨22, 1, uN⟩  -- GP pvm.tex:1394-1395
  | .ecalli .. => ⟨100, 4, uA⟩  -- GP pvm.tex:1397-1398

/-- DEC, WAIT, EXE, FIN (GP pvm.tex:958); ∅ is `none`. -/
inductive RobState | dec | wait | exe | fin
  deriving DecidableEq, Repr

/-- ℝ (GP pvm.tex:954-964). -/
structure Entry where
  s : Option RobState
  c : Nat
  p : List Nat
  r : List Reg
  t : Units
  deriving Repr

/-- 𝕊 (GP pvm.tex:941-952). -/
structure Sim where
  i : Option Addr
  c : Nat
  d : Nat
  e : Nat
  t : Units
  r : Array Entry
  deriving Repr

def instrAt (d : Isa) (p : Program) (pc : Addr) : Instr := (d.decode p pc).getD .trap

/-- 𝔛' (GP pvm.tex:1027-1037): 𝔛^mov (GP pvm.tex:1039-1057) or 𝔛^dec (GP pvm.tex:1059-1080). -/
def ingest (d : Isa) (p : Program) (pc : Addr) (x : Sim) : Sim :=
  let i := instrAt d p pc
  let s := srcRegs i
  let r := dstRegs i
  let w := row d p pc i
  match i with
  | .moveReg .. =>
    { x with i := some (d.nextPc p pc), d := x.d - 1,
             r := x.r.map fun e => { e with
               r := if e.r.any s.contains then e.r ++ r.filter (· ∉ e.r) else e.r.filter (· ∉ r) } }
  | _ =>
    let deps := (List.range x.r.size).filter fun j => x.r[j]?.any (·.r.any s.contains)
    { x with i := if i.isTerminator then none else some (d.nextPc p pc), d := x.d - w.d,
             r := (x.r.map fun e => { e with r := e.r.filter (· ∉ r) }).push
               ⟨some .dec, w.c, deps, r, w.x⟩ }

/-- 𝔖 (GP pvm.tex:1097-1110). -/
def ready (x : Sim) : Option Nat :=
  x.r.findIdx? fun e =>
    e.s == some .wait && e.t.le x.t && e.p.all fun k => x.r[k]?.any (·.c == 0)

/-- 𝔛'' (GP pvm.tex:1082-1095). -/
def start (x : Sim) (n : Nat) : Sim :=
  { x with e := x.e - 1, t := x.t - (x.r[n]?.map (·.t)).getD uN,
           r := x.r.modify n fun e => { e with s := some .exe } }

/-- 𝔛''' (GP pvm.tex:1112-1136). `∀ k ≤ j, FIN or ∅` holds exactly below the first entry that is neither. -/
def tick (x : Sim) : Sim :=
  let q := (x.r.findIdx? fun e => !(e.s == some .fin || e.s == none)).getD x.r.size
  { x with d := 4, e := 5, c := x.c + 1,
           t := x.r.foldl (fun t e => if e.s == some .exe && e.c == 1 then t + e.t else t) x.t,
           r := x.r.mapIdx fun j e => { e with
             s := if j < q then none else match e.s with
               | some .dec => some .wait
               | some .exe => if e.c == 0 then some .fin else e.s
               | s => s
             c := if e.s == some .exe && e.c > 0 then e.c - 1 else e.c } }

/-- One case of 𝔛 (GP pvm.tex:1014-1025); `none` once converged. -/
def simStep (d : Isa) (p : Program) (x : Sim) : Option Sim :=
  let l := x.r.countP (·.s.isSome)
  if let some pc := x.i.filter fun pc => (row d p pc (instrAt d p pc)).d ≤ x.d && l < 32 then
    some (ingest d p pc x)
  else if let some n := (ready x).filter fun _ => x.e > 0 then some (start x n)
  else if x.i.isNone && l == 0 then none
  else some (tick x)

/-- 𝔛 run to convergence (GP pvm.tex:1012-1025). -/
def sim (d : Isa) (p : Program) : Nat → Sim → Sim
  | 0,     x => x
  | f + 1, x =>
    match simStep d p x with
    | some y => sim d p f y
    | none   => x

-- Fuel: ≤ |c| + 1 instructions, each ingested and started once and done ≤ č + 3 ≤ 103 cycles
-- after the previous one.
/-- x^final (GP pvm.tex:1007-1008). -/
def simFinal (d : Isa) (p : Program) (pc : Addr) : Sim :=
  sim d p (128 * (p.code.size + 2)) ⟨some pc, 0, 4, 5, ⟨4, 4, 4, 1, 1⟩, #[]⟩

/-- ϱ^Δ (GP pvm.tex:1000-1010). -/
def gasCost (d : Isa) (p : Program) (pc : Addr) : Nat := max ((simFinal d p pc).c - 3) 1

theorem gasCost_pos (d : Isa) (p : Program) (pc : Addr) : 1 ≤ gasCost d p pc :=
  Nat.le_max_right _ _

/-- Every entry 𝔛^dec adds counts down to 0, so 𝔛''' (at c = 1) frees its units. -/
theorem row_c_pos (d : Isa) (p : Program) (pc : Addr) (i : Instr) (h : ∀ r a, i ≠ .moveReg r a) :
    0 < (row d p pc i).c := by
  cases i <;> simp [row, bcost] at h ⊢ <;> split <;> omega

end Pvm.Spec
