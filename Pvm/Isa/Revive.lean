/-
ReviveV1: the GP blob (GP pvm.tex:49-56), encoding (GP pvm.tex:81-148) and operand groups (GP pvm.tex:276), with its own opcode
numbers.
-/
import Pvm.Common.Isa
import Pvm.Spec.Operands
import Pvm.Spec.Serialization

namespace Pvm.Revive
open Pvm Pvm.Spec

/-- (k ⌢ [1, 1, …])_i (GP pvm.tex:92-97). -/
def kPad (p : Program) (i : Nat) : Bool := p.bitmask[i]?.getD true

/-- k_i = 1 (GP pvm.tex:68-71). -/
def kSet (p : Program) (i : Nat) : Bool := p.bitmask[i]?.getD false

/-- skip (GP pvm.tex:92-97). -/
def skip (p : Program) (i : Nat) : Nat :=
  ((List.range 24).find? fun j => kPad p (i + 1 + j)).getD 24

/-- Arguments at ı + 1, ℓ = skip(ı) (GP pvm.tex:279-281). -/
def site (p : Program) (i : Nat) : Site := { i := i, a := i + 1, l := skip p i }

/-- Opcode ↦ operand group and mnemonic; defined exactly on U (GP pvm.tex:136). -/
def op : Nat → Op
  | 0   => g0 .trap               -- GP pvm.tex:291-292
  | 1   => g0 .fallthrough        -- GP pvm.tex:293-294
  | 10  => gI .ecalli             -- GP pvm.tex:313-314
  | 20  => gRE .loadImm64         -- GP pvm.tex:330-331
  | 30  => gII .storeImmU8        -- GP pvm.tex:350
  | 31  => gII .storeImmU16       -- GP pvm.tex:351
  | 32  => gII .storeImmU32       -- GP pvm.tex:352
  | 33  => gII .storeImmU64       -- GP pvm.tex:353-354
  | 40  => gO .jump               -- GP pvm.tex:371-372
  | 50  => gRI .jumpInd           -- GP pvm.tex:392
  | 51  => gRI .loadImm           -- GP pvm.tex:393
  | 52  => gRI .loadU8            -- GP pvm.tex:394
  | 53  => gRI .loadI8            -- GP pvm.tex:395
  | 54  => gRI .loadU16           -- GP pvm.tex:396
  | 55  => gRI .loadI16           -- GP pvm.tex:397
  | 56  => gRI .loadU32           -- GP pvm.tex:398
  | 57  => gRI .loadI32           -- GP pvm.tex:399
  | 58  => gRI .loadU64           -- GP pvm.tex:400
  | 59  => gRI .storeU8           -- GP pvm.tex:401
  | 60  => gRI .storeU16          -- GP pvm.tex:402
  | 61  => gRI .storeU32          -- GP pvm.tex:403
  | 62  => gRI .storeU64          -- GP pvm.tex:404-405
  | 70  => gRII .storeImmIndU8    -- GP pvm.tex:427
  | 71  => gRII .storeImmIndU16   -- GP pvm.tex:428
  | 72  => gRII .storeImmIndU32   -- GP pvm.tex:429
  | 73  => gRII .storeImmIndU64   -- GP pvm.tex:430-431
  | 80  => gRIO .loadImmJump      -- GP pvm.tex:453
  | 81  => gRIO .branchEqImm      -- GP pvm.tex:454
  | 82  => gRIO .branchNeImm      -- GP pvm.tex:455
  | 83  => gRIO .branchLtUImm     -- GP pvm.tex:456
  | 84  => gRIO .branchLeUImm     -- GP pvm.tex:457
  | 85  => gRIO .branchGeUImm     -- GP pvm.tex:458
  | 86  => gRIO .branchGtUImm     -- GP pvm.tex:459
  | 87  => gRIO .branchLtSImm     -- GP pvm.tex:460
  | 88  => gRIO .branchLeSImm     -- GP pvm.tex:461
  | 89  => gRIO .branchGeSImm     -- GP pvm.tex:462
  | 90  => gRIO .branchGtSImm     -- GP pvm.tex:463-464
  | 100 => gRR .moveReg           -- GP pvm.tex:485
  | 102 => gRR .countSetBits64    -- GP pvm.tex:486
  | 103 => gRR .countSetBits32    -- GP pvm.tex:487
  | 104 => gRR .leadingZeroBits64 -- GP pvm.tex:488
  | 105 => gRR .leadingZeroBits32 -- GP pvm.tex:489
  | 106 => gRR .trailingZeroBits64-- GP pvm.tex:490
  | 107 => gRR .trailingZeroBits32-- GP pvm.tex:491
  | 108 => gRR .signExtend8       -- GP pvm.tex:492
  | 109 => gRR .signExtend16      -- GP pvm.tex:493
  | 110 => gRR .zeroExtend16      -- GP pvm.tex:494
  | 111 => gRR .reverseBytes      -- GP pvm.tex:495
  | 120 => gRRI .storeIndU8       -- GP pvm.tex:520
  | 121 => gRRI .storeIndU16      -- GP pvm.tex:521
  | 122 => gRRI .storeIndU32      -- GP pvm.tex:522
  | 123 => gRRI .storeIndU64      -- GP pvm.tex:523
  | 124 => gRRI .loadIndU8        -- GP pvm.tex:524
  | 125 => gRRI .loadIndI8        -- GP pvm.tex:525
  | 126 => gRRI .loadIndU16       -- GP pvm.tex:526
  | 127 => gRRI .loadIndI16       -- GP pvm.tex:527
  | 128 => gRRI .loadIndU32       -- GP pvm.tex:528
  | 129 => gRRI .loadIndI32       -- GP pvm.tex:529
  | 130 => gRRI .loadIndU64       -- GP pvm.tex:530
  | 131 => gRRI .addImm32         -- GP pvm.tex:531
  | 132 => gRRI .andImm           -- GP pvm.tex:532
  | 133 => gRRI .xorImm           -- GP pvm.tex:533
  | 134 => gRRI .orImm            -- GP pvm.tex:534
  | 135 => gRRI .mulImm32         -- GP pvm.tex:535
  | 136 => gRRI .setLtUImm        -- GP pvm.tex:536
  | 137 => gRRI .setLtSImm        -- GP pvm.tex:537
  | 138 => gRRI .shloLImm32       -- GP pvm.tex:538
  | 139 => gRRI .shloRImm32       -- GP pvm.tex:539
  | 140 => gRRI .sharRImm32       -- GP pvm.tex:540
  | 141 => gRRI .negAddImm32      -- GP pvm.tex:541
  | 142 => gRRI .setGtUImm        -- GP pvm.tex:542
  | 143 => gRRI .setGtSImm        -- GP pvm.tex:543
  | 144 => gRRI .shloLImmAlt32    -- GP pvm.tex:544
  | 145 => gRRI .shloRImmAlt32    -- GP pvm.tex:545
  | 146 => gRRI .sharRImmAlt32    -- GP pvm.tex:546
  | 147 => gRRI .cmovIzImm        -- GP pvm.tex:547-550
  | 148 => gRRI .cmovNzImm        -- GP pvm.tex:551-554
  | 149 => gRRI .addImm64         -- GP pvm.tex:555
  | 150 => gRRI .mulImm64         -- GP pvm.tex:556
  | 151 => gRRI .shloLImm64       -- GP pvm.tex:558
  | 152 => gRRI .shloRImm64       -- GP pvm.tex:559
  | 153 => gRRI .sharRImm64       -- GP pvm.tex:560
  | 154 => gRRI .negAddImm64      -- GP pvm.tex:561
  | 155 => gRRI .shloLImmAlt64    -- GP pvm.tex:562
  | 156 => gRRI .shloRImmAlt64    -- GP pvm.tex:563
  | 157 => gRRI .sharRImmAlt64    -- GP pvm.tex:564
  | 158 => gRRI .rotR64Imm        -- GP pvm.tex:565
  | 159 => gRRI .rotR64ImmAlt     -- GP pvm.tex:566
  | 160 => gRRI .rotR32Imm        -- GP pvm.tex:567
  | 161 => gRRI .rotR32ImmAlt     -- GP pvm.tex:568-569
  | 170 => gRRO .branchEq         -- GP pvm.tex:592
  | 171 => gRRO .branchNe         -- GP pvm.tex:593
  | 172 => gRRO .branchLtU        -- GP pvm.tex:594
  | 173 => gRRO .branchLtS        -- GP pvm.tex:595
  | 174 => gRRO .branchGeU        -- GP pvm.tex:596
  | 175 => gRRO .branchGeS        -- GP pvm.tex:597-598
  | 180 => gRRII .loadImmJumpInd  -- GP pvm.tex:624-628
  | 190 => gRRR .add32            -- GP pvm.tex:652
  | 191 => gRRR .sub32            -- GP pvm.tex:653
  | 192 => gRRR .mul32            -- GP pvm.tex:654
  | 193 => gRRR .divU32           -- GP pvm.tex:655-658
  | 194 => gRRR .divS32           -- GP pvm.tex:659-664
  | 195 => gRRR .remU32           -- GP pvm.tex:665-668
  | 196 => gRRR .remS32           -- GP pvm.tex:669-673
  | 197 => gRRR .shloL32          -- GP pvm.tex:674
  | 198 => gRRR .shloR32          -- GP pvm.tex:675
  | 199 => gRRR .sharR32          -- GP pvm.tex:676
  | 200 => gRRR .add64            -- GP pvm.tex:678
  | 201 => gRRR .sub64            -- GP pvm.tex:679
  | 202 => gRRR .mul64            -- GP pvm.tex:680
  | 203 => gRRR .divU64           -- GP pvm.tex:681-684
  | 204 => gRRR .divS64           -- GP pvm.tex:685-689
  | 205 => gRRR .remU64           -- GP pvm.tex:690-693
  | 206 => gRRR .remS64           -- GP pvm.tex:694-697
  | 207 => gRRR .shloL64          -- GP pvm.tex:698
  | 208 => gRRR .shloR64          -- GP pvm.tex:699
  | 209 => gRRR .sharR64          -- GP pvm.tex:700
  | 210 => gRRR .and              -- GP pvm.tex:702
  | 211 => gRRR .xor              -- GP pvm.tex:703
  | 212 => gRRR .or               -- GP pvm.tex:704
  | 213 => gRRR .mulUpperSS       -- GP pvm.tex:705
  | 214 => gRRR .mulUpperUU       -- GP pvm.tex:706
  | 215 => gRRR .mulUpperSU       -- GP pvm.tex:707
  | 216 => gRRR .setLtU           -- GP pvm.tex:708
  | 217 => gRRR .setLtS           -- GP pvm.tex:709
  | 218 => gRRR .cmovIz           -- GP pvm.tex:710-713
  | 219 => gRRR .cmovNz           -- GP pvm.tex:714-717
  | 220 => gRRR .rotL64           -- GP pvm.tex:718
  | 221 => gRRR .rotL32           -- GP pvm.tex:719
  | 222 => gRRR .rotR64           -- GP pvm.tex:720
  | 223 => gRRR .rotR32           -- GP pvm.tex:721
  | 224 => gRRR .andInv           -- GP pvm.tex:722
  | 225 => gRRR .orInv            -- GP pvm.tex:723
  | 226 => gRRR .xnor             -- GP pvm.tex:724
  | 227 => gRRR .max              -- GP pvm.tex:725
  | 228 => gRRR .maxU             -- GP pvm.tex:726
  | 229 => gRRR .min              -- GP pvm.tex:727
  | 230 => gRRR .minU             -- GP pvm.tex:728-729
  | _   => none

/-- The instruction with opcode c_n (GP pvm.tex:276). -/
def ins (p : Program) (n : Nat) : Option Instr :=
  p.code[n]? >>= fun c => (op c.toNat).map (· p (site p n))

/-- c_n ∈ T (GP pvm.tex:110-134). -/
def isT (p : Program) (n : Nat) : Bool := (ins p n).any Instr.isTerminator

/-- k_n = 1 ∧ c_n ∈ U (GP pvm.tex:137-139). -/
def inU (p : Program) (n : Nat) : Bool := kSet p n && (ins p n).isSome

/-- k_n = 1 ∧ c_n ∈ T (GP pvm.tex:137-139). -/
def inT (p : Program) (n : Nat) : Bool := kSet p n && isT p n

/-- v_inst (GP pvm.tex:68-71). -/
def vInst (p : Program) (i : Nat) : Bool := p.bitmask.size == p.code.size && inU p i

/-- v_inst, then the operand group of c_ı (GP pvm.tex:68-71). -/
def decode (p : Program) (pc : Addr) : Option Instr :=
  if vInst p pc.toNat then ins p pc.toNat else none

/-- v_blob (GP pvm.tex:59-67); ı grows and stays ≤ |k|, so |k| + 1 steps decide it. -/
def vBlob (p : Program) : Nat → Nat → Bool
  | 0,        _ => false
  | fuel + 1, i =>
    let n := i + 1 + skip p i
    if i > 0 && i == p.bitmask.size then true
    else if n == p.bitmask.size && !isT p i then false
    else vInst p i && vBlob p fuel n

/-- ϖ (GP pvm.tex:137-139); skip ≤ 24 puts n in [j - 25, j). -/
def isBlockStart (p : Program) (j : Nat) : Bool :=
  inU p j && (j == 0 || (List.range (min j 25)).any fun d =>
    let n := j - 1 - d
    inT p n && n + 1 + skip p n == j)

/-- 𝔏 (GP pvm.tex:143-148); `max ∅` ↦ 0, unreachable under v_blob (GP pvm.tex:59-67). -/
def basicBlockStart (p : Program) (pc : Addr) : Addr :=
  BitVec.ofNat 32
    (((List.range (min (pc.toNat + 1) p.code.size)).reverse.find? (isBlockStart p)).getD 0)

/-- deblob's `(c, k, j)` (GP pvm.tex:49-56): the blob is exactly
    `E(|j|) ⌢ E₁(z) ⌢ E(|c|) ⌢ E_z(j) ⌢ E(c) ⌢ E(k)` with `|c| ≤ Z_C`, `|j| ≤ Z_J` and `z ≤ 4`,
    so every `j_i` is a `pvmreg`; `E_z(j)` is `E_z` of each entry in turn (GP serialization.tex:116-123). `E(k)` leaves `|k|` open up to padding; v_inst's `|k| = |c|`
    settles it. v_blob is `isa.valid`, v_inst at ı `isa.decode`. -/
def deblob (b : Array UInt8) : Option Program := do
  let (nj, i) ← natAt b 0
  let (z, i) ← fixedAt b i 1
  let (nc, i) ← natAt b i
  guard (nj ≤ maxJumps ∧ z ≤ 4 ∧ nc ≤ maxCode)
  let (o, i) ← octetsAt b i (nj * z)
  let js := (List.range (if z = 0 then 0 else nj)).map fun e =>
    ofLE (o.extract (e * z) (e * z + z))
  let (c, i) ← octetsAt b i nc
  let (k, i) ← bitsAt b i nc
  guard (i == b.size)
  pure { code := c, bitmask := k,
         jumpTable := { len := nj, entries := (js.map (BitVec.ofNat 64)).toArray } }

def isa : Isa where
  valid p         := vBlob p (p.bitmask.size + 1) 0
  decode          := decode
  nextPc p pc     := pc + 1 + BitVec.ofNat 32 (skip p pc.toNat)  -- GP pvm.tex:202-204
  isBlockStart    := isBlockStart
  basicBlockStart := basicBlockStart
  trapOrUnlikely x := x == 0  -- `op` has `trap` at 0 (GP pvm.tex:291-292) and no `unlikely`

/-- deblob keeps `|c| ≤ Z_C` and `|j| ≤ Z_J` (GP pvm.tex:53). -/
theorem deblob_caps {b : Array UInt8} {p : Program} (h : deblob b = some p) :
    p.code.size ≤ maxCode ∧ p.jumpTable.len ≤ maxJumps := by
  simp only [deblob, bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨⟨nj, i₁⟩, -, ⟨z, i₂⟩, -, ⟨nc, i₃⟩, -, u, hg, ⟨o, i₄⟩, -, ⟨c, i₅⟩, hc, ⟨k, i₆⟩, -, h⟩ := h
  split at hg
  · rename_i hcap
    split at h
    · obtain ⟨_, _, h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨(octetsAt_size hc) ▸ hcap.2.2, hcap.1⟩
    · simp at h
  · simp at hg

/-- deblob's `k` has `|c|` bits: v_inst's `|k| = |c|` (GP pvm.tex:68-71) holds of every program it returns. -/
theorem deblob_mask {b : Array UInt8} {p : Program} (h : deblob b = some p) :
    p.bitmask.size = p.code.size := by
  simp only [deblob, bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨⟨nj, i₁⟩, -, ⟨z, i₂⟩, -, ⟨nc, i₃⟩, -, u, hg, ⟨o, i₄⟩, -, ⟨c, i₅⟩, hc, ⟨k, i₆⟩, hk, h⟩ := h
  split at h
  · obtain ⟨_, _, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    simp only [bitsAt, bind, Option.bind_eq_some_iff, pure, guard] at hk
    obtain ⟨⟨o', m⟩, -, hk⟩ := hk
    split at hk
    · obtain ⟨_, _, hk⟩ := hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      rw [← hk.1, octetsAt_size hc]
      simp
    · simp at hk
  · simp at h

theorem skip_le (p : Program) (i : Nat) : skip p i ≤ 24 := by
  unfold skip
  cases h : (List.range 24).find? _ with
  | none => simp
  | some j => simpa using Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

theorem decode_lt {p : Program} {pc : Addr} {i : Instr} (h : decode p pc = some i) :
    pc.toNat < p.code.size := by
  unfold decode at h
  split at h
  · rename_i hv
    simp only [vInst, inU, kSet, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨hs, hk, -⟩ := hv
    rcases Nat.lt_or_ge pc.toNat p.bitmask.size with hl | hl
    · omega
    · rw [Array.getElem?_eq_none hl] at hk
      simp at hk
  · simp at h

theorem nextPc_gt {p : Program} {pc : Addr} {i : Instr} (h : decode p pc = some i)
    (hc : p.code.size + 25 ≤ 2 ^ 32) : pc.toNat < (isa.nextPc p pc).toNat := by
  have := decode_lt h
  have := skip_le p pc.toNat
  have : (1 : BitVec 32).toNat = 1 := rfl
  simp only [isa, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Pvm.Revive
