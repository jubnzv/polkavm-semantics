/-
Latest64: the GP operand groups (GP pvm.tex:276) on an encoding that GP 0.8.1 does not describe, defined
below. `Program.bitmask` is unused.

c = `Program.code`, n = |c|, ζ = c ⌢ [0, 0, …] (GP pvm.tex:104-106), B = 1024, U = the domain of `op`,
T = the opcodes in U whose mnemonic is in GP T (GP pvm.tex:110-134). `sbrk` (509) and `memset` (510) are
assigned but not in U: GP 0.8.1 does not define them, and only their length is given here.

Opcode: c_ı = 255 ⇒ r(ı) = 255 + ζ_{ı+1}, o(ı) = 2; otherwise r(ı) = c_ı, o(ı) = 1.
Length: L(ı) = o(ı) + A(r(ı)), with A(r) from `op` for r ∈ U, A(509) = 1, and 0 for any other r.
Macro block of ı: from b(ı) = ı − (ı mod B) to e(ı) = min(b(ı) + B, n).
Instruction starts S: in every macro block [b, e), s₀ = b and s_{m+1} = s_m + λ(s_m) while
  s_m < e, where λ(s) = min(L(s), e(s) − s).
Instructions: for s ∈ S, I(s) is the mnemonic of r(s), read with its GP operand group from s + o(s) with
  ℓ = A(r(s)), if r(s) ∈ U ∧ (s + L(s) < e(s) ∨ (s + L(s) = e(s) ∧ r(s) ∈ T)); I(s) is undefined if
  r(s) ∈ {509, 510} ∧ s + L(s) < e(s); otherwise I(s) = trap.
Block starts: ϖ = { b < n : b ≡ 0 (mod B) } ∪ { s + λ(s) < n : s ∈ S ∧ I(s) ∈ T }.
𝔏(ı) = max(j ∈ ϖ : j ≤ ı) (GP pvm.tex:143-148), and 0 for n = 0.
decode(ı) = I(ı) for ı ∈ S where I(ı) is defined, and none otherwise.
nextPc(ı) = ı + λ(ı) for ı ∈ S, and ı + 1 otherwise.
Every program is valid: GP 0.8.1 has no v_blob for this encoding.
-/
import Pvm.Common.Isa
import Pvm.Spec.Operands

namespace Pvm.L64
open Pvm Pvm.Spec

def B : Nat := 1024

/-- (r(ı), o(ı)). -/
def opc (p : Program) (i : Nat) : Nat × Nat :=
  if codeByte p i == 255 then (255 + (codeByte p (i + 1)).toNat, 2) else ((codeByte p i).toNat, 1)

/-- Opcode ↦ A(r), operand group and mnemonic; defined exactly on U. -/
def op : Nat → Nat × Op
  | 0   => (0, g0 .trap)                    -- GP pvm.tex:291-292
  | 1   => (0, g0 .fallthrough)             -- GP pvm.tex:293-294
  | 2   => (0, g0 .unlikely)                -- GP pvm.tex:295-296
  | 3   => (1, gRI .jumpInd)                -- GP pvm.tex:392
  | 4   => (1, gRI .loadImm)                -- GP pvm.tex:393
  | 5   => (2, gRI .loadImm)                -- GP pvm.tex:393
  | 6   => (3, gRI .loadImm)                -- GP pvm.tex:393
  | 7   => (4, gRI .loadImm)                -- GP pvm.tex:393
  | 8   => (5, gRI .loadImm)                -- GP pvm.tex:393
  | 9   => (5, gRI .loadU8)                 -- GP pvm.tex:394
  | 10  => (4, gRI .loadI8)                 -- GP pvm.tex:395
  | 11  => (5, gRI .loadU16)                -- GP pvm.tex:396
  | 12  => (5, gRI .loadI16)                -- GP pvm.tex:397
  | 13  => (4, gRI .loadI32)                -- GP pvm.tex:399
  | 14  => (5, gRI .loadI32)                -- GP pvm.tex:399
  | 15  => (5, gRI .loadU32)                -- GP pvm.tex:398
  | 16  => (4, gRI .loadU64)                -- GP pvm.tex:400
  | 17  => (5, gRI .loadU64)                -- GP pvm.tex:400
  | 18  => (5, gRI .storeU8)                -- GP pvm.tex:401
  | 19  => (5, gRI .storeU16)               -- GP pvm.tex:402
  | 20  => (5, gRI .storeU32)               -- GP pvm.tex:403
  | 21  => (4, gRI .storeU64)               -- GP pvm.tex:404-405
  | 22  => (5, gRI .storeU64)               -- GP pvm.tex:404-405
  | 23  => (4, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 24  => (5, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 25  => (6, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 26  => (7, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 27  => (8, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 28  => (2, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 29  => (3, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 30  => (4, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 31  => (5, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 32  => (6, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 33  => (9, gRIO .branchEqImm)           -- GP pvm.tex:454
  | 34  => (2, gRIO .branchNeImm)           -- GP pvm.tex:455
  | 35  => (3, gRIO .branchNeImm)           -- GP pvm.tex:455
  | 36  => (4, gRIO .branchNeImm)           -- GP pvm.tex:455
  | 37  => (6, gRIO .branchNeImm)           -- GP pvm.tex:455
  | 38  => (3, gRIO .branchLtUImm)          -- GP pvm.tex:456
  | 39  => (4, gRIO .branchLtUImm)          -- GP pvm.tex:456
  | 40  => (5, gRIO .branchLtUImm)          -- GP pvm.tex:456
  | 41  => (9, gRIO .branchLtUImm)          -- GP pvm.tex:456
  | 42  => (2, gRIO .branchLtSImm)          -- GP pvm.tex:460
  | 43  => (3, gRIO .branchLtSImm)          -- GP pvm.tex:460
  | 44  => (4, gRIO .branchLtSImm)          -- GP pvm.tex:460
  | 45  => (9, gRIO .branchLtSImm)          -- GP pvm.tex:460
  | 46  => (3, gRIO .branchGeUImm)          -- GP pvm.tex:458
  | 47  => (4, gRIO .branchGeUImm)          -- GP pvm.tex:458
  | 48  => (5, gRIO .branchGeUImm)          -- GP pvm.tex:458
  | 49  => (2, gRIO .branchGeSImm)          -- GP pvm.tex:462
  | 50  => (3, gRIO .branchGeSImm)          -- GP pvm.tex:462
  | 51  => (9, gRIO .branchGeSImm)          -- GP pvm.tex:462
  | 52  => (2, gRIO .branchLeSImm)          -- GP pvm.tex:461
  | 53  => (3, gRIO .branchLeSImm)          -- GP pvm.tex:461
  | 54  => (6, gRIO .branchLeSImm)          -- GP pvm.tex:461
  | 55  => (3, gRIO .branchLeUImm)          -- GP pvm.tex:457
  | 56  => (4, gRIO .branchLeUImm)          -- GP pvm.tex:457
  | 57  => (6, gRIO .branchLeUImm)          -- GP pvm.tex:457
  | 58  => (3, gRIO .branchGtSImm)          -- GP pvm.tex:463-464
  | 59  => (4, gRIO .branchGtSImm)          -- GP pvm.tex:463-464
  | 60  => (5, gRIO .branchGtSImm)          -- GP pvm.tex:463-464
  | 61  => (9, gRIO .branchGtSImm)          -- GP pvm.tex:463-464
  | 62  => (3, gRIO .branchGtUImm)          -- GP pvm.tex:459
  | 63  => (4, gRIO .branchGtUImm)          -- GP pvm.tex:459
  | 64  => (5, gRIO .branchGtUImm)          -- GP pvm.tex:459
  | 65  => (9, gRIO .branchGtUImm)          -- GP pvm.tex:459
  | 66  => (1, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 67  => (2, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 68  => (3, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 69  => (4, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 70  => (5, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 71  => (2, gRII .storeImmIndU16)        -- GP pvm.tex:428
  | 72  => (3, gRII .storeImmIndU16)        -- GP pvm.tex:428
  | 73  => (4, gRII .storeImmIndU16)        -- GP pvm.tex:428
  | 74  => (5, gRII .storeImmIndU16)        -- GP pvm.tex:428
  | 75  => (1, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 76  => (2, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 77  => (3, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 78  => (4, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 79  => (6, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 80  => (9, gRII .storeImmIndU32)        -- GP pvm.tex:429
  | 81  => (1, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 82  => (2, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 83  => (3, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 84  => (4, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 85  => (5, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 86  => (6, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 87  => (7, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 88  => (1, gRRI .storeIndU8)            -- GP pvm.tex:520
  | 89  => (2, gRRI .storeIndU8)            -- GP pvm.tex:520
  | 90  => (3, gRRI .storeIndU8)            -- GP pvm.tex:520
  | 91  => (1, gRRI .storeIndU16)           -- GP pvm.tex:521
  | 92  => (2, gRRI .storeIndU16)           -- GP pvm.tex:521
  | 93  => (3, gRRI .storeIndU16)           -- GP pvm.tex:521
  | 94  => (1, gRRI .storeIndU32)           -- GP pvm.tex:522
  | 95  => (2, gRRI .storeIndU32)           -- GP pvm.tex:522
  | 96  => (3, gRRI .storeIndU32)           -- GP pvm.tex:522
  | 97  => (1, gRRI .storeIndU64)           -- GP pvm.tex:523
  | 98  => (2, gRRI .storeIndU64)           -- GP pvm.tex:523
  | 99  => (3, gRRI .storeIndU64)           -- GP pvm.tex:523
  | 100 => (1, gRRI .loadIndU8)             -- GP pvm.tex:524
  | 101 => (2, gRRI .loadIndU8)             -- GP pvm.tex:524
  | 102 => (3, gRRI .loadIndU8)             -- GP pvm.tex:524
  | 103 => (1, gRRI .loadIndI8)             -- GP pvm.tex:525
  | 104 => (2, gRRI .loadIndI8)             -- GP pvm.tex:525
  | 105 => (3, gRRI .loadIndI8)             -- GP pvm.tex:525
  | 106 => (1, gRRI .loadIndU16)            -- GP pvm.tex:526
  | 107 => (2, gRRI .loadIndU16)            -- GP pvm.tex:526
  | 108 => (3, gRRI .loadIndU16)            -- GP pvm.tex:526
  | 109 => (1, gRRI .loadIndI16)            -- GP pvm.tex:527
  | 110 => (2, gRRI .loadIndI16)            -- GP pvm.tex:527
  | 111 => (3, gRRI .loadIndI16)            -- GP pvm.tex:527
  | 112 => (1, gRRI .loadIndI32)            -- GP pvm.tex:529
  | 113 => (2, gRRI .loadIndI32)            -- GP pvm.tex:529
  | 114 => (3, gRRI .loadIndI32)            -- GP pvm.tex:529
  | 115 => (1, gRRI .loadIndU32)            -- GP pvm.tex:528
  | 116 => (2, gRRI .loadIndU32)            -- GP pvm.tex:528
  | 117 => (3, gRRI .loadIndU32)            -- GP pvm.tex:528
  | 118 => (1, gRRI .loadIndU64)            -- GP pvm.tex:530
  | 119 => (2, gRRI .loadIndU64)            -- GP pvm.tex:530
  | 120 => (3, gRRI .loadIndU64)            -- GP pvm.tex:530
  | 121 => (1, gRRI .addImm32)              -- GP pvm.tex:531
  | 122 => (2, gRRI .addImm32)              -- GP pvm.tex:531
  | 123 => (3, gRRI .addImm32)              -- GP pvm.tex:531
  | 124 => (5, gRRI .addImm32)              -- GP pvm.tex:531
  | 125 => (2, gRRI .addImm64)              -- GP pvm.tex:555
  | 126 => (3, gRRI .addImm64)              -- GP pvm.tex:555
  | 127 => (4, gRRI .addImm64)              -- GP pvm.tex:555
  | 128 => (5, gRRI .addImm64)              -- GP pvm.tex:555
  | 129 => (2, gRRI .andImm)                -- GP pvm.tex:532
  | 130 => (3, gRRI .andImm)                -- GP pvm.tex:532
  | 131 => (5, gRRI .andImm)                -- GP pvm.tex:532
  | 132 => (2, gRRI .xorImm)                -- GP pvm.tex:533
  | 133 => (3, gRRI .xorImm)                -- GP pvm.tex:533
  | 134 => (5, gRRI .xorImm)                -- GP pvm.tex:533
  | 135 => (2, gRRI .orImm)                 -- GP pvm.tex:534
  | 136 => (3, gRRI .orImm)                 -- GP pvm.tex:534
  | 137 => (5, gRRI .orImm)                 -- GP pvm.tex:534
  | 138 => (5, gRRI .mulImm32)              -- GP pvm.tex:535
  | 139 => (2, gRRI .mulImm64)              -- GP pvm.tex:556
  | 140 => (3, gRRI .mulImm64)              -- GP pvm.tex:556
  | 141 => (5, gRRI .mulImm64)              -- GP pvm.tex:556
  | 142 => (2, gRRI .setLtUImm)             -- GP pvm.tex:536
  | 143 => (3, gRRI .setLtUImm)             -- GP pvm.tex:536
  | 144 => (5, gRRI .setLtUImm)             -- GP pvm.tex:536
  | 145 => (1, gRRI .setLtSImm)             -- GP pvm.tex:537
  | 146 => (2, gRRI .setLtSImm)             -- GP pvm.tex:537
  | 147 => (2, gRRI .shloLImm32)            -- GP pvm.tex:538
  | 148 => (2, gRRI .shloLImm64)            -- GP pvm.tex:558
  | 149 => (2, gRRI .shloRImm32)            -- GP pvm.tex:539
  | 150 => (2, gRRI .shloRImm64)            -- GP pvm.tex:559
  | 151 => (2, gRRI .sharRImm32)            -- GP pvm.tex:540
  | 152 => (2, gRRI .sharRImm64)            -- GP pvm.tex:560
  | 153 => (1, gRRI .negAddImm32)           -- GP pvm.tex:541
  | 154 => (3, gRRI .negAddImm32)           -- GP pvm.tex:541
  | 155 => (1, gRRI .negAddImm64)           -- GP pvm.tex:561
  | 156 => (2, gRRI .negAddImm64)           -- GP pvm.tex:561
  | 157 => (5, gRRI .negAddImm64)           -- GP pvm.tex:561
  | 158 => (1, gRRI .setGtUImm)             -- GP pvm.tex:542
  | 159 => (5, gRRI .setGtUImm)             -- GP pvm.tex:542
  | 160 => (1, gRRI .setGtSImm)             -- GP pvm.tex:543
  | 161 => (2, gRRI .shloRImmAlt64)         -- GP pvm.tex:563
  | 162 => (5, gRRI .shloRImmAlt64)         -- GP pvm.tex:563
  | 163 => (5, gRRI .shloLImmAlt32)         -- GP pvm.tex:544
  | 164 => (2, gRRI .shloLImmAlt64)         -- GP pvm.tex:562
  | 165 => (1, gRRI .cmovIzImm)             -- GP pvm.tex:547-550
  | 166 => (2, gRRI .cmovIzImm)             -- GP pvm.tex:547-550
  | 167 => (5, gRRI .cmovIzImm)             -- GP pvm.tex:547-550
  | 168 => (1, gRRI .cmovNzImm)             -- GP pvm.tex:551-554
  | 169 => (2, gRRI .cmovNzImm)             -- GP pvm.tex:551-554
  | 170 => (5, gRRI .cmovNzImm)             -- GP pvm.tex:551-554
  | 171 => (2, gRRI .rotR32Imm)             -- GP pvm.tex:567
  | 172 => (2, gRRI .rotR64Imm)             -- GP pvm.tex:565
  | 173 => (2, gRRO .branchEq)              -- GP pvm.tex:592
  | 174 => (3, gRRO .branchEq)              -- GP pvm.tex:592
  | 175 => (5, gRRO .branchEq)              -- GP pvm.tex:592
  | 176 => (2, gRRO .branchNe)              -- GP pvm.tex:593
  | 177 => (3, gRRO .branchNe)              -- GP pvm.tex:593
  | 178 => (5, gRRO .branchNe)              -- GP pvm.tex:593
  | 179 => (2, gRRO .branchLtU)             -- GP pvm.tex:594
  | 180 => (3, gRRO .branchLtU)             -- GP pvm.tex:594
  | 181 => (2, gRRO .branchLtS)             -- GP pvm.tex:595
  | 182 => (3, gRRO .branchLtS)             -- GP pvm.tex:595
  | 183 => (2, gRRO .branchGeU)             -- GP pvm.tex:596
  | 184 => (3, gRRO .branchGeU)             -- GP pvm.tex:596
  | 185 => (2, gRRO .branchGeS)             -- GP pvm.tex:597-598
  | 186 => (3, gRRO .branchGeS)             -- GP pvm.tex:597-598
  | 187 => (2, gRRR .add32)                 -- GP pvm.tex:652
  | 188 => (2, gRRR .add64)                 -- GP pvm.tex:678
  | 189 => (2, gRRR .sub32)                 -- GP pvm.tex:653
  | 190 => (2, gRRR .sub64)                 -- GP pvm.tex:679
  | 191 => (2, gRRR .and)                   -- GP pvm.tex:702
  | 192 => (2, gRRR .xor)                   -- GP pvm.tex:703
  | 193 => (2, gRRR .or)                    -- GP pvm.tex:704
  | 194 => (2, gRRR .mul32)                 -- GP pvm.tex:654
  | 195 => (2, gRRR .mul64)                 -- GP pvm.tex:680
  | 196 => (2, gRRR .mulUpperUU)            -- GP pvm.tex:706
  | 197 => (2, gRRR .setLtU)                -- GP pvm.tex:708
  | 198 => (2, gRRR .setLtS)                -- GP pvm.tex:709
  | 199 => (2, gRRR .shloL32)               -- GP pvm.tex:674
  | 200 => (2, gRRR .shloL64)               -- GP pvm.tex:698
  | 201 => (2, gRRR .shloR32)               -- GP pvm.tex:675
  | 202 => (2, gRRR .shloR64)               -- GP pvm.tex:699
  | 203 => (2, gRRR .divU32)                -- GP pvm.tex:655-658
  | 204 => (2, gRRR .divU64)                -- GP pvm.tex:681-684
  | 205 => (2, gRRR .divS32)                -- GP pvm.tex:659-664
  | 206 => (2, gRRR .remU32)                -- GP pvm.tex:665-668
  | 207 => (2, gRRR .remU64)                -- GP pvm.tex:690-693
  | 208 => (2, gRRR .remS32)                -- GP pvm.tex:669-673
  | 209 => (2, gRRR .cmovIz)                -- GP pvm.tex:710-713
  | 210 => (2, gRRR .cmovNz)                -- GP pvm.tex:714-717
  | 211 => (2, gRRR .andInv)                -- GP pvm.tex:722
  | 212 => (2, gRRR .orInv)                 -- GP pvm.tex:723
  | 213 => (2, gRRR .xnor)                  -- GP pvm.tex:724
  | 214 => (2, gRRR .maxU)                  -- GP pvm.tex:726
  | 215 => (2, gRRR .minU)                  -- GP pvm.tex:728-729
  | 216 => (2, gRRR .rotL64)                -- GP pvm.tex:718
  | 217 => (1, gO .jump)                    -- GP pvm.tex:371-372
  | 218 => (2, gO .jump)                    -- GP pvm.tex:371-372
  | 219 => (3, gO .jump)                    -- GP pvm.tex:371-372
  | 220 => (4, gO .jump)                    -- GP pvm.tex:371-372
  | 221 => (1, gI .ecalli)                  -- GP pvm.tex:313-314
  | 222 => (6, gII .storeImmU8)             -- GP pvm.tex:350
  | 223 => (5, gII .storeImmU32)            -- GP pvm.tex:352
  | 224 => (6, gII .storeImmU32)            -- GP pvm.tex:352
  | 225 => (9, gII .storeImmU32)            -- GP pvm.tex:352
  | 226 => (5, gII .storeImmU64)            -- GP pvm.tex:353-354
  | 227 => (1, gRR .moveReg)                -- GP pvm.tex:485
  | 228 => (1, gRR .leadingZeroBits32)      -- GP pvm.tex:489
  | 229 => (1, gRR .leadingZeroBits64)      -- GP pvm.tex:488
  | 230 => (1, gRR .trailingZeroBits64)     -- GP pvm.tex:490
  | 231 => (1, gRR .countSetBits32)         -- GP pvm.tex:487
  | 232 => (1, gRR .countSetBits64)         -- GP pvm.tex:486
  | 233 => (1, gRR .signExtend8)            -- GP pvm.tex:492
  | 234 => (1, gRR .signExtend16)           -- GP pvm.tex:493
  | 235 => (1, gRR .zeroExtend16)           -- GP pvm.tex:494
  | 236 => (1, gRR .reverseBytes)           -- GP pvm.tex:495
  | 237 => (4, gRRII .loadImmJumpInd)       -- GP pvm.tex:624-628
  | 238 => (5, gRRII .loadImmJumpInd)       -- GP pvm.tex:624-628
  | 239 => (9, gRE .loadImm64)              -- GP pvm.tex:330-331
  | 255 => (5, gRI .jumpInd)                -- GP pvm.tex:392
  | 256 => (5, gRI .loadI8)                 -- GP pvm.tex:395
  | 257 => (9, gRIO .loadImmJump)           -- GP pvm.tex:453
  | 258 => (9, gRIO .branchNeImm)           -- GP pvm.tex:455
  | 259 => (9, gRIO .branchGeUImm)          -- GP pvm.tex:458
  | 260 => (9, gRIO .branchLeSImm)          -- GP pvm.tex:461
  | 261 => (9, gRIO .branchLeUImm)          -- GP pvm.tex:457
  | 262 => (9, gRII .storeImmIndU8)         -- GP pvm.tex:427
  | 263 => (9, gRII .storeImmIndU16)        -- GP pvm.tex:428
  | 264 => (9, gRII .storeImmIndU64)        -- GP pvm.tex:430-431
  | 265 => (5, gRRI .storeIndU8)            -- GP pvm.tex:520
  | 266 => (5, gRRI .storeIndU16)           -- GP pvm.tex:521
  | 267 => (5, gRRI .storeIndU32)           -- GP pvm.tex:522
  | 268 => (5, gRRI .storeIndU64)           -- GP pvm.tex:523
  | 269 => (5, gRRI .loadIndU8)             -- GP pvm.tex:524
  | 270 => (5, gRRI .loadIndI8)             -- GP pvm.tex:525
  | 271 => (5, gRRI .loadIndU16)            -- GP pvm.tex:526
  | 272 => (5, gRRI .loadIndI16)            -- GP pvm.tex:527
  | 273 => (5, gRRI .loadIndI32)            -- GP pvm.tex:529
  | 274 => (5, gRRI .loadIndU32)            -- GP pvm.tex:528
  | 275 => (5, gRRI .loadIndU64)            -- GP pvm.tex:530
  | 276 => (5, gRRI .setLtSImm)             -- GP pvm.tex:537
  | 277 => (5, gRRI .shloLImm32)            -- GP pvm.tex:538
  | 278 => (5, gRRI .shloLImm64)            -- GP pvm.tex:558
  | 279 => (5, gRRI .shloRImm32)            -- GP pvm.tex:539
  | 280 => (5, gRRI .shloRImm64)            -- GP pvm.tex:559
  | 281 => (5, gRRI .sharRImm32)            -- GP pvm.tex:540
  | 282 => (5, gRRI .sharRImm64)            -- GP pvm.tex:560
  | 283 => (5, gRRI .negAddImm32)           -- GP pvm.tex:541
  | 284 => (5, gRRI .setGtSImm)             -- GP pvm.tex:543
  | 285 => (5, gRRI .shloRImmAlt32)         -- GP pvm.tex:545
  | 286 => (5, gRRI .sharRImmAlt32)         -- GP pvm.tex:546
  | 287 => (5, gRRI .sharRImmAlt64)         -- GP pvm.tex:564
  | 288 => (5, gRRI .shloLImmAlt64)         -- GP pvm.tex:562
  | 289 => (5, gRRI .rotR32Imm)             -- GP pvm.tex:567
  | 290 => (5, gRRI .rotR32ImmAlt)          -- GP pvm.tex:568-569
  | 291 => (5, gRRI .rotR64Imm)             -- GP pvm.tex:565
  | 292 => (5, gRRI .rotR64ImmAlt)          -- GP pvm.tex:566
  | 293 => (5, gRRO .branchLtU)             -- GP pvm.tex:594
  | 294 => (5, gRRO .branchLtS)             -- GP pvm.tex:595
  | 295 => (5, gRRO .branchGeU)             -- GP pvm.tex:596
  | 296 => (5, gRRO .branchGeS)             -- GP pvm.tex:597-598
  | 297 => (2, gRRR .mulUpperSS)            -- GP pvm.tex:705
  | 298 => (2, gRRR .mulUpperSU)            -- GP pvm.tex:707
  | 299 => (2, gRRR .sharR32)               -- GP pvm.tex:676
  | 300 => (2, gRRR .sharR64)               -- GP pvm.tex:700
  | 301 => (2, gRRR .divS64)                -- GP pvm.tex:685-689
  | 302 => (2, gRRR .remS64)                -- GP pvm.tex:694-697
  | 303 => (2, gRRR .max)                   -- GP pvm.tex:725
  | 304 => (2, gRRR .min)                   -- GP pvm.tex:727
  | 305 => (2, gRRR .rotL32)                -- GP pvm.tex:719
  | 306 => (2, gRRR .rotR32)                -- GP pvm.tex:721
  | 307 => (2, gRRR .rotR64)                -- GP pvm.tex:720
  | 308 => (4, gI .ecalli)                  -- GP pvm.tex:313-314
  | 309 => (9, gII .storeImmU8)             -- GP pvm.tex:350
  | 310 => (9, gII .storeImmU16)            -- GP pvm.tex:351
  | 311 => (9, gII .storeImmU64)            -- GP pvm.tex:353-354
  | 312 => (1, gRR .trailingZeroBits32)     -- GP pvm.tex:491
  | 313 => (10, gRRII .loadImmJumpInd)      -- GP pvm.tex:624-628
  | _   => (0, none)

/-- A(r) of `sbrk` and `memset`. -/
def ext : Nat → Option Nat
  | 509 => some 1
  | 510 => some 0
  | _   => none

/-- L(ı). -/
def len (p : Program) (i : Nat) : Nat := let (r, o) := opc p i; o + (ext r).getD (op r).1

/-- e(ı). -/
def blockEnd (p : Program) (i : Nat) : Nat := min (i - i % B + B) p.code.size

/-- λ(s). -/
def lam (p : Program) (s : Nat) : Nat := min (len p s) (blockEnd p s - s)

/-- s, s + λ(s), … below e. -/
def walk (p : Program) (e : Nat) : Nat → Nat → List Nat
  | 0,        _ => []
  | fuel + 1, s => if s < e then s :: walk p e fuel (s + lam p s) else []

/-- S ∩ [b, e(b)). -/
def chain (p : Program) (b : Nat) : List Nat := walk p (blockEnd p b) B b

/-- ı ∈ S. -/
def inS (p : Program) (i : Nat) : Bool := (chain p (i - i % B)).contains i

/-- Arguments at ı + o(ı), ℓ = A(r(ı)). -/
def site (p : Program) (i : Nat) : Site :=
  let (r, o) := opc p i; { i := i, a := i + o, l := (op r).1 }

/-- The instruction with opcode r(ı); none for r(ı) ∉ U. -/
def ins (p : Program) (i : Nat) : Option Instr := (op (opc p i).1).2.map (· p (site p i))

/-- s + L(s) < e(s), or s + L(s) = e(s) and `i` is in T (GP pvm.tex:110-134). -/
def fits (p : Program) (s : Nat) (i : Instr) : Bool :=
  s + len p s < blockEnd p s || s + len p s == blockEnd p s && i.isTerminator

/-- I(s) for s ∈ S; none where it is undefined. -/
def instr (p : Program) (s : Nat) : Option Instr :=
  if (ext (opc p s).1).isSome && s + len p s < blockEnd p s then none
  else some (((ins p s).filter (fits p s)).getD .trap)

def decode (p : Program) (pc : Addr) : Option Instr :=
  if inS p pc.toNat then instr p pc.toNat else none

/-- ϖ; s + λ(s) stays within the macro block of s or is the next multiple of B. -/
def isBlockStart (p : Program) (j : Nat) : Bool :=
  inS p j && (j % B == 0 || (chain p (j - j % B)).any fun s =>
    (instr p s).any Instr.isTerminator && s + lam p s == j)

/-- 𝔏 (GP pvm.tex:143-148); a multiple of B below n is in ϖ, so the last macro block up to ı has it. -/
def basicBlockStart (p : Program) (pc : Addr) : Addr :=
  let i := min pc.toNat (p.code.size - 1)
  BitVec.ofNat 32 ((((chain p (i - i % B)).filter (· ≤ i)).reverse.find? (isBlockStart p)).getD 0)

def isa : Isa where
  valid _         := true
  decode          := decode
  nextPc p pc     := pc + BitVec.ofNat 32 (if inS p pc.toNat then lam p pc.toNat else 1)
  isBlockStart    := isBlockStart
  basicBlockStart := basicBlockStart
  trapOrUnlikely x := x == 0 || x == 2  -- `op`: `trap` at 0, `unlikely` at 2 (GP pvm.tex:291-296)

theorem mem_walk {p : Program} {e : Nat} : ∀ {f s x : Nat}, x ∈ walk p e f s → x < e
  | 0, _, _, h => by simp [walk] at h
  | f + 1, s, x, h => by
    unfold walk at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact mem_walk h
    · simp at h

theorem inS_lt {p : Program} {i : Nat} (h : inS p i = true) : i < blockEnd p i := by
  unfold inS chain at h
  have := mem_walk (List.contains_iff_mem.mp h)
  simp only [blockEnd, B] at this ⊢
  omega

theorem decode_lt {p : Program} {pc : Addr} {i : Instr} (h : decode p pc = some i) :
    pc.toNat < p.code.size := by
  unfold decode at h
  split at h
  · rename_i hs
    have := inS_lt hs
    simp only [blockEnd] at this
    omega
  · simp at h

theorem len_pos (p : Program) (i : Nat) : 1 ≤ len p i := by
  have : 1 ≤ (opc p i).2 := by unfold opc; split <;> simp
  show 1 ≤ (opc p i).2 + (ext (opc p i).1).getD (op (opc p i).1).1
  omega

theorem nextPc_gt {p : Program} {pc : Addr} {i : Instr} (h : decode p pc = some i)
    (hc : p.code.size < 2 ^ 32) : pc.toNat < (isa.nextPc p pc).toNat := by
  unfold decode at h
  split at h
  · rename_i hs
    have h1 := inS_lt hs
    have := len_pos p pc.toNat
    simp only [isa, hs, if_true, BitVec.toNat_add, BitVec.toNat_ofNat, lam]
    simp only [blockEnd] at h1 ⊢
    omega
  · simp at h

end Pvm.L64
