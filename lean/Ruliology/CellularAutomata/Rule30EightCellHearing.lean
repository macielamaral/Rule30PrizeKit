module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30Certificates.EightCellHearing

/-!
# Eight-cell strip certificate: `PairDensity 2 15`, `PairDensity 7 52`, and `287/128` (`< 1.165` bits/step) two-column entropy

Formalizes the 8-cell right-strip subset-dominance cover certificates (`cells 1..8`, free eastern input
at `cell 9`):
1. **`5952`-state (`≤ 12,000`) 8-cell subset-dominance cover**:
   - **12-step worst-case OR-word super-norm (`147/16`)**: `strip8_or_word_count` bounds
     `57 * 16 ^ m * (dfaWords8 idx0 c).length ≤ 591 * 147 ^ m` for every center word `c` of
     length `12 * m`, yielding `problem1_of_eight_cell_pairs`
     (`147 ^ b < 2 ^ (24 * a + 4 * b) → PairDensity a b → Rule30Prize.Problem1`),
     **`five_in_thirty_seven : PairDensity 5 37 → Rule30Prize.Problem1`** (`5/37 ≈ 0.135135`),
     **`seven_in_fifty_two : PairDensity 7 52 → Rule30Prize.Problem1`** (`7/52 ≈ 0.134615`), and
     **`two_in_fifteen : PairDensity 2 15 → Rule30Prize.Problem1`** (`2/15 ≈ 0.133333 < 3/22`).
   - **1-step two-column super-eigenvector (`97/43 < 61/27`)** on the `5952`-state cover:
     `twoColCount_eight_cell_compact_mul_le` bounds `43 ^ n * twoColCount a n ≤ 37 * 97 ^ n`
     (`log₂(97/43) ≈ 1.173647 < 1.175850`).
2. **Refined `22239`-state 1-step 8-cell subset-dominance cover (`287/128`, `< 1.165` bits/step)**:
   - `twoColCount_eight_cell_mul_le` bounds `128 ^ n * twoColCount a n ≤ 43 * 287 ^ n`
     (`log₂(287/128) ≈ 1.164907 < 1.165` bits/step), strictly beating `61/27` (`rate_lt_61_27`)
     and Hedlund's `4 * 3 ^ m` for all `m ≥ 11` (`twoColCount_eight_cell_lt_hedlund`).
-/

set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 131072

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EightCellHearing

open Ruliology.CellularAutomata.Rule30EightCellHearing.Data
open D16 Idx
open Rule30Jen Rule30Realization Rule30HorizontalDiversity Rule30TerminalCensus Rule30TerminalHearing

def kP : Nat := 147
def kQ : Nat := 16
def kwMin : Nat := 57
def kw0 : Nat := 591
def kBsuf : Nat := 10
def kBtot : Nat := 12
def kLanes : Nat := 1024
def all64 : Nat := nat_lit 0xffffffffffffffff
def all128 : Nat := nat_lit 0xffffffffffffffffffffffffffffffff
def all256 : Nat := nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def repN : Nat -> Nat
  | 0 => 0
  | n + 1 => 1 + 65536 * repN n


noncomputable def cD0 : Bool -> D16 := Bool.rec d1 d0
noncomputable def cD2 : Bool -> D16 := Bool.rec d3 d2
noncomputable def cD4 : Bool -> D16 := Bool.rec d5 d4
noncomputable def cD6 : Bool -> D16 := Bool.rec d7 d6
noncomputable def cD8 : Bool -> D16 := Bool.rec d9 d8
noncomputable def cDa : Bool -> D16 := Bool.rec db da
noncomputable def cDc : Bool -> D16 := Bool.rec dd dc
noncomputable def cDe : Bool -> D16 := Bool.rec df de
noncomputable def cQ0 : Bool -> Bool -> D16 := Bool.rec cD2 cD0
noncomputable def cQ4 : Bool -> Bool -> D16 := Bool.rec cD6 cD4
noncomputable def cQ8 : Bool -> Bool -> D16 := Bool.rec cDa cD8
noncomputable def cQc : Bool -> Bool -> D16 := Bool.rec cDe cDc
noncomputable def cO0 : Bool -> Bool -> Bool -> D16 := Bool.rec cQ4 cQ0
noncomputable def cO8 : Bool -> Bool -> Bool -> D16 := Bool.rec cQc cQ8

noncomputable def toD16Core (r : Nat) : D16 :=
  Bool.rec cO8 cO0
    (Nat.beq (Nat.land r (nat_lit 8)) (nat_lit 0))
    (Nat.beq (Nat.land r (nat_lit 4)) (nat_lit 0))
    (Nat.beq (Nat.land r (nat_lit 2)) (nat_lit 0))
    (Nat.beq (Nat.land r (nat_lit 1)) (nat_lit 0))

noncomputable def toD16 (n : Nat) : D16 :=
  Nat.rec d0 (fun p _ => toD16Core (Nat.succ p)) (Nat.land n (nat_lit 15))


noncomputable def z4_H (_ : H4) : H3 := zH3
noncomputable def z8_H (_ : H8) : H3 := zH3

noncomputable def gH1 (d : D16) (t : H1) : Nat := D16.rec H1.x0 H1.x1 H1.x2 H1.x3 H1.x4 H1.x5 H1.x6 H1.x7 H1.x8 H1.x9 H1.xa H1.xb H1.xc H1.xd H1.xe H1.xf d t
noncomputable def gH2 (c d : D16) (t : H2) : Nat := gH1 d (D16.rec H2.x0 H2.x1 H2.x2 H2.x3 H2.x4 H2.x5 H2.x6 H2.x7 H2.x8 H2.x9 H2.xa H2.xb H2.xc H2.xd H2.xe H2.xf c t)
noncomputable def gH3 (b c d : D16) (t : H3) : Nat := gH2 c d (D16.rec H3.x0 H3.x1 H3.x2 H3.x3 H3.x4 H3.x5 H3.x6 H3.x7 H3.x8 H3.x9 H3.xa H3.xb H3.xc H3.xd H3.xe H3.xf b t)
noncomputable def gH4 (a b c d : D16) (t : H4) : Nat :=
  gH3 b c d (D16.rec H4.x0 H4.x1 z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H z4_H a t)
noncomputable def gH8 (a b c d : D16) (t : H8) : Nat :=
  gH3 b c d (D16.rec H8.x0 H8.x1 H8.x2 H8.x3 H8.x4 H8.x5 H8.x6 H8.x7 z8_H z8_H z8_H z8_H z8_H z8_H z8_H z8_H a t)
noncomputable def gIdx (t : H4) (i : Idx) : Nat :=
  Idx.rec (nat_lit 0) (fun b c d => gH3 b c d t.x0) (fun b c d => gH3 b c d t.x1) i
noncomputable def gNat4 (t : H4) (u : Nat) : Nat :=
  gH4 (toD16 (Nat.shiftRight u (nat_lit 12))) (toD16 (Nat.shiftRight u (nat_lit 8)))
      (toD16 (Nat.shiftRight u (nat_lit 4))) (toD16 u) t
noncomputable def gNat8 (t : H8) (u : Nat) : Nat :=
  gH8 (toD16 (Nat.shiftRight u (nat_lit 12))) (toD16 (Nat.shiftRight u (nat_lit 8)))
      (toD16 (Nat.shiftRight u (nat_lit 4))) (toD16 u) t

abbrev NodePred := Idx -> Idx -> Idx -> Nat -> Nat -> Bool

noncomputable def gRH1 (d : D16) (t : RH1) : RN := D16.rec RH1.x0 RH1.x1 RH1.x2 RH1.x3 RH1.x4 RH1.x5 RH1.x6 RH1.x7 RH1.x8 RH1.x9 RH1.xa RH1.xb RH1.xc RH1.xd RH1.xe RH1.xf d t
noncomputable def gRH2 (c d : D16) (t : RH2) : RN := gRH1 d (D16.rec RH2.x0 RH2.x1 RH2.x2 RH2.x3 RH2.x4 RH2.x5 RH2.x6 RH2.x7 RH2.x8 RH2.x9 RH2.xa RH2.xb RH2.xc RH2.xd RH2.xe RH2.xf c t)
noncomputable def gRH3 (b c d : D16) (t : RH3) : RN := gRH2 c d (D16.rec RH3.x0 RH3.x1 RH3.x2 RH3.x3 RH3.x4 RH3.x5 RH3.x6 RH3.x7 RH3.x8 RH3.x9 RH3.xa RH3.xb RH3.xc RH3.xd RH3.xe RH3.xf b t)
noncomputable def gR (t : RH4) (i : Idx) : RN :=
  Idx.rec RN.z (fun b c d => gRH3 b c d t.x0) (fun b c d => gRH3 b c d t.x1) i

noncomputable def mp0 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RN) : Nat := RN.rec (nat_lit 0) f r
noncomputable def mp1 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH1) : H1 := H1.mk (mp0 f r.x0) (mp0 f r.x1) (mp0 f r.x2) (mp0 f r.x3) (mp0 f r.x4) (mp0 f r.x5) (mp0 f r.x6) (mp0 f r.x7) (mp0 f r.x8) (mp0 f r.x9) (mp0 f r.xa) (mp0 f r.xb) (mp0 f r.xc) (mp0 f r.xd) (mp0 f r.xe) (mp0 f r.xf)
noncomputable def mp2 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH2) : H2 := H2.mk (mp1 f r.x0) (mp1 f r.x1) (mp1 f r.x2) (mp1 f r.x3) (mp1 f r.x4) (mp1 f r.x5) (mp1 f r.x6) (mp1 f r.x7) (mp1 f r.x8) (mp1 f r.x9) (mp1 f r.xa) (mp1 f r.xb) (mp1 f r.xc) (mp1 f r.xd) (mp1 f r.xe) (mp1 f r.xf)
noncomputable def mp3 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH3) : H3 := H3.mk (mp2 f r.x0) (mp2 f r.x1) (mp2 f r.x2) (mp2 f r.x3) (mp2 f r.x4) (mp2 f r.x5) (mp2 f r.x6) (mp2 f r.x7) (mp2 f r.x8) (mp2 f r.x9) (mp2 f r.xa) (mp2 f r.xb) (mp2 f r.xc) (mp2 f r.xd) (mp2 f r.xe) (mp2 f r.xf)
noncomputable def mp4 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH4) : H4 := H4.mk (mp3 f r.x0) (mp3 f r.x1)

noncomputable def band (a b : Bool) : Bool := Bool.rec false b a

theorem bool_rec_false_eq {b c : Bool} (h : Bool.rec false b c = true) : c = true ∧ b = true := by
  cases c <;> cases b <;> simp at h ⊢

theorem band_eq_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true :=
  bool_rec_false_eq h

noncomputable def al0 (f : NodePred) (r : RN) (v : Nat) : Bool :=
  RN.rec true (fun e0 e1 e2 w => f e0 e1 e2 w v) r
noncomputable def al1 (f : NodePred) (r : RH1) (v : H1) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (al0 f r.xf v.xf) (al0 f r.xe v.xe)) (Bool.rec false (al0 f r.xd v.xd) (al0 f r.xc v.xc))) (Bool.rec false (Bool.rec false (al0 f r.xb v.xb) (al0 f r.xa v.xa)) (Bool.rec false (al0 f r.x9 v.x9) (al0 f r.x8 v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (al0 f r.x7 v.x7) (al0 f r.x6 v.x6)) (Bool.rec false (al0 f r.x5 v.x5) (al0 f r.x4 v.x4))) (Bool.rec false (Bool.rec false (al0 f r.x3 v.x3) (al0 f r.x2 v.x2)) (Bool.rec false (al0 f r.x1 v.x1) (al0 f r.x0 v.x0)))))
noncomputable def al2 (f : NodePred) (r : RH2) (v : H2) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (al1 f r.xf v.xf) (al1 f r.xe v.xe)) (Bool.rec false (al1 f r.xd v.xd) (al1 f r.xc v.xc))) (Bool.rec false (Bool.rec false (al1 f r.xb v.xb) (al1 f r.xa v.xa)) (Bool.rec false (al1 f r.x9 v.x9) (al1 f r.x8 v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (al1 f r.x7 v.x7) (al1 f r.x6 v.x6)) (Bool.rec false (al1 f r.x5 v.x5) (al1 f r.x4 v.x4))) (Bool.rec false (Bool.rec false (al1 f r.x3 v.x3) (al1 f r.x2 v.x2)) (Bool.rec false (al1 f r.x1 v.x1) (al1 f r.x0 v.x0)))))
noncomputable def al3 (f : NodePred) (r : RH3) (v : H3) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (al2 f r.xf v.xf) (al2 f r.xe v.xe)) (Bool.rec false (al2 f r.xd v.xd) (al2 f r.xc v.xc))) (Bool.rec false (Bool.rec false (al2 f r.xb v.xb) (al2 f r.xa v.xa)) (Bool.rec false (al2 f r.x9 v.x9) (al2 f r.x8 v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (al2 f r.x7 v.x7) (al2 f r.x6 v.x6)) (Bool.rec false (al2 f r.x5 v.x5) (al2 f r.x4 v.x4))) (Bool.rec false (Bool.rec false (al2 f r.x3 v.x3) (al2 f r.x2 v.x2)) (Bool.rec false (al2 f r.x1 v.x1) (al2 f r.x0 v.x0)))))
noncomputable def al4 (f : NodePred) (r : RH4) (v : H4) : Bool :=
  Bool.rec false (al3 f r.x1 v.x1) (al3 f r.x0 v.x0)

noncomputable def alU0 (f : Nat -> Bool) (x : Nat) : Bool :=
  Bool.rec (f x) true (Nat.beq x (nat_lit 0))
noncomputable def alU1 (f : Nat -> Bool) (v : H1) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (alU0 f v.xf) (alU0 f v.xe)) (Bool.rec false (alU0 f v.xd) (alU0 f v.xc))) (Bool.rec false (Bool.rec false (alU0 f v.xb) (alU0 f v.xa)) (Bool.rec false (alU0 f v.x9) (alU0 f v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (alU0 f v.x7) (alU0 f v.x6)) (Bool.rec false (alU0 f v.x5) (alU0 f v.x4))) (Bool.rec false (Bool.rec false (alU0 f v.x3) (alU0 f v.x2)) (Bool.rec false (alU0 f v.x1) (alU0 f v.x0)))))
noncomputable def alU2 (f : Nat -> Bool) (v : H2) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (alU1 f v.xf) (alU1 f v.xe)) (Bool.rec false (alU1 f v.xd) (alU1 f v.xc))) (Bool.rec false (Bool.rec false (alU1 f v.xb) (alU1 f v.xa)) (Bool.rec false (alU1 f v.x9) (alU1 f v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (alU1 f v.x7) (alU1 f v.x6)) (Bool.rec false (alU1 f v.x5) (alU1 f v.x4))) (Bool.rec false (Bool.rec false (alU1 f v.x3) (alU1 f v.x2)) (Bool.rec false (alU1 f v.x1) (alU1 f v.x0)))))
noncomputable def alU3 (f : Nat -> Bool) (v : H3) : Bool := (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (alU2 f v.xf) (alU2 f v.xe)) (Bool.rec false (alU2 f v.xd) (alU2 f v.xc))) (Bool.rec false (Bool.rec false (alU2 f v.xb) (alU2 f v.xa)) (Bool.rec false (alU2 f v.x9) (alU2 f v.x8)))) (Bool.rec false (Bool.rec false (Bool.rec false (alU2 f v.x7) (alU2 f v.x6)) (Bool.rec false (alU2 f v.x5) (alU2 f v.x4))) (Bool.rec false (Bool.rec false (alU2 f v.x3) (alU2 f v.x2)) (Bool.rec false (alU2 f v.x1) (alU2 f v.x0)))))
noncomputable def alU4 (f : Nat -> Bool) (v : H4) : Bool :=
  Bool.rec false (alU3 f v.x1) (alU3 f v.x0)
noncomputable def alU8Lo (f : Nat -> Bool) (v : H8) : Bool :=
  Bool.rec false
    (Bool.rec false (alU3 f v.x3) (alU3 f v.x2))
    (Bool.rec false (alU3 f v.x1) (alU3 f v.x0))
noncomputable def alU8Hi (f : Nat -> Bool) (v : H8) : Bool :=
  Bool.rec false
    (Bool.rec false (alU3 f v.x7) (alU3 f v.x6))
    (Bool.rec false (alU3 f v.x5) (alU3 f v.x4))


noncomputable def ok13 (rs : RH4) (tr : H4) : Bool :=
  al4 (fun _ _ _ _ vi => Nat.beq (Nat.land vi hi3L) (nat_lit 0)) rs tr

noncomputable def stepStr (rs : RH4) (tr : H4) (sh : Nat) : H4 :=
  mp4 (fun e0 e1 e2 _ => Nat.lor (Nat.add (gIdx tr e0) (gIdx tr e1)) (Nat.shiftLeft (gIdx tr e2) sh)) rs
noncomputable def step0 (rs : RH4) (tr : H4) : H4 :=
  mp4 (fun e0 e1 _ _ => Nat.add (gIdx tr e0) (gIdx tr e1)) rs
noncomputable def step1 (rs : RH4) (tr : H4) : H4 :=
  mp4 (fun _ _ e2 _ => gIdx tr e2) rs

noncomputable def chkV4Node (tr0 tr1 : H4) (e0 e1 e2 : Idx) (w _ : Nat) : Bool :=
  let v00 := Nat.add (gIdx tr0 e0) (gIdx tr0 e1)
  let v01 := Nat.add (gIdx tr1 e0) (gIdx tr1 e1)
  let v10 := gIdx tr0 e2
  let v11 := gIdx tr1 e2
  let qcap := Nat.shiftRight (Nat.mul (nat_lit 147) w) (nat_lit 4)
  let base := Nat.mul repL (Nat.sub (nat_lit 32767) qcap)
  band (band (Nat.beq (Nat.land (Nat.add base v00) msbL) (nat_lit 0))
             (Nat.beq (Nat.land (Nat.add base v01) msbL) (nat_lit 0)))
       (band (Nat.beq (Nat.land (Nat.add base v10) msbL) (nat_lit 0))
             (Nat.beq (Nat.land (Nat.add base v11) msbL) (nat_lit 0)))

noncomputable def runFast (rs : RH4) : List Nat -> H4 -> H4 :=
  List.rec (fun tr => tr) (fun sh _ ih tr => ih (stepStr rs tr sh))

noncomputable def trInit : H4 := mp4 (fun _ _ _ w => w) rsTree

noncomputable def checkAll : Bool :=
  let t6 := runFast rsTree shA trInit
  Bool.rec false
    (let t9 := runFast rsTree shB t6
     Bool.rec false
       (let p := stepStr rsTree t9 (nat_lit 8192)
        Bool.rec false
          (al4 (chkV4Node (step0 rsTree p) (step1 rsTree p)) rsTree p)
          (ok13 rsTree p))
       (ok13 rsTree t9))
    (ok13 rsTree t6)

theorem strip_cert_ok : checkAll = true := by decide +kernel


noncomputable def gED (i : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun p _ => gNat8 eDict (Nat.succ p)) i

noncomputable def gOD (i : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun p _ => gNat4 oDict (Nat.succ p)) i

noncomputable def byteLookup (t : H1) (j : D16) (v : Nat) : Nat :=
  Nat.rec (nat_lit 0)
    (fun p _ => Nat.land (Nat.shiftRight (gH1 j t) (Nat.shiftLeft (Nat.succ p) (nat_lit 8))) all256)
    v

noncomputable def ev8bLo (t : H1) (m64 : Nat) : Nat :=
  Bool.rec ((Nat.lor (Nat.lor (Nat.lor (byteLookup t d0 (Nat.land (Nat.shiftRight m64 (nat_lit 0)) (nat_lit 255))) (byteLookup t d1 (Nat.land (Nat.shiftRight m64 (nat_lit 8)) (nat_lit 255)))) (Nat.lor (byteLookup t d2 (Nat.land (Nat.shiftRight m64 (nat_lit 16)) (nat_lit 255))) (byteLookup t d3 (Nat.land (Nat.shiftRight m64 (nat_lit 24)) (nat_lit 255))))) (Nat.lor (Nat.lor (byteLookup t d4 (Nat.land (Nat.shiftRight m64 (nat_lit 32)) (nat_lit 255))) (byteLookup t d5 (Nat.land (Nat.shiftRight m64 (nat_lit 40)) (nat_lit 255)))) (Nat.lor (byteLookup t d6 (Nat.land (Nat.shiftRight m64 (nat_lit 48)) (nat_lit 255))) (byteLookup t d7 (Nat.land (Nat.shiftRight m64 (nat_lit 56)) (nat_lit 255))))))) (nat_lit 0) (Nat.beq m64 (nat_lit 0))

noncomputable def ev8bHi (t : H1) (m64 : Nat) : Nat :=
  Bool.rec ((Nat.lor (Nat.lor (Nat.lor (byteLookup t d8 (Nat.land (Nat.shiftRight m64 (nat_lit 0)) (nat_lit 255))) (byteLookup t d9 (Nat.land (Nat.shiftRight m64 (nat_lit 8)) (nat_lit 255)))) (Nat.lor (byteLookup t da (Nat.land (Nat.shiftRight m64 (nat_lit 16)) (nat_lit 255))) (byteLookup t db (Nat.land (Nat.shiftRight m64 (nat_lit 24)) (nat_lit 255))))) (Nat.lor (Nat.lor (byteLookup t dc (Nat.land (Nat.shiftRight m64 (nat_lit 32)) (nat_lit 255))) (byteLookup t dd (Nat.land (Nat.shiftRight m64 (nat_lit 40)) (nat_lit 255)))) (Nat.lor (byteLookup t de (Nat.land (Nat.shiftRight m64 (nat_lit 48)) (nat_lit 255))) (byteLookup t df (Nat.land (Nat.shiftRight m64 (nat_lit 56)) (nat_lit 255))))))) (nat_lit 0) (Nat.beq m64 (nat_lit 0))

noncomputable def ev16b (t : H1) (m128 : Nat) : Nat :=
  Nat.lor (ev8bLo t (Nat.land m128 all64)) (ev8bHi t (Nat.shiftRight m128 (nat_lit 64)))

noncomputable def chkEDictEntry (ent : Nat) : Bool :=
  Nat.beq (Nat.shiftRight ent (nat_lit 128)) (ev16b nib00 (Nat.land ent all128))

noncomputable def chkODictEntry (ent : Nat) : Bool :=
  Nat.beq (Nat.shiftRight ent (nat_lit 128)) (ev16b nib01 (Nat.land ent all128))

theorem edict_ok : band (alU8Lo chkEDictEntry eDict) (alU8Hi chkEDictEntry eDict) = true := by decide +kernel
theorem odict_ok : alU4 chkODictEntry oDict = true := by decide +kernel


noncomputable def flipHalf (y : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land y all128) (nat_lit 128)) (Nat.shiftRight y (nat_lit 128))

noncomputable def chkTarget1 (y : Nat) (e : Idx) : Bool :=
  RN.rec (Nat.beq y (nat_lit 0))
    (fun _ _ _ _ => Nat.beq (Nat.land y (gIdx t1Tree e)) (nat_lit 0))
    (gR rsTree e)

noncomputable def coverNode8 (e0 e1 e2 : Idx) (w nd : Nat) : Bool :=
  let ie := Nat.land (Nat.shiftRight nd (nat_lit 256)) (nat_lit 16383)
  let io := Nat.land (Nat.shiftRight nd (nat_lit 270)) (nat_lit 16383)
  let we := Nat.shiftRight nd (nat_lit 284)
  let ente := gED ie
  let ento := gOD io
  let y0 := Nat.shiftRight ente (nat_lit 128)
  let y1 := Nat.shiftRight ento (nat_lit 128)
  let m_rec := Nat.lor (Nat.land ente all128) (Nat.shiftLeft (Nat.land ento all128) (nat_lit 128))
  let s1 := Nat.add (Nat.add (Nat.shiftRight (gIdx t1Tree e0) (nat_lit 284))
                             (Nat.shiftRight (gIdx t1Tree e1) (nat_lit 284)))
                    (Nat.shiftRight (gIdx t1Tree e2) (nat_lit 284))
  band
    (band (Nat.beq (Nat.xor all256 (Nat.land nd all256)) m_rec)
      (band (Nat.ble (nat_lit 57) w)
        (band (Nat.ble w (nat_lit 591))
          (band (Nat.ble (nat_lit 517) we)
            (Nat.ble (Nat.mul (nat_lit 43) s1) (Nat.mul (nat_lit 97) we))))))
    (band (chkTarget1 y0 e0) (band (chkTarget1 y1 e1) (chkTarget1 (flipHalf (Nat.lor y0 y1)) e2)))

noncomputable def wOfR : RN -> Nat := RN.rec (nat_lit 0) (fun _ _ _ w => w)

noncomputable def checkCover8 : Bool :=
  band
    (band (Nat.beq (Nat.land (gIdx t1Tree idx0) all256) (nat_lit 0))
      (band (Nat.beq (wOfR (gR rsTree idx0)) (nat_lit 591))
        (band (Nat.beq (Nat.shiftRight (gIdx t1Tree idx0) (nat_lit 284)) (nat_lit 10707))
          (RN.rec false (fun _ _ _ _ => true) (gR rsTree idx0)))))
    (al4 coverNode8 rsTree t1Tree)

theorem cover_ok : checkCover8 = true := by decide +kernel


noncomputable def gz2 (e : Nat) : Nat :=
  Nat.rec (gNat8 t2Tree (nat_lit 0))
    (fun p _ => gNat8 t2Tree (Nat.succ p))
    e

noncomputable def chkTarget2 (y e : Nat) : Bool :=
  let d := gz2 e
  Bool.rec (Nat.beq (Nat.land y d) (nat_lit 0)) (Nat.beq y (nat_lit 0)) (Nat.beq d (nat_lit 0))

noncomputable def coverAndEigNode2 (nd : Nat) : Bool :=
  let e0 := Nat.land (Nat.shiftRight nd (nat_lit 256)) (nat_lit 32767)
  let e1 := Nat.land (Nat.shiftRight nd (nat_lit 271)) (nat_lit 32767)
  let e2 := Nat.land (Nat.shiftRight nd (nat_lit 286)) (nat_lit 32767)
  let ie := Nat.land (Nat.shiftRight nd (nat_lit 301)) (nat_lit 16383)
  let io := Nat.land (Nat.shiftRight nd (nat_lit 315)) (nat_lit 8191)
  let wq := Nat.shiftRight nd (nat_lit 328)
  let ente := gED ie
  let ento := gOD io
  let y0 := Nat.shiftRight ente (nat_lit 128)
  let y1 := Nat.shiftRight ento (nat_lit 128)
  let m_rec := Nat.lor (Nat.land ente all128) (Nat.shiftLeft (Nat.land ento all128) (nat_lit 128))
  let s := Nat.add (Nat.add (Nat.shiftRight (gz2 e0) (nat_lit 328))
                            (Nat.shiftRight (gz2 e1) (nat_lit 328)))
                   (Nat.shiftRight (gz2 e2) (nat_lit 328))
  band
    (band (Nat.beq (Nat.xor all256 (Nat.land nd all256)) m_rec)
      (band (Nat.ble (nat_lit 34304) wq)
        (Nat.ble (Nat.mul (nat_lit 128) s) (Nat.mul (nat_lit 287) wq))))
    (band (chkTarget2 y0 e0) (band (chkTarget2 y1 e1) (chkTarget2 (flipHalf (Nat.lor y0 y1)) e2)))

noncomputable def checkCover2Hdr : Bool :=
  band (Nat.beq (Nat.land (gNat8 t2Tree (nat_lit 0)) all256) (nat_lit 0))
    (band (Nat.beq (Nat.shiftRight (gNat8 t2Tree (nat_lit 0)) (nat_lit 328)) (nat_lit 808766))
      (Nat.beq (gNat8 t2Tree (nat_lit 22239)) (nat_lit 0)))

theorem cover2_hdr_ok : checkCover2Hdr = true := by decide +kernel

theorem cover2_ok : band (alU8Lo coverAndEigNode2 t2Tree) (alU8Hi coverAndEigNode2 t2Tree) = true := by decide +kernel

theorem cover2_lo_ok : alU8Lo coverAndEigNode2 t2Tree = true := (band_eq_true cover2_ok).1
theorem cover2_hi_ok : alU8Hi coverAndEigNode2 t2Tree = true := (band_eq_true cover2_ok).2

/-! ### Part 1: Soundness of `sToPos`, Byte Lookup Tables, and `flipHalf` -/

noncomputable def sToPos (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight permPacked (Nat.shiftLeft s (nat_lit 3))) (nat_lit 255)
noncomputable def posToS (p : Nat) : Nat :=
  Nat.land (Nat.shiftRight invPermPacked (Nat.shiftLeft p (nat_lit 3))) (nat_lit 255)
def flipPos (p : Nat) : Nat := if p < 128 then p + 128 else p - 128

noncomputable def hasBit (x mask : Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land x mask) (nat_lit 0))

noncomputable def b2n (b : Bool) : Nat := Bool.rec (nat_lit 0) (nat_lit 1) b

def code8 (f : Nat -> Bool) : Nat :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) +
  2 * ((if f 3 then 1 else 0) + 2 * ((if f 4 then 1 else 0) + 2 * ((if f 5 then 1 else 0) +
  2 * ((if f 6 then 1 else 0) + 2 * (if f 7 then 1 else 0)))))))

def nextCode8 (c0 : Bool) (s : Nat) (ext : Bool) : Nat :=
  code8 (fun j =>
    let l := if j = 0 then c0 else s.testBit (j - 1)
    let m := s.testBit j
    let r := if j = 7 then ext else s.testBit (j + 1)
    rule l m r)

noncomputable def nextCode8Fast (c0 : Bool) (s : Nat) (ext : Bool) : Nat :=
  let b0 := hasBit s (nat_lit 1)
  let b1 := hasBit s (nat_lit 2)
  let b2 := hasBit s (nat_lit 4)
  let b3 := hasBit s (nat_lit 8)
  let b4 := hasBit s (nat_lit 16)
  let b5 := hasBit s (nat_lit 32)
  let b6 := hasBit s (nat_lit 64)
  let b7 := hasBit s (nat_lit 128)
  Nat.add (b2n (rule c0 b0 b1))
    (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b0 b1 b2))
      (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b1 b2 b3))
        (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b2 b3 b4))
          (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b3 b4 b5))
            (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b4 b5 b6))
              (Nat.mul (nat_lit 2) (Nat.add (b2n (rule b5 b6 b7))
                (Nat.mul (nat_lit 2) (b2n (rule b6 b7 ext)))))))))))))))

noncomputable def bitOutMask (basePos j r : Nat) : Nat :=
  let s := posToS (basePos + 8 * j + r)
  Nat.lor (Nat.shiftLeft (nat_lit 1) (sToPos (nextCode8Fast false s false)))
          (Nat.shiftLeft (nat_lit 1) (sToPos (nextCode8Fast false s true)))

noncomputable def expByteMasks (m0 m1 m2 m3 m4 m5 m6 m7 v : Nat) : Nat :=
  Nat.lor
    (Nat.lor (Nat.lor (if hasBit v (nat_lit 1) then m0 else 0) (if hasBit v (nat_lit 2) then m1 else 0))
             (Nat.lor (if hasBit v (nat_lit 4) then m2 else 0) (if hasBit v (nat_lit 8) then m3 else 0)))
    (Nat.lor (Nat.lor (if hasBit v (nat_lit 16) then m4 else 0) (if hasBit v (nat_lit 32) then m5 else 0))
             (Nat.lor (if hasBit v (nat_lit 64) then m6 else 0) (if hasBit v (nat_lit 128) then m7 else 0)))

noncomputable def chkOneByteTbl (t : H1) (jd : D16) (m0 m1 m2 m3 m4 m5 m6 m7 : Nat) : Nat -> Bool :=
  Nat.rec true (fun v ih =>
    Bool.rec false (Nat.beq (byteLookup t jd v) (expByteMasks m0 m1 m2 m3 m4 m5 m6 m7 v)) ih)

noncomputable def chkAllByteTbls (t : H1) (basePos : Nat) : Nat -> Bool :=
  Nat.rec true (fun j ih =>
    Bool.rec false
      (chkOneByteTbl t (toD16 j)
        (bitOutMask basePos j 0) (bitOutMask basePos j 1) (bitOutMask basePos j 2) (bitOutMask basePos j 3)
        (bitOutMask basePos j 4) (bitOutMask basePos j 5) (bitOutMask basePos j 6) (bitOutMask basePos j 7)
        256) ih)

theorem nib_byte_ok :
    band (chkAllByteTbls nib00 0 16) (chkAllByteTbls nib01 128 16) = true := by
  decide +kernel

noncomputable def chkPermStep (s : Nat) : Bool :=
  let p := sToPos s
  let b0 := Nat.beq (Nat.land s (nat_lit 1)) (nat_lit 1)
  band (Nat.ble (Nat.succ p) (nat_lit 256))
    (band (Nat.beq (posToS p) s)
      (band (Bool.rec (Nat.ble (Nat.succ p) (nat_lit 128)) (Nat.ble (nat_lit 128) p) b0)
        (band (Nat.beq (sToPos (nextCode8Fast true s false)) (flipPos (sToPos (nextCode8Fast false s false))))
              (Nat.beq (sToPos (nextCode8Fast true s true)) (flipPos (sToPos (nextCode8Fast false s true)))))))

noncomputable def chkPermAll : Nat -> Bool :=
  Nat.rec true (fun s ih => Bool.rec false (chkPermStep s) ih)

theorem perm_all_ok : chkPermAll 256 = true := by decide +kernel

theorem chkPermAll_spec : ∀ N s, s < N → chkPermAll N = true → chkPermStep s = true
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | N + 1, s, hs, h => by
    obtain ⟨hp, hc⟩ := bool_rec_false_eq h
    by_cases heq : s = N
    · subst heq; exact hc
    · exact chkPermAll_spec N s (by omega) hp

theorem perm_step_of_lt {s : Nat} (hs : s < 256) : chkPermStep s = true :=
  chkPermAll_spec 256 s hs perm_all_ok

theorem sToPos_lt (s : Fin 256) : sToPos s.val < 256 := by
  obtain ⟨h1, _⟩ := band_eq_true (perm_step_of_lt s.isLt)
  exact Nat.le_of_ble_eq_true h1

theorem posToS_sToPos (s : Fin 256) : posToS (sToPos s.val) = s.val := by
  obtain ⟨_, hrest⟩ := band_eq_true (perm_step_of_lt s.isLt)
  obtain ⟨h2, _⟩ := band_eq_true hrest
  exact Nat.eq_of_beq_eq_true h2

theorem testBit0_eq_beq1 (x : Nat) : x.testBit 0 = Nat.beq (Nat.land x (nat_lit 1)) (nat_lit 1) := by
  rw [Nat.testBit_zero]; change decide (x % 2 = 1) = Nat.beq (x &&& (2 ^ 1 - 1)) 1
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> rw [h] <;> rfl

theorem sToPos_even_lt (s : Fin 256) (he : s.val.testBit 0 = false) : sToPos s.val < 128 := by
  obtain ⟨_, hrest1⟩ := band_eq_true (perm_step_of_lt s.isLt)
  obtain ⟨_, hrest2⟩ := band_eq_true hrest1
  obtain ⟨h3, _⟩ := band_eq_true hrest2
  rw [testBit0_eq_beq1] at he; rw [he] at h3; dsimp only at h3
  exact Nat.le_of_ble_eq_true h3

theorem sToPos_odd_range (s : Fin 256) (ho : s.val.testBit 0 = true) : 128 ≤ sToPos s.val ∧ sToPos s.val < 256 := by
  obtain ⟨h1, hrest1⟩ := band_eq_true (perm_step_of_lt s.isLt)
  obtain ⟨_, hrest2⟩ := band_eq_true hrest1
  obtain ⟨h3, _⟩ := band_eq_true hrest2
  rw [testBit0_eq_beq1] at ho; rw [ho] at h3; dsimp only at h3
  exact ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h1⟩

theorem beq_n0_false_of_ne {x : Nat} (h : x ≠ 0) : Nat.beq x (nat_lit 0) = false := by
  cases hb : Nat.beq x (nat_lit 0)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ne_zero_of_testBit {x r : Nat} (h : x.testBit r = true) : x ≠ 0 := by
  intro hz; subst hz; simp at h

theorem land_255_lt (x : Nat) : Nat.land x (nat_lit 255) < 256 := by
  have h : Nat.land x (nat_lit 255) = x &&& (2 ^ 8 - 1) := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

theorem testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) := Nat.testBit_xor a b i
theorem testBit_shr' (a b i : Nat) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) := Nat.testBit_shiftRight a
theorem testBit_shl' (a b i : Nat) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) := Nat.testBit_shiftLeft a

private theorem pow2_byte_testBit (r : Fin 8) (i : Nat) :
    ((2 : Nat) ^ r.val).testBit i = decide (i = r.val) := by
  by_cases hi : i < 8
  · revert r
    have h64 : ∀ (r i : Fin 8), ((2 : Nat) ^ r.val).testBit i.val = decide (i.val = r.val) := by decide +kernel
    exact fun r => h64 r ⟨i, hi⟩
  · have hlt : (2 : Nat) ^ r.val < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow hlt, decide_eq_false (by omega)]

private theorem hasBit_eq_testBit (x : Nat) (r : Fin 8) :
    hasBit x ((2 : Nat) ^ r.val) = x.testBit r.val := by
  unfold hasBit
  cases htb : x.testBit r.val
  · have hz : Nat.land x ((2 : Nat) ^ r.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_land', Nat.zero_testBit, pow2_byte_testBit r i]
      by_cases hir : i = r.val
      · subst hir; simp [htb]
      · simp [hir]
    rw [hz]; rfl
  · have hnz : Nat.land x ((2 : Nat) ^ r.val) ≠ 0 := by
      apply ne_zero_of_testBit (r := r.val)
      rw [testBit_land', htb, pow2_byte_testBit r r.val, decide_eq_true rfl]; rfl
    rw [beq_n0_false_of_ne hnz]

private theorem hb0 (s : Nat) : hasBit s (nat_lit 1) = s.testBit 0 := hasBit_eq_testBit s ⟨0, by decide⟩
private theorem hb1 (s : Nat) : hasBit s (nat_lit 2) = s.testBit 1 := hasBit_eq_testBit s ⟨1, by decide⟩
private theorem hb2 (s : Nat) : hasBit s (nat_lit 4) = s.testBit 2 := hasBit_eq_testBit s ⟨2, by decide⟩
private theorem hb3 (s : Nat) : hasBit s (nat_lit 8) = s.testBit 3 := hasBit_eq_testBit s ⟨3, by decide⟩
private theorem hb4 (s : Nat) : hasBit s (nat_lit 16) = s.testBit 4 := hasBit_eq_testBit s ⟨4, by decide⟩
private theorem hb5 (s : Nat) : hasBit s (nat_lit 32) = s.testBit 5 := hasBit_eq_testBit s ⟨5, by decide⟩
private theorem hb6 (s : Nat) : hasBit s (nat_lit 64) = s.testBit 6 := hasBit_eq_testBit s ⟨6, by decide⟩
private theorem hb7 (s : Nat) : hasBit s (nat_lit 128) = s.testBit 7 := hasBit_eq_testBit s ⟨7, by decide⟩
private theorem b2n_eq_ite (b : Bool) : b2n b = (if b then 1 else 0) := by cases b <;> rfl

theorem nextCode8Fast_eq (c0 : Bool) (s : Nat) (ext : Bool) :
    nextCode8Fast c0 s ext = nextCode8 c0 s ext := by
  unfold nextCode8Fast nextCode8 code8
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, b2n_eq_ite, Nat.add_eq, Nat.mul_eq, ↓reduceIte]; rfl

theorem sToPos_next_true (s : Fin 256) (ext : Bool) :
    sToPos (nextCode8 true s.val ext) = flipPos (sToPos (nextCode8 false s.val ext)) := by
  rw [← nextCode8Fast_eq, ← nextCode8Fast_eq]
  obtain ⟨_, hrest1⟩ := band_eq_true (perm_step_of_lt s.isLt)
  obtain ⟨_, hrest2⟩ := band_eq_true hrest1
  obtain ⟨_, h45⟩ := band_eq_true hrest2
  obtain ⟨h4, h5⟩ := band_eq_true h45
  cases ext
  · exact Nat.eq_of_beq_eq_true h4
  · exact Nat.eq_of_beq_eq_true h5

theorem shr_shr_eq (m a b : Nat) : Nat.shiftRight (Nat.shiftRight m a) b = Nat.shiftRight m (a + b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shr', testBit_shr', testBit_shr', Nat.add_assoc]

/-! ### Part 2: `H4` / `H8` / `RH4` Combinator Soundness -/

theorem gH1_z : ∀ d : D16, gH1 d zH1 = 0 := by intro d; cases d <;> rfl
theorem gRH1_z : ∀ d : D16, gRH1 d zR1 = RN.z := by intro d; cases d <;> rfl
theorem gH1_mp1 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH1) (d : D16) :
    gH1 d (mp1 f r) = mp0 f (gRH1 d r) := by cases d <;> rfl

theorem al1_spec (f : NodePred) (r : RH1) (v : H1)
    (h : al1 f r v = true) (k : D16) :
    al0 f (gRH1 k r) (gH1 k v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

theorem alU1_spec (f : Nat -> Bool) (v : H1)
    (h : alU1 f v = true) (k : D16) :
    alU0 f (gH1 k v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

attribute [local irreducible] zH1 zR1 gH1 gRH1 mp1 al1 alU1

theorem gH2_z : ∀ c d : D16, gH2 c d zH2 = 0 := by intro c d; cases c <;> exact gH1_z d
theorem gRH2_z : ∀ c d : D16, gRH2 c d zR2 = RN.z := by intro c d; cases c <;> exact gRH1_z d
theorem gH2_mp2 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH2) (c d : D16) :
    gH2 c d (mp2 f r) = mp0 f (gRH2 c d r) := by
  cases c
  · exact gH1_mp1 f r.x0 d
  · exact gH1_mp1 f r.x1 d
  · exact gH1_mp1 f r.x2 d
  · exact gH1_mp1 f r.x3 d
  · exact gH1_mp1 f r.x4 d
  · exact gH1_mp1 f r.x5 d
  · exact gH1_mp1 f r.x6 d
  · exact gH1_mp1 f r.x7 d
  · exact gH1_mp1 f r.x8 d
  · exact gH1_mp1 f r.x9 d
  · exact gH1_mp1 f r.xa d
  · exact gH1_mp1 f r.xb d
  · exact gH1_mp1 f r.xc d
  · exact gH1_mp1 f r.xd d
  · exact gH1_mp1 f r.xe d
  · exact gH1_mp1 f r.xf d

theorem al2_spec (f : NodePred) (r : RH2) (v : H2)
    (h : al2 f r v = true) (k : D16) (d : D16) :
    al0 f (gRH2 k d r) (gH2 k d v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact al1_spec f r.x0 v.x0 h0 d
  · exact al1_spec f r.x1 v.x1 h1 d
  · exact al1_spec f r.x2 v.x2 h2 d
  · exact al1_spec f r.x3 v.x3 h3 d
  · exact al1_spec f r.x4 v.x4 h4 d
  · exact al1_spec f r.x5 v.x5 h5 d
  · exact al1_spec f r.x6 v.x6 h6 d
  · exact al1_spec f r.x7 v.x7 h7 d
  · exact al1_spec f r.x8 v.x8 h8 d
  · exact al1_spec f r.x9 v.x9 h9 d
  · exact al1_spec f r.xa v.xa ha d
  · exact al1_spec f r.xb v.xb hb d
  · exact al1_spec f r.xc v.xc hc d
  · exact al1_spec f r.xd v.xd hd d
  · exact al1_spec f r.xe v.xe he d
  · exact al1_spec f r.xf v.xf hf d

theorem alU2_spec (f : Nat -> Bool) (v : H2)
    (h : alU2 f v = true) (k : D16) (d : D16) :
    alU0 f (gH2 k d v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact alU1_spec f v.x0 h0 d
  · exact alU1_spec f v.x1 h1 d
  · exact alU1_spec f v.x2 h2 d
  · exact alU1_spec f v.x3 h3 d
  · exact alU1_spec f v.x4 h4 d
  · exact alU1_spec f v.x5 h5 d
  · exact alU1_spec f v.x6 h6 d
  · exact alU1_spec f v.x7 h7 d
  · exact alU1_spec f v.x8 h8 d
  · exact alU1_spec f v.x9 h9 d
  · exact alU1_spec f v.xa ha d
  · exact alU1_spec f v.xb hb d
  · exact alU1_spec f v.xc hc d
  · exact alU1_spec f v.xd hd d
  · exact alU1_spec f v.xe he d
  · exact alU1_spec f v.xf hf d

attribute [local irreducible] zH2 zR2 gH2 gRH2 mp2 al2 alU2

theorem gH3_z : ∀ b c d : D16, gH3 b c d zH3 = 0 := by intro b c d; cases b <;> exact gH2_z c d
theorem gRH3_z : ∀ b c d : D16, gRH3 b c d zR3 = RN.z := by intro b c d; cases b <;> exact gRH2_z c d
theorem gH3_mp3 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH3) (b c d : D16) :
    gH3 b c d (mp3 f r) = mp0 f (gRH3 b c d r) := by
  cases b
  · exact gH2_mp2 f r.x0 c d
  · exact gH2_mp2 f r.x1 c d
  · exact gH2_mp2 f r.x2 c d
  · exact gH2_mp2 f r.x3 c d
  · exact gH2_mp2 f r.x4 c d
  · exact gH2_mp2 f r.x5 c d
  · exact gH2_mp2 f r.x6 c d
  · exact gH2_mp2 f r.x7 c d
  · exact gH2_mp2 f r.x8 c d
  · exact gH2_mp2 f r.x9 c d
  · exact gH2_mp2 f r.xa c d
  · exact gH2_mp2 f r.xb c d
  · exact gH2_mp2 f r.xc c d
  · exact gH2_mp2 f r.xd c d
  · exact gH2_mp2 f r.xe c d
  · exact gH2_mp2 f r.xf c d

theorem al3_spec (f : NodePred) (r : RH3) (v : H3)
    (h : al3 f r v = true) (k : D16) (c d : D16) :
    al0 f (gRH3 k c d r) (gH3 k c d v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact al2_spec f r.x0 v.x0 h0 c d
  · exact al2_spec f r.x1 v.x1 h1 c d
  · exact al2_spec f r.x2 v.x2 h2 c d
  · exact al2_spec f r.x3 v.x3 h3 c d
  · exact al2_spec f r.x4 v.x4 h4 c d
  · exact al2_spec f r.x5 v.x5 h5 c d
  · exact al2_spec f r.x6 v.x6 h6 c d
  · exact al2_spec f r.x7 v.x7 h7 c d
  · exact al2_spec f r.x8 v.x8 h8 c d
  · exact al2_spec f r.x9 v.x9 h9 c d
  · exact al2_spec f r.xa v.xa ha c d
  · exact al2_spec f r.xb v.xb hb c d
  · exact al2_spec f r.xc v.xc hc c d
  · exact al2_spec f r.xd v.xd hd c d
  · exact al2_spec f r.xe v.xe he c d
  · exact al2_spec f r.xf v.xf hf c d

theorem alU3_spec (f : Nat -> Bool) (v : H3)
    (h : alU3 f v = true) (k : D16) (c d : D16) :
    alU0 f (gH3 k c d v) = true := by
  obtain ⟨h07, h8f⟩ := bool_rec_false_eq h
  obtain ⟨h03, h47⟩ := bool_rec_false_eq h07; obtain ⟨h8b, hcf⟩ := bool_rec_false_eq h8f
  obtain ⟨h01, h23⟩ := bool_rec_false_eq h03; obtain ⟨h45, h67⟩ := bool_rec_false_eq h47
  obtain ⟨h89, hab⟩ := bool_rec_false_eq h8b; obtain ⟨hcd, hef⟩ := bool_rec_false_eq hcf
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  obtain ⟨h8, h9⟩ := bool_rec_false_eq h89; obtain ⟨ha, hb⟩ := bool_rec_false_eq hab
  obtain ⟨hc, hd⟩ := bool_rec_false_eq hcd; obtain ⟨he, hf⟩ := bool_rec_false_eq hef
  cases k
  · exact alU2_spec f v.x0 h0 c d
  · exact alU2_spec f v.x1 h1 c d
  · exact alU2_spec f v.x2 h2 c d
  · exact alU2_spec f v.x3 h3 c d
  · exact alU2_spec f v.x4 h4 c d
  · exact alU2_spec f v.x5 h5 c d
  · exact alU2_spec f v.x6 h6 c d
  · exact alU2_spec f v.x7 h7 c d
  · exact alU2_spec f v.x8 h8 c d
  · exact alU2_spec f v.x9 h9 c d
  · exact alU2_spec f v.xa ha c d
  · exact alU2_spec f v.xb hb c d
  · exact alU2_spec f v.xc hc c d
  · exact alU2_spec f v.xd hd c d
  · exact alU2_spec f v.xe he c d
  · exact alU2_spec f v.xf hf c d

attribute [local irreducible] zH3 zR3 gH3 gRH3 mp3 al3 alU3

theorem gIdx_mp4 (f : Idx -> Idx -> Idx -> Nat -> Nat) (r : RH4) (i : Idx) :
    gIdx (mp4 f r) i = mp0 f (gR r i) := by
  cases i with
  | Z => rfl
  | I0 b c d => exact gH3_mp3 f r.x0 b c d
  | I1 b c d => exact gH3_mp3 f r.x1 b c d

theorem al4_spec (f : NodePred) (r : RH4) (v : H4)
    (h : al4 f r v = true) (i : Idx) : al0 f (gR r i) (gIdx v i) = true := by
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h
  cases i with
  | Z => rfl
  | I0 b c d => exact al3_spec f r.x0 v.x0 h0 b c d
  | I1 b c d => exact al3_spec f r.x1 v.x1 h1 b c d

theorem alU4_Nat_spec (f : Nat -> Bool) (v : H4) (h : alU4 f v = true) (u : Nat) :
    alU0 f (gNat4 v u) = true := by
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h
  unfold gNat4 gH4
  cases (toD16 (Nat.shiftRight u (nat_lit 12)))
  · exact alU3_spec f v.x0 h0 _ _ _
  · exact alU3_spec f v.x1 h1 _ _ _
  all_goals (dsimp only [z4_H]; rw [gH3_z]; rfl)

theorem alU8_Nat_spec (f : Nat -> Bool) (v : H8)
    (hlo : alU8Lo f v = true) (hhi : alU8Hi f v = true) (u : Nat) :
    alU0 f (gNat8 v u) = true := by
  obtain ⟨h01, h23⟩ := bool_rec_false_eq hlo
  obtain ⟨h0, h1⟩ := bool_rec_false_eq h01; obtain ⟨h2, h3⟩ := bool_rec_false_eq h23
  obtain ⟨h45, h67⟩ := bool_rec_false_eq hhi
  obtain ⟨h4, h5⟩ := bool_rec_false_eq h45; obtain ⟨h6, h7⟩ := bool_rec_false_eq h67
  unfold gNat8 gH8
  cases (toD16 (Nat.shiftRight u (nat_lit 12)))
  · exact alU3_spec f v.x0 h0 _ _ _
  · exact alU3_spec f v.x1 h1 _ _ _
  · exact alU3_spec f v.x2 h2 _ _ _
  · exact alU3_spec f v.x3 h3 _ _ _
  · exact alU3_spec f v.x4 h4 _ _ _
  · exact alU3_spec f v.x5 h5 _ _ _
  · exact alU3_spec f v.x6 h6 _ _ _
  · exact alU3_spec f v.x7 h7 _ _ _
  all_goals (dsimp only [z8_H]; rw [gH3_z]; rfl)

attribute [local irreducible] gIdx gNat4 gNat8 gR mp4 al4 alU4 alU8Lo alU8Hi

theorem ev16b_zero (t : H1) : ev16b t 0 = 0 := by
  unfold ev16b ev8bLo ev8bHi
  have h1 : Nat.land 0 all64 = 0 := Nat.zero_and _
  have h2 : Nat.shiftRight 0 (nat_lit 64) = 0 := by decide
  have hb0 : Nat.beq 0 (nat_lit 0) = true := by decide
  rw [h1, h2, hb0]; dsimp only; decide

theorem gED_sound (ie : Nat) :
    Nat.shiftRight (gED ie) (nat_lit 128) = ev16b nib00 (Nat.land (gED ie) all128) := by
  cases ie with
  | zero =>
    change Nat.shiftRight (nat_lit 0) (nat_lit 128) = ev16b nib00 (Nat.land 0 all128)
    rw [show Nat.land 0 all128 = 0 from Nat.zero_and _, ev16b_zero]
  | succ p =>
    change Nat.shiftRight (gNat8 eDict (Nat.succ p)) (nat_lit 128) =
           ev16b nib00 (Nat.land (gNat8 eDict (Nat.succ p)) all128)
    obtain ⟨hlo, hhi⟩ := band_eq_true edict_ok
    have hal := alU8_Nat_spec chkEDictEntry eDict hlo hhi (Nat.succ p)
    unfold alU0 at hal
    cases hbe : Nat.beq (gNat8 eDict (Nat.succ p)) (nat_lit 0) <;> rw [hbe] at hal <;> dsimp only at hal
    · exact Nat.eq_of_beq_eq_true hal
    · rw [Nat.eq_of_beq_eq_true hbe, show Nat.land 0 all128 = 0 from Nat.zero_and _, ev16b_zero]

theorem gOD_sound (io : Nat) :
    Nat.shiftRight (gOD io) (nat_lit 128) = ev16b nib01 (Nat.land (gOD io) all128) := by
  cases io with
  | zero =>
    change Nat.shiftRight (nat_lit 0) (nat_lit 128) = ev16b nib01 (Nat.land 0 all128)
    rw [show Nat.land 0 all128 = 0 from Nat.zero_and _, ev16b_zero]
  | succ p =>
    change Nat.shiftRight (gNat4 oDict (Nat.succ p)) (nat_lit 128) =
           ev16b nib01 (Nat.land (gNat4 oDict (Nat.succ p)) all128)
    have hal := alU4_Nat_spec chkODictEntry oDict odict_ok (Nat.succ p)
    unfold alU0 at hal
    cases hbe : Nat.beq (gNat4 oDict (Nat.succ p)) (nat_lit 0) <;> rw [hbe] at hal <;> dsimp only at hal
    · exact Nat.eq_of_beq_eq_true hal
    · rw [Nat.eq_of_beq_eq_true hbe, show Nat.land 0 all128 = 0 from Nat.zero_and _, ev16b_zero]

theorem chkOneByteTbl_spec (t : H1) (jd : D16) (m0 m1 m2 m3 m4 m5 m6 m7 : Nat) :
    ∀ V v, v < V → chkOneByteTbl t jd m0 m1 m2 m3 m4 m5 m6 m7 V = true →
    byteLookup t jd v = expByteMasks m0 m1 m2 m3 m4 m5 m6 m7 v
  | 0, _, hv, _ => absurd hv (Nat.not_lt_zero _)
  | V + 1, v, hv, h => by
    obtain ⟨hprev, hcur⟩ := bool_rec_false_eq h
    by_cases heq : v = V
    · subst heq; exact Nat.eq_of_beq_eq_true hcur
    · exact chkOneByteTbl_spec t jd m0 m1 m2 m3 m4 m5 m6 m7 V v (by omega) hprev

theorem chkAllByteTbls_spec (t : H1) (basePos : Nat) : ∀ J j, j < J → chkAllByteTbls t basePos J = true →
    ∀ v < 256, byteLookup t (toD16 j) v =
      expByteMasks (bitOutMask basePos j 0) (bitOutMask basePos j 1) (bitOutMask basePos j 2) (bitOutMask basePos j 3)
                   (bitOutMask basePos j 4) (bitOutMask basePos j 5) (bitOutMask basePos j 6) (bitOutMask basePos j 7) v
  | 0, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | J + 1, j, hj, h, v, hv => by
    obtain ⟨hprev, hcur⟩ := bool_rec_false_eq h
    by_cases heq : j = J
    · subst heq; exact chkOneByteTbl_spec t (toD16 j) _ _ _ _ _ _ _ _ 256 v hv hcur
    · exact chkAllByteTbls_spec t basePos J j (by omega) hprev v hv

theorem bitOutMask_testBit (basePos j r : Nat) (ext : Bool) :
    (bitOutMask basePos j r).testBit (sToPos (nextCode8 false (posToS (basePos + 8 * j + r)) ext)) = true := by
  unfold bitOutMask; dsimp only; rw [nextCode8Fast_eq, nextCode8Fast_eq, testBit_lor']
  have h1 : ∀ k : Nat, (Nat.shiftLeft (nat_lit 1) k).testBit k = true := by
    intro k; rw [testBit_shl', decide_eq_true (Nat.le_refl k), Nat.sub_self]; rfl
  cases ext
  · rw [h1, Bool.true_or]
  · rw [h1, Bool.or_true]

theorem expByteVal_testBit (basePos j v r : Nat) (hr : r < 8) (hvr : v.testBit r = true) (ext : Bool) :
    (expByteMasks (bitOutMask basePos j 0) (bitOutMask basePos j 1) (bitOutMask basePos j 2) (bitOutMask basePos j 3)
                  (bitOutMask basePos j 4) (bitOutMask basePos j 5) (bitOutMask basePos j 6) (bitOutMask basePos j 7) v).testBit
      (sToPos (nextCode8 false (posToS (basePos + 8 * j + r)) ext)) = true := by
  have hbm := bitOutMask_testBit basePos j r ext
  unfold expByteMasks
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hvr, ↓reduceIte, testBit_lor', hbm, Bool.true_or, Bool.or_true]

theorem land_all64_byte (m128 j : Nat) (hj : j < 8) :
    Nat.land (Nat.shiftRight (Nat.land m128 all64) (8 * j)) (nat_lit 255) =
    Nat.land (Nat.shiftRight m128 (8 * j)) (nat_lit 255) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land', testBit_shr', testBit_shr', testBit_land']
  by_cases hi : i < 8
  · rw [show all64 = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
  · have hk : (nat_lit 255).testBit i = false := by
      rw [show (nat_lit 255) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
    rw [hk, Bool.and_false, Bool.and_false]

attribute [local irreducible] byteLookup

theorem ev8bLo_mem (t : H1) (m64 j b : Nat) (hj : j < 8) (hmnz : m64 ≠ 0)
    (htb : (byteLookup t (toD16 j) (Nat.land (Nat.shiftRight m64 (8 * j)) (nat_lit 255))).testBit b = true) :
    (ev8bLo t m64).testBit b = true := by
  unfold ev8bLo; rw [beq_n0_false_of_ne hmnz]; dsimp only
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (byteLookup t d0 (Nat.land (Nat.shiftRight m64 (nat_lit 0)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d1 (Nat.land (Nat.shiftRight m64 (nat_lit 8)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d2 (Nat.land (Nat.shiftRight m64 (nat_lit 16)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d3 (Nat.land (Nat.shiftRight m64 (nat_lit 24)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d4 (Nat.land (Nat.shiftRight m64 (nat_lit 32)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d5 (Nat.land (Nat.shiftRight m64 (nat_lit 40)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d6 (Nat.land (Nat.shiftRight m64 (nat_lit 48)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d7 (Nat.land (Nat.shiftRight m64 (nat_lit 56)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]

theorem ev8bHi_mem (t : H1) (m64 j b : Nat) (hj1 : 8 ≤ j) (hj2 : j < 16) (hmnz : m64 ≠ 0)
    (htb : (byteLookup t (toD16 j) (Nat.land (Nat.shiftRight m64 (8 * (j - 8))) (nat_lit 255))).testBit b = true) :
    (ev8bHi t m64).testBit b = true := by
  unfold ev8bHi; rw [beq_n0_false_of_ne hmnz]; dsimp only
  rcases (by omega : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (byteLookup t d8 (Nat.land (Nat.shiftRight m64 (nat_lit 0)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t d9 (Nat.land (Nat.shiftRight m64 (nat_lit 8)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t da (Nat.land (Nat.shiftRight m64 (nat_lit 16)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t db (Nat.land (Nat.shiftRight m64 (nat_lit 24)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t dc (Nat.land (Nat.shiftRight m64 (nat_lit 32)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t dd (Nat.land (Nat.shiftRight m64 (nat_lit 40)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t de (Nat.land (Nat.shiftRight m64 (nat_lit 48)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]
  · change (byteLookup t df (Nat.land (Nat.shiftRight m64 (nat_lit 56)) (nat_lit 255))).testBit b = true at htb
    simp only [testBit_lor', htb, Bool.true_or, Bool.or_true]

theorem ev16b_mem (t : H1) (m128 p b : Nat) (hp : p < 128) (hmp : m128.testBit p = true)
    (hb : (byteLookup t (toD16 (p / 8)) (Nat.land (Nat.shiftRight m128 (8 * (p / 8))) (nat_lit 255))).testBit b = true) :
    (ev16b t m128).testBit b = true := by
  have hj : p / 8 < 16 := by omega
  generalize hj_eq : p / 8 = j at hj hb
  unfold ev16b; rw [testBit_lor']
  by_cases hj8 : j < 8
  · have h64_bit : (Nat.land m128 all64).testBit p = true := by
      rw [testBit_land', hmp, show all64 = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true (by omega)]; rfl
    have hmnz : Nat.land m128 all64 ≠ 0 := ne_zero_of_testBit h64_bit
    have hb' : (byteLookup t (toD16 j)
        (Nat.land (Nat.shiftRight (Nat.land m128 all64) (8 * j)) (nat_lit 255))).testBit b = true := by
      rw [land_all64_byte m128 j hj8]; exact hb
    rw [ev8bLo_mem t (Nat.land m128 all64) j b hj8 hmnz hb', Bool.true_or]
  · have hhi_bit : (Nat.shiftRight m128 (nat_lit 64)).testBit (p - 64) = true := by
      rw [testBit_shr', show 64 + (p - 64) = p by omega]; exact hmp
    have hmnz : Nat.shiftRight m128 (nat_lit 64) ≠ 0 := ne_zero_of_testBit hhi_bit
    have hsh : Nat.shiftRight (Nat.shiftRight m128 (nat_lit 64)) (8 * (j - 8)) = Nat.shiftRight m128 (8 * j) := by
      rw [shr_shr_eq]; change Nat.shiftRight m128 (64 + 8 * (j - 8)) = _; congr 1; omega
    have hb' : (byteLookup t (toD16 j)
        (Nat.land (Nat.shiftRight (Nat.shiftRight m128 (nat_lit 64)) (8 * (j - 8))) (nat_lit 255))).testBit b = true := by
      rw [hsh]; exact hb
    rw [ev8bHi_mem t (Nat.shiftRight m128 (nat_lit 64)) j b (by omega) hj hmnz hb', Bool.or_true]

theorem testBit_255 : ∀ r : Fin 8, (nat_lit 255).testBit r.val = true := by decide +kernel

theorem ev16b_step_sound {t : H1} {basePos : Nat} (hnib : chkAllByteTbls t basePos 16 = true)
    {m128 s p : Nat} (hs : s < 256) (hp_lt : p < 128) (hpos : basePos + p = sToPos s)
    (hms : m128.testBit p = true) (ext : Bool) :
    (ev16b t m128).testBit (sToPos (nextCode8 false s ext)) = true := by
  have hj : p / 8 < 16 := by omega
  have hr : p % 8 < 8 := by omega
  let v := Nat.land (Nat.shiftRight m128 (8 * (p / 8))) (nat_lit 255)
  have hv_lt : v < 256 := land_255_lt _
  have hvr : v.testBit (p % 8) = true := by
    dsimp only [v]
    rw [testBit_land', testBit_255 ⟨p % 8, hr⟩, Bool.and_true, testBit_shr',
      show 8 * (p / 8) + p % 8 = p by omega]
    exact hms
  have htbl_eq := chkAllByteTbls_spec t basePos 16 (p / 8) hj hnib v hv_lt
  have hexp := expByteVal_testBit basePos (p / 8) v (p % 8) hr hvr ext
  have hs_eq : posToS (basePos + 8 * (p / 8) + p % 8) = s := by
    rw [show basePos + 8 * (p / 8) + p % 8 = basePos + p by omega, hpos]
    exact posToS_sToPos ⟨s, hs⟩
  rw [hs_eq, ← htbl_eq] at hexp
  exact ev16b_mem t m128 p _ hp_lt hms hexp

theorem testBit_flipHalf_of_true {y p : Nat} (hp : p < 256) (hy : y.testBit p = true) :
    (flipHalf y).testBit (flipPos p) = true := by
  unfold flipHalf flipPos
  by_cases hp128 : p < 128
  · simp only [hp128, ↓reduceIte]
    rw [testBit_lor', testBit_shl', testBit_land',
      show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : 128 ≤ p + 128), Bool.true_and,
      show p + 128 - 128 = p by omega, decide_eq_true hp128, Bool.and_true, hy, Bool.true_or]
  · simp only [hp128, ↓reduceIte]
    rw [testBit_lor', testBit_shr', show 128 + (p - 128) = p by omega, hy, Bool.or_true]

theorem mrec_split_even {m mlo mhi p : Nat} (hm : m = Nat.lor (Nat.land mlo all128) (Nat.shiftLeft (Nat.land mhi all128) (nat_lit 128)))
    (hp : p < 128) (hbit : m.testBit p = true) : (Nat.land mlo all128).testBit p = true := by
  rw [hm, testBit_lor', testBit_shl', decide_eq_false (by omega : ¬ (128 ≤ p)), Bool.false_and, Bool.or_false] at hbit
  exact hbit

theorem mrec_split_odd {m mlo mhi p : Nat} (hm : m = Nat.lor (Nat.land mlo all128) (Nat.shiftLeft (Nat.land mhi all128) (nat_lit 128)))
    (hp1 : 128 ≤ p) (hp2 : p < 256) (hbit : m.testBit p = true) : (Nat.land mhi all128).testBit (p - 128) = true := by
  rw [hm, testBit_lor', testBit_land', show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_false (by omega : ¬ (p < 128)), Bool.and_false, Bool.false_or, testBit_shl',
    decide_eq_true hp1, Bool.true_and] at hbit
  exact hbit

def rStrip8 (x : Int -> Bool) (t : Nat) : Nat := code8 (fun j => evol x t ((j : Int) + 1))

private theorem bit01_lt (b : Bool) : (if b then 1 else 0) < 2 := by cases b <;> decide

theorem code8_lt (f : Nat -> Bool) : code8 f < 256 := by
  unfold code8
  have h0 := bit01_lt (f 0); have h1 := bit01_lt (f 1); have h2 := bit01_lt (f 2); have h3 := bit01_lt (f 3)
  have h4 := bit01_lt (f 4); have h5 := bit01_lt (f 5); have h6 := bit01_lt (f 6); have h7 := bit01_lt (f 7)
  omega

private theorem testBit0_of_mod2 {x : Nat} {b : Bool} (h : x % 2 = if b then 1 else 0) : x.testBit 0 = b := by
  rw [Nat.testBit_zero, h]; cases b <;> rfl

theorem code8_testBit (f : Nat -> Bool) (j : Nat) (hj : j < 8) : (code8 f).testBit j = f j := by
  have htb : (code8 f).testBit j = ((code8 f) / 2 ^ j).testBit 0 := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [htb]; apply testBit0_of_mod2
  unfold code8
  have h0 := bit01_lt (f 0); have h1 := bit01_lt (f 1); have h2 := bit01_lt (f 2); have h3 := bit01_lt (f 3)
  have h4 := bit01_lt (f 4); have h5 := bit01_lt (f 5); have h6 := bit01_lt (f 6); have h7 := bit01_lt (f 7)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem code8_congr {f g : Nat -> Bool} (h : ∀ j, j < 8 → f j = g j) : code8 f = code8 g := by
  unfold code8
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem nextCode8_lt (c0 : Bool) (s : Nat) (ext : Bool) : nextCode8 c0 s ext < 256 := by
  unfold nextCode8; exact code8_lt _

theorem rStrip8_lt (x : Int -> Bool) (t : Nat) : rStrip8 x t < 256 := by
  unfold rStrip8; exact code8_lt _

theorem rStrip8_bit0 (x : Int -> Bool) (t : Nat) : (rStrip8 x t).testBit 0 = evol x t 1 := by
  unfold rStrip8; exact code8_testBit _ 0 (by decide)

theorem rStrip8_succ (x : Int -> Bool) (t : Nat) :
    rStrip8 x (t + 1) = nextCode8 (evol x t 0) (rStrip8 x t) (evol x t 9) := by
  unfold rStrip8 nextCode8; apply code8_congr; intro j hj; show rule _ _ _ = _
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 0 (by decide), code8_testBit _ 1 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 0 (by decide), code8_testBit _ 1 (by decide), code8_testBit _ 2 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 1 (by decide), code8_testBit _ 2 (by decide), code8_testBit _ 3 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 2 (by decide), code8_testBit _ 3 (by decide), code8_testBit _ 4 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 3 (by decide), code8_testBit _ 4 (by decide), code8_testBit _ 5 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 4 (by decide), code8_testBit _ 5 (by decide), code8_testBit _ 6 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 5 (by decide), code8_testBit _ 6 (by decide), code8_testBit _ 7 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code8_testBit _ 6 (by decide), code8_testBit _ 7 (by decide)]; congr 1

attribute [local irreducible] code8 nextCode8 rStrip8

theorem step_y0_sound {ente s : Nat} (hs : s < 256) (hs0 : s.testBit 0 = false)
    (heq : Nat.shiftRight ente (nat_lit 128) = ev16b nib00 (Nat.land ente all128))
    (hbit : (Nat.land ente all128).testBit (sToPos s) = true) (ext : Bool) :
    (Nat.shiftRight ente (nat_lit 128)).testBit (sToPos (nextCode8 false s ext)) = true := by
  rw [heq]
  have hp_lt : sToPos s < 128 := sToPos_even_lt ⟨s, hs⟩ hs0
  exact ev16b_step_sound (p := sToPos s) (band_eq_true nib_byte_ok).1 hs hp_lt (Nat.zero_add _) hbit ext

theorem step_y1_sound {ento s : Nat} (hs : s < 256) (hs1 : s.testBit 0 = true)
    (heq : Nat.shiftRight ento (nat_lit 128) = ev16b nib01 (Nat.land ento all128))
    (hbit : (Nat.land ento all128).testBit (sToPos s - 128) = true) (ext : Bool) :
    (Nat.shiftRight ento (nat_lit 128)).testBit (sToPos (nextCode8 false s ext)) = true := by
  rw [heq]
  have ⟨hge, hlt⟩ := sToPos_odd_range ⟨s, hs⟩ hs1
  change 128 ≤ sToPos s at hge
  change sToPos s < 256 at hlt
  exact ev16b_step_sound (p := sToPos s - 128) (band_eq_true nib_byte_ok).2 hs (by omega) (by omega) hbit ext

theorem step_y2_sound {m ente ento s : Nat} (hs : s < 256)
    (hm : m = Nat.lor (Nat.land ente all128) (Nat.shiftLeft (Nat.land ento all128) (nat_lit 128)))
    (he0 : Nat.shiftRight ente (nat_lit 128) = ev16b nib00 (Nat.land ente all128))
    (he1 : Nat.shiftRight ento (nat_lit 128) = ev16b nib01 (Nat.land ento all128))
    (hbit : m.testBit (sToPos s) = true) (ext : Bool) :
    (flipHalf (Nat.lor (Nat.shiftRight ente (nat_lit 128)) (Nat.shiftRight ento (nat_lit 128)))).testBit
      (sToPos (nextCode8 true s ext)) = true := by
  rw [sToPos_next_true ⟨s, hs⟩ ext]
  apply testBit_flipHalf_of_true (sToPos_lt ⟨nextCode8 false s ext, nextCode8_lt false s ext⟩)
  rw [testBit_lor']
  cases hs0 : s.testBit 0
  · have hlo := mrec_split_even hm (sToPos_even_lt ⟨s, hs⟩ hs0) hbit
    rw [step_y0_sound hs hs0 he0 hlo ext, Bool.true_or]
  · have ⟨hge, hlt⟩ := sToPos_odd_range ⟨s, hs⟩ hs0
    have hhi := mrec_split_odd hm hge hlt hbit
    rw [step_y1_sound hs hs0 he1 hhi ext, Bool.or_true]

theorem all256_testBit {p : Nat} (hp : p < 256) : all256.testBit p = true := by
  rw [show all256 = 2 ^ 256 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hp

theorem all256_xor_zero : Nat.xor all256 0 = all256 := Nat.xor_zero all256

attribute [local irreducible] ev16b ev8bLo ev8bHi chkAllByteTbls gED gOD all64 all128 all256 sToPos posToS flipHalf

noncomputable def mask1Of (q : Idx) : Nat := Nat.xor all256 (Nat.land (gIdx t1Tree q) all256)
noncomputable def eig1Wf (q : Idx) : Nat := Nat.shiftRight (gIdx t1Tree q) (nat_lit 284)
noncomputable def isLive1 (q : Idx) : Bool := RN.rec false (fun _ _ _ _ => true) (gR rsTree q)
noncomputable def e1_00 (q : Idx) : Idx := RN.rec Z (fun e0 _ _ _ => e0) (gR rsTree q)
noncomputable def e1_01 (q : Idx) : Idx := RN.rec Z (fun _ e1 _ _ => e1) (gR rsTree q)
noncomputable def e1_11 (q : Idx) : Idx := RN.rec Z (fun _ _ e2 _ => e2) (gR rsTree q)
noncomputable def wOf (q : Idx) : Nat := wOfR (gR rsTree q)

theorem chkTarget1_sound {y : Nat} {e : Idx} {p' : Nat} (hc : chkTarget1 y e = true)
    (hp' : p' < 256) (hy : y.testBit p' = true) :
    isLive1 e = true ∧ (mask1Of e).testBit p' = true := by
  unfold chkTarget1 at hc; unfold isLive1
  cases hr : gR rsTree e <;> rw [hr] at hc <;> dsimp only at hc ⊢
  · have hy0 : y = 0 := Nat.eq_of_beq_eq_true hc; subst hy0; simp at hy
  · refine ⟨rfl, ?_⟩
    have hland : Nat.land y (gIdx t1Tree e) = 0 := Nat.eq_of_beq_eq_true hc
    have hb := congrArg (fun z => z.testBit p') hland
    rw [testBit_land', Nat.zero_testBit, hy, Bool.true_and] at hb
    unfold mask1Of
    rw [testBit_xor', testBit_land', hb, Bool.false_and, all256_testBit hp']
    rfl

theorem cover_facts :
    mask1Of idx0 = all256 ∧ wOf idx0 = kw0 ∧ eig1Wf idx0 = 10707 ∧ isLive1 idx0 = true ∧
    ∀ q : Idx, ∀ e0 e1 e2 w, gR rsTree q = RN.m e0 e1 e2 w →
      kwMin ≤ w ∧ w ≤ kw0 ∧ 517 ≤ eig1Wf q ∧
      43 * (eig1Wf e0 + eig1Wf e1 + eig1Wf e2) ≤ 97 * eig1Wf q ∧
      (∀ s < 256, (mask1Of q).testBit (sToPos s) = true → ∀ c0 ext : Bool,
        let tgt := if c0 then e2 else if s.testBit 0 then e1 else e0
        isLive1 tgt = true ∧ (mask1Of tgt).testBit (sToPos (nextCode8 c0 s ext)) = true) := by
  obtain ⟨hhdr, hal⟩ := band_eq_true cover_ok
  obtain ⟨hm0, hrest1⟩ := band_eq_true hhdr
  obtain ⟨hw0, hrest2⟩ := band_eq_true hrest1
  obtain ⟨heig0, hlive0⟩ := band_eq_true hrest2
  have hmask0 : mask1Of idx0 = all256 := by
    unfold mask1Of; rw [Nat.eq_of_beq_eq_true hm0]; exact all256_xor_zero
  refine ⟨hmask0, Nat.eq_of_beq_eq_true hw0, Nat.eq_of_beq_eq_true heig0, hlive0,
    fun q e0 e1 e2 w hr => ?_⟩
  have hnode : coverNode8 e0 e1 e2 w (gIdx t1Tree q) = true := by
    have h := al4_spec coverNode8 rsTree t1Tree hal q; rw [hr] at h; exact h
  obtain ⟨hbnd, hedg⟩ := band_eq_true hnode
  obtain ⟨hmrec, hb1⟩ := band_eq_true hbnd
  obtain ⟨hwmin, hb2⟩ := band_eq_true hb1
  obtain ⟨hwmax, hb3⟩ := band_eq_true hb2
  obtain ⟨hemin, hestep⟩ := band_eq_true hb3
  obtain ⟨hok0, hok12⟩ := band_eq_true hedg
  obtain ⟨hok1, hok2⟩ := band_eq_true hok12
  let ie := Nat.land (Nat.shiftRight (gIdx t1Tree q) (nat_lit 256)) (nat_lit 16383)
  let io := Nat.land (Nat.shiftRight (gIdx t1Tree q) (nat_lit 270)) (nat_lit 16383)
  have hm_eq : mask1Of q =
      Nat.lor (Nat.land (gED ie) all128)
              (Nat.shiftLeft (Nat.land (gOD io) all128) (nat_lit 128)) :=
    Nat.eq_of_beq_eq_true hmrec
  refine ⟨Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hwmax,
    Nat.le_of_ble_eq_true hemin, Nat.le_of_ble_eq_true hestep, fun s hs hbit c0 ext => ?_⟩
  have hp_nxt : sToPos (nextCode8 c0 s ext) < 256 := sToPos_lt ⟨nextCode8 c0 s ext, nextCode8_lt c0 s ext⟩
  cases c0
  · cases hs0 : s.testBit 0
    · dsimp only [↓reduceIte, Bool.false_eq_true]
      have hlo := mrec_split_even hm_eq (sToPos_even_lt ⟨s, hs⟩ hs0) hbit
      have hy0 := step_y0_sound hs hs0 (gED_sound ie) hlo ext
      exact chkTarget1_sound hok0 hp_nxt hy0
    · dsimp only [↓reduceIte, Bool.false_eq_true]
      have ⟨hge, hlt⟩ := sToPos_odd_range ⟨s, hs⟩ hs0
      have hhi := mrec_split_odd hm_eq hge hlt hbit
      have hy1 := step_y1_sound hs hs0 (gOD_sound io) hhi ext
      exact chkTarget1_sound hok1 hp_nxt hy1
  · dsimp only [↓reduceIte]
    have hy2 := step_y2_sound hs hm_eq (gED_sound ie) (gOD_sound io) hbit ext
    exact chkTarget1_sound hok2 hp_nxt hy2

attribute [local irreducible] coverNode8 chkTarget1

noncomputable def dfaWords8 : Idx -> List Bool -> List (List Bool)
  | q, [] => if isLive1 q then [[]] else []
  | q, false :: cs =>
    if isLive1 q then
      (dfaWords8 (e1_00 q) cs).map (false :: ·) ++ (dfaWords8 (e1_01 q) cs).map (true :: ·)
    else []
  | q, true :: cs =>
    if isLive1 q then (dfaWords8 (e1_11 q) cs).map (true :: ·) else []

def segment (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | t, n + 1 => f t :: segment f (t + 1) n

theorem segment_length (f : Nat -> Bool) (t n : Nat) : (segment f t n).length = n := by
  induction n generalizing t with | zero => rfl | succ n ih => simp [segment, ih]

theorem strip8_or_words_mem_aux (x : Int -> Bool) : ∀ n t (q : Idx),
    isLive1 q = true → (mask1Of q).testBit (sToPos (rStrip8 x t)) = true →
    segment (fun i => evol x i 0 || evol x i 1) t n ∈ dfaWords8 q (segment (fun i => evol x i 0) t n)
  | 0, _, q, hq, _ => by simp [segment, dfaWords8, hq]
  | n + 1, t, q, hq, hm => by
    have hlive_copy := hq
    unfold isLive1 at hq
    cases hr : gR rsTree q with
    | z => rw [hr] at hq; contradiction
    | m e0 e1 e2 w =>
      obtain ⟨_, _, _, _, hstep⟩ := cover_facts.2.2.2.2 q e0 e1 e2 w hr
      have hs_lt : rStrip8 x t < 256 := rStrip8_lt x t
      have hs0 : (rStrip8 x t).testBit 0 = evol x t 1 := rStrip8_bit0 x t
      have he00 : e1_00 q = e0 := by unfold e1_00; rw [hr]
      have he01 : e1_01 q = e1 := by unfold e1_01; rw [hr]
      have he11 : e1_11 q = e2 := by unfold e1_11; rw [hr]
      have hsucc := rStrip8_succ x t
      simp only [segment]
      cases hc_val : evol x t 0
      · simp only [dfaWords8, hlive_copy, ↓reduceIte, Bool.false_or, he00, he01]
        have htr := hstep (rStrip8 x t) hs_lt hm false (evol x t 9)
        rw [hc_val] at hsucc; rw [← hsucc] at htr
        cases h1_val : evol x t 1
        · rw [hs0, h1_val] at htr; dsimp only [Bool.false_eq_true, ↓reduceIte] at htr
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) e0 htr.1 htr.2, rfl⟩)
        · rw [hs0, h1_val] at htr; dsimp only [Bool.false_eq_true, ↓reduceIte] at htr
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) e1 htr.1 htr.2, rfl⟩)
      · simp only [dfaWords8, hlive_copy, ↓reduceIte, Bool.true_or, he11]
        have htr := hstep (rStrip8 x t) hs_lt hm true (evol x t 9)
        rw [hc_val] at hsucc; rw [← hsucc] at htr; dsimp only [↓reduceIte] at htr
        exact List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) e2 htr.1 htr.2, rfl⟩

/-- **Eight-cell OR-word cover (`5952 ≤ 12,000` states).** -/
theorem strip8_or_words_mem (x : Int -> Bool) (t n : Nat) :
    segment (fun i => evol x i 0 || evol x i 1) t n ∈ dfaWords8 idx0 (segment (fun i => evol x i 0) t n) := by
  obtain ⟨hm0, _, _, hlive0, _⟩ := cover_facts
  apply strip8_or_words_mem_aux x n t idx0 hlive0
  rw [hm0]; exact all256_testBit (sToPos_lt ⟨rStrip8 x t, rStrip8_lt x t⟩)

/-! ### Part 3: 16-Bit SIMD Lane Extraction & 12-Step OR-Word Growth (`147/16`) -/

def BitBounded (B x : Nat) : Prop := ∀ j, B ≤ j → x.testBit j = false

theorem repL_eq : repL = repN kLanes := by decide +kernel
theorem hi3L_eq : hi3L = repN kLanes * 57344 := by decide +kernel
theorem msbL_eq : msbL = repN kLanes * 32768 := by decide +kernel

theorem lor_shift_bounded {B a b : Nat} (ha : BitBounded B a) (hb : BitBounded B b) :
    BitBounded (2 * B) (Nat.lor a (Nat.shiftLeft b B)) := by
  intro j hj; rw [testBit_lor', testBit_shl', ha j (by omega), hb (j - B) (by omega)]; simp

def digit (v k : Nat) : Nat := (v / 65536 ^ k) % 65536
theorem digit_zero (v : Nat) : digit v 0 = v % 65536 := by simp [digit]
theorem digit_succ (v k : Nat) : digit v (k + 1) = digit (v / 65536) k := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]
theorem digit_lt (v k : Nat) : digit v k < 65536 := Nat.mod_lt _ (by omega)

theorem digit_add : ∀ k a b, (∀ j, j ≤ k → digit a j + digit b j < 65536) →
    digit (a + b) k = digit a k + digit b k ∧ (a + b) / 65536 ^ (k + 1) = a / 65536 ^ (k + 1) + b / 65536 ^ (k + 1)
  | 0, a, b, h => by have h0 := h 0 (Nat.le_refl 0); simp only [digit, Nat.pow_zero, Nat.div_one] at h0 ⊢; omega
  | k + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _); simp only [digit_zero] at h0
    have hdiv : (a + b) / 65536 = a / 65536 + b / 65536 := by omega
    have ih := digit_add k (a / 65536) (b / 65536) (fun j hj => by simpa [digit_succ] using h (j + 1) (by omega))
    rw [digit_succ, digit_succ, digit_succ, hdiv]
    refine ⟨ih.1, ?_⟩
    have hp : 65536 ^ (k + 1 + 1) = 65536 * 65536 ^ (k + 1) := Nat.pow_succ'
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv, ih.2]

theorem testBit_digit (v k r : Nat) (hr : r < 16) : (digit v k).testBit r = v.testBit (16 * k + r) := by
  unfold digit; rw [show 65536 = 2 ^ 16 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

theorem digit_mul_repN : ∀ n c k, c < 65536 → k < n → digit (repN n * c) k = c
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, c, 0, _, _ => by
    unfold repN; rw [digit_zero, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  | n + 1, c, k + 1, hc, hk => by
    unfold repN; rw [digit_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hdiv : (c + 65536 * (repN n * c)) / 65536 = repN n * c := by omega
    rw [hdiv]; exact digit_mul_repN n c k hc (by omega)

theorem bitBounded_iff_div_zero (L x : Nat) : BitBounded (16 * L) x ↔ x / 65536 ^ L = 0 := by
  rw [show 65536 = 2 ^ 16 from rfl, ← Nat.pow_mul]
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_div_two_pow, Nat.zero_testBit]; exact h _ (by omega)
  · intro h j hj; have hb := congrArg (fun z => z.testBit (j - 16 * L)) h
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit, show j - 16 * L + 16 * L = j by omega] at hb; exact hb

theorem digit_lor_shift {L a b : Nat} (ha : BitBounded (16 * L) a) (k : Nat) :
    digit (Nat.lor a (Nat.shiftLeft b (16 * L))) k = if k < L then digit a k else digit b (k - L) := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 16
  · rw [testBit_digit _ _ _ hr, testBit_lor', testBit_shl']
    by_cases hk : k < L
    · have hlt : ¬ (16 * L ≤ 16 * k + r) := by omega
      simp [hk, testBit_digit _ _ _ hr, hlt]
    · have hge : 16 * L ≤ 16 * k + r := by omega
      rw [ha (16 * k + r) hge, Bool.false_or]
      simp [hk, testBit_digit _ _ _ hr, hge]; congr 1; omega
  · have hd16 : ∀ x, digit x k < 2 ^ 16 := fun x => digit_lt x k
    have hd16' : ∀ x, digit x (k - L) < 2 ^ 16 := fun x => digit_lt x (k - L)
    have h1 : digit (Nat.lor a (Nat.shiftLeft b (16 * L))) k < 2 ^ r :=
      Nat.lt_of_lt_of_le (hd16 _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
    have h2 : (if k < L then digit a k else digit b (k - L)) < 2 ^ r := by
      split
      · exact Nat.lt_of_lt_of_le (hd16 _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
      · exact Nat.lt_of_lt_of_le (hd16' _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem lt_8192_of_bits {u : Nat} (hu : u < 65536)
    (h13 : u.testBit 13 = false) (h14 : u.testBit 14 = false) (h15 : u.testBit 15 = false) : u < 8192 := by
  have d13 : (u / 2 ^ 13).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h13
  have d14 : (u / 2 ^ 14).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h14
  have d15 : (u / 2 ^ 15).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h15
  rw [Nat.testBit_zero] at d13 d14 d15; simp at d13 d14 d15; omega

theorem lt_32768_of_bit15 {u : Nat} (hu : u < 65536) (h15 : u.testBit 15 = false) : u < 32768 := by
  have d15 : (u / 2 ^ 15).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h15
  rw [Nat.testBit_zero] at d15; simp at d15; omega

theorem tb57344_13 : (57344 : Nat).testBit 13 = true := by decide +kernel
theorem tb57344_14 : (57344 : Nat).testBit 14 = true := by decide +kernel
theorem tb57344_15 : (57344 : Nat).testBit 15 = true := by decide +kernel
theorem tb32768_15 : (32768 : Nat).testBit 15 = true := by decide +kernel
theorem two_pow_kBsuf : 2 ^ kBsuf = kLanes := by decide +kernel

theorem hi3L_digit_lt {x k : Nat} (hk : k < kLanes) (h : Nat.beq (Nat.land x hi3L) (nat_lit 0) = true) :
    digit x k < 8192 := by
  have hland : Nat.land x hi3L = 0 := Nat.eq_of_beq_eq_true h
  have hd_hi : digit hi3L k = 57344 := by rw [hi3L_eq]; exact digit_mul_repN kLanes 57344 k (by omega) hk
  apply lt_8192_of_bits (digit_lt _ _)
  · have hb := congrArg (fun z => z.testBit (16 * k + 13)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 13 (by omega), ← testBit_digit _ _ 13 (by omega), hd_hi] at hb
    rw [tb57344_13, Bool.and_true] at hb; exact hb
  · have hb := congrArg (fun z => z.testBit (16 * k + 14)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 14 (by omega), ← testBit_digit _ _ 14 (by omega), hd_hi] at hb
    rw [tb57344_14, Bool.and_true] at hb; exact hb
  · have hb := congrArg (fun z => z.testBit (16 * k + 15)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 15 (by omega), ← testBit_digit _ _ 15 (by omega), hd_hi] at hb
    rw [tb57344_15, Bool.and_true] at hb; exact hb

noncomputable def dfaWeight : List Bool -> Idx -> Nat
  | [], q => wOf q
  | false :: cs, q => if isLive1 q then dfaWeight cs (e1_00 q) + dfaWeight cs (e1_01 q) else 0
  | true :: cs, q => if isLive1 q then dfaWeight cs (e1_11 q) else 0

theorem dfaWeight_false (cs : List Bool) (q : Idx) (hq : isLive1 q = true) :
    dfaWeight (false :: cs) q = dfaWeight cs (e1_00 q) + dfaWeight cs (e1_01 q) := by
  simp only [dfaWeight, hq, ↓reduceIte]

theorem dfaWeight_true (cs : List Bool) (q : Idx) (hq : isLive1 q = true) :
    dfaWeight (true :: cs) q = dfaWeight cs (e1_11 q) := by
  simp only [dfaWeight, hq, ↓reduceIte]

theorem dfaWeight_z {q : Idx} (hz : gR rsTree q = RN.z) : ∀ c, dfaWeight c q = 0
  | [] => by unfold dfaWeight wOf; rw [hz]; rfl
  | false :: _ => by have : isLive1 q = false := by unfold isLive1; rw [hz]
                     simp [dfaWeight, this]
  | true :: _ => by have : isLive1 q = false := by unfold isLive1; rw [hz]
                    simp [dfaWeight, this]

theorem dfaWeight_le_pow : ∀ (c : List Bool) (q : Idx), dfaWeight c q ≤ kw0 * 2 ^ c.length
  | [], q => by
    simp only [dfaWeight, List.length_nil, Nat.pow_zero, Nat.mul_one]
    unfold wOf
    cases hr : gR rsTree q with
    | z => exact Nat.zero_le _
    | m e0 e1 e2 w => exact (cover_facts.2.2.2.2 q e0 e1 e2 w hr).2.1
  | false :: cs, q => by
    by_cases hq : isLive1 q
    · have h0 := dfaWeight_le_pow cs (e1_00 q); have h1 := dfaWeight_le_pow cs (e1_01 q)
      simp only [dfaWeight, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]; unfold kw0 at h0 h1 ⊢; omega
    · simp [dfaWeight, hq]
  | true :: cs, q => by
    by_cases hq : isLive1 q
    · have h2 := dfaWeight_le_pow cs (e1_11 q)
      simp only [dfaWeight, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]; unfold kw0 at h2 ⊢; omega
    · simp [dfaWeight, hq]

def wordOf : Nat -> Nat -> List Bool
  | 0, _ => []
  | d + 1, k => (if k < 2 ^ d then false else true) :: wordOf d (if k < 2 ^ d then k else k - 2 ^ d)

theorem wordOf_length : ∀ d k, (wordOf d k).length = d
  | 0, _ => rfl
  | d + 1, k => by simp [wordOf, wordOf_length d]

def codeList : List Bool -> Nat
  | [] => 0
  | false :: xs => codeList xs
  | true :: xs => 2 ^ xs.length + codeList xs

theorem codeList_lt : ∀ xs : List Bool, codeList xs < 2 ^ xs.length
  | [] => by decide
  | false :: xs => by have := codeList_lt xs; unfold codeList; rw [List.length_cons, Nat.pow_succ]; omega
  | true :: xs => by have := codeList_lt xs; unfold codeList; rw [List.length_cons, Nat.pow_succ]; omega

theorem wordOf_codeList : ∀ xs : List Bool, wordOf xs.length (codeList xs) = xs
  | [] => rfl
  | false :: xs => by
    have hlt := codeList_lt xs; simp only [List.length_cons, codeList, wordOf, hlt, ↓reduceIte, wordOf_codeList xs]
  | true :: xs => by
    have hlt := codeList_lt xs; have hge : ¬ (2 ^ xs.length + codeList xs < 2 ^ xs.length) := by omega
    simp only [List.length_cons, codeList, wordOf, hge, ↓reduceIte,
      show 2 ^ xs.length + codeList xs - 2 ^ xs.length = codeList xs by omega, wordOf_codeList xs]

def VecInv (L : Nat) (f : Nat -> Idx -> Nat) (tr : H4) : Prop :=
  (∀ q, gR rsTree q = RN.z → gIdx tr q = 0) ∧
  (∀ q, BitBounded (16 * L) (gIdx tr q)) ∧
  (∀ q k, k < L → digit (gIdx tr q) k = f k q)

theorem ok13_digit_lt {tr : H4} (hok : ok13 rsTree tr = true)
    (hz0 : ∀ q, gR rsTree q = RN.z → gIdx tr q = 0) (q : Idx) {k : Nat} (hk : k < kLanes) :
    digit (gIdx tr q) k < 8192 := by
  have hal := al4_spec (fun _ _ _ _ vi => Nat.beq (Nat.land vi hi3L) (nat_lit 0)) rsTree tr hok q
  cases hr : gR rsTree q with
  | z => rw [hz0 q hr]; simp [digit]
  | m _ _ _ _ => rw [hr] at hal; exact hi3L_digit_lt hk hal

theorem v0_inv : VecInv 1 (fun k q => dfaWeight (wordOf 0 k) q) trInit := by
  unfold trInit
  refine ⟨fun q hz => by rw [gIdx_mp4, hz]; rfl, fun q => ?_, fun q k hk => ?_⟩
  · rw [gIdx_mp4]
    cases hr : gR rsTree q with
    | z => intro j _; exact Nat.zero_testBit j
    | m e0 e1 e2 w =>
      dsimp only [mp0]
      have hwmax := (cover_facts.2.2.2.2 q e0 e1 e2 w hr).2.1
      have hw_lt : w < 2 ^ 16 := by unfold kw0 at hwmax; omega
      exact fun j hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  · have hk0 : k = 0 := by omega
    subst hk0; rw [gIdx_mp4]
    cases hr : gR rsTree q with
    | z => simp [mp0, digit, dfaWeight_z hr]
    | m e0 e1 e2 w =>
      dsimp only [mp0, wordOf, dfaWeight]; unfold wOf; rw [hr]; dsimp only [wOfR]
      have hwmax := (cover_facts.2.2.2.2 q e0 e1 e2 w hr).2.1
      have hw_lt : w < 65536 := by unfold kw0 at hwmax; omega
      rw [digit_zero, Nat.mod_eq_of_lt hw_lt]

attribute [local irreducible] trInit

theorem stepCore_inv {d : Nat} {tr : H4} (hinv : VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr)
    (hbound : ∀ u, ∀ j, j < 2 ^ d → digit (gIdx tr u) j < 32768) :
    VecInv (2 ^ (d + 1)) (fun k q => dfaWeight (wordOf (d + 1) k) q) (stepStr rsTree tr (16 * 2 ^ d)) := by
  obtain ⟨_, hbdd, hdig⟩ := hinv
  unfold stepStr
  refine ⟨fun q hz => by rw [gIdx_mp4, hz]; rfl, fun q => ?_, fun q k hk => ?_⟩
  · rw [gIdx_mp4]
    cases hr : gR rsTree q with
    | z => intro j _; exact Nat.zero_testBit j
    | m e0 e1 e2 _ =>
      dsimp only [mp0]
      let v00 := gIdx tr e0; let v01 := gIdx tr e1
      have hsum_no : ∀ j, j ≤ 2 ^ d - 1 → digit v00 j + digit v01 j < 65536 := by
        intro j hj; have hj' : j < 2 ^ d := by have := Nat.two_pow_pos d; omega
        have l0 := hbound e0 j hj'; have l1 := hbound e1 j hj'; dsimp only [v00, v01]; omega
      have hdiv0 : (v00 + v01) / 65536 ^ (2 ^ d) = 0 := by
        have hp := Nat.two_pow_pos d
        have hda := (digit_add (2 ^ d - 1) v00 v01 hsum_no).2
        rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hda
        rw [hda, (bitBounded_iff_div_zero _ _).mp (hbdd e0), (bitBounded_iff_div_zero _ _).mp (hbdd e1)]
      have hb_sum : BitBounded (16 * 2 ^ d) (Nat.add v00 v01) := (bitBounded_iff_div_zero _ _).mpr hdiv0
      rw [Nat.pow_succ, show 16 * (2 ^ d * 2) = 2 * (16 * 2 ^ d) by omega]
      exact lor_shift_bounded hb_sum (hbdd e2)
  · rw [gIdx_mp4]
    cases hr : gR rsTree q with
    | z => simp [mp0, digit, dfaWeight_z hr]
    | m e0 e1 e2 _ =>
      dsimp only [mp0]
      have hlive : isLive1 q = true := by unfold isLive1; rw [hr]
      have he00 : e1_00 q = e0 := by unfold e1_00; rw [hr]
      have he01 : e1_01 q = e1 := by unfold e1_01; rw [hr]
      have he11 : e1_11 q = e2 := by unfold e1_11; rw [hr]
      let v00 := gIdx tr e0; let v01 := gIdx tr e1
      have hsum_no : ∀ j, j < 2 ^ d → digit v00 j + digit v01 j < 65536 := by
        intro j hj; have l0 := hbound e0 j hj; have l1 := hbound e1 j hj; dsimp only [v00, v01]; omega
      have hdiv0 : (v00 + v01) / 65536 ^ (2 ^ d) = 0 := by
        have hp := Nat.two_pow_pos d
        have hda := (digit_add (2 ^ d - 1) v00 v01 (fun j hj => hsum_no j (by omega))).2
        rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hda
        rw [hda, (bitBounded_iff_div_zero _ _).mp (hbdd e0), (bitBounded_iff_div_zero _ _).mp (hbdd e1)]
      have hb_sum : BitBounded (16 * 2 ^ d) (Nat.add v00 v01) := (bitBounded_iff_div_zero _ _).mpr hdiv0
      rw [digit_lor_shift hb_sum k]
      by_cases hkd : k < 2 ^ d
      · simp only [hkd, ↓reduceIte, wordOf, dfaWeight, hlive, he00, he01]
        rw [Nat.add_eq, (digit_add k v00 v01 (fun j hj => hsum_no j (by omega))).1, hdig e0 k hkd, hdig e1 k hkd]
      · have hk2 : k - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
        simp only [hkd, ↓reduceIte, wordOf, dfaWeight, hlive, he11]; exact hdig e2 (k - 2 ^ d) hk2

theorem stepFast_inv {d : Nat} {tr : H4} (hd : d < 6)
    (hinv : VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr) :
    VecInv (2 ^ (d + 1)) (fun k q => dfaWeight (wordOf (d + 1) k) q) (stepStr rsTree tr (16 * 2 ^ d)) := by
  apply stepCore_inv hinv
  intro u j hj; rw [hinv.2.2 u j hj]; dsimp only
  have hw := dfaWeight_le_pow (wordOf d j) u; rw [wordOf_length] at hw
  have hpow : 2 ^ d ≤ 32 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 5)) (by decide)
  have hmul : kw0 * 2 ^ d ≤ kw0 * 32 := Nat.mul_le_mul_left kw0 hpow
  unfold kw0 at hw hmul; omega

theorem dfaWeight_step_bound {B d : Nat} (hB : 0 < B)
    (h : ∀ u, ∀ j, j < 2 ^ d → dfaWeight (wordOf d j) u < B) :
    ∀ u, ∀ k, k < 2 ^ (d + 1) → dfaWeight (wordOf (d + 1) k) u < 2 * B := by
  intro u k hk
  by_cases hkd : k < 2 ^ d
  · simp only [wordOf, hkd, ↓reduceIte, dfaWeight]
    split
    · have l0 := h (e1_00 u) k hkd; have l1 := h (e1_01 u) k hkd; omega
    · omega
  · have hk2 : k - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    simp only [wordOf, hkd, ↓reduceIte, dfaWeight]
    split
    · have l2 := h (e1_11 u) (k - 2 ^ d) hk2; omega
    · omega

attribute [local irreducible] wordOf

def shFrom : Nat -> Nat -> List Nat
  | _, 0 => []
  | d, m + 1 => (16 * 2 ^ d) :: shFrom (d + 1) m

theorem shA_eq : shA = shFrom 0 6 := by decide +kernel
theorem shB_eq : shB = [16 * 2 ^ 6, 16 * 2 ^ 7, 16 * 2 ^ 8] := by decide +kernel

theorem runFast_inv : ∀ m d tr, d + m ≤ 6 → VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr →
    VecInv (2 ^ (d + m)) (fun k q => dfaWeight (wordOf (d + m) k) q) (runFast rsTree (shFrom d m) tr)
  | 0, _, tr, _, hinv => by simpa [shFrom, runFast] using hinv
  | m + 1, d, tr, hdm, hinv => by
    change VecInv _ _ (runFast rsTree (shFrom (d + 1) m) (stepStr rsTree tr (16 * 2 ^ d)))
    have hrec := runFast_inv m (d + 1) _ (by omega) (stepFast_inv (by omega) hinv)
    simpa [show d + 1 + m = d + (m + 1) by omega] using hrec

theorem runFast_shB (tr : H4) :
    runFast rsTree shB tr =
      stepStr rsTree (stepStr rsTree (stepStr rsTree tr (16 * 2 ^ 6)) (16 * 2 ^ 7)) (16 * 2 ^ 8) := by
  rw [shB_eq]; rfl

attribute [local irreducible] runFast

def DigitInv (f : Nat -> Idx -> Nat) (tr : H4) : Prop :=
  (∀ q, gR rsTree q = RN.z → gIdx tr q = 0) ∧
  ∀ u j, j < kLanes → digit (gIdx tr u) j = f j u

theorem step0_dfa {tr : H4} (hok : ok13 rsTree tr = true)
    (hinv : DigitInv (fun j u => dfaWeight (wordOf kBsuf j) u) tr) :
    DigitInv (fun j u => dfaWeight (false :: wordOf kBsuf j) u) (step0 rsTree tr) ∧
    (∀ u j, j < kLanes → digit (gIdx (step0 rsTree tr) u) j < 16384) := by
  obtain ⟨hz0, hdig⟩ := hinv
  unfold step0
  refine ⟨⟨fun q hz => by rw [gIdx_mp4, hz]; rfl, fun u j hj => ?_⟩, fun u j hj => ?_⟩
  · rw [gIdx_mp4]
    cases hr : gR rsTree u with
    | z => simp [mp0, digit, dfaWeight_z hr]
    | m e0 e1 _ _ =>
      dsimp only [mp0]
      have hlive : isLive1 u = true := by unfold isLive1; rw [hr]
      have he00 : e1_00 u = e0 := by unfold e1_00; rw [hr]
      have he01 : e1_01 u = e1 := by unfold e1_01; rw [hr]
      have hsum : ∀ i, i ≤ j → digit (gIdx tr e0) i + digit (gIdx tr e1) i < 65536 := by
        intro i hi
        have l0 := ok13_digit_lt hok hz0 e0 (k := i) (by omega)
        have l1 := ok13_digit_lt hok hz0 e1 (k := i) (by omega); omega
      rw [Nat.add_eq, (digit_add j _ _ hsum).1, hdig e0 j hj, hdig e1 j hj,
        dfaWeight_false _ u hlive, he00, he01]
  · rw [gIdx_mp4]
    cases hr : gR rsTree u with
    | z => simp [mp0, digit]
    | m e0 e1 _ _ =>
      dsimp only [mp0]
      have hsum : ∀ i, i ≤ j → digit (gIdx tr e0) i + digit (gIdx tr e1) i < 65536 := by
        intro i hi
        have l0 := ok13_digit_lt hok hz0 e0 (k := i) (by omega)
        have l1 := ok13_digit_lt hok hz0 e1 (k := i) (by omega); omega
      rw [Nat.add_eq, (digit_add j _ _ hsum).1]
      have l0 := ok13_digit_lt hok hz0 e0 hj; have l1 := ok13_digit_lt hok hz0 e1 hj; omega

theorem step1_dfa {tr : H4} (hok : ok13 rsTree tr = true)
    (hinv : DigitInv (fun j u => dfaWeight (wordOf kBsuf j) u) tr) :
    DigitInv (fun j u => dfaWeight (true :: wordOf kBsuf j) u) (step1 rsTree tr) ∧
    (∀ u j, j < kLanes → digit (gIdx (step1 rsTree tr) u) j < 8192) := by
  obtain ⟨hz0, hdig⟩ := hinv
  unfold step1
  refine ⟨⟨fun q hz => by rw [gIdx_mp4, hz]; rfl, fun u j hj => ?_⟩, fun u j hj => ?_⟩
  · rw [gIdx_mp4]
    cases hr : gR rsTree u with
    | z => simp [mp0, digit, dfaWeight_z hr]
    | m _ _ e2 _ =>
      dsimp only [mp0]
      have hlive : isLive1 u = true := by unfold isLive1; rw [hr]
      have he11 : e1_11 u = e2 := by unfold e1_11; rw [hr]
      rw [dfaWeight_true _ u hlive, he11]; exact hdig e2 j hj
  · rw [gIdx_mp4]
    cases hr : gR rsTree u with
    | z => simp [mp0, digit]
    | m _ _ e2 _ => exact ok13_digit_lt hok hz0 e2 hj

attribute [local irreducible] ok13 stepStr step0 step1

theorem msb_check_direct {base x k pad : Nat} (hk : k < kLanes)
    (hbase : ∀ j, j ≤ k → digit base j = pad) (hpad : pad ≤ 32767)
    (hx : ∀ j, j ≤ k → digit x j < 32768)
    (hbe : Nat.beq (Nat.land (Nat.add base x) msbL) (nat_lit 0) = true) :
    pad + digit x k < 32768 := by
  have hland : Nat.land (Nat.add base x) msbL = 0 := Nat.eq_of_beq_eq_true hbe
  have hsum : ∀ j, j ≤ k → digit base j + digit x j < 65536 := by
    intro j hj; rw [hbase j hj]; have := hx j hj; omega
  have htot : digit (Nat.add base x) k = pad + digit x k := by
    rw [Nat.add_eq, (digit_add k _ _ hsum).1, hbase k (Nat.le_refl k)]
  have hd_msb : digit msbL k = 32768 := by rw [msbL_eq]; exact digit_mul_repN kLanes 32768 k (by omega) hk
  have hb15 := congrArg (fun z => z.testBit (16 * k + 15)) hland
  rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 15 (by omega), ← testBit_digit _ _ 15 (by omega), hd_msb] at hb15
  rw [tb32768_15, Bool.and_true] at hb15
  have hlt := lt_32768_of_bit15 (digit_lt _ _) hb15
  rwa [htot] at hlt

theorem chkV4_spec {p : H4} (hokp : ok13 rsTree p = true)
    (hinv : DigitInv (fun j u => dfaWeight (wordOf kBsuf j) u) p)
    (hal : al4 (chkV4Node (step0 rsTree p) (step1 rsTree p)) rsTree p = true) :
    ∀ (q : Idx) (k : Nat), k < kLanes → ∀ b0 b1 : Bool,
      kQ * dfaWeight (b0 :: b1 :: wordOf kBsuf k) q ≤ kP * wOf q := by
  have ⟨hd0, hlt0⟩ := step0_dfa hokp hinv
  have ⟨hd1, hlt1⟩ := step1_dfa hokp hinv
  generalize step0 rsTree p = tr0 at hal hd0 hlt0
  generalize step1 rsTree p = tr1 at hal hd1 hlt1
  intro q k hk b0 b1
  cases hr : gR rsTree q with
  | z => rw [dfaWeight_z hr]; unfold wOf; rw [hr]; dsimp only [wOfR]; omega
  | m e0 e1 e2 w =>
    have hlive : isLive1 q = true := by unfold isLive1; rw [hr]
    have he00 : e1_00 q = e0 := by unfold e1_00; rw [hr]
    have he01 : e1_01 q = e1 := by unfold e1_01; rw [hr]
    have he11 : e1_11 q = e2 := by unfold e1_11; rw [hr]
    have hwmax := (cover_facts.2.2.2.2 q e0 e1 e2 w hr).2.1
    have hnode : chkV4Node tr0 tr1 e0 e1 e2 w (gIdx p q) = true := by
      have h := al4_spec (chkV4Node tr0 tr1) rsTree p hal q; rw [hr] at h; exact h
    obtain ⟨hc0, hc1⟩ := band_eq_true hnode
    obtain ⟨hb00, hb01⟩ := band_eq_true hc0
    obtain ⟨hb10, hb11⟩ := band_eq_true hc1
    let qcap := (147 * w) / 16
    let pad := 32767 - qcap
    let base := Nat.mul repL (Nat.sub (nat_lit 32767) (Nat.shiftRight (Nat.mul (nat_lit 147) w) (nat_lit 4)))
    have hqcap_eq : Nat.shiftRight (Nat.mul (nat_lit 147) w) (nat_lit 4) = qcap := by
      change (147 * w) >>> 4 = (147 * w) / 16; rw [Nat.shiftRight_eq_div_pow]
    have hqcap_le : qcap ≤ 32767 := by
      have hm : 147 * w ≤ 147 * kw0 := Nat.mul_le_mul_left 147 hwmax
      dsimp only [qcap, kw0] at hm ⊢; omega
    have hbase_d : ∀ j, j ≤ k → digit base j = pad := by
      intro j hj; dsimp only [base, pad]; rw [hqcap_eq, Nat.mul_eq, Nat.sub_eq, repL_eq]
      exact digit_mul_repN kLanes (32767 - qcap) j (by omega) (by omega)
    have hw_eq : wOf q = w := by unfold wOf; rw [hr]; rfl
    rw [hw_eq]
    have fin_mul : ∀ d : Nat, pad + d < 32768 → kQ * d ≤ kP * w := by
      intro d hd; dsimp only [pad, qcap, kQ, kP] at hqcap_le hd ⊢; omega
    cases b0 <;> cases b1
    · let v := Nat.add (gIdx tr0 e0) (gIdx tr0 e1)
      have hsum : ∀ j, j < kLanes → digit (gIdx tr0 e0) j + digit (gIdx tr0 e1) j < 32768 := by
        intro j hj; have la := hlt0 e0 j hj; have lb := hlt0 e1 j hj; omega
      have hv_lt : ∀ j, j ≤ k → digit v j < 32768 := by
        intro j hj; dsimp only [v]; rw [Nat.add_eq, (digit_add j _ _ (fun i hi => by have := hsum i (by omega); omega)).1]
        exact hsum j (by omega)
      have heq : digit v k = dfaWeight (false :: false :: wordOf kBsuf k) q := by
        dsimp only [v]; rw [Nat.add_eq, (digit_add k _ _ (fun i hi => by have := hsum i (by omega); omega)).1, hd0.2 e0 k hk, hd0.2 e1 k hk,
          dfaWeight_false _ q hlive, he00, he01]
      have hmb := msb_check_direct hk hbase_d (by omega) hv_lt hb00
      change pad + digit v k < 32768 at hmb; rw [heq] at hmb; exact fin_mul _ hmb
    · let v := Nat.add (gIdx tr1 e0) (gIdx tr1 e1)
      have hsum : ∀ j, j < kLanes → digit (gIdx tr1 e0) j + digit (gIdx tr1 e1) j < 32768 := by
        intro j hj; have la := hlt1 e0 j hj; have lb := hlt1 e1 j hj; omega
      have hv_lt : ∀ j, j ≤ k → digit v j < 32768 := by
        intro j hj; dsimp only [v]; rw [Nat.add_eq, (digit_add j _ _ (fun i hi => by have := hsum i (by omega); omega)).1]
        exact hsum j (by omega)
      have heq : digit v k = dfaWeight (false :: true :: wordOf kBsuf k) q := by
        dsimp only [v]; rw [Nat.add_eq, (digit_add k _ _ (fun i hi => by have := hsum i (by omega); omega)).1, hd1.2 e0 k hk, hd1.2 e1 k hk,
          dfaWeight_false _ q hlive, he00, he01]
      have hmb := msb_check_direct hk hbase_d (by omega) hv_lt hb01
      change pad + digit v k < 32768 at hmb; rw [heq] at hmb; exact fin_mul _ hmb
    · have heq : digit (gIdx tr0 e2) k = dfaWeight (true :: false :: wordOf kBsuf k) q := by
        rw [dfaWeight_true _ q hlive, he11]; exact hd0.2 e2 k hk
      have hmb := msb_check_direct hk hbase_d (by omega) (fun j hj => by have := hlt0 e2 j (by omega); omega) hb10
      change pad + digit (gIdx tr0 e2) k < 32768 at hmb; rw [heq] at hmb; exact fin_mul _ hmb
    · have heq : digit (gIdx tr1 e2) k = dfaWeight (true :: true :: wordOf kBsuf k) q := by
        rw [dfaWeight_true _ q hlive, he11]; exact hd1.2 e2 k hk
      have hmb := msb_check_direct hk hbase_d (by omega) (fun j hj => by have := hlt1 e2 j (by omega); omega) hb11
      change pad + digit (gIdx tr1 e2) k < 32768 at hmb; rw [heq] at hmb; exact fin_mul _ hmb

attribute [local irreducible] chkV4Node

theorem p_inv_from_cert :
    let t6 := runFast rsTree shA trInit
    let t9 := runFast rsTree shB t6
    let p := stepStr rsTree t9 (nat_lit 8192)
    ok13 rsTree p = true ∧ DigitInv (fun j u => dfaWeight (wordOf kBsuf j) u) p ∧
    al4 (chkV4Node (step0 rsTree p) (step1 rsTree p)) rsTree p = true := by
  have hcert := strip_cert_ok
  unfold checkAll at hcert
  obtain ⟨hok6, hc1⟩ := bool_rec_false_eq hcert
  obtain ⟨hok9, hc2⟩ := bool_rec_false_eq hc1
  obtain ⟨hokp, hal⟩ := bool_rec_false_eq hc2
  have ht6 : VecInv (2 ^ 6) (fun k q => dfaWeight (wordOf 6 k) q) (runFast rsTree shA trInit) := by
    rw [shA_eq]; simpa using runFast_inv 6 0 trInit (by decide) v0_inv
  have hb6_w : ∀ u j, j < 2 ^ 6 → dfaWeight (wordOf 6 j) u < 8192 := by
    intro u j hj
    have hdig : digit (gIdx (runFast rsTree shA trInit) u) j = dfaWeight (wordOf 6 j) u := ht6.2.2 u j hj
    rw [← hdig]
    exact ok13_digit_lt hok6 ht6.1 u (by dsimp [kLanes]; omega)
  have ht7 := stepCore_inv ht6 (fun u j hj => by rw [ht6.2.2 u j hj]; dsimp only; have := hb6_w u j hj; omega)
  have hb7_w := dfaWeight_step_bound (by omega : 0 < 8192) hb6_w
  have ht8 := stepCore_inv ht7 (fun u j hj => by rw [ht7.2.2 u j hj]; dsimp only; have := hb7_w u j hj; omega)
  have hb8_w := dfaWeight_step_bound (by omega : 0 < 16384) hb7_w
  have ht9_step := stepCore_inv ht8 (fun u j hj => by rw [ht8.2.2 u j hj]; dsimp only; exact hb8_w u j hj)
  have ht9_eq : runFast rsTree shB (runFast rsTree shA trInit) =
      stepStr rsTree (stepStr rsTree (stepStr rsTree (runFast rsTree shA trInit) (16 * 2 ^ 6)) (16 * 2 ^ 7)) (16 * 2 ^ 8) :=
    runFast_shB _
  rw [← ht9_eq] at ht9_step
  have hp_inv := stepCore_inv ht9_step (fun u j hj => by
    have := ok13_digit_lt hok9 ht9_step.1 u (k := j) (by dsimp [kLanes]; omega); omega)
  have hsh9 : 16 * 2 ^ 9 = (nat_lit 8192) := rfl
  rw [hsh9] at hp_inv
  refine ⟨hokp, ⟨hp_inv.1, fun u j hj => ?_⟩, hal⟩
  simpa [kBsuf] using hp_inv.2.2 u j (by dsimp [kLanes] at hj; omega)

theorem block_bound_one (c : List Bool) (hc : c.length = kBtot) (q : Idx) :
    kQ * dfaWeight c q ≤ kP * wOf q := by
  rcases c with _ | ⟨b0, _ | ⟨b1, cs⟩⟩
  · cases hc
  · simp [kBtot] at hc
  · have hcs : cs.length = kBsuf := by simp only [List.length_cons] at hc; unfold kBtot at hc; unfold kBsuf; omega
    have hk : codeList cs < kLanes := by
      have := codeList_lt cs; rw [hcs, two_pow_kBsuf] at this; exact this
    have hword : wordOf kBsuf (codeList cs) = cs := by rw [← hcs]; exact wordOf_codeList cs
    obtain ⟨hokp, hinv, hal⟩ := p_inv_from_cert
    have hspec := chkV4_spec hokp hinv hal q (codeList cs) hk b0 b1
    rwa [hword] at hspec

theorem dfaWeight_append_le : ∀ (u v : List Bool) {a b : Nat}, (∀ q, a * dfaWeight v q ≤ b * wOf q) →
    ∀ q, a * dfaWeight (u ++ v) q ≤ b * dfaWeight u q
  | [], v, _, _, hv, q => hv q
  | false :: us, v, a, b, hv, q => by
    by_cases hq : isLive1 q
    · simp only [List.cons_append, dfaWeight, hq, ↓reduceIte, Nat.mul_add]
      exact Nat.add_le_add (dfaWeight_append_le us v hv (e1_00 q)) (dfaWeight_append_le us v hv (e1_01 q))
    · simp [dfaWeight, hq]
  | true :: us, v, a, b, hv, q => by
    by_cases hq : isLive1 q
    · simp only [List.cons_append, dfaWeight, hq, ↓reduceIte]; exact dfaWeight_append_le us v hv (e1_11 q)
    · simp [dfaWeight, hq]

theorem dfaWeight_blocks : ∀ m (c : List Bool), c.length = kBtot * m → ∀ q, kQ ^ m * dfaWeight c q ≤ kP ^ m * wOf q
  | 0, c, hc, q => by have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hc); subst this; simp [dfaWeight]
  | m + 1, c, hc, q => by
    let pre := c.take (kBtot * m); let last := c.drop (kBtot * m)
    have hpre : pre.length = kBtot * m := by simp only [pre, List.length_take, hc, Nat.mul_succ]; omega
    have hlast : last.length = kBtot := by simp only [last, List.length_drop, hc, Nat.mul_succ]; omega
    have hcat : c = pre ++ last := (List.take_append_drop _ _).symm
    rw [hcat, Nat.pow_succ, Nat.pow_succ]
    calc (kQ ^ m * kQ) * dfaWeight (pre ++ last) q
      _ = kQ ^ m * (kQ * dfaWeight (pre ++ last) q) := by rw [Nat.mul_assoc]
      _ ≤ kQ ^ m * (kP * dfaWeight pre q) := Nat.mul_le_mul_left _ (dfaWeight_append_le pre last (block_bound_one last hlast) q)
      _ = kP * (kQ ^ m * dfaWeight pre q) := by rw [← Nat.mul_assoc, Nat.mul_comm (kQ ^ m) kP, Nat.mul_assoc]
      _ ≤ kP * (kP ^ m * wOf q) := Nat.mul_le_mul_left _ (dfaWeight_blocks m pre hpre q)
      _ = (kP ^ m * kP) * wOf q := by rw [← Nat.mul_assoc, Nat.mul_comm kP (kP ^ m)]

theorem dfaWords8_length_le_weight : ∀ (c : List Bool) (q : Idx), kwMin * (dfaWords8 q c).length ≤ dfaWeight c q
  | [], q => by
    unfold dfaWords8 dfaWeight isLive1 wOf
    cases hr : gR rsTree q with
    | z => simp [wOfR]
    | m e0 e1 e2 w =>
      dsimp only [↓reduceIte, List.length_singleton, Nat.mul_one, wOfR]
      exact (cover_facts.2.2.2.2 q e0 e1 e2 w hr).1
  | false :: cs, q => by
    by_cases hq : isLive1 q
    · simp only [dfaWords8, dfaWeight, hq, ↓reduceIte, List.length_append, List.length_map, Nat.mul_add]
      exact Nat.add_le_add (dfaWords8_length_le_weight cs (e1_00 q)) (dfaWords8_length_le_weight cs (e1_01 q))
    · simp [dfaWords8, dfaWeight, hq]
  | true :: cs, q => by
    by_cases hq : isLive1 q
    · simp only [dfaWords8, dfaWeight, hq, ↓reduceIte, List.length_map]; exact dfaWords8_length_le_weight cs (e1_11 q)
    · simp [dfaWords8, dfaWeight, hq]

/-- **Eight-cell 12-step worst-case OR-word growth bound (`147/16`).** -/
theorem strip8_or_word_count (m : Nat) (c : List Bool) (hc : c.length = 12 * m) :
    57 * 16 ^ m * (dfaWords8 idx0 c).length ≤ 591 * 147 ^ m := by
  have hw0 := cover_facts.2.1
  have h1 := dfaWords8_length_le_weight c idx0
  have h2 := dfaWeight_blocks m c hc idx0
  rw [hw0] at h2
  have h3 := Nat.mul_le_mul_left (kQ ^ m) h1
  have h4 : (kwMin * kQ ^ m) * (dfaWords8 idx0 c).length ≤ kP ^ m * kw0 := calc
    (kwMin * kQ ^ m) * (dfaWords8 idx0 c).length
      = kQ ^ m * (kwMin * (dfaWords8 idx0 c).length) := by rw [Nat.mul_comm kwMin, Nat.mul_assoc]
    _ ≤ kQ ^ m * dfaWeight c idx0 := h3
    _ ≤ kP ^ m * kw0 := h2
  dsimp only [kwMin, kw0, kQ, kP] at h4
  calc 57 * 16 ^ m * (dfaWords8 idx0 c).length
      ≤ 147 ^ m * 591 := h4
    _ = 591 * 147 ^ m := Nat.mul_comm _ _

theorem seg_eq (f : Nat → Bool) : ∀ t n,
    Rule30Certificates.HorizontalDiversity.segment f t n = segment f t n
  | _, 0 => rfl
  | t, n + 1 => by simp only [Rule30Certificates.HorizontalDiversity.segment, segment, seg_eq f (t + 1) n]

theorem eight_covers : Rule30HorizontalDiversity.Covers (dfaWords8 idx0) := by
  intro x t n; rw [seg_eq, seg_eq]; exact strip8_or_words_mem x t n

theorem dfaWords8_len_pow : ∀ (c : List Bool) (q : Idx), (dfaWords8 q c).length ≤ 2 ^ c.length
  | [], q => by by_cases hq : isLive1 q <;> simp [dfaWords8, hq]
  | false :: cs, q => by
    have h1 := dfaWords8_len_pow cs (e1_00 q); have h2 := dfaWords8_len_pow cs (e1_01 q)
    by_cases hq : isLive1 q
    · simp only [dfaWords8, hq, ↓reduceIte, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]; omega
    · simp [dfaWords8, hq]
  | true :: cs, q => by
    have h1 := dfaWords8_len_pow cs (e1_11 q)
    by_cases hq : isLive1 q
    · simp only [dfaWords8, hq, ↓reduceIte, List.length_map, List.length_cons, Nat.pow_succ]; omega
    · simp [dfaWords8, hq]

def eightBudget (n : Nat) : Nat :=
  if n % 12 = 0 then 591 * 147 ^ (n / 12) / (57 * 16 ^ (n / 12)) else 2 ^ n

theorem eight_bound (c : List Bool) : (dfaWords8 idx0 c).length ≤ eightBudget c.length := by
  by_cases h : c.length % 12 = 0
  · simp only [eightBudget, h, ↓reduceIte]
    have hc : c.length = 12 * (c.length / 12) := by omega
    have h' := strip8_or_word_count (c.length / 12) c hc
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))).mpr
    rwa [Nat.mul_comm]
  · simp only [eightBudget, h, ↓reduceIte]; exact dfaWords8_len_pow c idx0

/-- **Eight-cell horizontal vocabulary bound under eventual center periodicity.** -/
theorem eight_cell_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (m : Nat) :
    57 * 16 ^ m * H (12 * m) ≤ 57 * 16 ^ m * T + P * (591 * 147 ^ m) := by
  have h := horizontal_count_of_channel (dfaWords8 idx0) (budget := eightBudget) eight_bound eight_covers hp per (12 * m)
  have hb : eightBudget (12 * m) = 591 * 147 ^ m / (57 * 16 ^ m) := by
    simp [eightBudget, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by omega : 0 < 12)]
  rw [hb] at h
  calc 57 * 16 ^ m * H (12 * m)
      ≤ 57 * 16 ^ m * (T + P * (591 * 147 ^ m / (57 * 16 ^ m))) := Nat.mul_le_mul_left _ h
    _ = 57 * 16 ^ m * T + P * ((591 * 147 ^ m / (57 * 16 ^ m)) * (57 * 16 ^ m)) := by
        rw [Nat.mul_add]; ac_rfl
    _ ≤ 57 * 16 ^ m * T + P * (591 * 147 ^ m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _

private theorem row_take {w w' : Nat} (h : w ≤ w') (t : Nat) : (row w' t).take (w + 1) = row w t := by
  unfold row; rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

private theorem H_mono {w w' : Nat} (h : w ≤ w') : H w ≤ H w' := by
  have hc : ∀ t, row w t ∈ (language w').map (List.take (w + 1)) := fun t =>
    List.mem_map.mpr ⟨row w' t, mem_language.mpr ⟨t, rfl⟩, row_take h t⟩
  simpa [H] using count_le_cover hc

private theorem pow_le_of_pow_le {x y N : Nat} (hN : 0 < N) (h : x ^ N ≤ y ^ N) : x ≤ y :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left hlt (by omega))

private theorem vocab_at_density {s N a b : Nat} (c : Census s N) (hN : 0 < N)
    (hm : a * (s * N) ≤ b * pairSum c.pairs s) : (4 ^ a) ^ s ≤ (H s) ^ b := by
  apply pow_le_of_pow_le hN
  calc ((4 ^ a) ^ s) ^ N = 4 ^ (a * (s * N)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 4 ^ (b * pairSum c.pairs s) := Nat.pow_le_pow_right (by decide) hm
    _ = (4 ^ pairSum c.pairs s) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ ((H s) ^ N) ^ b := Nat.pow_le_pow_left (vocabulary_budget c) b
    _ = ((H s) ^ b) ^ N := Nat.pow_right_comm _ N b

private theorem growth_gap (u v A : Nat) (hu : 0 < u) (hv : u < v) :
    ∃ L : Nat, ∀ s ≥ L, A * u ^ s < v ^ s := by
  have linear (s : Nat) : (s + u) * u ^ s ≤ u * v ^ s := by
    induction s with
    | zero => simp
    | succ k ih =>
      have step : (k + 1 + u) * u ≤ (u + 1) * (k + u) := calc
        _ = (k + u) * u + u := by rw [show k + 1 + u = (k + u) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (k + u) * u + (k + u) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [Nat.add_mul u 1 (k + u), Nat.one_mul, Nat.mul_comm u (k + u)]
      calc (k + 1 + u) * u ^ (k + 1)
          = ((k + 1 + u) * u) * u ^ k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((u + 1) * (k + u)) * u ^ k := Nat.mul_le_mul_right _ step
        _ = (u + 1) * ((k + u) * u ^ k) := Nat.mul_assoc ..
        _ ≤ v * (u * v ^ k) := Nat.mul_le_mul (by omega) ih
        _ = u * v ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨u * A + 1, fun s hs => Nat.lt_of_not_ge fun low => ?_⟩
  have h := Nat.le_trans (linear s) (Nat.mul_le_mul_left u low)
  rw [← Nat.mul_assoc] at h
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu))

private theorem four_pow_twelve (a : Nat) : (4 ^ a) ^ 12 = 2 ^ (24 * a) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega

/-- **Eight-cell terminal hearing theorem.** Any `PairDensity a b` satisfying `147 ^ b < 2 ^ (24 * a + 4 * b)` implies `Problem1`. -/
theorem problem1_of_eight_cell_pairs {a b : Nat} (gap : 147 ^ b < 2 ^ (24 * a + 4 * b))
    (ab : PairDensity a b) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  obtain ⟨L, hL⟩ := growth_gap (147 ^ b) (2 ^ (24 * a + 4 * b)) (2 ^ (24 * a) * (57 * T + 591 * P) ^ b)
    (Nat.pow_pos (by omega)) gap
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab (12 * L)
  have hv := vocab_at_density c hN hm
  have hcap := eight_cell_count hP per (s / 12 + 1)
  generalize hk : s / 12 = k at hcap
  have hks : 12 * k ≤ s := by omega
  have hkL : L ≤ k + 1 := by omega
  have hsm : s ≤ 12 * (k + 1) := by omega
  have hpow : 16 ^ (k + 1) ≤ 147 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  have h1 : H (12 * (k + 1)) * 16 ^ (k + 1) ≤ (57 * T + 591 * P) * 147 ^ (k + 1) := calc
    _ = 16 ^ (k + 1) * H (12 * (k + 1)) := Nat.mul_comm _ _
    _ ≤ 57 * (16 ^ (k + 1) * H (12 * (k + 1))) := Nat.le_mul_of_pos_left _ (by omega)
    _ = 57 * 16 ^ (k + 1) * H (12 * (k + 1)) := (Nat.mul_assoc ..).symm
    _ ≤ 57 * 16 ^ (k + 1) * T + P * (591 * 147 ^ (k + 1)) := hcap
    _ ≤ 57 * 147 ^ (k + 1) * T + P * (591 * 147 ^ (k + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) _
    _ = (57 * T + 591 * P) * 147 ^ (k + 1) := by rw [Nat.add_mul]; ac_rfl
  have h2 : (H (12 * (k + 1))) ^ b * (16 ^ b) ^ (k + 1) ≤ (57 * T + 591 * P) ^ b * (147 ^ b) ^ (k + 1) := by
    have := Nat.pow_le_pow_left h1 b
    rwa [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm 16, Nat.pow_right_comm 147] at this
  have h3 : (4 ^ a) ^ (12 * k) ≤ (H (12 * (k + 1))) ^ b :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hks)
      (Nat.le_trans hv (Nat.pow_le_pow_left (H_mono hsm) b))
  have h16pow : 2 ^ (4 * b) = 16 ^ b := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul]
  have e : (2 ^ (24 * a + 4 * b)) ^ (k + 1) = 2 ^ (24 * a) * ((4 ^ a) ^ (12 * k) * (16 ^ b) ^ (k + 1)) := by
    rw [Nat.pow_mul (4 ^ a) 12 k, four_pow_twelve, Nat.pow_add 2 (24 * a) (4 * b), h16pow,
      Nat.mul_pow (2 ^ (24 * a)) (16 ^ b) (k + 1), Nat.pow_succ (2 ^ (24 * a)) k]
    ac_rfl
  have h4 : (2 ^ (24 * a + 4 * b)) ^ (k + 1) ≤ 2 ^ (24 * a) * (57 * T + 591 * P) ^ b * (147 ^ b) ^ (k + 1) := by
    rw [e, Nat.mul_assoc (2 ^ (24 * a))]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h3) h2)
  exact Nat.not_lt_of_ge h4 (hL (k + 1) hkL)

private theorem gap_5_37 : 147 ^ 37 < 2 ^ (24 * 5 + 4 * 37) := by decide +kernel
private theorem gap_7_52 : 147 ^ 52 < 2 ^ (24 * 7 + 4 * 52) := by decide +kernel
private theorem gap_2_15 : 147 ^ 15 < 2 ^ (24 * 2 + 4 * 15) := by decide +kernel

/-- **`PairDensity 5 37` implies `Problem1` (`5/37 ≈ 0.135135 < 3/22 ≈ 0.136364`).** -/
theorem five_in_thirty_seven (h : PairDensity 5 37) : Rule30Prize.Problem1 :=
  problem1_of_eight_cell_pairs gap_5_37 h

/-- **`PairDensity 7 52` implies `Problem1` (`7/52 ≈ 0.134615 < 5/37 < 3/22`).** -/
theorem seven_in_fifty_two (h : PairDensity 7 52) : Rule30Prize.Problem1 :=
  problem1_of_eight_cell_pairs gap_7_52 h

/-- **`PairDensity 2 15` implies `Problem1` (`2/15 ≈ 0.133333 < 7/52 < 3/22`).** -/
theorem two_in_fifteen (h : PairDensity 2 15) : Rule30Prize.Problem1 :=
  problem1_of_eight_cell_pairs gap_2_15 h

/-! ### Part 4: Two-Column Language & `5952`-State (`97/43`) + `22239`-State (`287/128 < 1.165` bits/step) Bounds -/

def twoColWord (a : Int) (n : Nat) (x : Int → Bool) : List (Bool × Bool) :=
  (List.range n).map fun t => (evol x t a, evol x t (a + 1))

noncomputable def allTwoColWords : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n + 1 =>
    ((allTwoColWords n).map ((false, false) :: ·) ++
     (allTwoColWords n).map ((false, true) :: ·)) ++
    ((allTwoColWords n).map ((true, false) :: ·) ++
     (allTwoColWords n).map ((true, true) :: ·))

private theorem mem_allTwoColWords : ∀ ws : List (Bool × Bool), ws ∈ allTwoColWords ws.length
  | [] => by simp [allTwoColWords]
  | (b0, b1) :: ws => by have ih := mem_allTwoColWords ws; cases b0 <;> cases b1 <;> simp [allTwoColWords, ih]

private theorem allTwoColWords_nodup : ∀ n : Nat, (allTwoColWords n).Nodup
  | 0 => by simp [allTwoColWords]
  | n + 1 => by
    have ih := allTwoColWords_nodup n
    have nm (p : Bool × Bool) : ((allTwoColWords n).map (p :: ·)).Nodup :=
      List.pairwise_map.mpr (ih.imp fun h eq => h (List.cons.inj eq).2)
    have disj (p q : Bool × Bool) (hne : p ≠ q) :
        ∀ u ∈ (allTwoColWords n).map (p :: ·), ∀ v ∈ (allTwoColWords n).map (q :: ·), u ≠ v := by
      intro u hu v hv eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact hne (List.cons.inj eq).1
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩,
      List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩, ?_⟩
    intro u hu v hv eq
    rcases List.mem_append.mp hu with hu0 | hu1 <;> rcases List.mem_append.mp hv with hv0 | hv1
    · exact disj _ _ (by decide) u hu0 v hv0 eq
    · exact disj _ _ (by decide) u hu0 v hv1 eq
    · exact disj _ _ (by decide) u hu1 v hv0 eq
    · exact disj _ _ (by decide) u hu1 v hv1 eq

noncomputable def twoColLanguage (a : Int) (n : Nat) : List (List (Bool × Bool)) := by
  classical exact (allTwoColWords n).filter fun w => decide (∃ x : Int → Bool, twoColWord a n x = w)

noncomputable def twoColCount (a : Int) (n : Nat) : Nat := (twoColLanguage a n).length

theorem mem_twoColLanguage {w : List (Bool × Bool)} {a : Int} {n : Nat} :
    w ∈ twoColLanguage a n ↔ ∃ x : Int → Bool, twoColWord a n x = w := by
  classical
  simp only [twoColLanguage, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, rfl⟩; simpa [twoColWord] using mem_allTwoColWords (twoColWord a n x)

theorem twoColLanguage_nodup (a : Int) (n : Nat) : (twoColLanguage a n).Nodup := by
  classical exact List.Pairwise.filter _ (allTwoColWords_nodup n)

theorem twoColCount_le_cover {a : Int} {n : Nat} {L : List (List (Bool × Bool))}
    (hcov : ∀ x : Int → Bool, twoColWord a n x ∈ L) : twoColCount a n ≤ L.length := by
  apply (twoColLanguage_nodup a n).length_le_of_subset
  intro w hw; obtain ⟨x, rfl⟩ := mem_twoColLanguage.mp hw; exact hcov x

theorem twoColCount_zero (a : Int) : twoColCount a 0 = 1 := by
  have hle : twoColCount a 0 ≤ 1 := by
    unfold twoColCount twoColLanguage; exact Nat.le_trans (List.length_filter_le _ _) (by decide)
  have hmem : ([] : List (Bool × Bool)) ∈ twoColLanguage a 0 := mem_twoColLanguage.mpr ⟨fun _ => false, rfl⟩
  have hpos : 0 < twoColCount a 0 := List.length_pos_of_mem hmem
  omega

theorem evol_shift (x : Int → Bool) (d : Int) : ∀ (t : Nat) (p : Int),
    evol (fun q => x (q + d)) t p = evol x t (p + d)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun q => x (q + d)) t (p - 1)) (evol (fun q => x (q + d)) t p) (evol (fun q => x (q + d)) t (p + 1)) =
         rule (evol x t (p + d - 1)) (evol x t (p + d)) (evol x t (p + d + 1))
    rw [evol_shift x d t (p - 1), evol_shift x d t p, evol_shift x d t (p + 1),
        show p - 1 + d = p + d - 1 by omega, show p + 1 + d = p + d + 1 by omega]

def twoColSegNeg1 (y : Int → Bool) : Nat → Nat → List (Bool × Bool)
  | _, 0 => []
  | t, k + 1 => (evol y t (-1), evol y t 0) :: twoColSegNeg1 y (t + 1) k

private theorem map_range_add {α : Type} (f : Nat → α) : ∀ (n t : Nat),
    (List.range n).map (fun k => f (t + k)) =
      match n with | 0 => [] | k + 1 => f t :: (List.range k).map (fun j => f (t + 1 + j))
  | 0, _ => rfl
  | k + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]; congr 1
    apply List.map_congr_left; intro j _; show f (t + (j + 1)) = f (t + 1 + j); congr 1; omega

theorem twoColWord_eq_segNeg1 (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x = twoColSegNeg1 (fun q => x (q + (a + 1))) 0 n := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  have step : ∀ (k t : Nat),
      (List.range k).map (fun j => (evol x (t + j) a, evol x (t + j) (a + 1))) = twoColSegNeg1 y t k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t; rw [map_range_add (fun s => (evol x s a, evol x s (a + 1))) (k + 1) t]
      dsimp only [twoColSegNeg1]; rw [← ih (t + 1)]; congr 1
      have h1 := evol_shift x (a + 1) t (-1); have h2 := evol_shift x (a + 1) t 0
      rw [show (-1 : Int) + (a + 1) = a by omega] at h1
      rw [show (0 : Int) + (a + 1) = a + 1 by omega] at h2
      exact Prod.ext h1.symm h2.symm
  simpa [twoColWord] using step n 0

def nextBit (u1 : Bool) : List Bool → Bool | [] => u1 | b1 :: _ => b1

def decodeTwoCol (u0 u1 : Bool) : List Bool → List Bool → List (Bool × Bool)
  | b0 :: bs, o0 :: os => (xor (nextBit u1 bs) o0, b0) :: decodeTwoCol u0 u1 bs os
  | _, _ => [(u0, u1)]

theorem decodeTwoCol_evol (y : Int → Bool) : ∀ (m t : Nat),
    decodeTwoCol (evol y (t + m) (-1)) (evol y (t + m) 0)
      (segment (fun i => evol y i 0) t m) (segment (fun i => evol y i 0 || evol y i 1) t m) =
    twoColSegNeg1 y t (m + 1)
  | 0, t => by simp [segment, decodeTwoCol, twoColSegNeg1]
  | k + 1, t => by
    have hnb : nextBit (evol y (t + (k + 1)) 0) (segment (fun i => evol y i 0) (t + 1) k) = evol y (t + 1) 0 := by
      cases k <;> simp [segment, nextBit]
    have hleft : xor (evol y (t + 1) 0) (evol y t 0 || evol y t 1) = evol y t (-1) := by
      have rl := rule_left (evol y t (-1)) (evol y t 0) (evol y t 1)
      show xor (rule (evol y t (0 - 1)) (evol y t 0) (evol y t (0 + 1))) (evol y t 0 || evol y t 1) = evol y t (-1)
      simpa using rl.symm
    have ih := decodeTwoCol_evol y k (t + 1)
    rw [show t + 1 + k = t + (k + 1) by omega] at ih
    simp only [segment, decodeTwoCol, hnb, hleft, ih, twoColSegNeg1]

noncomputable def dfaPairListPoly {Q : Type} (live : Q → Bool) (f00 f01 f11 : Q → Q) :
    Q → Nat → List (List Bool × List Bool)
  | q, 0 => if live q then [([], [])] else []
  | q, m + 1 =>
    if live q then
      ((dfaPairListPoly live f00 f01 f11 (f00 q) m).map (fun p => (false :: p.1, false :: p.2)) ++
       (dfaPairListPoly live f00 f01 f11 (f01 q) m).map (fun p => (false :: p.1, true :: p.2))) ++
      (dfaPairListPoly live f00 f01 f11 (f11 q) m).map (fun p => (true :: p.1, true :: p.2))
    else []

theorem dfaPairListPoly_weight_bound {Q : Type} {P D wMin : Nat}
    {live : Q → Bool} {f00 f01 f11 : Q → Q} {wf : Q → Nat}
    (hfacts : ∀ q, live q = true → wMin ≤ wf q ∧ D * (wf (f00 q) + wf (f01 q) + wf (f11 q)) ≤ P * wf q) :
    ∀ (m : Nat) (q : Q), D ^ m * wMin * (dfaPairListPoly live f00 f01 f11 q m).length ≤ P ^ m * wf q
  | 0, q => by
    by_cases hq : live q
    · simp only [dfaPairListPoly, hq, ↓reduceIte, List.length_singleton, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact (hfacts q hq).1
    · simp [dfaPairListPoly, hq]
  | m + 1, q => by
    by_cases hq : live q
    · obtain ⟨_, hstep⟩ := hfacts q hq
      have ih0 := dfaPairListPoly_weight_bound hfacts m (f00 q)
      have ih1 := dfaPairListPoly_weight_bound hfacts m (f01 q)
      have ih2 := dfaPairListPoly_weight_bound hfacts m (f11 q)
      simp only [dfaPairListPoly, hq, ↓reduceIte, List.length_append, List.length_map]
      let L0 := (dfaPairListPoly live f00 f01 f11 (f00 q) m).length
      let L1 := (dfaPairListPoly live f00 f01 f11 (f01 q) m).length
      let L2 := (dfaPairListPoly live f00 f01 f11 (f11 q) m).length
      change D ^ (m + 1) * wMin * (L0 + L1 + L2) ≤ P ^ (m + 1) * wf q
      calc D ^ (m + 1) * wMin * (L0 + L1 + L2)
          = D * (D ^ m * wMin * L0 + D ^ m * wMin * L1 + D ^ m * wMin * L2) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
        _ ≤ D * (P ^ m * wf (f00 q) + P ^ m * wf (f01 q) + P ^ m * wf (f11 q)) :=
              Nat.mul_le_mul_left D (Nat.add_le_add (Nat.add_le_add ih0 ih1) ih2)
        _ = P ^ m * (D * (wf (f00 q) + wf (f01 q) + wf (f11 q))) := by
              simp only [Nat.mul_add]; ac_rfl
        _ ≤ P ^ m * (P * wf q) := Nat.mul_le_mul_left _ hstep
        _ = P ^ (m + 1) * wf q := by rw [Nat.pow_succ]; ac_rfl
    · simp [dfaPairListPoly, hq]

noncomputable def twoColCoverFrom (ps : List (List Bool × List Bool)) : List (List (Bool × Bool)) :=
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

theorem twoColCoverFrom_length (ps : List (List Bool × List Bool)) :
    (twoColCoverFrom ps).length = 4 * ps.length := by
  unfold twoColCoverFrom; simp only [List.length_append, List.length_map]; omega

theorem mem_dfaPairList1 : ∀ (b : List Bool) (q : Idx) (o : List Bool),
    o ∈ dfaWords8 q b → (b, o) ∈ dfaPairListPoly isLive1 e1_00 e1_01 e1_11 q b.length
  | [], q, o, ho => by
    by_cases hq : isLive1 q
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_singleton] at ho; subst ho; simp [dfaPairListPoly, hq]
    · simp [dfaWords8, hq] at ho
  | false :: cs, q, o, ho => by
    by_cases hq : isLive1 q
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_append, List.mem_map] at ho
      simp only [List.length_cons, dfaPairListPoly, hq, ↓reduceIte]
      rcases ho with ⟨os, hos, rfl⟩ | ⟨os, hos, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList1 cs (e1_00 q) os hos, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList1 cs (e1_01 q) os hos, rfl⟩))
    · simp [dfaWords8, hq] at ho
  | true :: cs, q, o, ho => by
    by_cases hq : isLive1 q
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_map] at ho
      obtain ⟨os, hos, rfl⟩ := ho
      simp only [List.length_cons, dfaPairListPoly, hq, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList1 cs (e1_11 q) os hos, rfl⟩)
    · simp [dfaWords8, hq] at ho

theorem twoColWord_mem_compact (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCoverFrom (dfaPairListPoly isLive1 e1_00 e1_01 e1_11 idx0 m) := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  have hmem : o ∈ dfaWords8 idx0 b := strip8_or_words_mem y 0 m
  have hblen : b.length = m := segment_length _ 0 m
  have hp : (b, o) ∈ dfaPairListPoly isLive1 e1_00 e1_01 e1_11 idx0 m := by
    rw [← hblen]; exact mem_dfaPairList1 b idx0 o hmem
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]; simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]; unfold twoColCoverFrom
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

theorem eig1_facts : ∀ q : Idx, isLive1 q = true →
    517 ≤ eig1Wf q ∧ 43 * (eig1Wf (e1_00 q) + eig1Wf (e1_01 q) + eig1Wf (e1_11 q)) ≤ 97 * eig1Wf q := by
  intro q hq; unfold isLive1 at hq
  cases hr : gR rsTree q with
  | z => rw [hr] at hq; contradiction
  | m e0 e1 e2 w =>
    have ⟨_, _, hmin, hst, _⟩ := cover_facts.2.2.2.2 q e0 e1 e2 w hr
    have he00 : e1_00 q = e0 := by unfold e1_00; rw [hr]
    have he01 : e1_01 q = e1 := by unfold e1_01; rw [hr]
    have he11 : e1_11 q = e2 := by unfold e1_11; rw [hr]
    rw [he00, he01, he11]; exact ⟨hmin, hst⟩

/-- **Two-column bound on the `5952`-state (`≤ 12,000`) 8-cell cover (`97/43 < 61/27`).** -/
theorem twoColCount_eight_cell_compact_mul_le (a : Int) : ∀ n : Nat,
    43 ^ n * twoColCount a n ≤ 37 * 97 ^ n
  | 0 => by rw [twoColCount_zero]; omega
  | m + 1 => by
    have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairListPoly isLive1 e1_00 e1_01 e1_11 idx0 m).length := by
      rw [← twoColCoverFrom_length]; exact twoColCount_le_cover (twoColWord_mem_compact a m)
    have hw := dfaPairListPoly_weight_bound eig1_facts m idx0
    rw [cover_facts.2.2.1] at hw
    have hscaled : 517 * 43 ^ m * twoColCount a (m + 1) ≤ 4 * 10707 * 97 ^ m :=
      calc 517 * 43 ^ m * twoColCount a (m + 1)
          ≤ 517 * 43 ^ m * (4 * (dfaPairListPoly isLive1 e1_00 e1_01 e1_11 idx0 m).length) := Nat.mul_le_mul_left _ hcov
        _ = 4 * (43 ^ m * 517 * (dfaPairListPoly isLive1 e1_00 e1_01 e1_11 idx0 m).length) := by ac_rfl
        _ ≤ 4 * (97 ^ m * 10707) := Nat.mul_le_mul_left 4 hw
        _ = 4 * 10707 * 97 ^ m := by ac_rfl
    have hc : 43 * (4 * 10707 * 97 ^ m) ≤ 517 * (37 * 97 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 43 * (4 * 10707 * 97 ^ m)
          = (43 * 4 * 10707) * 97 ^ m := by ac_rfl
        _ ≤ (517 * 37 * 97) * 97 ^ m :=
            Nat.mul_le_mul_right (97 ^ m) (by omega : 43 * 4 * 10707 ≤ 517 * 37 * 97)
        _ = 517 * (37 * (97 ^ m * 97)) := by ac_rfl
    have h' : 517 * (43 ^ (m + 1) * twoColCount a (m + 1)) ≤ 517 * (37 * 97 ^ (m + 1)) :=
      calc 517 * (43 ^ (m + 1) * twoColCount a (m + 1))
          = 43 * (517 * 43 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 43 * (4 * 10707 * 97 ^ m) := Nat.mul_le_mul_left 43 hscaled
        _ ≤ 517 * (37 * 97 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by omega : 0 < 517)

/-! ### Part 5: Refined `22239`-State 8-Cell Cover (`287/128`, `log₂(287/128) ≈ 1.164907 < 1.165` bits/step) -/

noncomputable def node2 (q : Nat) : Nat := gNat8 t2Tree q
noncomputable def isLive2 (q : Nat) : Bool := Bool.rec true false (Nat.beq (node2 q) (nat_lit 0))
noncomputable def mask2Of (q : Nat) : Nat := Nat.xor all256 (Nat.land (node2 q) all256)
noncomputable def eig2Wf (q : Nat) : Nat := Nat.shiftRight (node2 q) (nat_lit 328)
noncomputable def e2_00 (q : Nat) : Nat := Nat.land (Nat.shiftRight (node2 q) (nat_lit 256)) (nat_lit 32767)
noncomputable def e2_01 (q : Nat) : Nat := Nat.land (Nat.shiftRight (node2 q) (nat_lit 271)) (nat_lit 32767)
noncomputable def e2_11 (q : Nat) : Nat := Nat.land (Nat.shiftRight (node2 q) (nat_lit 286)) (nat_lit 32767)

theorem gz2_eq_node2 (e : Nat) : gz2 e = node2 e := by
  cases e <;> rfl

theorem chkTarget2_sound {y e p' : Nat} (hc : chkTarget2 y e = true)
    (hp' : p' < 256) (hy : y.testBit p' = true) :
    isLive2 e = true ∧ (mask2Of e).testBit p' = true := by
  unfold chkTarget2 at hc; dsimp only at hc; rw [gz2_eq_node2] at hc
  cases hd0 : Nat.beq (node2 e) (nat_lit 0) <;> rw [hd0] at hc <;> dsimp only at hc
  · refine ⟨by unfold isLive2; rw [hd0], ?_⟩
    have hland : Nat.land y (node2 e) = 0 := Nat.eq_of_beq_eq_true hc
    have hb := congrArg (fun z => z.testBit p') hland
    rw [testBit_land', Nat.zero_testBit, hy, Bool.true_and] at hb
    unfold mask2Of
    rw [testBit_xor', testBit_land', hb, Bool.false_and, all256_testBit hp']
    rfl
  · have hy0 : y = 0 := Nat.eq_of_beq_eq_true hc; subst hy0; simp at hy

theorem cover2_facts :
    mask2Of 0 = all256 ∧ eig2Wf 0 = 808766 ∧ isLive2 0 = true ∧
    (∀ q : Nat, isLive2 q = true →
      34304 ≤ eig2Wf q ∧ 128 * (eig2Wf (e2_00 q) + eig2Wf (e2_01 q) + eig2Wf (e2_11 q)) ≤ 287 * eig2Wf q) ∧
    (∀ q : Nat, isLive2 q = true → ∀ s < 256, (mask2Of q).testBit (sToPos s) = true → ∀ c0 ext : Bool,
      let tgt := if c0 then e2_11 q else if s.testBit 0 then e2_01 q else e2_00 q
      isLive2 tgt = true ∧ (mask2Of tgt).testBit (sToPos (nextCode8 c0 s ext)) = true) := by
  have hhdr : checkCover2Hdr = true := cover2_hdr_ok
  unfold checkCover2Hdr at hhdr
  obtain ⟨hm0, hrest⟩ := band_eq_true hhdr
  obtain ⟨hw0, _⟩ := band_eq_true hrest
  have hmask0 : mask2Of 0 = all256 := by
    unfold mask2Of node2; rw [Nat.eq_of_beq_eq_true hm0]; exact all256_xor_zero
  have hw0_eq : eig2Wf 0 = 808766 := Nat.eq_of_beq_eq_true hw0
  have hlive0 : isLive2 0 = true := by
    unfold isLive2
    cases hb : Nat.beq (node2 0) (nat_lit 0)
    · rfl
    · have : eig2Wf 0 = 0 := by unfold eig2Wf; rw [Nat.eq_of_beq_eq_true hb]
      rw [hw0_eq] at this; omega
  have hnode : ∀ q, isLive2 q = true → coverAndEigNode2 (node2 q) = true := by
    intro q hq; unfold isLive2 at hq
    have hal := alU8_Nat_spec coverAndEigNode2 t2Tree cover2_lo_ok cover2_hi_ok q
    unfold alU0 at hal; change Bool.rec _ true (Nat.beq (node2 q) (nat_lit 0)) = true at hal
    cases hb : Nat.beq (node2 q) (nat_lit 0) <;> rw [hb] at hq hal
    · exact hal
    · contradiction
  refine ⟨hmask0, hw0_eq, hlive0, fun q hq => ?_, fun q hq s hs hbit c0 ext => ?_⟩
  · obtain ⟨hbnd, _⟩ := band_eq_true (hnode q hq)
    obtain ⟨_, hb1⟩ := band_eq_true hbnd
    obtain ⟨hwmin, hstep⟩ := band_eq_true hb1
    have hstep' : Nat.ble (128 * (eig2Wf (e2_00 q) + eig2Wf (e2_01 q) + eig2Wf (e2_11 q))) (287 * eig2Wf q) = true := by
      simpa only [gz2_eq_node2, eig2Wf, e2_00, e2_01, e2_11, Nat.mul_eq, Nat.add_eq] using hstep
    exact ⟨Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hstep'⟩
  · obtain ⟨hbnd, hedg⟩ := band_eq_true (hnode q hq)
    obtain ⟨hmrec, _⟩ := band_eq_true hbnd
    obtain ⟨hok0, hok12⟩ := band_eq_true hedg
    obtain ⟨hok1, hok2⟩ := band_eq_true hok12
    let ie := Nat.land (Nat.shiftRight (node2 q) (nat_lit 301)) (nat_lit 16383)
    let io := Nat.land (Nat.shiftRight (node2 q) (nat_lit 315)) (nat_lit 8191)
    have hm_eq : mask2Of q =
        Nat.lor (Nat.land (gED ie) all128)
                (Nat.shiftLeft (Nat.land (gOD io) all128) (nat_lit 128)) :=
      Nat.eq_of_beq_eq_true hmrec
    have hp_nxt : sToPos (nextCode8 c0 s ext) < 256 := sToPos_lt ⟨nextCode8 c0 s ext, nextCode8_lt c0 s ext⟩
    cases c0
    · cases hs0 : s.testBit 0
      · dsimp only [↓reduceIte, Bool.false_eq_true]
        have hlo := mrec_split_even hm_eq (sToPos_even_lt ⟨s, hs⟩ hs0) hbit
        have hy0 := step_y0_sound hs hs0 (gED_sound ie) hlo ext
        exact chkTarget2_sound hok0 hp_nxt hy0
      · dsimp only [↓reduceIte, Bool.false_eq_true]
        have ⟨hge, hlt⟩ := sToPos_odd_range ⟨s, hs⟩ hs0
        have hhi := mrec_split_odd hm_eq hge hlt hbit
        have hy1 := step_y1_sound hs hs0 (gOD_sound io) hhi ext
        exact chkTarget2_sound hok1 hp_nxt hy1
    · dsimp only [↓reduceIte]
      have hy2 := step_y2_sound hs hm_eq (gED_sound ie) (gOD_sound io) hbit ext
      exact chkTarget2_sound hok2 hp_nxt hy2

attribute [local irreducible] coverAndEigNode2 chkTarget2 gz2 node2

theorem strip8_pair_mem2_aux (x : Int -> Bool) : ∀ m t (q : Nat),
    isLive2 q = true → (mask2Of q).testBit (sToPos (rStrip8 x t)) = true →
    (segment (fun i => evol x i 0) t m, segment (fun i => evol x i 0 || evol x i 1) t m) ∈
      dfaPairListPoly isLive2 e2_00 e2_01 e2_11 q m
  | 0, _, q, hq, _ => by simp [segment, dfaPairListPoly, hq]
  | m + 1, t, q, hq, hm => by
    have hstep := cover2_facts.2.2.2.2 q hq
    have hs_lt : rStrip8 x t < 256 := rStrip8_lt x t
    have hs0 : (rStrip8 x t).testBit 0 = evol x t 1 := rStrip8_bit0 x t
    have hsucc := rStrip8_succ x t
    simp only [segment, dfaPairListPoly, hq, ↓reduceIte]
    cases hc_val : evol x t 0
    · simp only [Bool.false_or]
      have htr := hstep (rStrip8 x t) hs_lt hm false (evol x t 9)
      rw [hc_val] at hsucc; rw [← hsucc] at htr
      cases h1_val : evol x t 1
      · rw [hs0, h1_val] at htr; dsimp only [Bool.false_eq_true, ↓reduceIte] at htr
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, strip8_pair_mem2_aux x m (t + 1) (e2_00 q) htr.1 htr.2, rfl⟩))
      · rw [hs0, h1_val] at htr; dsimp only [Bool.false_eq_true, ↓reduceIte] at htr
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, strip8_pair_mem2_aux x m (t + 1) (e2_01 q) htr.1 htr.2, rfl⟩))
    · simp only [Bool.true_or]
      have htr := hstep (rStrip8 x t) hs_lt hm true (evol x t 9)
      rw [hc_val] at hsucc; rw [← hsucc] at htr; dsimp only [↓reduceIte] at htr
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨_, strip8_pair_mem2_aux x m (t + 1) (e2_11 q) htr.1 htr.2, rfl⟩)

theorem twoColWord_mem_cover2 (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCoverFrom (dfaPairListPoly isLive2 e2_00 e2_01 e2_11 0 m) := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  obtain ⟨hm0, _, hlive0, _⟩ := cover2_facts
  have hp : (b, o) ∈ dfaPairListPoly isLive2 e2_00 e2_01 e2_11 0 m := by
    apply strip8_pair_mem2_aux y m 0 0 hlive0
    rw [hm0]; exact all256_testBit (sToPos_lt ⟨rStrip8 y 0, rStrip8_lt y 0⟩)
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]; simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]; unfold twoColCoverFrom
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

theorem twoColCount_eight_cell_scaled_succ (a : Int) (m : Nat) :
    34304 * 128 ^ m * twoColCount a (m + 1) ≤ 4 * 808766 * 287 ^ m := by
  have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairListPoly isLive2 e2_00 e2_01 e2_11 0 m).length := by
    rw [← twoColCoverFrom_length]; exact twoColCount_le_cover (twoColWord_mem_cover2 a m)
  have hw := dfaPairListPoly_weight_bound cover2_facts.2.2.2.1 m 0
  rw [cover2_facts.2.1] at hw
  calc 34304 * 128 ^ m * twoColCount a (m + 1)
      ≤ 34304 * 128 ^ m * (4 * (dfaPairListPoly isLive2 e2_00 e2_01 e2_11 0 m).length) := Nat.mul_le_mul_left _ hcov
    _ = 4 * (128 ^ m * 34304 * (dfaPairListPoly isLive2 e2_00 e2_01 e2_11 0 m).length) := by ac_rfl
    _ ≤ 4 * (287 ^ m * 808766) := Nat.mul_le_mul_left 4 hw
    _ = 4 * 808766 * 287 ^ m := by ac_rfl

/-- **Eight-cell two-column successor bound (`287/128`).** -/
theorem twoColCount_eight_cell_succ_le (a : Int) (m : Nat) :
    128 ^ m * twoColCount a (m + 1) ≤ 95 * 287 ^ m := by
  have h := twoColCount_eight_cell_scaled_succ a m
  have hc : 4 * 808766 * 287 ^ m ≤ 34304 * (95 * 287 ^ m) := by
    rw [← Nat.mul_assoc 34304 95]
    exact Nat.mul_le_mul_right (287 ^ m) (by omega : 4 * 808766 ≤ 34304 * 95)
  have h' : 34304 * (128 ^ m * twoColCount a (m + 1)) ≤ 34304 * (95 * 287 ^ m) := by
    rw [← Nat.mul_assoc]; exact Nat.le_trans h hc
  exact Nat.le_of_mul_le_mul_left h' (by omega : 0 < 34304)

/-- **Eight-cell uniform two-column exponential bound (`287/128`, `log₂(287/128) ≈ 1.164907 < 1.165` bits/step).** -/
theorem twoColCount_eight_cell_mul_le (a : Int) : ∀ n : Nat,
    128 ^ n * twoColCount a n ≤ 43 * 287 ^ n
  | 0 => by rw [twoColCount_zero]; omega
  | m + 1 => by
    have h := twoColCount_eight_cell_scaled_succ a m
    have hc : 128 * (4 * 808766 * 287 ^ m) ≤ 34304 * (43 * 287 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 128 * (4 * 808766 * 287 ^ m)
          = (128 * 4 * 808766) * 287 ^ m := by ac_rfl
        _ ≤ (34304 * 43 * 287) * 287 ^ m :=
            Nat.mul_le_mul_right (287 ^ m) (by omega : 128 * 4 * 808766 ≤ 34304 * 43 * 287)
        _ = 34304 * (43 * (287 ^ m * 287)) := by ac_rfl
    have h' : 34304 * (128 ^ (m + 1) * twoColCount a (m + 1)) ≤ 34304 * (43 * 287 ^ (m + 1)) :=
      calc 34304 * (128 ^ (m + 1) * twoColCount a (m + 1))
          = 128 * (34304 * 128 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 128 * (4 * 808766 * 287 ^ m) := Nat.mul_le_mul_left 128 h
        _ ≤ 34304 * (43 * 287 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by omega : 0 < 34304)

/-- **Eight-cell division-form two-column bound (`287/128`).** -/
theorem twoColCount_eight_cell_le (a : Int) (n : Nat) :
    twoColCount a n ≤ 43 * 287 ^ n / 128 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 128))).mpr
  rw [Nat.mul_comm]; exact twoColCount_eight_cell_mul_le a n

/-- **Strict improvement over the 7-cell `61/27` rate (`287 * 27 < 61 * 128`).** -/
theorem rate_lt_61_27 : 287 * 27 < 61 * 128 := by omega

private theorem hedlund8_base : 95 * 287 ^ 11 < 4 * 384 ^ 11 := by decide +kernel

private theorem pow_lt_hedlund8 : ∀ m : Nat, 11 ≤ m →
    95 * 287 ^ m < 4 * 384 ^ m
  | 0, hm => absurd hm (by omega)
  | m + 1, hm => by
    by_cases heq : m + 1 = 11
    · rw [heq]; exact hedlund8_base
    · have ih := pow_lt_hedlund8 m (by omega)
      calc 95 * 287 ^ (m + 1)
          = 287 * (95 * 287 ^ m) := by rw [Nat.pow_succ]; ac_rfl
        _ < 287 * (4 * 384 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 384 * (4 * 384 ^ m) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * 384 ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- **Strict improvement over Hedlund's `4 * 3 ^ m` bound for all `11 ≤ m`.** -/
theorem twoColCount_eight_cell_lt_hedlund (a : Int) {m : Nat} (hm : 11 ≤ m) :
    twoColCount a (m + 1) < 4 * 3 ^ m := by
  have h1 := twoColCount_eight_cell_succ_le a m
  have h2 := pow_lt_hedlund8 m hm
  have h3 : 4 * 384 ^ m = 128 ^ m * (4 * 3 ^ m) := by
    rw [show (384 : Nat) = 128 * 3 by decide, Nat.mul_pow]; ac_rfl
  rw [h3] at h2
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

end Ruliology.CellularAutomata.Rule30EightCellHearing
