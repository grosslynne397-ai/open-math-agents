import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1
import Mathlib

-- Step arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H2.R1.H1
-- Credit: @grosslynne397-ai
-- Source: Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
-- The finite no-tie range is from the reduction by @bigdegenenergy.

namespace SmallGlasby

open Finset

/-- The last binomial coefficient and the sum of powers through that entry.
The recurrence performs exact natural-number division. -/
def tab (m l n : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (1,1) (fun i z =>
    let a := z.1 * (m - i) / (i+1)
    (a,z.2 + a ^ l)) n

lemma tab_spec (m l n : Nat) :
    tab m l n = (m.choose n, ∑ i ∈ range (n+1), (m.choose i)^l) := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    have hs : m.choose n * (m - n) / (n+1) = m.choose (n+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    have step : tab m l (n+1) =
        let a := (tab m l n).1 * (m-n) / (n+1)
        (a,(tab m l n).2 + a^l) := rfl
    rw [step, ih, sum_range_succ _ (n+1)]
    simp only [hs]

def test (l k : Nat) : Bool :=
  (tab (3*k+1) l k).2 * (tab (k+1) l (k+1)).2 !=
    (tab (3*k+1) l (k+1)).2 * (tab k l k).2

/-- Check precisely the admissible positive indices at most n. -/
def row (l n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ok =>
    ok && (if (k+1+1)^2 < 2*l^3 then test l (k+1) else true)) n

lemma row_sound {l n : Nat} (h : row l n = true) (k : Nat)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hb : (k+1)^2 < 2*l^3) : test l k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (row l n && (if (n+1+1)^2 < 2*l^3 then test l (n+1) else true)) = true at h
    have hh := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le hkn with e | e
    · subst k
      simpa only [if_pos hb] using hh.2
    · exact ih hh.1 (Nat.le_of_lt_succ e)

lemma cap {l k : Nat} (hl : l < 32) (h : (k+1)^2 < 2*l^3) : k ≤ 243 := by
  have hm := Nat.pow_le_pow_left (show l ≤ 31 by omega) 3
  by_contra! hlarge
  have hk := Nat.pow_le_pow_left (show 245 ≤ k+1 by omega) 2
  omega

lemma inequality {l k : Nat} (h : test l k = true) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  simpa only [test, tab_spec, bne_iff_ne] using h

-- Split the finite checks by exponent to keep each kernel calculation small.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked8 : row 8 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked9 : row 9 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked10 : row 10 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked11 : row 11 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked12 : row 12 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked13 : row 13 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked14 : row 14 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked15 : row 15 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked16 : row 16 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked17 : row 17 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked18 : row 18 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked19 : row 19 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked20 : row 20 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked21 : row 21 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked22 : row 22 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked23 : row 23 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked24 : row 24 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked25 : row 25 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked26 : row 26 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked27 : row 27 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked28 : row 28 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked29 : row 29 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked30 : row 30 243 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma checked31 : row 31 243 = true := by decide +kernel

lemma checked {l : Nat} (hl : 8 ≤ l) (hl' : l < 32) : row l 243 = true := by
  interval_cases l
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31

end SmallGlasby

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro l k hl hl' hk hbound
  exact SmallGlasby.inequality (SmallGlasby.row_sound (SmallGlasby.checked hl hl') k hk
    (SmallGlasby.cap hl' hbound) hbound)
