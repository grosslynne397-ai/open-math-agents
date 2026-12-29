import OMAReductions.R_oeis_a095689_R2
import Mathlib

/-!
For any injection of positive integers, the total downward displacement on
a prefix is bounded by the upward displacement truncated at the prefix end.
Thus it suffices to control upward outliers, and only on dyadic prefixes.
This removes the need for a separate estimate on late appearances.
The finite inequality H1 is proved below. The dyadic estimate H2 remains open.

Credit: @grosslynne397-ai
Source: https://oeis.org/A095689 and https://oeis.org/A094870
The parent reduction is by @parton69. The freshness proof adapts its use of a
candidate above twice the maximum of the prefix. Statement by @gblacher2.
-/

namespace OMA.R_oeis_a095689_R2_H2_R2

open Finset
open OMA.S_oeis_a095689 (A094870 terms)

/-- Deficit of the prefix after clipping the values at its right endpoint. -/
def H1 : Prop :=
  ∀ N : ℕ, (∑ i ∈ Icc 1 N, (N - A094870 i)) ≤ ∑ i ∈ Icc 1 N, (N - i)

/-- Only count large upward displacements on the prefixes of lengths 2^d. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ((Icc 1 (2^d)).filter fun i => i + 2^d / L < A094870 i).card ≤ 2^d / L

lemma fresh (n : ℕ) :
    0 < A094870 (n+1) ∧ A094870 (n+1) ∉ terms n ∧
    terms (n+1) = terms n ++ [A094870 (n+1)] := by
  cases n with
  | zero => exact ⟨by decide, by simp [terms], rfl⟩
  | succ n =>
    let l := terms (n+1)
    let S := {t : ℕ | 0 < t ∧ t ∉ l ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n+2 →
      (t:ℤ) - l.getD (n+1-i) 0 ≠
        (l.getD (n+1-i) 0:ℤ) - l.getD (n+1-2*i) 0}
    let m := l.toFinset.sup id
    have le (x : ℕ) (hx : x ∈ l) : x ≤ m :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
    have bound (i : ℕ) : l.getD i 0 ≤ m := by
      rw [List.getD_eq_getElem?_getD]
      cases h : l[i]? with
      | none => exact Nat.zero_le _
      | some x => exact le x (List.mem_of_getElem? h)
    have hS : S.Nonempty := by
      refine ⟨2*m+1, by omega, fun h => ?_, ?_⟩
      · have := le _ h
        omega
      · intro i _ _ eq
        have := bound (n+1-i)
        omega
    have ht : terms (n+2) = l ++ [sInf S] := by rw [terms]
    have hv : A094870 (n+2) = sInf S := by rw [A094870,ht]; simp
    have hs := Nat.sInf_mem hS
    rw [hv]
    exact ⟨hs.1, hs.2.1, ht⟩

lemma mem_prefix (i n : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    A094870 i ∈ terms n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [(fresh n).2.2, List.mem_append, List.mem_singleton]
    by_cases h : i ≤ n
    · exact Or.inl (ih h)
    · exact Or.inr (congrArg A094870 (by omega))

theorem deficit : H1 := by
  intro N
  let P := Icc 1 N
  have sep (i j : ℕ) (hi : 0 < i) (hlt : i < j) : A094870 i ≠ A094870 j := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro h
    exact (fresh q).2.1 (h ▸ mem_prefix i q hi (by omega))
  have hinj : Set.InjOn A094870 P := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j (mem_Icc.mp hi).1 h e).elim
    · exact h
    · exact (sep j i (mem_Icc.mp hj).1 h e.symm).elim
  have hpos (j : ℕ) (hj : j ∈ P.image A094870) : 0 < j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := (mem_Icc.mp hi).1
    cases i with
    | zero => omega
    | succ i => exact (fresh i).1
  change (∑ i ∈ P, (N - A094870 i)) ≤ ∑ i ∈ P, (N - i)
  calc
    _ = ∑ j ∈ P.image A094870, (N - j) := (sum_image hinj).symm
    _ ≤ ∑ j ∈ P ∪ P.image A094870, (N - j) :=
      sum_le_sum_of_subset (subset_union_right)
    _ = ∑ j ∈ P, (N - j) := by
      symm
      apply sum_subset subset_union_left
      intro j hj hnot
      have := hpos j ((mem_union.mp hj).resolve_left hnot)
      have h : ¬ (1 ≤ j ∧ j ≤ N) := fun h => hnot (mem_Icc.mpr h)
      omega



/-- A finite transfer estimate, with no growth bound on the injection. -/
theorem transfer (h : H1) (N q u : ℕ) :
    ((Icc 1 N).filter fun i => A094870 i + q < i).card * (q+1) ≤
    N * u + ((Icc 1 N).filter fun i => i + u < A094870 i).card * N := by
  have hsum := sum_le_sum (s := Icc 1 N)
    (f := fun i => (if A094870 i + q < i then q+1 else 0) + (N-i))
    (g := fun i => (N - A094870 i) + u + (if i + u < A094870 i then N else 0))
    (by
      intro i hi
      have := (mem_Icc.mp hi).2
      split_ifs <;> omega)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, Nat.card_Icc] at hsum
  have hN : N + 1 - 1 = N := by omega
  simp only [hN] at hsum
  have := h N
  rw [mul_add, mul_one]
  omega

/-- The upper-outlier hypothesis of the original split already suffices.
Only the dyadic subsequence is needed here. -/
theorem dyadic_of_upper (h : OMA.R_oeis_a095689_R2.H1) : H2 := by
  intro L hL
  obtain ⟨M,hM⟩ := h L hL
  exact ⟨M, fun d hd => hM _ (hd.trans (Nat.lt_two_pow_self (n := d)).le)⟩

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2.H2 := by
  intro pack upper K hk
  let L := 4 * K^2
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨d₀,hd₀⟩ := upper L hl
  refine ⟨2^d₀, ?_⟩
  intro N hn
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  let d := Nat.log 2 N + 1
  let T := 2^d
  let u := T / L
  have hnt : N ≤ T := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have ht : T ≤ 2*N := by
    unfold T d
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn0.ne')
  have hdu : d₀ ≤ d := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have hs : ((Icc 1 N).filter fun i => i + u < A094870 i).card ≤ u := by
    refine le_trans (card_le_card ?_) (hd₀ d hdu)
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl hnt)
  have hb : (2 * K^2) * u ≤ N := by
    have hd : L * u ≤ T := Nat.mul_div_le T L
    have e : L * u = 2 * ((2*K^2) * u) := by unfold L; ring
    omega
  let c := ((Icc 1 N).filter fun i => A094870 i + N / K < i).card
  have hc : c * (N/K+1) ≤ N*u + u*N :=
    (transfer pack N (N/K) u).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  change c ≤ N/K
  by_contra! bad
  have hq : N < K * (N/K+1) := by
    rw [mul_add, mul_one]
    have := Nat.div_add_mod N K
    have := Nat.mod_lt N hk
    omega
  have hkc : N < K*c := hq.trans_le (Nat.mul_le_mul_left _ bad)
  have hlt : N*N < N*N := calc
    _ < (K*c) * (K*(N/K+1)) := Nat.mul_lt_mul_of_lt_of_lt hkc hq
    _ = K^2 * (c * (N/K+1)) := by ring
    _ ≤ K^2 * (N*u + u*N) := Nat.mul_le_mul_left _ hc
    _ = N * ((2*K^2)*u) := by ring
    _ ≤ N*N := Nat.mul_le_mul_left _ hb
  exact lt_irrefl _ hlt

end OMA.R_oeis_a095689_R2_H2_R2
