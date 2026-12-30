import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Credit: @grosslynne397-ai
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406568
-- Signed digits in the two table tests of @iKzN.

open Finset

/-- Remove the units digit. The tail estimate leaves a strict gap to
both moduli, and a zero sum forces the removed digit to be zero. -/
private lemma signed_digits (n : ℕ) (f : Fin n → ℤ) (bound : ∀ i, |f i| ≤ 301) :
    let v := ∑ i, f i * 512^i.val
    511 * |v| ≤ 301 * (512^n - 1) ∧ (v = 0 → ∀ i, f i = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t := ∑ i : Fin n, f i.succ * 512^i.val
    have split : (∑ i, f i * 512^i.val) = f 0 + t * 512 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
        t, sum_mul]
    have tail := ih (fun i => f i.succ) (fun i => bound i.succ)
    change 511 * |t| ≤ 301 * (512^n - 1) ∧ (t = 0 → ∀ i : Fin n, f i.succ = 0) at tail
    dsimp only
    rw [split]
    constructor
    · rw [pow_succ]
      have e := abs_add_le (f 0) (t * 512)
      rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<512)] at e
      linarith [bound 0, tail.1]
    · intro h
      have := abs_le.mp (bound 0)
      have a : f 0 = 0 := by omega
      have b : t = 0 := by omega
      exact Fin.cases a (tail.2 b)

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ e he f h d
  obtain ⟨size,unique⟩ := signed_digits n f h
  apply unique
  apply Int.eq_zero_of_abs_lt_dvd d
  have big : (1:ℤ) < 512^n := one_lt_pow₀ (by decide) (NeZero.ne n)
  rcases he with rfl | rfl <;> omega
