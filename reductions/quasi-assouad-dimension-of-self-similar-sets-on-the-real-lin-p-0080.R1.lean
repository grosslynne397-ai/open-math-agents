import OMAStatements.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080
import Mathlib

/-!
# One integer scale per spectral slope

Credit: @grosslynne397-ai
Source: Falconer, Fraser and Käenmäki, arXiv:2606.28830, section 2.3.

H1 is a general transfer of interval covers through an affine self-embedding.
The lemma below proves it, including existence of a minimizing cover.
H2 is the unresolved estimate. For one fixed generator of modulus t, it only
tests radii t^(n*k) and t^(n*(k+1)), with k and n positive integers. No
separation or common ratio is assumed. The final equivalence also shows
that the grid estimate is necessary. The argument uses one generator to
place a smaller copy inside the original set, even when its slope is negative.
-/

namespace OMA.R_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080_R1

open Set OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080

def H1 : Prop :=
  ∀ (K : Set ℝ), IsCompact K → ∀ a b : ℝ, 0 < |a| →
    (∀ z ∈ K, a * z + b ∈ K) →
    ∀ (i : ℕ) (x : ℝ), x ∈ K →
    ∀ r R u U : ℝ, 0 < u → u ≤ |a| ^ i * r → |a| ^ i * R ≤ U →
    ∃ y ∈ K, N r (K ∩ Icc (x - R) (x + R)) ≤ N u (K ∩ Icc (y - U) (y + U))

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a b : Fin m → ℝ, (∀ j, 0 < |a j| ∧ |a j| < 1) →
    ∀ K : Set ℝ, IsCompact K → K.Nonempty → K = ⋃ j, (fun z => a j * z + b j) '' K →
    ∃ j : Fin m, ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ n : ℕ, 0 < n →
        let t := |a j| ^ n
        (N (t ^ k * t) (K ∩ Icc (x - t ^ k) (x + t ^ k)) : ℝ) ≤
          C * (1 / t) ^ ((dimH K).toReal + ε)

lemma interval_iff (z x r : ℝ) : z ∈ Icc (x-r) (x+r) ↔ |z-x| ≤ r := by
  rw [mem_Icc, abs_le]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

lemma optimalCover {K : Set ℝ} (hK : IsCompact K) {u : ℝ} (hu : 0 < u) :
    ∃ c : Fin (N u K) → ℝ, K ⊆ ⋃ j, Icc (c j - u) (c j + u) := by
  classical
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun z : ℝ => Metric.ball z u)
    (fun _ => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self hu⟩)
  apply Nat.sInf_mem (s := {k | ∃ c : Fin k → ℝ, K ⊆ ⋃ j, Icc (c j - u) (c j + u)})
  refine ⟨F.card, fun j => (F.equivFin.symm j).val, ?_⟩
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hF hz)
  obtain ⟨hFp,hzp⟩ := mem_iUnion.mp hp
  refine mem_iUnion.mpr ⟨F.equivFin ⟨p,hFp⟩, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply, interval_iff]
  simpa only [Real.dist_eq] using (Metric.mem_ball.mp hzp).le

lemma pullback : H1 := by
  intro K hK a b ha hmap i x hx r R u U hu hinner houter
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ z ∈ K, a ^ i * z + d ∈ K := by
    clear hinner houter
    induction i with
    | zero => exact ⟨0, by intro z hz; simpa using hz⟩
    | succ n ih =>
      obtain ⟨d,hd⟩ := ih
      refine ⟨a*d+b, fun z hz => ?_⟩
      rw [show a ^ (n+1)*z+(a*d+b) = a*(a^n*z+d)+b by ring]
      exact hmap _ (hd z hz)
  let y := a ^ i * x + d
  refine ⟨y, hd x hx, ?_⟩
  obtain ⟨c,hc⟩ := optimalCover (hK.inter_right isClosed_Icc) hu
    (K := K ∩ Icc (y-U) (y+U))
  have hpow := pow_pos ha i
  have hne := pow_ne_zero i (abs_pos.mp ha)
  apply Nat.sInf_le
  refine ⟨fun j => (c j - d) / a ^ i, ?_⟩
  rintro z ⟨hz,hzR⟩
  have hzU : a ^ i * z + d ∈ Icc (y-U) (y+U) := by
    rw [interval_iff, show a ^ i * z + d - y = a ^ i * (z-x) by dsimp [y]; ring,
      abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left ((interval_iff _ _ _).mp hzR) hpow.le).trans houter
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ⟨hd z hz, hzU⟩)
  refine mem_iUnion.mpr ⟨j, (interval_iff _ _ _).mpr ?_⟩
  apply le_of_mul_le_mul_left _ hpow
  rw [← abs_pow, ← abs_mul, show a ^ i * (z - (c j - d) / a ^ i) =
      a ^ i * z + d - c j by field_simp; ring]
  simpa only [abs_pow] using ((interval_iff _ _ _).mp hj).trans hinner

lemma roundDown {t x : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ t * x ≤ t ^ n ∧ t ^ n ≤ x := by
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one hx hx1 ht ht1
  refine ⟨m+1, Nat.succ_pos _, ?_, hm.le⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hm' ht.le

/-- Write v = t^n and S = v^k. Round t*r/R down to v, then round S/R
down to t^i. The first rounding gives t^2*r/R ≤ v ≤ t*r/R, the second
gives t*S ≤ t^i*R ≤ S, and consequently S*v ≤ t^i*r. The factor t^(-2)
is independent of the center and both requested radii. -/
lemma chooseScales {t r R : ℝ} {k : ℕ} (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r)
    (hrR : r < R) (hpow : (r / R) ^ k ≤ R) :
    ∃ n i : ℕ, 0 < n ∧ (t ^ n) ^ k * t ^ n ≤ t ^ i * r ∧
      t ^ i * R ≤ (t ^ n) ^ k ∧ 1 / t ^ n ≤ 1 / t ^ 2 * (R / r) := by
  have hR := hr.trans hrR
  have hr1 := (div_le_one hR).mpr hrR.le
  have hr0 := div_pos hr hR
  have htq : t * (r/R) ≤ r/R := mul_le_of_le_one_left hr0.le ht1.le
  obtain ⟨n,hn,hn₁,hn₂⟩ := roundDown ht ht1 (mul_pos ht hr0) (htq.trans hr1)
  have hS : (t^n)^k ≤ R := (pow_le_pow_left₀ (pow_pos ht n).le (hn₂.trans htq) k).trans hpow
  have hs0 := pow_pos (pow_pos ht n) k
  obtain ⟨i,_,hi₁,hi₂⟩ := roundDown ht ht1 (div_pos hs0 hR) ((div_le_one hR).mpr hS)
  refine ⟨n,i,hn, ?_, (le_div_iff₀ hR).mp hi₂, ?_⟩
  · calc
      (t ^ n) ^ k * t ^ n ≤ (t ^ n) ^ k * (t * (r / R)) :=
        mul_le_mul_of_nonneg_left hn₂ hs0.le
      _ = t * ((t^n)^k / R) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi₁ hr.le
  · calc
      1 / t ^ n ≤ 1 / (t * (t * (r / R))) :=
        one_div_le_one_div_of_le (by positivity) hn₁
      _ = _ := by field_simp

theorem main : H1 → H2 → type_of% @OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080.main := by
  intro transfer grid m hm a b hab K hK hne hinv δ hδ ε hε
  obtain ⟨j,hgrid⟩ := grid m hm a b hab K hK hne hinv
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / δ)
  have hk0 : 0 < k := by exact_mod_cast (div_pos one_pos hδ).trans hk
  have hkδ : 1 ≤ δ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hk.le
  obtain ⟨C,hC,hbound⟩ := hgrid k hk0 ε hε
  obtain ⟨ht,ht1⟩ := hab j
  have hself : ∀ z ∈ K, a j * z + b j ∈ K := by
    intro z hz
    exact hinv.symm ▸ mem_iUnion.mpr ⟨j, z, hz, rfl⟩
  let s := (dimH K).toReal + ε
  have hs : 0 ≤ s := add_nonneg ENNReal.toReal_nonneg hε.le
  refine ⟨C * (1 / |a j| ^ 2) ^ s, ?_⟩
  intro x hx r R hr hrδ hδR hR1
  have hrR := hr.trans_le (hrδ.trans hδR.le)
  have hr' : r / R ≤ R ^ δ := by
    rw [Real.rpow_add hrR, Real.rpow_one, mul_comm] at hrδ
    exact (div_le_iff₀ hrR).mpr hrδ
  have hpow : (r/R)^k ≤ R := by
    calc
      (r/R)^k ≤ (R ^ δ) ^ k := pow_le_pow_left₀ (div_pos hr hrR).le hr' k
      _ = R ^ (δ * (k : ℝ)) := (Real.rpow_mul_natCast hrR.le δ k).symm
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hrR hR1.le hkδ
      _ = R := Real.rpow_one R
  obtain ⟨n,i,hn,hu,hU,hratio⟩ := chooseScales ht ht1 hr (hrδ.trans_lt hδR) hpow
  obtain ⟨y,hy,hle⟩ := transfer K hK (a j) (b j) ht hself i x hx r R _ _
    (mul_pos (pow_pos (pow_pos ht n) k) (pow_pos ht n)) hu hU
  calc
    _ ≤ (N ((|a j| ^ n) ^ k * |a j| ^ n)
        (K ∩ Icc (y - (|a j| ^ n) ^ k) (y + (|a j| ^ n) ^ k)) : ℝ) :=
      Nat.cast_le.mpr hle
    _ ≤ C * (1 / |a j| ^ n) ^ s := hbound y hy n hn
    _ ≤ C * (1 / |a j| ^ 2 * (R/r)) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hs) hC
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 / |a j| ^ 2) (div_pos hrR hr).le, ← mul_assoc]

/-- The reduction is lossless. The reverse direction takes the spectral
parameter equal to the reciprocal of a positive integer. -/
lemma integerGrid_iff : H2 ↔ (type_of% @OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080.main) := by
  refine ⟨main pullback, ?_⟩
  intro h m hm a b hab K hK hne hinv
  let j : Fin m := ⟨0, hm⟩
  refine ⟨j, ?_⟩
  intro k hk ε hε
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C,hC⟩ := h m hm a b hab K hK hne hinv (1 / (k : ℝ)) (by positivity) ε hε
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx n hn
  let t := |a j| ^ n
  have ht : 0 < t := pow_pos (hab j).1 n
  have ht1 : t < 1 := pow_lt_one₀ (hab j).1.le (hab j).2 hn.ne'
  have htk := pow_pos ht k
  have hr : (t ^ k) ^ (1 + 1 / (k : ℝ) : ℝ) = t ^ k * t := by
    rw [Real.rpow_add htk, Real.rpow_one, ← Real.rpow_natCast_mul ht.le,
      show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one]
  have hest := hC x hx (t ^ k * t) (t ^ k) (mul_pos htk ht) hr.ge
    (hr.trans_lt (mul_lt_of_lt_one_right htk ht1)) (pow_lt_one₀ ht.le ht1 hk.ne')
  rw [show t ^ k / (t ^ k * t) = 1 / t by field_simp] at hest
  exact hest.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (one_div_nonneg.mpr ht.le) _))

end OMA.R_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080_R1
