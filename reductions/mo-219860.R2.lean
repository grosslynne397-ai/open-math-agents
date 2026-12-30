import OMAStatements.S_mo_219860

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/219860
-- The disk continuity lemmas and the stabilization argument below are adapted
-- from @Ico-NLE, reductions/mo-219860.R1.lean (#91891). We use growing windows.
open Metric Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal symmDiff

namespace OMA.R_mo_219860_R2
open OMA.S_mo_219860 (Plane)

/-- The area of the part of a moving closed disk in a fixed set is jointly continuous
in the center and radius. Restriction of volume handles Lebesgue measurable colors as well. -/
theorem continuous_disk_area (S : Set Plane) :
    Continuous fun p : Plane × ℝ => volume (S ∩ closedBall p.1 p.2) := by
  let μ : Measure Plane := volume.restrict S
  have apply_disk (c : Plane) (r : ℝ) : μ (closedBall c r) = volume (S ∩ closedBall c r) := by
    rw [show μ = volume.restrict S from rfl, Measure.restrict_apply isClosed_closedBall.measurableSet,
      inter_comm]
  simp_rw [← apply_disk]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 p) isClosed_closedBall.measurableSet
    (fun _ => isClosed_closedBall.measurableSet) (B := closedBall p.1 (p.2 + 2))
    isClosed_closedBall.measurableSet
  · exact ((Measure.restrict_le_self (s := S) (μ := volume) _) |>.trans_lt
      (measure_closedBall_lt_top (μ := volume) ..)).ne
  · have hc : ∀ᶠ q : Plane × ℝ in 𝓝 p, dist q.1 p.1 < 1 :=
      (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simp)
    have hr : ∀ᶠ q : Plane × ℝ in 𝓝 p, q.2 < p.2 + 1 :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [hc, hr] with q hqc hqr
    intro x hx
    exact (dist_triangle x q.1 p.1).trans (by linarith [mem_closedBall.mp hx])
  · have hoff : ∀ᵐ x ∂μ, x ∉ sphere p.1 p.2 :=
      ae_mono Measure.restrict_le_self (by
        change ∀ᵐ x ∂(volume : Measure Plane), x ∉ sphere p.1 p.2
        exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume p.1 p.2))
    filter_upwards [hoff] with x hx
    have hd : dist x p.1 ≠ p.2 := hx
    have hdist : ContinuousAt (fun q : Plane × ℝ => dist x q.1) p :=
      (continuous_const.dist continuous_fst).continuousAt
    rcases hd.lt_or_gt with h | h
    · filter_upwards [hdist.eventually_lt continuous_snd.continuousAt h] with q hq
      exact iff_of_true hq.le h.le
    · filter_upwards [continuous_snd.continuousAt.eventually_lt hdist h] with q hq
      exact iff_of_false (not_le.mpr hq) (not_le.mpr h)

set_option maxHeartbeats 1000000 in
/-- The same set of centers suffices for both colors of a fixed partition. -/
theorem all_centers_of_dense {C : Set Plane} (hC : Dense C) (A : Set Plane)
    (hA : ∀ c ∈ C, volume (A ∩ closedBall c 1) = volume (closedBall c 1) / 2) :
    ∀ c : Plane, volume (A ∩ closedBall c 1) = volume (closedBall c 1) / 2 := by
  have cp : Continuous (fun c : Plane => (c, (1 : ℝ))) := continuous_id.prodMk continuous_const
  have leftSide : Continuous fun c : Plane => volume (A ∩ closedBall c 1) :=
    (continuous_disk_area A).comp (f := fun c : Plane => (c, (1 : ℝ))) cp
  have disk : Continuous fun c : Plane => volume (closedBall c 1) := by
    simpa only [univ_inter, Function.comp_def] using (continuous_disk_area univ).comp (f := fun c : Plane => (c, (1 : ℝ))) cp
  have rightSide := (ENNReal.continuous_div_const 2 (by norm_num)).comp disk
  exact fun c => congrFun (Continuous.ext_on hC leftSide rightSide (fun _ hx => hA _ hx)) c

/-- Summably small successive changes produce almost-everywhere stabilization in a disk. -/
private theorem disk_limit (A : ℕ → Set Plane) (hA : ∀ n, MeasurableSet (A n))
    (D : Set Plane) (hD : MeasurableSet D) (hfin : volume D ≠ ∞)
    (W : ℕ → Set Plane) (sub : ∀ᶠ n in atTop, D ⊆ W n)
    (hsum : (∑' n, volume ((A n ∆ A (n+1)) ∩ W n)) ≠ ∞) :
    Tendsto (fun n => volume (A n ∩ D)) atTop (𝓝 (volume (liminf A atTop ∩ D))) := by
  apply tendsto_measure_of_ae_tendsto_indicator atTop ((MeasurableSet.measurableSet_liminf hA).inter hD)
    (fun n => (hA n).inter hD) hD hfin (Eventually.of_forall fun _ => inter_subset_right)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  by_cases hd : x ∈ D
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.and sub)
    have same : ∀ n ≥ N, (x ∈ A n ↔ x ∈ A N) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hstep : x ∉ A k ∆ A (k+1) := fun h => (hN k hk).1 ⟨h, (hN k hk).2 hd⟩
        rw [Set.mem_symmDiff] at hstep
        exact (show x ∈ A (k+1) ↔ x ∈ A k by tauto).trans ih
    have tail := eventually_atTop.mpr ⟨N, same⟩
    have limit : x ∈ liminf A atTop ↔ x ∈ A N := by
      rw [mem_liminf_iff_eventually_mem, eventually_congr tail, eventually_const]
    filter_upwards [tail] with n hn
    exact and_congr_left fun _ => hn.trans limit.symm
  · exact Eventually.of_forall fun _ => iff_of_false (fun h => hd h.2) (fun h => hd h.2)

-- The permitted menu at a level is independent of the horizon.
theorem branch (I : ℕ → Type) [∀ n, Finite (I n)]
    (R : ∀ n, I n → I (n+1) → Prop)
    (h : ∀ N : ℕ, ∃ a : ∀ n, I n, ∀ n ≤ N, R n (a n) (a (n+1))) :
    ∃ a : ∀ n, I n, ∀ n, R n (a n) (a (n+1)) := by
  classical
  let _ : ∀ n, TopologicalSpace (I n) := fun _ => ⊥
  have : ∀ n, DiscreteTopology (I n) := fun _ => ⟨rfl⟩
  let T (n : ℕ) := {a : ∀ j, I j | R n (a n) (a (n+1))}
  have closed (n : ℕ) : IsClosed (T n) := by
    let S := {p : I n × I (n+1) | R n p.1 p.2}
    exact (isClosed_discrete S).preimage
      ((continuous_apply n).prodMk (continuous_apply (n+1)))
  have finite (s : Finset ℕ) : (⋂ n ∈ s, T n).Nonempty := by
    obtain ⟨a,ha⟩ := h (s.sup id)
    exact ⟨a,mem_iInter₂.mpr fun n hn => ha n (Finset.le_sup (f := id) hn)⟩
  obtain ⟨a,ha⟩ := CompactSpace.iInter_nonempty closed finite
  exact ⟨a,mem_iInter.mp ha⟩

private theorem window {d : ℕ → Plane} {k n : ℕ} (h : k ≤ n) :
    closedBall (d k) 1 ⊆ ⋃ i : Fin (n+1), closedBall (d i.val) 1 :=
  subset_iUnion (fun i : Fin (n+1) => closedBall (d i.val) 1) ⟨k,Nat.lt_succ_of_le h⟩

-- Approximate any bounded measurable piece by a finite union from a given basis.
private theorem approx (U : ℕ → Set Plane) (hU : IsTopologicalBasis (range U))
    (S : Set Plane) (hs : MeasurableSet S) (hf : volume S ≠ ∞)
    (e : ℝ≥0∞) (he : e ≠ 0) :
    ∃ s : Finset ℕ, volume ((⋃ i ∈ s, U i) ∆ S) ≤ e + e := by
  classical
  obtain ⟨K,hKS,hK,hsmall⟩ := hs.exists_isCompact_sdiff_lt hf he
  obtain ⟨V,hSV,hV,_,hbig⟩ := hs.exists_isOpen_sdiff_lt hf he
  have cover : K ⊆ ⋃ i ∈ {i | U i ⊆ V}, U i := by
    intro x hx
    obtain ⟨_,⟨i,rfl⟩,hx',hi⟩ := hU.mem_nhds_iff.mp (hV.mem_nhds (hSV (hKS hx)))
    exact mem_iUnion₂.mpr ⟨i,hi,hx'⟩
  obtain ⟨b,hb,hfin,hcover⟩ := hK.elim_finite_subcover_image
    (fun i _ => hU.isOpen (mem_range_self i)) cover
  let W := ⋃ i ∈ hfin.toFinset, U i
  have sub : W ⊆ V := iUnion₂_subset fun i hi => hb (hfin.mem_toFinset.mp hi)
  have super : K ⊆ W := by simpa [W] using hcover
  have diff : W ∆ S ⊆ (V \ S) ∪ (S \ K) := by
    intro x hx
    rw [mem_symmDiff] at hx
    exact hx.elim (fun h => Or.inl ⟨sub h.1,h.2⟩)
      (fun h => Or.inr ⟨h.1,fun a => h.2 (super a)⟩)
  exact ⟨hfin.toFinset,(measure_mono diff).trans
    ((measure_union_le _ _).trans (add_le_add hbig.le hsmall.le))⟩

private theorem allowance : (∑' n : ℕ, (4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)^n) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  norm_num

-- Finite combinatorics on successive levels of any fixed countable basis.
def H1 : Prop :=
  ∀ (d : ℕ → Plane), DenseRange d → ∀ (U : ℕ → Set Plane),
    IsTopologicalBasis (range U) → ∃ b : ℕ → Finset ℕ,
    ∀ N : ℕ, ∃ a : ∀ n, ↥(b n).powerset, ∀ n ≤ N,
      let D := fun i => closedBall (d i) 1
      let W := ⋃ i : Fin (n+1), D i.val
      let M := fun j => ⋃ i ∈ (a j).val, U i
      let e := 4 * (2⁻¹ : ℝ≥0∞)^n
      (∀ k ≤ n, volume (M n ∩ D k) ≤ volume (D k) / 2 + e ∧
        volume (D k) / 2 ≤ volume (M n ∩ D k) + e) ∧
      volume ((M n ∆ M (n+1)) ∩ W) ≤ e

def H2 : Prop :=
  ∀ (I : ℕ → Type) [∀ n, Finite (I n)] (R : ∀ n, I n → I (n+1) → Prop),
    (∀ N : ℕ, ∃ a : ∀ n, I n, ∀ n ≤ N, R n (a n) (a (n+1))) →
      ∃ a : ∀ n, I n, ∀ n, R n (a n) (a (n+1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_219860.main := by
  intro finite glue
  let d := denseSeq Plane
  have hd : DenseRange d := denseRange_denseSeq Plane
  obtain ⟨U,hU⟩ := exists_seq_basis Plane
  obtain ⟨b,hb⟩ := finite d hd U hU
  let I := fun n => ↥(b n).powerset
  let D := fun i => closedBall (d i) 1
  let W := fun n => ⋃ i : Fin (n+1), D i.val
  let P (n : ℕ) (s : I n) := ⋃ i ∈ s.val, U i
  let e := fun n : ℕ => 4 * (2⁻¹ : ℝ≥0∞)^n
  let R := fun n (s : I n) (t : I (n+1)) =>
    (∀ k ≤ n, volume (P n s ∩ D k) ≤ volume (D k) / 2 + e n ∧
        volume (D k) / 2 ≤ volume (P n s ∩ D k) + e n) ∧
        volume ((P n s ∆ P (n+1) t) ∩ W n) ≤ e n
  obtain ⟨a,ha⟩ := glue I R hb
  let A := fun n => P n (a n)
  have hA (n) : MeasurableSet (A n) :=
    (isOpen_biUnion (fun i _ => hU.isOpen (mem_range_self i))).measurableSet
  let S := liminf A atTop
  have hS : MeasurableSet S := MeasurableSet.measurableSet_liminf hA
  have sum : (∑' n, volume ((A n ∆ A (n+1)) ∩ W n)) ≠ ∞ :=
    ne_top_of_le_ne_top allowance (ENNReal.tsum_le_tsum (fun n => (ha n).2))
  have bal : ∀ c : Plane, volume (S ∩ closedBall c 1) = volume (closedBall c 1) / 2 := by
    apply all_centers_of_dense hd
    rintro _ ⟨k,rfl⟩
    have lim := disk_limit A hA (D k) isClosed_closedBall.measurableSet
      (measure_closedBall_lt_top ..).ne W (eventually_atTop.mpr ⟨k,fun n h => window h⟩) sum
    have he : Tendsto e atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top allowance
    have lim' : Tendsto (fun n => volume (A n ∩ D k) + e n) atTop
        (𝓝 (volume (S ∩ D k))) := by simpa [S] using lim.add he
    have hc : Tendsto (fun n => volume (D k) / 2 + e n) atTop
        (𝓝 (volume (D k) / 2)) := by
      simpa using (tendsto_const_nhds (x := volume (D k) / 2) (f := atTop)).add he
    exact le_antisymm
      (le_of_tendsto_of_tendsto lim hc (eventually_atTop.mpr ⟨k,fun n h => ((ha n).1 k h).1⟩))
      (le_of_tendsto_of_tendsto tendsto_const_nhds lim'
        (eventually_atTop.mpr ⟨k,fun n h => ((ha n).1 k h).2⟩))
  refine ⟨S, Sᶜ, hS.nullMeasurableSet, hS.compl.nullMeasurableSet, disjoint_compl_right,
    union_compl_self S, fun c => ⟨bal c, ?_⟩⟩
  have eq : Sᶜ ∩ closedBall c 1 = closedBall c 1 \ (S ∩ closedBall c 1) := by ext; grind
  rw [eq,measure_sdiff inter_subset_right (hS.inter isClosed_closedBall.measurableSet).nullMeasurableSet
    (measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top ..).ne), bal,
    ENNReal.sub_half (measure_closedBall_lt_top ..).ne]

set_option maxHeartbeats 1200000 in
theorem criterion_iff : H1 ↔ (type_of% @OMA.S_mo_219860.main) := by
  classical
  refine ⟨fun h => main h branch, ?_⟩
  rintro ⟨A,_,hm,_,_,_,h⟩ d _ U hU
  obtain ⟨S,hS,he⟩ := hm
  let D := fun k => closedBall (d k) 1
  have bal (k : ℕ) : volume (S ∩ D k) = volume (D k) / 2 :=
    (measure_congr (ae_eq_set_inter he.symm (ae_eq_refl _))).trans (h (d k)).1
  let W := fun n => ⋃ i : Fin (n+1), D i.val
  let e := fun n : ℕ => (2⁻¹ : ℝ≥0∞)^n
  have small (n : ℕ) : ∃ b : Finset ℕ,
      volume ((⋃ i ∈ b, U i) ∆ (S ∩ W n)) ≤ e n + e n := by
    have hW : IsCompact (W n) := isCompact_iUnion fun _ => isCompact_closedBall _ _
    exact approx U hU _ (hS.inter hW.isClosed.measurableSet)
      (measure_ne_top_of_subset inter_subset_right hW.measure_ne_top) (e n) (by
        exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)))
  choose b hb using small
  let M := fun n => ⋃ i ∈ b n, U i
  let E := fun n => M n ∆ (S ∩ W n)
  have low (n : ℕ) : volume (E n) ≤ e n + e n := hb n
  have cmp (n : ℕ) : e (n+1) ≤ e n := by
    dsimp [e]
    rw [pow_succ]
    nth_rw 2 [← mul_one ((2⁻¹ : ℝ≥0∞) ^ n)]
    exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr (by norm_num)) bot_le
  have four (n : ℕ) : e n + e n + (e n + e n) = 4 * e n := by ring
  have two (n : ℕ) : volume (E n) ≤ 4 * e n :=
    (low n).trans ((le_add_self).trans_eq (four n))
  refine ⟨b, fun N => ⟨fun n => ⟨b n,Finset.mem_powerset.mpr le_rfl⟩, ?_⟩⟩
  intro n _
  constructor
  · intro k hk
    change volume (M n ∩ D k) ≤ volume (D k) / 2 + 4 * e n ∧
      volume (D k) / 2 ≤ volume (M n ∩ D k) + 4 * e n
    rw [← bal k]
    have sub : D k ⊆ W n := window hk
    have lr : M n ∩ D k ⊆ (S ∩ D k) ∪ E n := by
      rintro x ⟨hx,hd⟩
      by_cases hs : x ∈ S
      · exact Or.inl ⟨hs,hd⟩
      · exact Or.inr (mem_symmDiff.mpr (Or.inl ⟨hx,fun h => hs h.1⟩))
    have rl : S ∩ D k ⊆ (M n ∩ D k) ∪ E n := by
      rintro x ⟨hx,hd⟩
      by_cases hm : x ∈ M n
      · exact Or.inl ⟨hm,hd⟩
      · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨⟨hx,sub hd⟩,hm⟩))
    exact ⟨(measure_mono lr).trans ((measure_union_le _ _).trans (add_le_add le_rfl (two n))),
      (measure_mono rl).trans ((measure_union_le _ _).trans (add_le_add le_rfl (two n)))⟩
  · have sub : W n ⊆ W (n+1) := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact window (d := d) (show i.val ≤ n+1 by omega) hi
    have diff : (M n ∆ M (n+1)) ∩ W n ⊆ E n ∪ E (n+1) := by
      rintro x ⟨hx,hxW⟩
      have hxW' := sub hxW
      simp only [E,mem_union,mem_symmDiff,mem_inter_iff,hxW,hxW',and_true] at hx ⊢
      tauto
    exact (measure_mono diff).trans ((measure_union_le _ _).trans
      ((add_le_add (low n) ((low (n+1)).trans (add_le_add (cmp n) (cmp n)))).trans_eq (four n)))

end OMA.R_mo_219860_R2
