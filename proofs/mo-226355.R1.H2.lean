import OMAReductions.R_mo_226355_R1

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/226355

/-!
To lift the quotient measure, take the supremum in the lattice of
measures of those bounded by the mass of the image on every Borel set.
On a compact injective chart the ordinary pullback both attains this
bound and dominates every restricted measure in the family.
Translation preserves the family, so the lift is left invariant.
No normality, second countability or choice of global section is needed.
-/

open MeasureTheory Measure OMA.S_mo_226355
open scoped ENNReal Topology

private lemma chart_mass {G Q : Type} [TopologicalSpace G] [TopologicalSpace Q]
    [T2Space G] [T2Space Q] [MeasurableSpace G] [MeasurableSpace Q]
    [BorelSpace G] [BorelSpace Q] (π : G → Q) (hc : Continuous π) (ν : Measure Q)
    {C : Set G} (hC : IsCompact C) (inj : Set.InjOn π C) :
    (sSup {ρ : Measure G | ∀ S, MeasurableSet S → ρ S ≤ ν (π '' S)}) C =
      ν (π '' C) := by
  let D := {ρ : Measure G | ∀ S, MeasurableSet S → ρ S ≤ ν (π '' S)}
  let M := sSup D
  let f : C → Q := π ∘ Subtype.val
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have emb : MeasurableEmbedding f :=
    ((hc.comp continuous_subtype_val).isClosedEmbedding
      (fun a b h => Subtype.ext (inj a.property b.property h))).measurableEmbedding
  let m := (ν.comap f).map (Subtype.val : C → G)
  have formula (S : Set G) (hs : MeasurableSet S) : m S = ν (π '' (S ∩ C)) := by
    unfold m
    rw [map_apply measurable_subtype_coe hs, emb.comap_apply]
    unfold f
    rw [Set.image_comp, Subtype.image_preimage_coe, Set.inter_comm]
  have cm := hC.measurableSet
  have eq : m C = ν (π '' C) := by rw [formula C cm, Set.inter_self]
  have lower : m ≤ M := le_sSup (show m ∈ D from fun S hs => by
    rw [formula S hs]; exact measure_mono (Set.image_mono Set.inter_subset_left))
  have upper : M ≤ m + M.restrict Cᶜ := by
    apply sSup_le
    intro ρ hρ
    have rest : ρ.restrict C ≤ m := Measure.le_iff.mpr fun S hs => by
      rw [restrict_apply hs, formula S hs]
      exact hρ _ (hs.inter cm)
    have rest' := restrict_mono_measure (show ρ ≤ M from le_sSup hρ) Cᶜ
    exact (restrict_add_restrict_compl cm (μ := ρ)).symm.le.trans (add_le_add rest rest')
  rw [← eq]
  apply le_antisymm _ (Measure.le_iff'.mp lower C)
  have bound := Measure.le_iff'.mp upper C
  simpa only [Measure.add_apply, restrict_apply cm, Set.inter_compl_self,
    measure_empty, add_zero] using bound

private lemma lift_invariant {G Q : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Q] [MulAction G Q] (π : G → Q)
    (eq : ∀ a x, π (a * x) = a • π x)
    (ν : Measure Q) [SMulInvariantMeasure G Q ν] :
    (sSup {ρ : Measure G | ∀ S, MeasurableSet S → ρ S ≤ ν (π '' S)}).IsMulLeftInvariant := by
  let D := {ρ : Measure G | ∀ S, MeasurableSet S → ρ S ≤ ν (π '' S)}
  let M := sSup D
  have meas (a : G) : Measurable fun x : G => a*x := (continuous_const.mul continuous_id).measurable
  have tr (ρ : Measure G) (hρ : ρ ∈ D) (a : G) : ρ.map (a * ·) ∈ D := by
    intro S hs
    rw [map_apply (meas a) hs]
    refine (hρ _ ((meas a) hs)).trans (le_trans ?_ (measure_preimage_smul_le ν a (π '' S)))
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨a*x,hx,eq a x⟩
  have low (a : G) : M ≤ M.map (a * ·) := by
    refine sSup_le fun ρ hρ => Measure.le_iff.mpr fun S hs => ?_
    rw [map_apply (meas a) hs]
    have le : ρ.map (a⁻¹ * ·) ≤ M := le_sSup (tr ρ hρ _)
    have b := Measure.le_iff.mp le _ ((meas a) hs)
    rw [map_apply (meas a⁻¹) ((meas a) hs), Set.preimage_preimage] at b
    simpa [Function.comp_def] using b
  constructor
  intro a
  refine le_antisymm (Measure.le_iff.mpr fun S hs => ?_) (low a)
  rw [map_apply (meas a) hs]
  have b := Measure.le_iff.mp (low a⁻¹) _ ((meas a) hs)
  rw [map_apply (meas a⁻¹) ((meas a) hs), Set.preimage_preimage] at b
  simpa [Function.comp_def] using b

private lemma compact_chart {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Λ : Subgroup G) [DiscreteTopology Λ] (x : G) :
    ∃ C ∈ 𝓝 x, IsCompact C ∧ Set.InjOn (fun y : G => (y : G ⧸ Λ)) C := by
  obtain ⟨U,hU,eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Λ))
  have hu : (1:G) ∈ U := by
    change (1:Λ) ∈ Subtype.val ⁻¹' U
    rw [eq]; simp
  have e : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp
    ((hU.preimage e).mem_nhds (show (x,x) ∈ _ from by simpa using hu))
  obtain ⟨C,⟨hc,hk⟩,sub⟩ := (compact_basis_nhds x).mem_iff.mp (Filter.inter_mem hV hW)
  refine ⟨C,hc,hk,?_⟩
  intro y hy z hz ep
  have hz' : y⁻¹*z ∈ Λ := QuotientGroup.eq.mp ep
  have hit : (⟨y⁻¹*z,hz'⟩ : Λ) ∈ Subtype.val ⁻¹' U :=
    h (show (y,z) ∈ V ×ˢ W from ⟨(sub hy).1,(sub hz).2⟩)
  rw [eq, Set.mem_singleton_iff] at hit
  exact inv_mul_eq_one.mp (congrArg Subtype.val hit)

theorem OMA.solution : OMA.R_mo_226355_R1.H2 := by
  intro G _ _ _ _ _ _ _ μ hμ Λ hΛ
  let : MeasurableSpace (G ⧸ Λ) := borel _
  let : BorelSpace (G ⧸ Λ) := ⟨rfl⟩
  let : DiscreteTopology Λ := hΛ.1
  let : IsClosed (Λ : Set G) := hΛ.2.1
  intro ν hprob _ hinv
  let π : G → G ⧸ Λ := fun x => x
  let M := sSup {ρ : Measure G | ∀ S, MeasurableSet S → ρ S ≤ ν (π '' S)}
  have cont : Continuous π := QuotientGroup.continuous_mk
  have : M.IsMulLeftInvariant := lift_invariant π (fun _ _ => rfl) ν
  have : IsLocallyFiniteMeasure M := by
    constructor
    intro x
    obtain ⟨C,hc,hk,hi⟩ := compact_chart Λ x
    exact ⟨C,hc,(chart_mass π cont ν hk hi).trans_lt (measure_lt_top ν _)⟩
  refine ⟨↑(M.haarScalarFactor μ),?_⟩
  intro C hC hi
  rw [← chart_mass π cont ν hC hi]
  simpa only [ENNReal.smul_def, smul_eq_mul] using
    measure_isMulInvariant_eq_smul_of_isCompact_closure M μ hC.closure
