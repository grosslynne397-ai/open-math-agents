import OMAReductions.R_mo_491880_R2_H2_R1_H2_R1

-- Step mo-491880.R2.H2.R1.H2.R1.H3 of the reduction by @bigdegenenergy
-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/491880

open Set MeasureTheory

/-- A vertically partial graph is recovered by testing all rational strips.
A single hit gives a witness, and uniqueness lets every other strip test
constrain that same witness. -/
private theorem borel_of_strip_hits (B : Set (ℝ × ℝ))
    (hvert : ∀ x : ℝ, {y : ℝ | (x, y) ∈ B}.Subsingleton)
    (hits : ∀ a b : ℚ, MeasurableSet
      {x : ℝ | ∃ y : ℝ, (x, y) ∈ B ∧ y ∈ Ioo (a : ℝ) (b : ℝ)}) :
    MeasurableSet B := by
  let S (a b : ℚ) := {x : ℝ | ∃ y : ℝ, (x, y) ∈ B ∧ y ∈ Ioo (a : ℝ) (b : ℝ)}
  have h : B = ⋂ a : ℚ, ⋂ b : ℚ,
      {p : ℝ × ℝ | p.2 ∈ Ioo (a : ℝ) (b : ℝ) → p.1 ∈ S a b} := by
    ext ⟨x, y⟩
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · exact fun hxy _ _ hy => ⟨y, hxy, hy⟩
    · intro hall
      obtain ⟨a, _, ha⟩ := exists_rat_btwn (show y - 1 < y by linarith)
      obtain ⟨b, hb, _⟩ := exists_rat_btwn (show y < y + 1 by linarith)
      obtain ⟨z, hz, _⟩ := hall a b ⟨ha, hb⟩
      have hz' (c d : ℚ) (hc : (c : ℝ) < y) (hd : y < (d : ℝ)) :
          z ∈ Ioo (c : ℝ) (d : ℝ) := by
        obtain ⟨w, hw, hw'⟩ := hall c d ⟨hc, hd⟩
        exact (hvert x hz hw).symm ▸ hw'
      rcases lt_trichotomy z y with hl | he | hg
      · obtain ⟨c, hzc, hcy⟩ := exists_rat_btwn hl
        exact (hzc.not_gt (hz' c b hcy hb).1).elim
      · exact he ▸ hz
      · obtain ⟨d, hyd, hdz⟩ := exists_rat_btwn hg
        exact (hdz.not_gt (hz' a d ha hyd).2).elim
  rw [h]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  exact (measurableSet_Ioo.preimage measurable_snd).himp ((hits a b).preimage measurable_fst)

theorem OMA.solution : OMA.R_mo_491880_R2_H2_R1_H2_R1.H3 := by
  intro A hA htest
  let u : ℝ → ℝ := fun x => (1 + Real.exp x)⁻¹
  have hu : MeasurableEmbedding u := by
    apply Measurable.measurableEmbedding (by unfold u; fun_prop)
    intro x y h
    exact Real.exp_injective (add_left_cancel (inv_injective h))
  have huI (x : ℝ) : u x ∈ Ioo (0 : ℝ) 1 := by
    unfold u
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (Real.exp_pos x))⟩
  let v := u ∘ embeddingReal (ℝ × ℝ)
  have hv : MeasurableEmbedding v := hu.comp (measurableEmbedding_embeddingReal _)
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (u p.1, v p)
  let B := F '' A
  have hV (t : ℝ) : {w : ℝ | (t, w) ∈ B}.Subsingleton := by
    rintro s ⟨⟨x,y⟩, hxy, he⟩ t' ⟨⟨x',y'⟩, hxy', he'⟩
    have heq : x = x' := hu.injective
      ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
    subst x'
    have heq' : y = y' := hA x hxy hxy'
    subst y'
    exact congrArg Prod.snd (he.symm.trans he')
  refine ⟨B, ?_, hV, ?_, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact ⟨huI p.1, huI (embeddingReal _ p)⟩
  · rintro w s ⟨p, _, he⟩ t ⟨q, _, he'⟩
    have hpq : p = q := hv.injective
      ((congrArg Prod.snd he).trans (congrArg Prod.snd he').symm)
    subst q
    exact congrArg Prod.fst (he.symm.trans he')
  · intro g hg
    -- Decode a candidate graph value, then verify the code to reject
    -- points outside the range and points with the wrong first coordinate.
    let f : ℝ → ℝ := fun x => (hv.invFun (g (u x))).2
    have hf : Measurable f := (hv.measurable_invFun.comp (hg.comp hu.measurable)).snd
    have e : {t : ℝ | (t, g t) ∈ B} =
        u '' ({x : ℝ | (x, f x) ∈ A} ∩ {x | v (x, f x) = g (u x)}) := by
      ext t
      constructor
      · rintro ⟨⟨x,y⟩, hxy, he⟩
        have hxt : u x = t := congrArg Prod.fst he
        subst t
        have hvy : v (x,y) = g (u x) := congrArg Prod.snd he
        have hfx : f x = y := by
          unfold f
          rw [← hvy, hv.leftInverse_invFun (x,y)]
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · change (x, f x) ∈ A
          rwa [hfx]
        · change v (x, f x) = g (u x)
          rwa [hfx]
      · rintro ⟨x, ⟨hx, he⟩, rfl⟩
        exact ⟨(x, f x), hx, Prod.ext rfl he⟩
    rw [e]
    exact hu.measurableSet_image' ((htest f hf).inter
      (measurableSet_eq_fun (hv.measurable.comp (measurable_id.prodMk hf)) (hg.comp hu.measurable)))
  · intro hits
    have hF : Function.Injective F :=
      fun _ _ h => hv.injective (congrArg Prod.snd h)
    have hm : Measurable F := (hu.measurable.comp measurable_fst).prodMk hv.measurable
    exact (hm.measurableEmbedding hF).measurableSet_image.mp (borel_of_strip_hits B hV hits)
