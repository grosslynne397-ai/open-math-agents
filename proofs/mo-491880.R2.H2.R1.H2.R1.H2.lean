import OMAReductions.R_mo_491880_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy for the reduction and its rational endpoint strategy.
-- Source: https://mathoverflow.net/questions/491880

open Set MeasureTheory

namespace EndpointRecovery

lemma straddle {S : Set ℝ} {y : ℝ} (hy : y ∈ interior S) :
    ∃ a b : ℚ, (a : ℝ) ∈ S ∧ (b : ℝ) ∈ S ∧ (a : ℝ) < y ∧ y < (b : ℝ) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨a, hla, hay⟩ := exists_rat_btwn hl
  obtain ⟨b, hyb, hbu⟩ := exists_rat_btwn hu
  exact ⟨a, b, hs ⟨hla, hay.trans hu⟩, hs ⟨hl.trans hyb, hbu⟩, hay, hyb⟩

lemma between {S : Set ℝ} (hS : Convex ℝ S) {a b y : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hay : a < y) (hyb : y < b) : y ∈ interior S := by
  have hsub : Ioo a b ⊆ S := fun _ h => hS.ordConnected.out ha hb ⟨h.1.le, h.2.le⟩
  exact interior_maximal hsub isOpen_Ioo ⟨hay, hyb⟩

end EndpointRecovery

open EndpointRecovery in
theorem OMA.solution : OMA.R_mo_491880_R2_H2_R1_H2_R1.H2 := by
  classical
  intro A convexA graph
  let S (x : ℝ) := {y : ℝ | (x,y) ∈ A}
  have slice (q : ℚ) : MeasurableSet {x : ℝ | (q : ℝ) ∈ S x} :=
    graph (fun _ => (q : ℝ)) measurable_const
  let L (q : ℚ) (x : ℝ) : EReal := if (q : ℝ) ∈ S x then ((q : ℝ) : EReal) else ⊤
  let U (q : ℚ) (x : ℝ) : EReal := if (q : ℝ) ∈ S x then ((q : ℝ) : EReal) else ⊥
  let lo (x : ℝ) := ⨅ q : ℚ, L q x
  let hi (x : ℝ) := ⨆ q : ℚ, U q x
  have ml : Measurable lo := Measurable.iInf (f := L)
    (fun q => Measurable.ite (slice q) measurable_const measurable_const)
  have mu : Measurable hi := Measurable.iSup (f := U)
    (fun q => Measurable.ite (slice q) measurable_const measurable_const)
  have lower {x : ℝ} (q : ℚ) (hq : (q : ℝ) ∈ S x) : lo x ≤ ((q : ℝ) : EReal) :=
    iInf_le_of_le q (by simp [L, hq])
  have upper {x : ℝ} (q : ℚ) (hq : (q : ℝ) ∈ S x) : ((q : ℝ) : EReal) ≤ hi x :=
    le_iSup_of_le q (by simp [U, hq])
  let E (f : ℝ → EReal) := {p : ℝ × ℝ | (p.2 : EReal) = f p.1 ∧ (p.1, (f p.1).toReal) ∈ A}
  have me (f : ℝ → EReal) (hf : Measurable f) : MeasurableSet (E f) :=
    (measurableSet_eq_fun (measurable_coe_real_ereal.comp measurable_snd)
      (hf.comp measurable_fst)).inter ((graph _ hf.ereal_toReal).preimage measurable_fst)
  have eq : {p : ℝ × ℝ | p ∈ A ∧ (interior (S p.1)).Nonempty ∧ p.2 ∉ interior (S p.1)}
      = {p : ℝ × ℝ | lo p.1 < hi p.1} ∩ (E lo ∪ E hi) := by
    ext ⟨x,y⟩
    change (y ∈ S x ∧ (interior (S x)).Nonempty ∧ y ∉ interior (S x)) ↔
      lo x < hi x ∧ (((y : EReal) = lo x ∧ (lo x).toReal ∈ S x) ∨
        ((y : EReal) = hi x ∧ (hi x).toReal ∈ S x))
    constructor
    · rintro ⟨hy, ⟨z,hz⟩, hn⟩
      obtain ⟨a,b,ha,hb,haz,hzb⟩ := straddle hz
      refine ⟨(lower a ha).trans_lt ((EReal.coe_lt_coe_iff.mpr (haz.trans hzb)).trans_le
        (upper b hb)), ?_⟩
      rcases le_total y z with h | h
      · have hyb := h.trans_lt hzb
        have he : (y : EReal) = lo x := by
          apply le_antisymm
          · apply le_iInf
            intro q
            dsimp [L]
            split
            · rename_i hq
              exact EReal.coe_le_coe_iff.mpr
                (le_of_not_gt fun hqy => hn (between (convexA x) hq hb hqy hyb))
            · exact le_top
          · by_contra! hlt
            obtain ⟨t,hyt,ht⟩ := EReal.exists_between_coe_real hlt
            obtain ⟨q,hyq,hq⟩ := exists_rat_btwn (lt_min (EReal.coe_lt_coe_iff.mp hyt) hyb)
            have hqS := (convexA x).ordConnected.out hy hb ⟨hyq.le, (lt_min_iff.mp hq).2.le⟩
            exact (lower q hqS).not_gt ((EReal.coe_lt_coe_iff.mpr (lt_min_iff.mp hq).1).trans ht)
        exact Or.inl ⟨he, by rw [← he, EReal.toReal_coe]; exact hy⟩
      · have hay := haz.trans_le h
        have he : (y : EReal) = hi x := by
          apply le_antisymm
          · by_contra! hlt
            obtain ⟨t,ht,hty⟩ := EReal.exists_between_coe_real hlt
            obtain ⟨q,hq,hqy⟩ := exists_rat_btwn (max_lt (EReal.coe_lt_coe_iff.mp hty) hay)
            have hqS := (convexA x).ordConnected.out ha hy ⟨(max_lt_iff.mp hq).2.le, hqy.le⟩
            exact (upper q hqS).not_gt (ht.trans (EReal.coe_lt_coe_iff.mpr (max_lt_iff.mp hq).1))
          · apply iSup_le
            intro q
            dsimp [U]
            split
            · rename_i hq
              exact EReal.coe_le_coe_iff.mpr
                (le_of_not_gt fun hyq => hn (between (convexA x) ha hq hay hyq))
            · exact bot_le
        exact Or.inr ⟨he, by rw [← he, EReal.toReal_coe]; exact hy⟩
    · rintro ⟨hlt, ⟨he,hy⟩ | ⟨he,hy⟩⟩
      · rw [← he, EReal.toReal_coe] at hy
        rw [← he] at hlt
        obtain ⟨q,hq⟩ := lt_iSup_iff.mp hlt
        dsimp [U] at hq
        split at hq
        · rename_i hqS
          obtain ⟨z,hyz,hzq⟩ := exists_between (EReal.coe_lt_coe_iff.mp hq)
          refine ⟨hy, ⟨z, between (convexA x) hy hqS hyz hzq⟩, fun hh => ?_⟩
          obtain ⟨a,_,ha,_,hay,_⟩ := straddle hh
          exact (lower a ha).not_gt ((EReal.coe_lt_coe_iff.mpr hay).trans_eq he)
        · exact absurd hq (not_lt_of_ge bot_le)
      · rw [← he, EReal.toReal_coe] at hy
        rw [← he] at hlt
        obtain ⟨q,hq⟩ := iInf_lt_iff.mp hlt
        dsimp [L] at hq
        split at hq
        · rename_i hqS
          obtain ⟨z,hqz,hzy⟩ := exists_between (EReal.coe_lt_coe_iff.mp hq)
          refine ⟨hy, ⟨z, between (convexA x) hqS hy hqz hzy⟩, fun hh => ?_⟩
          obtain ⟨_,b,_,hb,_,hyb⟩ := straddle hh
          exact (upper b hb).not_gt (he.symm.trans_lt (EReal.coe_lt_coe_iff.mpr hyb))
        · exact absurd hq (not_lt_of_ge le_top)
  rw [show {p : ℝ × ℝ | p ∈ A ∧ (interior {y : ℝ | (p.1,y) ∈ A}).Nonempty ∧
    p.2 ∉ interior {y : ℝ | (p.1,y) ∈ A}} = _ from eq]
  exact (measurableSet_lt (ml.comp measurable_fst) (mu.comp measurable_fst)).inter
    ((me lo ml).union (me hi mu))
