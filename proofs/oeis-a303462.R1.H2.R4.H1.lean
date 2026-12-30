import OMAReductions.R_oeis_a303462_R1_H2_R4

-- Credit: @grosslynne397-ai
-- Source: https://oeis.org/A303462
-- The private greedy-sequence infrastructure through earlier is
-- from @Magicalliuning (Liuning Peng, with Gemini 4 Neon), reduction #407082,
-- adapting @Ho2ru's notes #2662934, #2662943, #2662947 and #2662958.
-- Source: reductions/oeis-a303462.R1.H2.R2.H2.R3.lean

-- The word_concat lemma is from @ordinarybob's guarded truncation proof.
-- Source: proofs/oeis-a303462.R1.H2.R2.H2.R1.H2.lean

namespace DecimalPrefix
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

private def word (m : ℕ) := (Nat.digits 10 m).reverse
private def tape (l : List ℕ) := (l.map word).flatten
private def next (s : List ℕ) :=
  if 0 < s.length ∧ s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1
private def Basic (l : List ℕ) := l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l)
private def Good (l : List ℕ) := Basic l ∧ next (tape l) ≠ 0
private def Fits (s : List ℕ) (m : ℕ) : Prop :=
  SelfSimilar (s ++ word m) ∧ next (s ++ word m) ≠ 0
private def Fresh (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ Fits (tape l) m

private lemma tape_add (l r : List ℕ) : tape (l ++ r) = tape l ++ tape r := by
  simp [tape]

private lemma tape_single (m : ℕ) : tape [m] = word m := by
  simp [tape]

private lemma tape_mem {l : List ℕ} {x : ℕ} (h : x ∈ tape l) : x < 10 := by
  obtain ⟨u, hu, hx⟩ := List.mem_flatten.mp h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)

private lemma size {l : List ℕ} {m : ℕ} (h : m ∈ l) : (word m).length ≤ (tape l).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  simp [tape]; omega

private lemma lead {n : ℕ} (h : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have he : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hne : word n ≠ [] := by simpa [word] using he
  rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 h.ne'

private lemma headsize {n : ℕ} (h : 0 < n) : 0 < (word n).length := by
  exact List.length_pos_iff.mpr (by simpa [word] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr h.ne')

private lemma encode {d : ℕ} {r : List ℕ} (h : d ≠ 0) (hd : ∀ c ∈ d :: r, c < 10) :
    ∃ n, 0 < n ∧ word n = d :: r := by
  let n := Nat.ofDigits 10 (d :: r).reverse
  have he : word n = d :: r := by
    unfold word n
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => hd x (List.mem_reverse.mp hx))
      (by intro hv; rw [List.getLast_reverse]; exact h), List.reverse_reverse]
  exact ⟨n, Nat.pos_of_ne_zero (fun z => by rw [z] at he; simp [word] at he), he⟩

private lemma next_lt {s : List ℕ} (h : ∀ d ∈ s, d < 10) : next s < 10 := by
  unfold next
  split
  · have hi : s.length / 2 < s.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · decide

private lemma fill_one {s : List ℕ} (h : SelfSimilar s) : SelfSimilar (s ++ [next s]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hl : 2 * i < s.length
  · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hl
  by_cases hz : i = 0
  · simp [hz]
  have e : 2 * i = s.length := by omega
  rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    List.getD_append _ _ _ _ (show i < s.length by omega)]
  unfold next
  rw [if_pos (by omega), show s.length / 2 = i by omega]

private lemma fill_more (k : ℕ) {s : List ℕ} (h : SelfSimilar s) (d : ∀ x ∈ s, x < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ x ∈ r, x < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero => exact ⟨[], rfl, by simp, by simpa using h⟩
  | succ k ih =>
    have hd := next_lt d
    obtain ⟨r, hl, hr, hs⟩ := ih (fill_one h) (by simpa [or_imp, forall_and] using And.intro d hd)
    exact ⟨next s :: r, by simp [hl], by simpa using And.intro hd hr, by simpa using hs⟩

private lemma grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r, hl, hr, hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp, forall_and] using And.intro d hd)
  obtain ⟨m, hm, hw⟩ := encode (r := r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw, s, tape_add, tape_single]
  refine ⟨m, ⟨?_, ?_, by rw [H]; exact hs⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨h.1.1, by simp, ?_⟩
    intro x hx y hy he
    have e : y = m := by simpa using hy
    have hm' : m ∈ l := by rwa [← e, ← he]
    have le := size hm'
    rw [hw, List.length_cons, hl] at le
    exact Nat.not_succ_le_self _ le
  · simpa [or_imp, forall_and] using And.intro h.1.2.1 hm
  · rw [H]
    have hj : ((s ++ [next s]) ++ r).length = 2 * s.length + 1 := by simp [hl]; omega
    rw [next, if_neg (by rw [hj]; omega)]
    decide

private def seg (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

private lemma seglen (f : ℕ → ℕ) (n : ℕ) : (seg f n).length = n := by simp [seg]

private lemma atSeg (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) : (seg f n).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (show i < (seg f n).length by rw [seglen]; exact hi)]
  simp [seg]

private lemma str_eq (f : ℕ → ℕ) (n : ℕ) : digitStr f n = tape (seg f n) := by
  simp [digitStr, tape, seg, word, Function.comp_def]

private lemma fixed_seg {l : List ℕ} {f : ℕ → ℕ} (h : ∀ i < l.length, f i = l.getD i 0) :
    seg f l.length = l := by
  apply List.ext_getElem (seglen f l.length)
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, atSeg _ h2, h i h2]

private lemma basic_prefix {u v : List ℕ} (p : u <+: v) (h : Basic v) : Basic u := by
  refine ⟨p.nodup h.1, fun x hx => h.2.1 x (p.subset hx), ?_⟩
  obtain ⟨w, rfl⟩ := p
  intro i hi
  have e := h.2.2 i (by rw [tape_add, List.length_append]; omega)
  rw [tape_add, List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < (tape u).length by omega)] at e
  exact e

private lemma basic_seg {f : ℕ → ℕ} (h : Valid f) (k : ℕ) : Basic (seg f k) := by
  refine ⟨List.nodup_range.map h.1, ?_, by rw [← str_eq]; exact h.2.2 k⟩
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact h.2.1 i

private lemma needs {l : List ℕ} (h : Extendable l) : Good l := by
  obtain ⟨f, hf, hl⟩ := h
  have ha := basic_seg hf l.length
  rw [fixed_seg hl] at ha
  refine ⟨ha, ?_⟩
  let n := f l.length
  have hn := hf.2.1 l.length
  have w : SelfSimilar (tape l ++ word n) := by
    have z := (basic_seg hf (l.length + 1)).2.2
    rw [show seg f (l.length + 1) = seg f l.length ++ [n] by simp [seg, List.range_succ, n],
      fixed_seg hl, tape_add, tape_single] at z
    exact z
  unfold next
  split
  · rename_i h'
    have e : 2 * ((tape l).length / 2) = (tape l).length := by omega
    have he := w ((tape l).length / 2) (by
      rw [List.length_append, e]
      exact Nat.lt_add_of_pos_right (headsize hn))
    rw [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_append _ _ _ _ (show (tape l).length / 2 < (tape l).length by omega)] at he
    exact he ▸ lead hn
  · decide

private noncomputable def growAt (l : {l // Good l}) : {l // Good l} :=
  ⟨l.val ++ [(grow l.property).choose], (grow l.property).choose_spec⟩

private lemma ext_iff (l : List ℕ) : Extendable l ↔ Good l := by
  refine ⟨needs, fun h => ?_⟩
  let L (n : ℕ) := (growAt^[n] ⟨l, h⟩).val
  have st (n : ℕ) : L (n + 1) = L n ++ [(grow (growAt^[n] ⟨l, h⟩).property).choose] := by
    simp only [L, Function.iterate_succ_apply', growAt]
  have lg (n : ℕ) : (L n).length = l.length + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st, List.length_append, List.length_singleton, ih, Nat.add_assoc]
  have pre {n m : ℕ} (e : n ≤ m) : L n <+: L m := by
    induction m, e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih => rw [st]; exact ih.trans (List.prefix_append _ _)
  let f (i : ℕ) := (L (i + 1)).getD i 0
  have matchL (i n : ℕ) (hi : i < (L n).length) : f i = (L n).getD i 0 := by
    have mono {x y : ℕ} (hu : i < (L x).length) (xy : x ≤ y) :
        (L x).getD i 0 = (L y).getD i 0 := by
      obtain ⟨w, hw⟩ := pre xy
      rw [← hw, List.getD_append _ _ _ _ hu]
    unfold f
    rcases le_total (i + 1) n with e | e
    · exact mono (by rw [lg]; omega) e
    · exact (mono hi e).symm
  have all (n : ℕ) : Basic (seg f n) := by
    have g : Good (L n) := (growAt^[n] ⟨l, h⟩).property
    apply basic_prefix _ g.1
    conv_rhs => rw [← fixed_seg (f := f) (l := L n) (fun i hi => matchL i n hi)]
    have r : ∀ m, n ≤ m → List.range n <+: List.range m := by
      intro m e
      induction m, e using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ m _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    exact (r _ (by rw [lg]; omega)).map f
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun i hi => matchL i 0 hi⟩
  · intro i j e
    let n := i + j + 1
    have hi : i < n := by unfold n; omega
    have hj : j < n := by unfold n; omega
    rw [← atSeg f hi, ← atSeg f hj, List.getD_eq_getElem _ _ (by rw [seglen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [seglen]; exact hj)] at e
    exact (all n).1.getElem_inj_iff.mp e
  · intro i
    exact (all (i + 1)).2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  · intro n
    rw [str_eq]
    exact (all n).2.2

private lemma allowed {l : List ℕ} (h : Good l) (m : ℕ) :
    Extendable (l ++ [m]) ↔ Fresh l m := by
  rw [ext_iff]
  simp only [Good, Basic, List.nodup_append_comm (l₁ := l) (l₂ := [m]), List.singleton_append,
    List.nodup_cons, List.mem_append, List.mem_singleton, tape_add, tape_single,
    h.1.1, Fresh, Fits, and_true]
  constructor
  · rintro ⟨⟨hn, hp, hs⟩, hg⟩
    exact ⟨hp m (.inr rfl), hn, hs, hg⟩
  · rintro ⟨hp, hn, hs, hg⟩
    exact ⟨⟨hn, by rintro x (hx | rfl); exact h.1.2.1 _ hx; exact hp, hs⟩, hg⟩

private lemma good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    change Good []
    simp [Good, Basic, tape, SelfSimilar, next]
  | succ k ih =>
    obtain ⟨x, hx⟩ := grow ih
    rw [terms]
    exact (ext_iff _).mp (Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨x, (ext_iff _).mpr hx⟩)

private lemma unroll (k : ℕ) :
    a (k + 1) = sInf {m | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

private lemma step (k : ℕ) : IsLeast {m | Fresh (terms k) m} (a (k + 1)) := by
  rw [unroll]
  have e : {m | Fresh (terms k) m} = {m | Extendable (terms k ++ [m])} :=
    Set.ext fun _ => (allowed (good k) _).symm
  rw [e]
  obtain ⟨m, hm⟩ := grow (good k)
  exact ⟨Nat.sInf_mem ⟨m, (ext_iff _).mpr hm⟩, fun _ h => Nat.sInf_le h⟩

private lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k + 1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp, hn, hf⟩))

private lemma word_concat {x z : ℕ} (hx : 0 < x) :
    word (10 ^ (Nat.digits 10 z).length * x + z) = word x ++ word z := by
  let L := Nat.digits 10 z ++ Nat.digits 10 x
  have hlt : ∀ c ∈ L, c < 10 := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Nat.digits_lt_base (by decide) h1
    · exact Nat.digits_lt_base (by decide) h2
  have hxne : Nat.digits 10 x ≠ [] :=
    (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hx.ne'
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
    intro h
    dsimp only [L]
    rw [List.getLast_append_of_ne_nil _ hxne]
    exact Nat.getLast_digit_ne_zero 10 hx.ne'
  have hval : Nat.ofDigits 10 L = 10 ^ (Nat.digits 10 z).length * x + z := by
    dsimp only [L]
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits, Nat.add_comm]
  have hdig : Nat.digits 10 (10 ^ (Nat.digits 10 z).length * x + z) = L := by
    rw [← hval]
    exact Nat.digits_ofDigits 10 (by decide) L hlt hlast
  unfold word
  rw [hdig]
  simp [L, List.reverse_append]

-- Occurrence in the specified half-open interval forces the prefix to
-- occur strictly earlier, even if the word is followed by a forced digit.
theorem prefix_before {m t x k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hl : (10*m+1)*10^(t-1) ≤ x) (hu : x < (10*m+10)*10^(t-1))
    (hx : a (k+1) = x) : ∃ i < k, a (i+1) = m := by
  let z := x - 10^t*m
  have e : 10^t*m = (10*m)*10^(t-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel ht, pow_succ]
    ring
  have ep : 10^t = 10*10^(t-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel ht, pow_succ']
  rw [add_mul, one_mul] at hl
  rw [add_mul] at hu
  have hz : 10^(t-1) ≤ z := by unfold z; omega
  have hz' : z < 10^t := by unfold z; omega
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have len : (Nat.digits 10 z).length = t := by
    have l := Nat.length_digits 10 z (by decide) pos.ne'
    have a := Nat.le_log_of_pow_le (by decide : 1 < 10) hz
    have b := Nat.log_lt_of_lt_pow pos.ne' hz'
    omega
  have ex : x = 10^(Nat.digits 10 z).length*m + z := by rw [len]; unfold z; omega
  have ss := (step k).1.2.2.1
  rw [hx, ex, word_concat hm, ← List.append_assoc] at ss
  have fits : Fits (tape (terms k)) m := by
    constructor
    · intro i hi
      have h := ss i (by rw [List.length_append]; omega)
      rwa [List.getD_append _ _ _ _ hi,
        List.getD_append _ _ _ _ (show i < (tape (terms k) ++ word m).length by omega)] at h
    · let s := tape (terms k) ++ word m
      change next s ≠ 0
      change SelfSimilar (s ++ word z) at ss
      unfold next
      split
      · rename_i he
        have sizez := headsize pos
        have h := ss (s.length / 2) (by
          have eq : (s ++ word z).length = s.length + (word z).length := List.length_append
          omega)
        rw [show 2 * (s.length / 2) = s.length by omega,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
          List.getD_append _ _ _ _ (by omega)] at h
        rw [← h]
        exact lead pos
      · decide
  have small : m < a (k+1) := by
    have h := Nat.le_mul_of_pos_left m (show 0 < 10^t by positivity)
    rw [hx]; unfold z at pos; omega
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem (earlier hm fits small)
  have hik : i < k := by rwa [terms_length] at hi
  refine ⟨i,hik,?_⟩
  rw [← terms_getD_eq_a (by omega) (show i+1 ≤ k by omega),
    Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
  exact hi'

end DecimalPrefix

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R4.H1 := by
  intro m hm miss t x ht hl hu i hi hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨j,_,hj⟩ := DecimalPrefix.prefix_before hm ht hl hu hx
  exact miss (j+1) (by omega) hj
