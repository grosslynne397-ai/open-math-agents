import OMAReductions.R_kolakoski_recurrent_R1_H1_R2

-- Credit: @grosslynne397-ai
-- Source: https://arxiv.org/abs/2611.06878
-- Finite-window split by @Gonhog-Creator (#408092).

/-!
The same even witness 23984 works for all the windows in this step.
Pack symbol K i as bit K i - 1. The low 16 bits of the state store the
run boundary, and the higher bits store the reconstructed symbols.
The seed stores [1,2,2] and boundary 3 after the first two runs.
Each transition reads the next run length from a certified earlier bit.
The finite arithmetic certificate below is checked by the Lean kernel.
-/

open OMA.S_kolakoski_recurrent

private def bump (j z : ℕ) : ℕ :=
  let d := ((z / 65536) >>> j) % 2 + 1
  z + d + (j%2) * ((2^d - 1) <<< (z%65536)) * 65536

private def kcode : ℕ → ℕ
  | 0 => 393219
  | n+1 => bump (n+2) (kcode n)

private lemma low_digit (z i n : ℕ) (h : i < n) :
    ((z % 2^n) >>> i) % 2 = (z >>> i) % 2 := by
  simp only [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self]
  have dvd : 2^i * 2 ∣ 2^n := by rw [← pow_succ]; exact pow_dvd_pow _ h
  rw [Nat.mod_mod_of_dvd z dvd]

private lemma packet {K s : ℕ → ℕ} (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j%2 = 0 then 1 else 2)
    (v : ∀ j, K j = 1 ∨ K j = 2)
    (n : ℕ) (z : ℕ) (hi : n < s n) (small : s (n+1) < 65536)
    (offset : z % 65536 = s n) (width : z / 65536 < 2^(s n))
    (rep : ∀ i < s n, K i = ((z / 65536) >>> i) % 2 + 1) :
    let y := bump n z
    y % 65536 = s (n+1) ∧ y / 65536 < 2^(s (n+1)) ∧
      ∀ i < s (n+1), K i = ((y / 65536) >>> i) % 2 + 1 := by
  let w := n%2 * (2^(K n) - 1)
  let u := z / 65536 + w * 2^(s n)
  have q : bump n z = s (n+1) + u * 65536 := by
    unfold bump u w
    dsimp only
    rw [← rep n hi, offset, Nat.shiftLeft_eq, hs]
    have eq := (Nat.mod_add_div' z 65536)
    rw [offset] at eq
    linarith only [eq]
  dsimp only
  rw [q,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt small,zero_add]
  refine ⟨rfl,?_,?_⟩
  · have hw : w+1 ≤ 2^(K n) := by
      unfold w
      rcases v n with h | h <;> rw [h] <;> norm_num <;> omega
    rw [hs,pow_add]
    unfold u
    nlinarith [Nat.mul_le_mul_right (2^(s n)) hw]
  · intro i h
    by_cases l : i < s n
    · rw [rep i l, ← low_digit u i (s n) l]
      unfold u
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt width]
    rw [hr n i (by omega) h]
    rw [hs] at h
    have e : u >>> s n = w := by
      unfold u
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt width,zero_add]
    rcases v n with h1 | h2
    · rw [show i = s n by omega,e]
      unfold w
      rw [h1]
      split <;> norm_num <;> omega
    · rcases (show i = s n ∨ i = s n + 1 by omega) with rfl | rfl
      · rw [e]
        unfold w
        rw [h2]
        split <;> norm_num <;> omega
      · rw [Nat.shiftRight_add,e]
        unfold w
        rw [h2,Nat.shiftRight_eq_div_pow]
        split <;> norm_num <;> omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private lemma verified :
    kcode 16384 % 65536 = 24578 ∧
    ((kcode 16384 / 65536) >>> 23984) % 2^75 = (kcode 16384 / 65536) % 2^75 := by
  decide +kernel

private lemma reconstruction (K : ℕ → ℕ) (hk : IsKolakoski K) :
    ∀ n : ℕ, n ≤ 16384 →
    ∀ i < kcode n % 65536, K i = ((kcode n / 65536) >>> i) % 2 + 1 := by
  obtain ⟨v,h0,s,z,hs,hr⟩ := hk
  have s1 : s 1 = 1 := by rw [show 1 = 0+1 by rfl,hs,z,h0]
  have k1 : K 1 = 2 := by
    have b := v 1
    exact hr 1 1 s1.le (by rw [hs]; omega)
  have s2 : s 2 = 3 := by rw [show 2 = 1+1 by rfl,hs,s1,k1]
  have k2 : K 2 = 2 := hr 1 2 (by omega) (by change 2 < s 2; omega)
  have size (n : ℕ) : n+2 < s (n+2) ∧ s (n+2) ≤ 2*(n+2) := by
    induction n with
    | zero => change 2 < s 2 ∧ s 2 ≤ 4; omega
    | succ n ih =>
      have := v (n+2)
      rw [show n.succ+2=n+2+1 by omega,hs]
      omega
  have go (n : ℕ) (hn : n ≤ 16384) :
      kcode n % 65536 = s (n+2) ∧ kcode n / 65536 < 2^s (n+2) ∧
        ∀ i < s (n+2), K i = ((kcode n/65536) >>> i) % 2 + 1 := by
    induction n with
    | zero =>
      rw [show 0+2=2 by rfl,s2,kcode]
      refine ⟨by decide,by decide,?_⟩
      intro i hi
      interval_cases i
      · rw [h0]; decide
      · rw [k1]; decide
      · rw [k2]; decide
    | succ n ih =>
      obtain ⟨a,b,c⟩ := ih (by omega)
      have bound := size (n+1)
      rw [show n+1+2=n+2+1 by omega] at bound
      rw [kcode]
      exact packet hs hr v (n+2) (kcode n) (size n).1 (by omega) a b c
  intro n hn i hi
  exact (go n hn).2.2 i (by rw [← (go n hn).1]; exact hi)

theorem OMA.solution : OMA.R_kolakoski_recurrent_R1_H1_R2.H1 := by
  intro K hk n hn hn' _ _ _ _
  let C := kcode 16384 / 65536
  have digits : ∀ i < 24578, K i = (C >>> i) % 2 + 1 := by
    intro i hi
    apply reconstruction K hk 16384 le_rfl i
    rw [verified.1]
    exact hi
  have same : (C >>> 23984) % 2^75 = C % 2^75 := verified.2
  refine ⟨23984,by decide,by decide,?_⟩
  intro t ht
  rw [digits (23984 + t) (by omega),digits t (by omega),Nat.shiftRight_add]
  have small : t < 75 := by omega
  rw [← low_digit (C >>> 23984) t 75 small, same,low_digit C t 75 small]
