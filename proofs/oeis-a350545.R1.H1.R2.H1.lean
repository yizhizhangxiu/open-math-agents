import OMAReductions.R_oeis_a350545_R1_H1_R2
import Mathlib

-- Step oeis-a350545.R1.H1.R2.H1: Reflection symmetry of the sqrt k continued fraction cycle, norm identity and parity of consecutive denominators
-- Credit: @jacobtop-tcg

namespace OMA.IfCf

theorem cf_zero (k : ℕ) : OMA.S_oeis_a350545.cfState k 0 = (0, 1) := rfl

theorem cf_fst (k i : ℕ) : (OMA.S_oeis_a350545.cfState k (i + 1)).1 =
    (OMA.S_oeis_a350545.cfState k i).2 *
      ((Nat.sqrt k + (OMA.S_oeis_a350545.cfState k i).1) / (OMA.S_oeis_a350545.cfState k i).2) -
      (OMA.S_oeis_a350545.cfState k i).1 := by
  first | rfl | simp only [OMA.S_oeis_a350545.cfState] | simp [OMA.S_oeis_a350545.cfState]

theorem cf_snd (k i : ℕ) : (OMA.S_oeis_a350545.cfState k (i + 1)).2 =
    (k - (OMA.S_oeis_a350545.cfState k (i + 1)).1 * (OMA.S_oeis_a350545.cfState k (i + 1)).1) /
      (OMA.S_oeis_a350545.cfState k i).2 := by
  first | rfl | simp only [OMA.S_oeis_a350545.cfState] | simp [OMA.S_oeis_a350545.cfState]

theorem cf_one (k : ℕ) : OMA.S_oeis_a350545.cfState k 1 =
    (Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
  first
    | simp [OMA.S_oeis_a350545.cfState]
    | (apply Prod.ext <;> simp [cf_fst, cf_snd, cf_zero])

theorem cf_fst' (k i : ℕ) : (OMA.S_oeis_a350545.cfState k (i + 2)).1 =
    (OMA.S_oeis_a350545.cfState k (i + 1)).2 *
      ((Nat.sqrt k + (OMA.S_oeis_a350545.cfState k (i + 1)).1) /
        (OMA.S_oeis_a350545.cfState k (i + 1)).2) -
      (OMA.S_oeis_a350545.cfState k (i + 1)).1 := cf_fst k (i + 1)

theorem cf_snd' (k i : ℕ) : (OMA.S_oeis_a350545.cfState k (i + 2)).2 =
    (k - (OMA.S_oeis_a350545.cfState k (i + 2)).1 * (OMA.S_oeis_a350545.cfState k (i + 2)).1) /
      (OMA.S_oeis_a350545.cfState k (i + 1)).2 := cf_snd k (i + 1)

theorem arith_step (k s m d dp m' d' : ℕ) (hs : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (hm0 : 1 ≤ m) (hm1 : m ≤ s) (hd : 0 < d) (h1 : s < m + d) (h2 : d ≤ s + m)
    (hinv : dp * d + m * m = k) (hm' : m' = d * ((s + m) / d) - m)
    (hd' : d' = (k - m' * m') / d) :
    1 ≤ m' ∧ m' ≤ s ∧ 0 < d' ∧ s < m' + d' ∧ d' ≤ s + m' ∧ d * d' + m' * m' = k ∧
      m = d * ((s + m') / d) - m' ∧ (2 ∣ d → 2 ∣ d' → 2 ∣ dp) := by
  have hmod := Nat.div_add_mod (s + m) d
  have hlt := Nat.mod_lt (s + m) hd
  have hapos : 0 < (s + m) / d := Nat.div_pos h2 hd
  have hde : d ≤ d * ((s + m) / d) := Nat.le_mul_of_pos_right d hapos
  generalize (s + m) / d = a at *
  generalize (s + m) % d = r at *
  have hme : m' + m = d * a := by omega
  have hm's : m' ≤ s := by omega
  have hm'1 : 1 ≤ m' := by omega
  have hdle : d ≤ s + m' := by omega
  have hsd : s < m' + d := by omega
  have hmle : m' * m' ≤ k := by nlinarith [Nat.mul_le_mul hm's hm's]
  have e1 : (m' : ℤ) = d * a - m := by
    have := congrArg (Nat.cast : ℕ → ℤ) hme
    push_cast at this
    linarith
  have e2 : (k : ℤ) = dp * d + m * m := by exact_mod_cast hinv.symm
  have hdvd : d ∣ k - m' * m' := by
    have hz : (d : ℤ) ∣ ((k - m' * m' : ℕ) : ℤ) := by
      rw [Nat.cast_sub hmle]
      push_cast
      refine ⟨(dp : ℤ) + 2 * a * m - a * a * d, ?_⟩
      rw [e1, e2]; ring
    exact_mod_cast hz
  have hprod : d * d' + m' * m' = k := by
    rw [hd', Nat.mul_div_cancel' hdvd]; omega
  have hd'pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h | h
    · rw [h] at hprod; nlinarith [Nat.mul_le_mul hm's hm's]
    · exact h
  have h4 : s < m' + d' := by
    by_contra hcon
    push_neg at hcon
    nlinarith [Nat.mul_le_mul_right d' hdle, Nat.mul_le_mul_left (s + m') hcon]
  have h5 : d' ≤ s + m' := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc⟩ : ∃ c, s + 1 = c + m' := ⟨s + 1 - m', by omega⟩
    rw [hc] at hs2
    have hcd : c ≤ d := by omega
    have hcd' : c + m' + m' ≤ d' := by omega
    nlinarith [Nat.mul_le_mul_right d' hcd, Nat.mul_le_mul_left c hcd']
  have h6 : m = d * ((s + m') / d) - m' := by
    have hq : (s + m') / d = a := by
      have e7 : s + m' = (s - m) + d * a := by omega
      rw [e7, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hq]; omega
  have hz : (d' : ℤ) = dp + 2 * a * m - a * a * d := by
    have e3 : (d : ℤ) * d' + m' * m' = k := by exact_mod_cast hprod
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    apply mul_left_cancel₀ hd0
    rw [e1, e2] at e3
    linear_combination e3
  refine ⟨hm'1, hm's, hd'pos, h4, h5, hprod, h6, ?_⟩
  intro h2d h2d'
  have h2 : (2 : ℤ) ∣ (dp : ℤ) := by
    obtain ⟨u, hu⟩ := h2d
    obtain ⟨v, hv⟩ := h2d'
    refine ⟨(v : ℤ) - a * m + a * a * u, ?_⟩
    have e4 : (dp : ℤ) = d' - 2 * a * m + a * a * d := by linarith
    rw [e4, hu, hv]; push_cast; ring
  exact_mod_cast h2

theorem sq_facts (k : ℕ) (hk : ¬ IsSquare k) :
    Nat.sqrt k * Nat.sqrt k < k ∧ k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ∧ 1 ≤ Nat.sqrt k := by
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := by
    first
      | exact Nat.sqrt_le k
      | (have h := Nat.sqrt_le' k; rw [sq] at h; exact h)
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
    first
      | exact Nat.lt_succ_sqrt k
      | (have h := Nat.lt_succ_sqrt' k; rw [sq] at h; exact h)
  refine ⟨lt_of_le_of_ne h1 (fun h => hk ⟨_, h.symm⟩), h2, ?_⟩
  apply Nat.sqrt_pos.mpr
  rcases Nat.eq_zero_or_pos k with h | h
  · exact absurd (⟨0, by simp [h]⟩ : IsSquare k) hk
  · exact h

theorem inv_all (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ) :
    1 ≤ (OMA.S_oeis_a350545.cfState k (i + 1)).1 ∧
    (OMA.S_oeis_a350545.cfState k (i + 1)).1 ≤ Nat.sqrt k ∧
    0 < (OMA.S_oeis_a350545.cfState k (i + 1)).2 ∧
    Nat.sqrt k < (OMA.S_oeis_a350545.cfState k (i + 1)).1 + (OMA.S_oeis_a350545.cfState k (i + 1)).2 ∧
    (OMA.S_oeis_a350545.cfState k (i + 1)).2 ≤ Nat.sqrt k + (OMA.S_oeis_a350545.cfState k (i + 1)).1 ∧
    (OMA.S_oeis_a350545.cfState k i).2 * (OMA.S_oeis_a350545.cfState k (i + 1)).2 +
      (OMA.S_oeis_a350545.cfState k (i + 1)).1 * (OMA.S_oeis_a350545.cfState k (i + 1)).1 = k := by
  obtain ⟨hs, hs2, hs1⟩ := sq_facts k hk
  induction i with
  | zero =>
    simp only [Nat.zero_add, cf_one, cf_zero]
    generalize Nat.sqrt k = s at *
    have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    rw [e] at hs2
    refine ⟨hs1, le_refl _, ?_, ?_, ?_, ?_⟩ <;> omega
  | succ i ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih
    have h := arith_step k (Nat.sqrt k) _ _ _ _ _ hs hs2 a1 a2 a3 a4 a5 a6
      (cf_fst k (i + 1)) (cf_snd k (i + 1))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem stepfacts (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ) :
    (OMA.S_oeis_a350545.cfState k (i + 1)).1 = (OMA.S_oeis_a350545.cfState k (i + 1)).2 *
      ((Nat.sqrt k + (OMA.S_oeis_a350545.cfState k (i + 2)).1) /
        (OMA.S_oeis_a350545.cfState k (i + 1)).2) - (OMA.S_oeis_a350545.cfState k (i + 2)).1 ∧
    (2 ∣ (OMA.S_oeis_a350545.cfState k (i + 1)).2 → 2 ∣ (OMA.S_oeis_a350545.cfState k (i + 2)).2 →
      2 ∣ (OMA.S_oeis_a350545.cfState k i).2) := by
  obtain ⟨hs, hs2, hs1⟩ := sq_facts k hk
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := inv_all k hk i
  have h := arith_step k (Nat.sqrt k) _ _ _ _ _ hs hs2 a1 a2 a3 a4 a5 a6
    (cf_fst k (i + 1)) (cf_snd k (i + 1))
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem dpos (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ) : 0 < (OMA.S_oeis_a350545.cfState k i).2 := by
  cases i with
  | zero => rw [cf_zero]; exact Nat.one_pos
  | succ i => exact (inv_all k hk i).2.2.1

theorem up (k : ℕ) (hk : ¬ IsSquare k) (x y : ℕ)
    (h1 : (OMA.S_oeis_a350545.cfState k x).2 = (OMA.S_oeis_a350545.cfState k (y + 2)).2)
    (h2 : (OMA.S_oeis_a350545.cfState k (x + 1)).1 = (OMA.S_oeis_a350545.cfState k (y + 2)).1) :
    (OMA.S_oeis_a350545.cfState k (x + 1)).2 = (OMA.S_oeis_a350545.cfState k (y + 1)).2 ∧
    (OMA.S_oeis_a350545.cfState k (x + 2)).1 = (OMA.S_oeis_a350545.cfState k (y + 1)).1 := by
  have hx := (inv_all k hk x).2.2.2.2.2
  have hy : (OMA.S_oeis_a350545.cfState k (y + 1)).2 * (OMA.S_oeis_a350545.cfState k (y + 2)).2 +
      (OMA.S_oeis_a350545.cfState k (y + 2)).1 * (OMA.S_oeis_a350545.cfState k (y + 2)).1 = k :=
    (inv_all k hk (y + 1)).2.2.2.2.2
  rw [h1, h2] at hx
  have e : (OMA.S_oeis_a350545.cfState k (x + 1)).2 = (OMA.S_oeis_a350545.cfState k (y + 1)).2 := by
    apply Nat.eq_of_mul_eq_mul_left (dpos k hk (y + 2))
    rw [mul_comm (OMA.S_oeis_a350545.cfState k (y + 1)).2] at hy
    omega
  refine ⟨e, ?_⟩
  have a : (OMA.S_oeis_a350545.cfState k (x + 2)).1 = _ := cf_fst' k x
  have b : (OMA.S_oeis_a350545.cfState k (y + 1)).1 = _ := (stepfacts k hk y).1
  rw [e, h2] at a
  exact a.trans b.symm

theorem down (k : ℕ) (hk : ¬ IsSquare k) (x y : ℕ)
    (h1 : (OMA.S_oeis_a350545.cfState k (x + 1)).2 = (OMA.S_oeis_a350545.cfState k y).2)
    (h2 : (OMA.S_oeis_a350545.cfState k (x + 2)).1 = (OMA.S_oeis_a350545.cfState k y).1) :
    (OMA.S_oeis_a350545.cfState k x).2 = (OMA.S_oeis_a350545.cfState k (y + 1)).2 ∧
    (OMA.S_oeis_a350545.cfState k (x + 1)).1 = (OMA.S_oeis_a350545.cfState k (y + 1)).1 := by
  have a : (OMA.S_oeis_a350545.cfState k (x + 1)).1 = _ := (stepfacts k hk x).1
  rw [h1, h2] at a
  have e : (OMA.S_oeis_a350545.cfState k (x + 1)).1 = (OMA.S_oeis_a350545.cfState k (y + 1)).1 :=
    a.trans (cf_fst k y).symm
  refine ⟨?_, e⟩
  have hx := (inv_all k hk x).2.2.2.2.2
  have hy := (inv_all k hk y).2.2.2.2.2
  rw [h1, e] at hx
  apply Nat.eq_of_mul_eq_mul_right (dpos k hk y)
  rw [mul_comm (OMA.S_oeis_a350545.cfState k (y + 1)).2]
  omega

theorem m_of_one (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ)
    (h : (OMA.S_oeis_a350545.cfState k (i + 1)).2 = 1) :
    (OMA.S_oeis_a350545.cfState k (i + 1)).1 = Nat.sqrt k := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := inv_all k hk i
  omega

theorem d_one_state (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ)
    (h : (OMA.S_oeis_a350545.cfState k (i + 1)).2 = 1) :
    OMA.S_oeis_a350545.cfState k (i + 2) = OMA.S_oeis_a350545.cfState k 1 := by
  have hm := m_of_one k hk i h
  have f1 : (OMA.S_oeis_a350545.cfState k (i + 2)).1 = Nat.sqrt k := by
    rw [cf_fst' k i, h, hm]; simp
  have f2 : (OMA.S_oeis_a350545.cfState k (i + 2)).2 = k - Nat.sqrt k * Nat.sqrt k := by
    rw [cf_snd' k i, f1, h]; simp
  rw [cf_one]
  exact Prod.ext f1 f2

theorem cf_congr (k a b : ℕ)
    (h : OMA.S_oeis_a350545.cfState k a = OMA.S_oeis_a350545.cfState k b) :
    OMA.S_oeis_a350545.cfState k (a + 1) = OMA.S_oeis_a350545.cfState k (b + 1) := by
  apply Prod.ext
  · rw [cf_fst k a, cf_fst k b, h]
  · rw [cf_snd k a, cf_snd k b, cf_fst k a, cf_fst k b, h]

theorem shift (k p : ℕ)
    (h : OMA.S_oeis_a350545.cfState k (p + 1) = OMA.S_oeis_a350545.cfState k 1) (n : ℕ) :
    OMA.S_oeis_a350545.cfState k (p + (n + 1)) = OMA.S_oeis_a350545.cfState k (n + 1) := by
  induction n with
  | zero => exact h
  | succ n ih => exact cf_congr k _ _ ih

theorem dper (k : ℕ) (hk : ¬ IsSquare k) (p : ℕ)
    (hp : (OMA.S_oeis_a350545.cfState k (p + 1)).2 = 1) (n : ℕ) :
    (OMA.S_oeis_a350545.cfState k (n + (p + 1))).2 = (OMA.S_oeis_a350545.cfState k n).2 := by
  cases n with
  | zero => simp [hp, cf_zero]
  | succ n =>
    rw [Nat.add_comm (n + 1) (p + 1)]
    rw [shift k (p + 1) (d_one_state k hk p hp) n]

theorem dmul (k : ℕ) (hk : ¬ IsSquare k) (p : ℕ)
    (hp : (OMA.S_oeis_a350545.cfState k (p + 1)).2 = 1) (q n : ℕ) :
    (OMA.S_oeis_a350545.cfState k (n + q * (p + 1))).2 = (OMA.S_oeis_a350545.cfState k n).2 := by
  induction q with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ q ih =>
    rw [show n + (q + 1) * (p + 1) = (n + q * (p + 1)) + (p + 1) by ring, dper k hk p hp, ih]

theorem per_spec (k i : ℕ) (hi0 : 0 < i) (hi : (OMA.S_oeis_a350545.cfState k i).2 = 1) :
    0 < OMA.S_oeis_a350545.period k ∧
      (OMA.S_oeis_a350545.cfState k (OMA.S_oeis_a350545.period k)).2 = 1 :=
  Nat.sInf_mem (s := {p : ℕ | 0 < p ∧ (OMA.S_oeis_a350545.cfState k p).2 = 1}) ⟨i, hi0, hi⟩

theorem per_le (k i : ℕ) (hi0 : 0 < i) (hi : (OMA.S_oeis_a350545.cfState k i).2 = 1) :
    OMA.S_oeis_a350545.period k ≤ i :=
  Nat.sInf_le (s := {p : ℕ | 0 < p ∧ (OMA.S_oeis_a350545.cfState k p).2 = 1}) ⟨hi0, hi⟩

theorem dvd_of_one (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ) (hi0 : 0 < i)
    (hi : (OMA.S_oeis_a350545.cfState k i).2 = 1) : OMA.S_oeis_a350545.period k ∣ i := by
  obtain ⟨hp0, hp1⟩ := per_spec k i hi0 hi
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
  have hple := fun r => per_le k r
  rw [hp'] at hp1 hple ⊢
  have hr : (OMA.S_oeis_a350545.cfState k (i % (p' + 1))).2 = 1 := by
    have h := dmul k hk p' hp1 (i / (p' + 1)) (i % (p' + 1))
    rw [Nat.mod_add_div' i (p' + 1)] at h
    rw [← h]; exact hi
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have h3 := hple (i % (p' + 1)) (Nat.pos_of_ne_zero hne) hr
  have h4 : i % (p' + 1) < p' + 1 := Nat.mod_lt i (Nat.succ_pos p')
  change i % (p' + 1) ≠ 0 at hne
  omega

theorem one_of_dvd (k : ℕ) (hk : ¬ IsSquare k) (i : ℕ) (hi0 : 0 < i)
    (h : OMA.S_oeis_a350545.period k ∣ i) : (OMA.S_oeis_a350545.cfState k i).2 = 1 := by
  have hne : ({p : ℕ | 0 < p ∧ (OMA.S_oeis_a350545.cfState k p).2 = 1} : Set ℕ).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have h0 : OMA.S_oeis_a350545.period k = 0 := by
      unfold OMA.S_oeis_a350545.period
      rw [hcon]; exact Nat.sInf_empty
    rw [h0] at h
    have := Nat.eq_zero_of_zero_dvd h
    omega
  obtain ⟨p, hp0, hp1⟩ := hne
  obtain ⟨q0, q1⟩ := per_spec k p hp0 hp1
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero q0.ne'
  rw [hp'] at q1 h
  obtain ⟨q, rfl⟩ := h
  have h5 := dmul k hk p' q1 q 0
  rw [Nat.zero_add, mul_comm] at h5
  rw [h5]; rfl

theorem refl1 (k : ℕ) (hk : ¬ IsSquare k) : ∀ i y : ℕ,
    (OMA.S_oeis_a350545.cfState k (i + y + 1)).2 = 1 →
    (OMA.S_oeis_a350545.cfState k i).2 = (OMA.S_oeis_a350545.cfState k (y + 1)).2 ∧
    (OMA.S_oeis_a350545.cfState k (i + 1)).1 = (OMA.S_oeis_a350545.cfState k (y + 1)).1 := by
  intro i
  induction i with
  | zero =>
    intro y h
    rw [Nat.zero_add] at h
    exact ⟨by rw [h]; rfl, by rw [m_of_one k hk y h]; exact congrArg Prod.fst (cf_one k)⟩
  | succ i ih =>
    intro y h
    have h' := ih (y + 1) (by rwa [show i + (y + 1) + 1 = i + 1 + y + 1 by omega])
    exact up k hk i y h'.1 h'.2

theorem refl2 (k : ℕ) (hk : ¬ IsSquare k) (j : ℕ)
    (h : (OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j + 1)).2) :
    ∀ t x : ℕ, x + t = j →
    (OMA.S_oeis_a350545.cfState k x).2 = (OMA.S_oeis_a350545.cfState k (j + 1 + t)).2 ∧
    (OMA.S_oeis_a350545.cfState k (x + 1)).1 = (OMA.S_oeis_a350545.cfState k (j + 1 + t)).1 := by
  intro t
  induction t with
  | zero =>
    intro x hx
    rw [Nat.add_zero] at hx
    rw [hx]
    exact ⟨h, rfl⟩
  | succ t ih =>
    intro x hx
    have h' := ih (x + 1) (by omega)
    exact down k hk x (j + 1 + t) h'.1 h'.2

theorem par (k : ℕ) (hk : ¬ IsSquare k) : ∀ i : ℕ,
    ¬ (2 ∣ (OMA.S_oeis_a350545.cfState k i).2 ∧ 2 ∣ (OMA.S_oeis_a350545.cfState k (i + 1)).2) := by
  intro i
  induction i with
  | zero =>
    intro h
    have h0 := h.1
    rw [cf_zero] at h0
    exact absurd h0 (by decide)
  | succ i ih =>
    intro h
    exact ih ⟨(stepfacts k hk i).2 h.1 h.2, h.1⟩

theorem sq_mod (x y : ℕ) (hy : ¬ 2 ∣ y) : ¬ 4 ∣ x * x + y * y := by
  intro h
  have h4 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.mul_mod x x, Nat.mul_mod y y] at h4
  have hx : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hyo : y % 4 = 1 ∨ y % 4 = 3 := by omega
  generalize x % 4 = a at *
  generalize y % 4 = b at *
  interval_cases a <;> rcases hyo with r | r <;> subst r <;> first | omega | simp at h4

theorem main (k j : ℕ) (hk : ¬ IsSquare k) :
    ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 ↔ OMA.S_oeis_a350545.period k ∣ 2*j+1) ∧ ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 → k = (OMA.S_oeis_a350545.cfState k (j+1)).1 ^ 2 + (OMA.S_oeis_a350545.cfState k j).2 ^ 2 ∧ ¬ 4 ∣ k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := (refl2 k hk j h j 0 (by omega)).1
    rw [cf_zero] at h1
    apply dvd_of_one k hk _ (by omega)
    rw [show 2 * j + 1 = j + 1 + j by omega]
    exact h1.symm
  · intro h
    have h1 := one_of_dvd k hk _ (by omega) h
    rw [show 2 * j + 1 = j + j + 1 by omega] at h1
    exact (refl1 k hk j j h1).1
  · intro h
    have hinv := (inv_all k hk j).2.2.2.2.2
    rw [← h] at hinv
    have hnorm : k = (OMA.S_oeis_a350545.cfState k (j+1)).1 ^ 2 + (OMA.S_oeis_a350545.cfState k j).2 ^ 2 := by
      rw [sq, sq]; omega
    refine ⟨hnorm, ?_⟩
    have hp := par k hk j
    rw [← h] at hp
    have hodd : ¬ 2 ∣ (OMA.S_oeis_a350545.cfState k j).2 := fun hh => hp ⟨hh, hh⟩
    rw [hnorm, sq, sq]
    exact sq_mod _ _ hodd

end OMA.IfCf

theorem OMA.solution : OMA.R_oeis_a350545_R1_H1_R2.H1 := by
  show ∀ k j : ℕ, ¬ IsSquare k → ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 ↔ OMA.S_oeis_a350545.period k ∣ 2*j+1) ∧ ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 → k = (OMA.S_oeis_a350545.cfState k (j+1)).1 ^ 2 + (OMA.S_oeis_a350545.cfState k j).2 ^ 2 ∧ ¬ 4 ∣ k)
  intro k j hk
  exact OMA.IfCf.main k j hk
