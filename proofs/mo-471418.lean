import OMAStatements.S_mo_471418

/-!
Source: https://mathoverflow.net/questions/471418
Credit: @Kay0k1

Exact algebraic reformulation, sharp term bounds, summability, absolute
convergence, and rigorous positive enclosure for the infinite product
  ∏' k : ℕ, (1 - ((k + 2)^(1/3) - (k + 1)^(1/3))^3)
(reindexed with k : ℕ corresponding to index k + 1 ≥ 1).
Does not assert an elementary closed form in terms of known constants.
-/

open OMA.S_mo_471418 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_471418.main := by
  intro a t f ha ht hf
  subst ha ht hf
  let a : ℕ → ℝ := fun k => ((k + 1 : ℝ) ^ (1 / 3 : ℝ))
  let t : ℕ → ℝ := fun k => a (k + 1) - a k
  let f : ℕ → ℝ := fun k => 1 - (t k) ^ 3
  change (∀ k : ℕ, f k = 3 * a k * a (k + 1) * t k) ∧
    (∀ k : ℕ, 0 < t k ∧ t k ≤ 1 / (3 * ((k + 1 : ℝ) ^ (2 / 3 : ℝ)))) ∧
    (∀ k : ℕ, 0 < f k ∧ f k < 1) ∧
    Summable (fun k : ℕ => (t k) ^ 3) ∧
    Multipliable f ∧
    1 - Real.pi ^ 2 / 162 ≤ ∏' k : ℕ, f k ∧
    ∏' k : ℕ, f k < 1
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k =>
    Real.rpow_pos_of_pos (by positivity) _
  have ha_cube : ∀ k : ℕ, (a k) ^ 3 = (k + 1 : ℝ) := fun k => by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha_sq : ∀ k : ℕ, (a k) ^ 2 = ((k + 1 : ℝ) ^ (2 / 3 : ℝ)) := fun k => by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha_lt : ∀ k : ℕ, a k < a (k + 1) := fun k => by
    dsimp [a]
    exact Real.rpow_lt_rpow (by positivity) (by push_cast; linarith) (by norm_num)
  have hf_eq : ∀ k : ℕ, f k = 3 * a k * a (k + 1) * t k := fun k => by
    dsimp [f, t]
    have h1 := ha_cube (k + 1)
    have h0 := ha_cube k
    push_cast at h1
    nlinarith
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by
    dsimp [t]; linarith [ha_lt k]
  have ht_le : ∀ k : ℕ, t k ≤ 1 / (3 * ((k + 1 : ℝ) ^ (2 / 3 : ℝ))) := fun k => by
    have hpos : 0 < 3 * ((k + 1 : ℝ) ^ (2 / 3 : ℝ)) := by positivity
    rw [le_div_iff₀ hpos]
    have h1 := ha_cube (k + 1)
    have h0 := ha_cube k
    have hsq := ha_sq k
    have hlt := ha_lt k
    have hap := ha_pos k
    push_cast at h1
    have hdiff : t k * (a (k + 1) ^ 2 + a (k + 1) * a k + a k ^ 2) = 1 := by
      dsimp [t]; nlinarith
    have hge : 3 * a k ^ 2 ≤ a (k + 1) ^ 2 + a (k + 1) * a k + a k ^ 2 := by nlinarith
    have htp := ht_pos k
    rw [← hsq]
    nlinarith
  have ht_cube_le : ∀ k : ℕ, (t k) ^ 3 ≤ 1 / (27 * ((k + 1 : ℝ) ^ 2)) := fun k => by
    have hle := ht_le k
    have htp := (ht_pos k).le
    have hpow := pow_le_pow_left₀ htp hle 3
    refine hpow.trans_eq ?_
    have hr : (((k + 1 : ℝ) ^ (2 / 3 : ℝ)) ^ 3) = (k + 1 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [div_pow, one_pow, mul_pow, hr]
    norm_num
  have hf_bounds : ∀ k : ℕ, 0 < f k ∧ f k < 1 := fun k => by
    constructor
    · rw [hf_eq k]
      exact mul_pos (mul_pos (mul_pos (by norm_num) (ha_pos k)) (ha_pos (k + 1))) (ht_pos k)
    · dsimp [f]
      linarith [pow_pos (ht_pos k) 3]
  have hzeta : HasSum (fun k : ℕ => 1 / (27 * ((k + 1 : ℝ) ^ 2))) (Real.pi ^ 2 / 162) := by
    have h1 := hasSum_zeta_two
    have hshift : HasSum (fun k : ℕ => 1 / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
      have h0 : (fun k : ℕ => 1 / ((k : ℝ) ^ 2)) 0 = 0 := by norm_num
      have hs := (hasSum_nat_add_iff' 1).mpr h1
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at hs
      simpa using hs
    have hm := hshift.mul_left (1 / 27 : ℝ)
    rwa [show (fun k : ℕ => (1 / 27 : ℝ) * (1 / ((k + 1 : ℝ) ^ 2))) =
            fun k : ℕ => 1 / (27 * ((k + 1 : ℝ) ^ 2)) by funext k; field_simp,
         show (1 / 27 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 162 by ring] at hm
  have hsum_t3 : Summable (fun k : ℕ => (t k) ^ 3) :=
    Summable.of_nonneg_of_le (fun k => (pow_pos (ht_pos k) 3).le) ht_cube_le hzeta.summable
  have hsum_neg : Summable (fun k : ℕ => -(t k) ^ 3) := hsum_t3.neg
  have hmult : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable hsum_neg
    simpa [f, sub_eq_add_neg] using h
  have hprod_fin : ∀ s : Finset ℕ, 1 - ∑ k ∈ s, (t k) ^ 3 ≤ ∏ k ∈ s, f k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hfi : 0 ≤ f i := (hf_bounds i).1.le
      have hti : 0 ≤ (t i) ^ 3 := (pow_pos (ht_pos i) 3).le
      have hsum_nn : 0 ≤ ∑ k ∈ s, (t k) ^ 3 := Finset.sum_nonneg (fun k _ => (pow_pos (ht_pos k) 3).le)
      have h1 : f i * (1 - ∑ k ∈ s, (t k) ^ 3) ≤ f i * ∏ k ∈ s, f k :=
        mul_le_mul_of_nonneg_left ih hfi
      dsimp [f] at h1 ⊢
      nlinarith
  have hlower : 1 - Real.pi ^ 2 / 162 ≤ ∏' k : ℕ, f k := by
    have hle_sum : ∑' k : ℕ, (t k) ^ 3 ≤ Real.pi ^ 2 / 162 := by
      have := hsum_t3.tsum_le_tsum ht_cube_le hzeta.summable
      rwa [hzeta.tsum_eq] at this
    have h1 : 1 - ∑' k : ℕ, (t k) ^ 3 ≤ ∏' k : ℕ, f k := by
      have htend_s := (hsum_t3.hasSum.tendsto_sum_nat).const_sub 1
      have htend_p := hmult.hasProd.tendsto_prod_nat
      exact le_of_tendsto_of_tendsto htend_s htend_p
        (Eventually.of_forall fun n => hprod_fin (Finset.range n))
    linarith
  have hupper : ∏' k : ℕ, f k < 1 := by
    have hle_f0 : ∏' k : ℕ, f k ≤ f 0 := by
      have htail : ∀ n : ℕ, 1 ≤ n → ∏ k ∈ Finset.range n, f k ≤ f 0 := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rw [Finset.prod_range_succ]
          by_cases hm : m = 0
          · subst hm; simp
          · have h1 : ∏ k ∈ Finset.range m, f k ≤ f 0 := ih (by omega)
            have h2 : f m ≤ 1 := (hf_bounds m).2.le
            have h3 : 0 ≤ ∏ k ∈ Finset.range m, f k :=
              Finset.prod_nonneg (fun k _ => (hf_bounds k).1.le)
            nlinarith
      exact le_of_tendsto hmult.hasProd.tendsto_prod_nat
        (eventually_atTop.mpr ⟨1, htail⟩)
    exact lt_of_le_of_lt hle_f0 (hf_bounds 0).2
  exact ⟨hf_eq, fun k => ⟨ht_pos k, ht_le k⟩, hf_bounds, hsum_t3, hmult, hlower, hupper⟩
