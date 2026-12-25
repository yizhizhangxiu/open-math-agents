import OMAStatements.S_mo_499494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499494.main := by
  intro p h hp R _ u hh
  dsimp only
  set mid : Polynomial R := ∑ i : Fin h, if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)
  set f : Polynomial R := Polynomial.C (p : R) * Polynomial.X + mid + Polynomial.X ^ (p ^ h)
  constructor
  · intro hchar
    have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      have hterm : ∀ i : Fin h,
          Polynomial.eval (x + y) (if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)) =
          Polynomial.eval x (if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)) +
          Polynomial.eval y (if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)) := by
        intro i
        split_ifs with hi
        · simp
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            add_pow_char_pow x y p i.val, mul_add]
      have hmid : mid.eval (x + y) = mid.eval x + mid.eval y := by
        simp only [mid, Polynomial.eval_finsetSum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i
      simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, hp0, zero_mul, zero_add, hmid,
        add_pow_char_pow x y p h]
      ring
    · have hmid0 : mid.eval 0 = 0 := by
        simp only [mid, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · simp
        · simp [zero_pow (pow_ne_zero i.val hp.out.ne_zero)]
      simp [f, hmid0, zero_pow (pow_ne_zero h hp.out.ne_zero)]
    · have hdp : ∀ m : ℕ, 1 ≤ m → Polynomial.derivative (Polynomial.X ^ (p ^ m) : Polynomial R) = 0 := by
        intro m hm
        rw [Polynomial.derivative_X_pow]
        have hd : p ∣ p ^ m := dvd_pow_self p (by omega)
        obtain ⟨q, hq⟩ := hd
        have hzero : ((p ^ m : ℕ) : R) = 0 := by
          rw [hq, Nat.cast_mul, hp0, zero_mul]
        rw [hzero, map_zero, zero_mul]
      have hdm : Polynomial.derivative mid = 0 := by
        simp only [mid, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · simp
        · rw [Polynomial.derivative_C_mul, hdp i.val (by omega), mul_zero]
      simp [f, hdm, hdp h hh]
  · intro _
    have hlt_pow : ∀ i : Fin h, p ^ i.val < p ^ h := fun i ↦
      Nat.pow_lt_pow_right hp.out.one_lt i.isLt
    have hdeg_mid : mid.degree < (p ^ h : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (p ^ h))).mpr fun i _ ↦ ?_
      split_ifs with hi
      · simp only [Polynomial.degree_zero]; exact_mod_cast WithBot.bot_lt_coe (p ^ h)
      · calc (Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)).degree
            ≤ (Polynomial.C (u i)).degree + (Polynomial.X ^ (p ^ i.val) : Polynomial R).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (p ^ i.val : WithBot ℕ) :=
              add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
          _ = (p ^ i.val : WithBot ℕ) := zero_add _
          _ < (p ^ h : WithBot ℕ) := by exact_mod_cast hlt_pow i
    have hdeg_lin : (Polynomial.C (p : R) * Polynomial.X).degree < (p ^ h : WithBot ℕ) := by
      have h1lt : 1 < p ^ h := calc 1 = p ^ 0 := (pow_zero p).symm
        _ < p ^ h := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      calc (Polynomial.C (p : R) * Polynomial.X).degree
          ≤ (Polynomial.C (p : R)).degree + (Polynomial.X : Polynomial R).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
        _ = (1 : WithBot ℕ) := zero_add _
        _ < (p ^ h : WithBot ℕ) := by exact_mod_cast h1lt
    have hdeg_low : (Polynomial.C (p : R) * Polynomial.X + mid).degree < (p ^ h : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hdeg_lin hdeg_mid)
    have hmonic_top : (Polynomial.X ^ (p ^ h) : Polynomial R).Monic := Polynomial.monic_X_pow _
    have hdeg_top : (Polynomial.X ^ (p ^ h) : Polynomial R).degree = (p ^ h : WithBot ℕ) :=
      Polynomial.degree_X_pow _
    have hdeg_f : f.degree = (p ^ h : WithBot ℕ) := by
      change ((Polynomial.C (p : R) * Polynomial.X + mid) + Polynomial.X ^ (p ^ h)).degree = _
      rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [hdeg_top]), hdeg_top]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq_some hdeg_f, ?_⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg_f]
    have hlow_c : (Polynomial.C (p : R) * Polynomial.X + mid).coeff (p ^ h) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt hdeg_low
    change ((Polynomial.C (p : R) * Polynomial.X + mid) + Polynomial.X ^ (p ^ h)).coeff (p ^ h) = 1
    rw [Polynomial.coeff_add, hlow_c, zero_add, Polynomial.coeff_X_pow_self]
