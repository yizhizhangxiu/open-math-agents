import OMAStatements.S_mo_219730

open OMA.S_mo_219730 Polynomial Matrix
open scoped BigOperators

private theorem conn_add_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (u v : Fin n → Polynomial K) :
    conn A (u + v) = conn A u + conn A v := by
  ext i
  simp only [conn, Pi.add_apply, derivative_add, Matrix.mulVec, dotProduct,
    mul_add, Finset.sum_add_distrib]
  abel

private theorem conn_smul_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (f : Polynomial K)
    (v : Fin n → Polynomial K) :
    conn A (f • v) = f • conn A v + derivative f • v := by
  ext i
  simp only [conn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_mul,
    Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum]
  rw [show (∑ j, A i j * (f * v j)) = ∑ j, f * (A i j * v j) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  ring

private theorem conn_zero_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) : conn A 0 = 0 := by
  ext i
  simp [conn, Matrix.mulVec, dotProduct]

private theorem iter_add_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (k : ℕ)
    (u v : Fin n → Polynomial K) :
    (conn A)^[k] (u + v) = (conn A)^[k] u + (conn A)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, conn_add_aux]

private theorem iter_const_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (k : ℕ) (c : K)
    (v : Fin n → Polynomial K) :
    (conn A)^[k] (C c • v) = C c • (conn A)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, conn_smul_aux, derivative_C,
      zero_smul, add_zero]

private theorem iter_X_aux {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (m : ℕ)
    (v : Fin n → Polynomial K) :
    (conn A)^[m + 1] ((X : Polynomial K) • v) =
      (X : Polynomial K) • (conn A)^[m + 1] v + C ((m + 1 : ℕ) : K) • (conn A)^[m] v := by
  induction m with
  | zero => simpa using conn_smul_aux A (X : Polynomial K) v
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, conn_add_aux, conn_smul_aux A (X : Polynomial K),
      conn_smul_aux A (C (((m + 1 : ℕ) : K)))]
    simp only [derivative_X, derivative_C, one_smul, zero_smul, add_zero,
      ← Function.iterate_succ_apply']
    simp only [Nat.cast_succ, map_add, map_one, add_smul, one_smul]
    abel

private theorem iter_linear_aux {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial K))
    (f : Polynomial K) (v : Fin n → Polynomial K) :
    (conn A)^[p] (f • v) = f • (conn A)^[p] v := by
  have hx (w : Fin n → Polynomial K) :
      (conn A)^[p] ( (X : Polynomial K) • w) = (X : Polynomial K) • (conn A)^[p] w := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have hz : ((m + 1 : ℕ) : K) = 0 := by
      change (m.succ : K) = 0
      rw [← hm, CharP.cast_eq_zero_iff K p]
    rw [hm, iter_X_aux, hz, map_zero, zero_smul, add_zero]
  have hpow (k : ℕ) : (conn A)^[p] ((X : Polynomial K) ^ k • v) = (X : Polynomial K) ^ k • (conn A)^[p] v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, mul_smul, hx, ih]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_smul, add_smul, iter_add_aux, hf, hg]
  | monomial k c => rw [← C_mul_X_pow_eq_monomial, mul_smul, mul_smul, iter_const_aux, hpow]

theorem OMA.solution : type_of% @OMA.S_mo_219730.main := by
  intro K p _ _ _
  refine ⟨?_, ?_, fun n => iter_linear_aux p (n := n), ?_⟩
  · intro f
    constructor
    · intro hf k hk
      cases k with
      | zero => exact (hk (dvd_zero p)).elim
      | succ k =>
        have h := congrArg (fun g : Polynomial K => g.coeff k) hf
        rw [coeff_derivative, coeff_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (fun he =>
          hk ((CharP.cast_eq_zero_iff K p _).mp (by simpa only [Nat.cast_succ] using he)))
    · intro hf
      ext k
      rw [coeff_derivative, coeff_zero]
      by_cases hk : p ∣ k + 1
      · rw [show (k : K) + 1 = 0 by simpa only [Nat.cast_succ] using (CharP.cast_eq_zero_iff K p _).mpr hk, mul_zero]
      · rw [hf _ hk, zero_mul]
  · intro f
    let A : Matrix (Fin 1) (Fin 1) (Polynomial K) := 0
    have h (k : ℕ) (g : Polynomial K) :
        (conn A)^[k] (fun _ => g) = fun _ => derivative^[k] g := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        ext i
        simp [conn, A, Matrix.mulVec, dotProduct]
    have hz (k : ℕ) : derivative^[k + 1] (1 : Polynomial K) = 0 := by
      rw [Function.iterate_succ_apply, derivative_one]
      induction k with
      | zero => rfl
      | succ k ih => simp [Function.iterate_succ_apply', ih]
    have he := iter_linear_aux p A f (fun _ => 1)
    have he' : derivative^[p] f = f * derivative^[p] (1 : Polynomial K) := by
      simpa only [Pi.smul_def, smul_eq_mul, mul_one, h] using
        congrFun he (0 : Fin 1)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [he', hm, hz, mul_zero]
  · intro n A Y hY hcol w
    have hz (k : ℕ) : (conn A)^[k] 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, conn_zero_aux]
    have hc (j : Fin n) : (conn A)^[p] (fun i => Y i j) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      rw [hm, Function.iterate_succ_apply, hcol, hz]
    have hh (u : Fin n → Polynomial K) : (conn A)^[p] (Y.mulVec u) = 0 := by
      have he : Y.mulVec u = ∑ j, u j • (fun i => Y i j) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [he]
      classical
      have hs (s : Finset (Fin n)) :
          (conn A)^[p] (∑ j ∈ s, u j • (fun i => Y i j)) = 0 := by
        induction s using Finset.induction_on with
        | empty => simpa using hz p
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, iter_add_aux, iter_linear_aux p, hc, ih, smul_zero, add_zero]
      exact hs Finset.univ
    have he : Y.mulVec (Y.adjugate.mulVec w) = Y.det • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hh' := hh (Y.adjugate.mulVec w)
    rw [he, iter_linear_aux p] at hh'
    funext i
    exact (mul_eq_zero.mp (congrFun hh' i)).resolve_left hY
