import OMAStatements.S_mo_130072

open MeasureTheory

lemma ig (L : ℝ) (f : ℝ → ℝ) (hL : 0 < L) : 0 ≤ ∫ s in (0:ℝ)..L, (f s)^2 :=
  intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _

lemma cs (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hL : 0 < L) :
    (∫ s in (0:ℝ)..L, f s)^2 ≤ L * ∫ s in (0:ℝ)..L, (f s)^2 := by
  set I := ∫ s in (0:ℝ)..L, f s
  have h := ig L (fun s => f s - I / L) hL
  have e : (∫ s in (0:ℝ)..L, (f s - I / L)^2) = (∫ s in (0:ℝ)..L, (f s)^2) - I^2 / L := by
    have : (fun s => (f s - I / L)^2) = fun s => ((f s)^2 - (2 * (I/L)) * f s) + (I/L)^2 := by
      funext s; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [sub_zero, smul_eq_mul]
      change _ - 2 * (I/L) * I + _ = _
      field_simp
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e] at h
  have := mul_nonneg hL.le h
  rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at this
  linarith

lemma dlin (a b : ℝ) : deriv (fun x : ℝ => a + b * x) = fun _ => b := by
  funext x
  simp

open OMA.S_mo_130072 in
theorem OMA.solution : type_of% @OMA.S_mo_130072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L tau g0 g1 x hL ht u
    have hd : (2 + tau * L) ≠ 0 := by positivity
    have hu : u = fun x => robinA L tau g0 g1 + robinB L tau g0 g1 * x := rfl
    have du : deriv u = fun _ => robinB L tau g0 g1 := by rw [hu, dlin]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [du]; simp
    · rw [du, hu]; simp only [robinA]; field_simp; ring
    · rw [du, hu]; simp only [robinA, robinB]; field_simp; ring
    · intro w hw h2 h0 h1
      have d1 : Differentiable ℝ w := hw.differentiable (by norm_num)
      have c : ∀ s, deriv w s = deriv w 0 := fun s =>
        is_const_of_deriv_eq_zero hw.differentiable_deriv_two h2 s 0
      have lin : ∀ s, w s = w 0 + deriv w 0 * s := fun s => by
        have := is_const_of_deriv_eq_zero (f := fun s => w s - deriv w 0 * s) (by fun_prop)
          (fun t => by rw [deriv_fun_sub (d1 t) (by fun_prop)]; simp [c t]) s 0
        simp at this; linarith
      rw [c L, lin L] at h1
      have e0 : deriv w 0 = tau * w 0 := by linarith
      rw [e0] at h1
      rw [lin x, e0, (mul_eq_zero.1 (by linear_combination h1 :
        w 0 * (tau * (2 + tau * L)) = 0)).resolve_right (by positivity)]; ring
  · intro L tau w x hL ht hw hx
    have cd : Continuous (deriv w) := hw.continuous_deriv le_rfl
    have d1 : Differentiable ℝ w := hw.differentiable (by norm_num)
    have J0 := ig L (deriv w) hL
    have key : (w x)^2 ≤ (1 / tau + L) * (tau * (w 0)^2 + ∫ s in (0:ℝ)..L, (deriv w s)^2) := by
      have b : (w x - w 0)^2 ≤ L * ∫ s in (0:ℝ)..L, (deriv w s)^2 := by
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]; simp; positivity
        · have := cs x (deriv w) cd h
          rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => d1 s) (cd.intervalIntegrable _ _)] at this
          refine this.trans ?_
          apply mul_le_mul hx.2 _ (ig x _ h) hL.le
          exact intervalIntegral.integral_mono_interval le_rfl h.le hx.2
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [show (1 / tau + L) * (tau * (w 0)^2 + ∫ s in (0:ℝ)..L, (deriv w s)^2) =
        (1 + L * tau) * (tau * (w 0)^2 + ∫ s in (0:ℝ)..L, (deriv w s)^2) / tau by field_simp,
        le_div_iff₀ ht]
      refine le_of_mul_le_mul_left ?_ hL
      nlinarith [sq_nonneg (L * tau * w 0 - (w x - w 0)),
        mul_nonneg (by positivity : 0 ≤ 1 + L * tau) (sub_nonneg.2 b)]
    refine ⟨key, fun h => ?_⟩
    unfold robinQuad at h
    have p := mul_nonneg ht.le (sq_nonneg (w 0))
    have q := mul_nonneg ht.le (sq_nonneg (w L))
    have w0 : w 0 ^ 2 = 0 := by nlinarith
    rw [show (∫ s in (0:ℝ)..L, (deriv w s)^2) = 0 by linarith, w0] at key
    exact (pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg (w x)])
  · intro L tau g0 g1 v hL ht hv
    have cd : Continuous (deriv v) := hv.continuous_deriv le_rfl
    have d1 : Differentiable ℝ v := hv.differentiable (by norm_num)
    have main : robinEnergy L tau g0 g1 (fun s => robinSol L tau g0 g1 s + v s) - robinEnergy L tau g0 g1 (robinSol L tau g0 g1) = (1 / 2 : ℝ) * robinQuad L tau v := by
      have hd : (2 + tau * L) ≠ 0 := by positivity
      set a := robinA L tau g0 g1 with ha
      set b := robinB L tau g0 g1 with hb
      have hu : robinSol L tau g0 g1 = fun x => a + b * x := rfl
      have e1 : deriv (fun s => a + b * s + v s) = fun s => b + deriv v s := by
        funext s
        rw [deriv_fun_add (by fun_prop) (d1 s)]; simp
      have i1 : (∫ s in (0:ℝ)..L, (b + deriv v s)^2) = b^2 * L + 2 * b * (v L - v 0) + ∫ s in (0:ℝ)..L, (deriv v s)^2 := by
        have : (fun s => (b + deriv v s)^2) = fun s => (b^2 + (2*b) * deriv v s) + (deriv v s)^2 := by
          funext s; ring
        rw [this, intervalIntegral.integral_add, intervalIntegral.integral_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          intervalIntegral.integral_deriv_eq_sub (fun s _ => d1 s) (cd.intervalIntegrable _ _)]
        · simp only [sub_zero, smul_eq_mul]; ring
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      have i2 : (∫ s in (0:ℝ)..L, b^2) = b^2 * L := by simp [mul_comm]
      have h0 : tau * a = g0 + b := by
        rw [ha]; unfold robinA; rw [← hb]; field_simp
      have h1 : b * (2 + tau * L) = g1 - g0 := by
        rw [hb]; unfold robinB; field_simp
      unfold robinEnergy robinQuad
      rw [hu, e1, dlin, i1, i2]
      linear_combination (v 0 + v L) * h0 + v L * h1
    refine ⟨main, ?_⟩
    have : 0 ≤ robinQuad L tau v := by
      have := ig L (deriv v) hL
      unfold robinQuad
      positivity
    linarith
  · intro k R tau hk hR ht f
    obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    have df : deriv f = fun r => ((n+1 : ℕ):ℝ) * r^n := by
      funext r; simp [f]
    have e : deriv f R + tau * f R = (((n+1 : ℕ):ℝ) + tau * R) * R^n := by
      rw [df]
      simp [f, pow_succ]; ring
    refine ⟨?_, e, by positivity, ?_, ?_⟩
    · rw [df]
      cases n <;> simp [f] <;> ring
    · rw [e]
      have : R^n ≠ 0 := pow_ne_zero _ hR.ne'
      simp only [f, pow_succ]
      rw [mul_comm ((_:ℝ) + tau * R), mul_div_mul_left _ _ this]
    · exact div_le_div_of_nonneg_left hR.le (by positivity) (by nlinarith)
