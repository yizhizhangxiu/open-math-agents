import OMAStatements.S_mo_405122

open OMA.S_mo_405122

theorem OMA.solution : type_of% @OMA.S_mo_405122.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hd h1 h2
    have hdiag := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) h2
    have hoff := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) h2
    have hsym := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) h1
    simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two] at hdiag hoff
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two] at hsym
    have hv : M 0 1 = M 1 0 := by
      rw [mul_comm Complex.I] at hsym
      exact (mul_right_cancel₀ Complex.I_ne_zero) hsym
    have ha : M 0 0 = M 1 1 := hdiag
    have hb : M 0 1 = 0 := by linear_combination (hoff + hv) / 2
    have hc : M 1 0 = 0 := hv.symm.trans hb
    rw [Matrix.det_fin_two, hb, hc, ← ha, zero_mul, sub_zero] at hd
    have hs : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hs with hs | hs
    · have he : M 0 0 = 1 := sub_eq_zero.mp hs
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hb, hc, ← ha, he]
    · have he : M 0 0 = -1 := by linear_combination hs
      right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hb, hc, ← ha, he]
  · intro e
    let N : Matrix (Fin 2) (Fin 2) ℂ := -1
    have hn : N * N = 1 := by simp [N]
    have hu : IsUnit N.det := Matrix.isUnit_det_of_left_inverse hn
    have hs : N ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
      exact hn
    have hh (k : ℤ) : N ^ (2 * k) = 1 := by
      rw [Matrix.zpow_mul N hu, hs, Matrix.one_zpow]
    constructor
    · rintro ⟨k, rfl⟩
      simpa only [two_mul] using hh k
    · rintro ⟨k, rfl⟩
      rw [Matrix.zpow_add hu, hh, one_mul, zpow_one]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [pauli1, Matrix.det_fin_two, Complex.I_mul_I]
    · norm_num [pauli2, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pauli1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply, Complex.I_mul_I]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pauli2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply, Complex.I_mul_I, Matrix.vecMul_apply_eq_sum]
    · intro A B ha hb hc he
      rw [hc, mul_assoc B A A⁻¹, Matrix.mul_nonsing_inv A (ha ▸ isUnit_one),
        mul_one, Matrix.mul_nonsing_inv B (hb ▸ isUnit_one)] at he
      have hh := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) he
      norm_num [Matrix.one_apply] at hh
  · intro e θ
    have h (φ : ℝ) : HasDerivAt (abCS e) ((e : ℝ) * φ) φ := by
      have heq : (e : ℝ) * φ = ((e : ℝ) / 2) *
          ((↑(2 : ℕ) : ℝ) * φ ^ (2 - 1 : ℕ) * 1) := by
        norm_num <;> ring
      rw [heq]
      exact ((hasDerivAt_id' φ).fun_pow 2).const_mul ((e : ℝ) / 2)
    refine ⟨h θ, ?_, ?_⟩
    · intro he
      rw [(h θ).deriv, mul_eq_zero]
      have hn : (e : ℝ) ≠ 0 := by exact_mod_cast he
      simp [hn]
    · intro he φ
      rw [(h φ).deriv, he]
      simp
