import OMAStatements.S_mo_133039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133039.main := by
  constructor
  · intro K _ m n A B D
    dsimp only
    have hdet : (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
      Matrix.det_fromBlocks_zero₂₁ A B D
    have hdet_ss : (Matrix.fromBlocks A 0 0 D).det = A.det * D.det :=
      Matrix.det_fromBlocks_zero₂₁ A 0 D
    have htr : (Matrix.fromBlocks A B 0 D).trace = (Matrix.fromBlocks A 0 0 D).trace := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have hch : ∀ X : Matrix (Fin m) (Fin n) K,
        (Matrix.fromBlocks A X 0 D).charpoly = A.charpoly * D.charpoly := fun X ↦ by
      rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly]
      have hcm : (Matrix.fromBlocks A X 0 D).charmatrix =
          Matrix.fromBlocks A.charmatrix (-(X.map Polynomial.C)) 0 D.charmatrix := by
        ext i j
        cases i <;> cases j <;> simp [Matrix.charmatrix, Matrix.fromBlocks, Matrix.diagonal]
      rw [hcm, Matrix.det_fromBlocks_zero₂₁]
    exact ⟨hdet.trans hdet_ss.symm, htr, hch B, (hch B).trans (hch 0).symm⟩
  · intro K _ _
    dsimp only
    have hch_t : (1 : Matrix (Fin 2) (Fin 2) K).charpoly = (Polynomial.X - 1) ^ 2 := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      simp [Matrix.diagonal]; ring
    have hch_u : ∀ k : ℤ, (!![(1 : K), (k : K); 0, 1]).charpoly = (Polynomial.X - 1) ^ 2 := fun k ↦ by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      simp [Matrix.diagonal]; ring
    refine ⟨fun k ↦ ⟨?_, ?_, (hch_u k).trans hch_t.symm, hch_u k⟩, fun j k ↦ ?_, ?_⟩
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rintro ⟨U, hU⟩
      have h1 := hU 1
      simp only [mul_one, Int.cast_one] at h1
      have hsub : (!![(1 : K), 1; 0, 1] - 1) * U.1 = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      have hmul : (!![(1 : K), 1; 0, 1] - 1) * (U.1 * U⁻¹.1) = 0 := by
        rw [← Matrix.mul_assoc, hsub, zero_mul]
      rw [show U.1 * U⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel U), mul_one] at hmul
      have h01 := congrFun (congrFun hmul 0) 1
      simp at h01
