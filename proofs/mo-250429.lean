import OMAStatements.S_mo_250429
import Mathlib

open OMA.S_mo_250429

theorem OMA.solution : type_of% @OMA.S_mo_250429.main := by
  let φ : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  let H : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]
  change (φ.det = 1 ∧ φ ^ 3 = 1 ∧ φ ≠ 1 ∧ φ ^ 2 ≠ 1 ∧ φ.mulVec ![1, 1, 1] = ![1, 1, 1] ∧
      ∀ i : Fin 3, φ.mulVec (Pi.single i 1) ≠ Pi.single i 1) ∧
    (∀ v : Fin 3 → ℤ, ∃ (a b c d : ℤ), v = a • (![0, 1, 0] : Fin 3 → ℤ) +
      b • (![0, 0, 1] : Fin 3 → ℤ) + c • φ.mulVec ![0, 1, 0] + d • φ.mulVec ![0, 0, 1]) ∧
    ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 1 + 2 - 0 + 0) - (1 - 3 + 3 - 1 + 0) = (1 - 0 + 2 - 0 + 1)) ∧
    (H.transpose = H ∧ H * H = 1 ∧ H.det = -1) ∧
    (∀ v : Fin 2 → ℤ, Even (v ⬝ᵥ H.mulVec v)) ∧
    (∀ a : ℝ, a ≠ 0 → 0 < (2 : ℝ) * a * a ∧ (2 : ℝ) * a * (-a) < 0)
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · -- (1) Cyclic permutation matrix φ in SL(3, Z) of order 3
    have hφ2 : φ * φ = (![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [φ])
    have hsq : φ ^ 2 = φ * φ := by rw [pow_succ, pow_one]
    have h3 : φ ^ 3 = φ ^ 2 * φ := pow_succ φ 2
    refine ⟨by rw [Matrix.det_fin_three]; simp [φ], ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3, hsq]
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hφ2, φ])
    · intro h; have := congr_fun (congr_fun h 0) 0; simp [φ] at this
    · intro h; have := congr_fun (congr_fun ((hsq.trans hφ2).symm.trans h) 0) 0; simp at this
    · ext i; fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro i h
      fin_cases i
      · have := congr_fun h 0; simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      · have := congr_fun h 1; simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      · have := congr_fun h 2; simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
  · -- (2) Longitudes and shifted longitudes span all of Z^3 (H_1 = 0)
    intro v
    refine ⟨v 1, v 2, 0, v 0, funext fun i => ?_⟩
    fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · -- (4) Hyperbolic form H symmetric, involutive, det = -1
    refine ⟨?_, ?_, by rw [Matrix.det_fin_two]; simp [H]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [H])
  · -- (5) Even lattice
    intro v; refine ⟨v 0 * v 1, ?_⟩
    simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · -- (6) Zero signature
    intro a ha
    have hsq : 0 < a * a := mul_self_pos.mpr ha
    exact ⟨by linarith, by linarith⟩
