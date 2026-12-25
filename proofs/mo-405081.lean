import OMAStatements.S_mo_405081
import Mathlib

open OMA.S_mo_405081

theorem OMA.solution : type_of% @OMA.S_mo_405081.main := by
  refine ⟨?_, ?_⟩
  · intro k _ Q hQ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨v, hv_ne, hv_ker⟩
        by_contra hdet
        have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet
        have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hunit
        have hv0 : v = 0 := by
          calc v = (1 : Matrix (Fin 3) (Fin 3) k).mulVec v := by simp
            _ = (Q⁻¹ * Q).mulVec v := by rw [hinv]
            _ = Q⁻¹.mulVec (Q.mulVec v) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
        exact hv_ne hv0
      · intro hdet
        by_contra hno
        push Not at hno
        have hinj : Function.Injective (Matrix.mulVecLin Q) := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro v hv
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
          by_contra hv_ne
          exact hno v ⟨hv_ne, hv⟩
        have hsurj : Function.Surjective (Matrix.mulVecLin Q) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
        have hunit : IsUnit Q.det := by
          have : IsUnit Q := by
            let e : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k) := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
            refine ⟨⟨Q, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
            · apply Matrix.toLin'.injective
              rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
              exact LinearMap.ext fun v => e.apply_symm_apply v
            · apply Matrix.toLin'.injective
              rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
              exact LinearMap.ext fun v => e.symm_apply_apply v
          exact (Matrix.isUnit_iff_isUnit_det Q).mp this
        exact (isUnit_iff_ne_zero.mp hunit) hdet
    · intro v ⟨_, hv⟩
      simp [quadForm, hv]
    · intro A
      have hsym : (A.transpose * Q * A).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]
      have hdet : (A.transpose * Q * A).det = A.det ^ 2 * Q.det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
      refine ⟨hsym, hdet, ?_⟩
      intro hunit
      rw [hdet]
      have hAne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
      simp [pow_ne_zero 2 hAne]
    · intro lam
      rw [Matrix.det_smul, Fintype.card_fin]
    · intro v w
      simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      have hcross : dotProduct w (Q.mulVec v) = dotProduct v (Q.mulVec w) := by
        have h1 : dotProduct w (Q.mulVec v) = (Q.transpose.mulVec w) ⬝ᵥ v := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        rw [hQ.eq] at h1
        rw [h1, dotProduct_comm]
      rw [hcross]; ring
  · intro k _ h2
    have hdiag_det : ∀ a b c : k, (diag3 a b c).det = a * b * c := by
      intro a b c
      simp [diag3, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
    have hdiag_mv : ∀ a b c : k, ∀ v : Fin 3 → k,
        (diag3 a b c).mulVec v = ![a * v 0, b * v 1, c * v 2] := by
      intro a b c v
      ext i; fin_cases i <;> simp [diag3, Matrix.mulVec_diagonal]
    have hdiag_qf : ∀ a b c : k, ∀ v : Fin 3 → k,
        quadForm (diag3 a b c) v = a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 := by
      intro a b c v
      simp only [quadForm, hdiag_mv, dotProduct, Fin.sum_univ_three]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hdiag_det]; ring
    · rintro ⟨v, hv_ne, hv_ker⟩
      rw [hdiag_mv] at hv_ker
      have h0 : v 0 = 0 := by
        have := congrArg (fun u : Fin 3 → k => u 0) hv_ker; simpa using this
      have h1 : v 1 = 0 := by
        have := congrArg (fun u : Fin 3 → k => u 1) hv_ker; simpa using this
      have h2' : v 2 = 0 := by
        have := congrArg (fun u : Fin 3 → k => u 2) hv_ker; simpa using this
      apply hv_ne; ext i; fin_cases i <;> simp [h0, h1, h2']
    · rw [hdiag_det]; ring
    · intro v
      constructor
      · rintro ⟨hv_ne, hv_ker⟩
        rw [hdiag_mv] at hv_ker
        have h0 : v 0 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 0) hv_ker; simpa using this
        have h1 : v 1 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 1) hv_ker; simpa using this
        refine ⟨h0, h1, ?_⟩
        intro h2'
        apply hv_ne; ext i; fin_cases i <;> simp [h0, h1, h2']
      · rintro ⟨h0, h1, h2ne⟩
        refine ⟨fun hv0 => h2ne (congrArg (fun u : Fin 3 → k => u 2) hv0), ?_⟩
        rw [hdiag_mv]; ext i; fin_cases i <;> simp [h0, h1]
    · intro v
      rw [hdiag_qf]
      have : (1 : k) * v 0 ^ 2 + -1 * v 1 ^ 2 + 0 * v 2 ^ 2 = (v 0 - v 1) * (v 0 + v 1) := by ring
      rw [this, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    · rw [hdiag_det]; ring
    · intro v
      constructor
      · rintro ⟨hv_ne, hv_ker⟩
        rw [hdiag_mv] at hv_ker
        have h0 : v 0 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 0) hv_ker; simpa using this
        refine ⟨h0, ?_⟩
        by_contra h12; push Not at h12
        apply hv_ne; ext i; fin_cases i <;> simp [h0, h12.1, h12.2]
      · rintro ⟨h0, h1 | h2'⟩
        · refine ⟨fun hv0 => h1 (congrArg (fun u : Fin 3 → k => u 1) hv0), ?_⟩
          rw [hdiag_mv]; ext i; fin_cases i <;> simp [h0]
        · refine ⟨fun hv0 => h2' (congrArg (fun u : Fin 3 → k => u 2) hv0), ?_⟩
          rw [hdiag_mv]; ext i; fin_cases i <;> simp [h0]
    · intro v; rw [hdiag_qf]; ring
    · intro t
      have hd : (diag3 (1 : k) (-1) t).det = -t := by rw [hdiag_det]; ring
      refine ⟨hd, ?_⟩
      constructor
      · rintro ⟨v, hv_ne, hv_ker⟩
        rw [hdiag_mv] at hv_ker
        have h0 : v 0 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 0) hv_ker; simpa using this
        have h1 : v 1 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 1) hv_ker; simpa using this
        have ht2 : t * v 2 = 0 := by
          have := congrArg (fun u : Fin 3 → k => u 2) hv_ker; simpa using this
        by_contra ht
        have h2' : v 2 = 0 := (mul_eq_zero.mp ht2).resolve_left ht
        apply hv_ne; ext i; fin_cases i <;> simp [h0, h1, h2']
      · intro ht
        subst ht
        refine ⟨![0, 0, 1], ?_, ?_⟩
        · intro h; have := congrArg (fun u : Fin 3 → k => u 2) h; simp at this
        · rw [hdiag_mv]; ext i; fin_cases i <;> simp
    · let e : symmMatSub k ≃ₗ[k] (Fin 6 → k) :=
        { toFun := fun Q => ![Q.1 0 0, Q.1 0 1, Q.1 0 2, Q.1 1 1, Q.1 1 2, Q.1 2 2]
          invFun := fun f =>
            ⟨Matrix.of fun i j =>
              match i, j with
              | 0, 0 => f 0 | 0, 1 => f 1 | 0, 2 => f 2
              | 1, 0 => f 1 | 1, 1 => f 3 | 1, 2 => f 4
              | 2, 0 => f 2 | 2, 1 => f 4 | 2, 2 => f 5,
             by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
          map_add' := fun Q1 Q2 => by funext i; fin_cases i <;> rfl
          map_smul' := fun c Q => by funext i; fin_cases i <;> rfl
          left_inv := fun Q => by
            apply Subtype.ext; ext i j
            have hsym := Q.2
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact (congrFun (congrFun hsym.eq _) _).symm
          right_inv := fun f => by funext i; fin_cases i <;> rfl }
      exact e.finrank_eq.trans (Module.finrank_fin_fun k)
