import OMAStatements.S_mo_456044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456044.main := by
  constructor
  · intro G₁ G₂ _ _ H₁ H₂ _ _ e he
    let f : G₁ ⧸ H₁ →* G₂ ⧸ H₂ :=
      QuotientGroup.map H₁ H₂ e.toMonoidHom fun x hx ↦ (he x).mp hx
    let g : G₂ ⧸ H₂ →* G₁ ⧸ H₁ :=
      QuotientGroup.map H₂ H₁ e.symm.toMonoidHom fun y hy ↦ by
        change e.symm y ∈ H₁
        rw [he (e.symm y)]; simpa using hy
    let qe : G₁ ⧸ H₁ ≃* G₂ ⧸ H₂ :=
      { toFun := f
        invFun := g
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          simp [f, g]
        right_inv := fun q ↦ by
          obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
          simp [f, g]
        map_mul' := map_mul f }
    refine ⟨qe, fun x ↦ rfl, fun qe' hqe' ↦ ?_⟩
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact hqe' x
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    let e : (ZMod n ≃+ ZMod n) ≃ (ZMod n)ˣ :=
      { toFun := fun α ↦
          { val := α 1
            inv := α.symm 1
            val_inv := by
              have hmul : ∀ (φ : ZMod n →+ ZMod n) (x : ZMod n), φ x = φ 1 * x := fun φ x ↦ by
                have := φ.map_zsmul (x.val : ℤ) 1
                have hx : ((x.val : ℤ) • (1 : ZMod n)) = x := by simp [ZMod.natCast_zmod_val]
                rw [hx] at this
                rw [this]; simp [ZMod.natCast_zmod_val, mul_comm]
              calc α 1 * α.symm 1 = α (α.symm 1) := (hmul α.toAddMonoidHom (α.symm 1)).symm
                _ = 1 := α.apply_symm_apply 1
            inv_val := by
              have hmul : ∀ (φ : ZMod n →+ ZMod n) (x : ZMod n), φ x = φ 1 * x := fun φ x ↦ by
                have := φ.map_zsmul (x.val : ℤ) 1
                have hx : ((x.val : ℤ) • (1 : ZMod n)) = x := by simp [ZMod.natCast_zmod_val]
                rw [hx] at this
                rw [this]; simp [ZMod.natCast_zmod_val, mul_comm]
              calc α.symm 1 * α 1 = α.symm (α 1) := (hmul α.symm.toAddMonoidHom (α 1)).symm
                _ = 1 := α.symm_apply_apply 1 }
        invFun := fun u ↦
          { toFun := fun x ↦ u.val * x
            invFun := fun x ↦ u.inv * x
            left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, u.inv_val, one_mul]
            right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, u.val_inv, one_mul]
            map_add' := fun x y ↦ mul_add _ _ _ }
        left_inv := fun α ↦ by
          ext x
          change α 1 * x = α.toAddMonoidHom x
          have := α.toAddMonoidHom.map_zsmul (x.val : ℤ) 1
          have hx : ((x.val : ℤ) • (1 : ZMod n)) = x := by simp [ZMod.natCast_zmod_val]
          rw [hx] at this
          rw [this]; simp [ZMod.natCast_zmod_val, mul_comm]
        right_inv := fun u ↦ by
          apply Units.ext; change u.val * 1 = u.val; exact mul_one _ }
    exact ⟨⟨e⟩, by rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]⟩
