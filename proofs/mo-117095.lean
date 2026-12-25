import OMAStatements.S_mo_117095
import Mathlib

open OMA.S_mo_117095

theorem OMA.solution : type_of% @OMA.S_mo_117095.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X A₁ A₂ _ _ _ a₁ a₂ h1 h2
    obtain ⟨f, hf, hf_u⟩ := h1 A₂ a₂
    obtain ⟨g, hg, hg_u⟩ := h2 A₁ a₁
    have hgf : g.comp f = AddMonoidHom.id A₁ := by
      have h1' : (g.comp f).comp a₁ = a₁ := by
        rw [AddMonoidHom.comp_assoc, hf, hg]
      have h2' : (AddMonoidHom.id A₁).comp a₁ = a₁ := rfl
      exact (h1 A₁ a₁).unique h1' h2'
    have hfg : f.comp g = AddMonoidHom.id A₂ := by
      have h1' : (f.comp g).comp a₂ = a₂ := by
        rw [AddMonoidHom.comp_assoc, hg, hf]
      have h2' : (AddMonoidHom.id A₂).comp a₂ = a₂ := rfl
      exact (h2 A₂ a₂).unique h1' h2'
    let e : A₁ ≃+ A₂ :=
      { toFun := f
        invFun := g
        left_inv := fun x => congrArg (fun φ : A₁ →+ A₁ => φ x) hgf
        right_inv := fun y => congrArg (fun φ : A₂ →+ A₂ => φ y) hfg
        map_add' := f.map_add }
    refine ⟨e, hf, ?_⟩
    intro e' he'
    have heq : e'.toAddMonoidHom = f := hf_u e'.toAddMonoidHom he'
    ext x; exact congrArg (fun φ : A₁ →+ A₂ => φ x) heq
  · intro X Y A B _ _ _ _ a b ha hb C _ f
    let fX : X →+ C := f.comp (AddMonoidHom.inl X Y)
    let fY : Y →+ C := f.comp (AddMonoidHom.inr X Y)
    obtain ⟨gX, hgX, hgX_u⟩ := ha C fX
    obtain ⟨gY, hgY, hgY_u⟩ := hb C fY
    let g : A × B →+ C := gX.coprod gY
    refine ⟨g, ?_, ?_⟩
    · ext ⟨x, y⟩
      change gX (a x) + gY (b y) = f (x, y)
      have hx : gX (a x) = f (x, 0) := congrArg (fun φ : X →+ C => φ x) hgX
      have hy : gY (b y) = f (0, y) := congrArg (fun φ : Y →+ C => φ y) hgY
      rw [hx, hy, ← map_add]
      congr 1; ext <;> simp
    · intro g' hg'
      have h1 : g'.comp (AddMonoidHom.inl A B) = gX := by
        apply hgX_u
        ext x
        have := congrArg (fun φ : X × Y →+ C => φ (x, 0)) hg'
        simpa [fX] using this
      have h2 : g'.comp (AddMonoidHom.inr A B) = gY := by
        apply hgY_u
        ext y
        have := congrArg (fun φ : X × Y →+ C => φ (0, y)) hg'
        simpa [fY] using this
      ext ⟨u, v⟩
      have huv : (u, v) = (u, 0) + (0, v) := by ext <;> simp
      rw [huv, map_add, map_add]
      have hu' : g' (u, 0) = gX u := congrArg (fun φ : A →+ C => φ u) h1
      have hv' : g' (0, v) = gY v := congrArg (fun φ : B →+ C => φ v) h2
      have hgu : g (u, 0) = gX u := by change gX u + gY 0 = gX u; simp
      have hgv : g (0, v) = gY v := by change gX 0 + gY v = gY v; simp
      rw [hu', hv', hgu, hgv]
  · intro S E _ _ hS B _ f
    refine ⟨f.comp (AddMonoidHom.inr S E), ?_, ?_⟩
    · ext ⟨s, e⟩
      change f (0, e) = f (s, e)
      congr 1; ext
      · exact Subsingleton.elim _ _
      · rfl
    · intro g' hg'
      ext e
      have := congrArg (fun φ : S × E →+ B => φ (0, e)) hg'
      simpa using this
  · intro S₁ S₂ E _ _ _ _ _
    exact ⟨AddEquiv.refl E, by ext ⟨s, e⟩; rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w; simp [latH]; ring
    · intro v w; simp [latOdd]; ring
    · intro v; exact ⟨v 0 * v 1, by simp [latH]; ring⟩
    · intro h
      have := h ![1, 0]
      simp [latOdd] at this
    · simp [Matrix.det_fin_two, latH, Pi.single_apply]
    · simp [Matrix.det_fin_two, latOdd, Pi.single_apply]
    · rintro ⟨e, he⟩
      let w := e.symm ![1, 0]
      have h1 : latH w w = latOdd ![1, 0] ![1, 0] := by
        rw [← he w w]; simp [w]
      have hev : Even (latH w w) := ⟨w 0 * w 1, by simp [latH]; ring⟩
      rw [h1] at hev
      simp [latOdd] at hev
