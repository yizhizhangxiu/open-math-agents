import OMAStatements.S_mo_416070
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_416070.main := by
  have hScheme : ∀ {X Y : Scheme} (f : X ⟶ Y), Etale f → (IsOpenImmersion f ↔ Mono f) := by
    intro X Y f hf
    constructor
    · intro hOpen
      exact inferInstance
    · intro hMono
      have ⟨hFlat, _, hLfp⟩ := (Etale.iff_flat_and_formallyUnramified (f := f)).1 hf
      exact IsOpenImmersion.of_flat_of_mono f
  refine ⟨hScheme, ?_, ?_⟩
  · intro Y U V φ
    have hEtaleLeft : Etale φ.left := inferInstance
    refine (hScheme φ.left hEtaleLeft).trans ?_
    constructor
    · intro hMonoLeft
      constructor
      intro W g₁ g₂ hg
      apply (Scheme.Etale.forget Y).map_injective
      apply (Over.forget Y).map_injective
      have h : (Scheme.Etale.forget Y ⋙ Over.forget Y).map g₁ ≫
          (Scheme.Etale.forget Y ⋙ Over.forget Y).map φ =
          (Scheme.Etale.forget Y ⋙ Over.forget Y).map g₂ ≫
          (Scheme.Etale.forget Y ⋙ Over.forget Y).map φ := by
        simpa only [Functor.map_comp] using congrArg (Scheme.Etale.forget Y ⋙ Over.forget Y).map hg
      have hφl : (Scheme.Etale.forget Y ⋙ Over.forget Y).map φ = φ.left := by
        dsimp only [Functor.comp_map, Scheme.Etale.forget, MorphismProperty.Over.forget,
          MorphismProperty.Comma.forget, Over.forget_map]
        rfl
      rw [hφl] at h
      exact (cancel_mono φ.left).1 h
    · intro hMonoPhi
      constructor
      intro W g₁ g₂ hg
      have : Mono ((Scheme.Etale.forget Y ⋙ Over.forget Y).map φ) :=
        Functor.map_mono (Scheme.Etale.forget Y ⋙ Over.forget Y) φ
      have hφ : Mono φ.left := this
      exact (cancel_mono φ.left).1 hg
  · intro X Y f hf
    refine (hScheme f hf).trans ?_
    constructor
    · intro hMono
      exact inferInstance
    · intro hDiagIso
      constructor
      intro W g₁ g₂ hg
      let l : W ⟶ pullback f f := pullback.lift g₁ g₂ hg
      have h1 : l ≫ inv (pullback.diagonal f) ≫ pullback.diagonal f ≫ pullback.fst f f = g₁ := by
        rw [IsIso.inv_hom_id_assoc, pullback.lift_fst]
      have h2 : l ≫ inv (pullback.diagonal f) ≫ pullback.diagonal f ≫ pullback.snd f f = g₂ := by
        rw [IsIso.inv_hom_id_assoc, pullback.lift_snd]
      rw [pullback.diagonal_fst, Category.comp_id] at h1
      rw [pullback.diagonal_snd, Category.comp_id] at h2
      exact h1.symm.trans h2
