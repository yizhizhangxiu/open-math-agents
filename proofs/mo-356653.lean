import OMAStatements.S_mo_356653
import Mathlib

open OMA.S_mo_356653

theorem OMA.solution : type_of% @OMA.S_mo_356653.main := by
  intro L X π
  dsimp only
  let R := {t : ℝ // 0 ≤ t}
  let rel : (L × R) → (L × R) → Prop := fun p q =>
    p = q ∨ (p.2.1 = 0 ∧ q.2.1 = 0 ∧ π p.1 = π q.1)
  have hE : Equivalence rel := {
    refl := fun p => Or.inl rfl
    symm := by
      rintro p q (rfl | ⟨hp, hq, hπ⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hp, hπ.symm⟩
    trans := by
      rintro p q r (rfl | ⟨hp, hq, hπ1⟩) (rfl | ⟨hq', hr, hπ2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hq', hr, hπ2⟩
      · exact Or.inr ⟨hp, hq, hπ1⟩
      · exact Or.inr ⟨hp, hr, hπ1.trans hπ2⟩
  }
  refine ⟨hE, ?_, ?_, ?_, ?_⟩
  · -- (1) Bijection L -> {q // rho_c q = 1}
    constructor
    · intro a b hab
      have hq : Quotient.mk ⟨rel, hE⟩ (a, (⟨1, zero_le_one⟩ : R)) =
          Quotient.mk ⟨rel, hE⟩ (b, (⟨1, zero_le_one⟩ : R)) := congr_arg Subtype.val hab
      rcases Quotient.exact hq with heq | ⟨h1, _, _⟩
      · exact congr_arg Prod.fst heq
      · norm_num at h1
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      refine ⟨p.1, Subtype.ext ?_⟩
      exact Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext hp.symm)))
  · -- (2) Bijection {q // rho_c q = 0} -> range pi
    constructor
    · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hπ
      apply Subtype.ext
      refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ h₁ h₂ hp => ?_) hq₁ hq₂ hπ
      exact Quotient.sound (Or.inr ⟨h₁, h₂, congr_arg Subtype.val hp⟩)
    · rintro ⟨x, a, rfl⟩
      exact ⟨⟨Quotient.mk ⟨rel, hE⟩ (a, ⟨0, le_rfl⟩), rfl⟩, rfl⟩
  · -- (3) Scaling action lambda >= 0
    intro lam hlam
    let sc : Quotient (⟨rel, hE⟩ : Setoid (L × R)) → Quotient (⟨rel, hE⟩ : Setoid (L × R)) :=
      Quotient.map (fun p => (p.1, (⟨lam * p.2.1, mul_nonneg hlam p.2.2⟩ : R))) (by
        rintro p q (rfl | ⟨hp, hq, hπ⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨by simp [hp], by simp [hq], hπ⟩)
    refine ⟨sc, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro q; exact Quotient.inductionOn q fun _ => rfl
    · intro q; exact Quotient.inductionOn q fun _ => rfl
    · intro q hq
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      change p.2.1 = 0 at hp
      exact Quotient.sound (Or.inr ⟨by simp [hp], hp, rfl⟩)
  · -- (4) Exponential radial flow
    refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      exact Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext (by simp))))
    · intro s₁ s₂ q
      refine Quotient.inductionOn q fun p => ?_
      exact Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext (by simp [Real.exp_add, mul_assoc]))))
    · intro s q; exact Quotient.inductionOn q fun _ => rfl
    · intro s q hq
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      change p.2.1 = 0 at hp
      exact Quotient.sound (Or.inr ⟨by simp [hp], hp, rfl⟩)
    · intro s
      constructor
      · intro a b hab
        have hq : Quotient.mk ⟨rel, hE⟩ (a, (⟨Real.exp s * 1, mul_nonneg (Real.exp_pos s).le zero_le_one⟩ : R)) =
            Quotient.mk ⟨rel, hE⟩ (b, (⟨Real.exp s * 1, mul_nonneg (Real.exp_pos s).le zero_le_one⟩ : R)) :=
          congr_arg Subtype.val hab
        rcases Quotient.exact hq with heq | ⟨h1, _, _⟩
        · exact congr_arg Prod.fst heq
        · linarith [Real.exp_pos s]
      · rintro ⟨q, hq⟩
        refine Quotient.inductionOn q (fun p hp => ?_) hq
        change p.2.1 = Real.exp s at hp
        refine ⟨p.1, Subtype.ext ?_⟩
        exact Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext (by change Real.exp s * 1 = p.2.1; rw [mul_one, hp]))))
