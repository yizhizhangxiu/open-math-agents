import OMAStatements.S_mo_430444
import Mathlib

open OMA.S_mo_430444

theorem OMA.solution : type_of% @OMA.S_mo_430444.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exhaustion inverse-limit existence and uniqueness
    intro B α s hcov ω hcompat
    have hex : ∀ x : B, ∃ i : ℕ, x ∈ s i := fun x => by
      have : x ∈ ⋃ i : ℕ, s i := by rw [hcov]; trivial
      exact Set.mem_iUnion.mp this
    let g : B → α := fun x => ω (Classical.choose (hex x)) x
    have hg : ∀ (i : ℕ) (x : B), x ∈ s i → g x = ω i x := fun i x hxi =>
      hcompat (Classical.choose (hex x)) i x (Classical.choose_spec (hex x)) hxi
    refine ⟨g, hg, fun g' hg' => funext fun x => ?_⟩
    obtain ⟨i, hi⟩ := hex x
    exact (hg' i x hi).trans (hg i x hi).symm
  · -- (2) Global uniqueness from exhaustion agreement
    intro B α s hcov η₁ η₂ h
    funext x
    have : x ∈ ⋃ i : ℕ, s i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    exact h i x hi
  · -- (3) Restriction preserves addition and multiplication
    intro B R _ s i f g
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · -- (4) Constant index and kernel rank imply constant cokernel rank
    intro B kerDim cokerDim ind k hind hker b₁ b₂
    have h1 := hind b₁; rw [hker b₁] at h1
    have h2 := hind b₂; rw [hker b₂] at h2
    omega
