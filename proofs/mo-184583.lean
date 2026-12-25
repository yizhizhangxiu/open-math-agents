import OMAStatements.S_mo_184583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184583.main := by
  intro R _ t
  have hunit : IsUnit (algebraMap R (Localization (Submonoid.powers t)) t) :=
    IsLocalization.map_units (Localization (Submonoid.powers t)) (⟨t, ⟨1, pow_one t⟩⟩ : Submonoid.powers t)
  refine ⟨hunit, ?_, ?_, ?_⟩
  · intro S _ f hf
    have hmap : ∀ y : Submonoid.powers t, IsUnit (f y) := by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow]
      exact hf.pow n
    refine ⟨IsLocalization.lift hmap, ?_, ?_⟩
    · ext r; exact IsLocalization.lift_eq hmap r
    · intro g hg
      refine IsLocalization.ringHom_ext (Submonoid.powers t) ?_
      rw [hg]; ext r; exact (IsLocalization.lift_eq hmap r).symm
  · intro x y
    rw [IsLocalization.eq_iff_exists (Submonoid.powers t)]
    constructor
    · rintro ⟨⟨_, ⟨n, rfl⟩⟩, h⟩; exact ⟨n, h⟩
    · rintro ⟨n, h⟩; exact ⟨⟨t ^ n, ⟨n, rfl⟩⟩, h⟩
  · intro hcan x y hxy
    rw [IsLocalization.eq_iff_exists (Submonoid.powers t)] at hxy
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, h⟩ := hxy
    induction n with
    | zero => simpa using h
    | succ k ih =>
      have h' : t * (t ^ k * x) = t * (t ^ k * y) := by
        calc t * (t ^ k * x) = t ^ (k + 1) * x := by rw [pow_succ', mul_assoc]
          _ = t ^ (k + 1) * y := h
          _ = t * (t ^ k * y) := by rw [pow_succ', mul_assoc]
      exact ih (hcan _ _ h')
