import OMAStatements.S_mo_473810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473810.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K T _ _ _ f ⟨hker, hrng⟩
    have hbij : Function.Bijective f :=
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrng⟩
    let e : T ≃ₗ[K] T := LinearEquiv.ofBijective f hbij
    refine ⟨hbij, e.symm.toLinearMap, ?_, ?_⟩
    · exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    · exact LinearMap.ext fun x ↦ e.symm_apply_apply x
  · intro E T _ _ _ _ _ _ _ h1
    have hmul := Module.finrank_mul_finrank ℚ E T
    rw [h1, mul_one] at hmul
    exact hmul.symm
  · intro ρ hle
    have hev : Even (22 - ρ) ↔ Even ρ := by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨11 - k, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨11 - k, by omega⟩
    refine ⟨hev, fun h1 h20 hρ ↦ ⟨?_, h20, hev.mpr hρ⟩⟩
    obtain ⟨k, hk⟩ := hρ; omega
