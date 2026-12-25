import OMAStatements.S_mo_92285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92285.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    refine ⟨by congr 1; ring, ?_⟩
    have hsub : HasDerivAt (fun z : ℂ ↦ x - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have hinv := hsub.inv hne
    refine hinv.congr_deriv ?_
    ring
  · intro S ι W Pk per hsym
    dsimp only
    refine ⟨fun p q ↦ ?_, fun hper j q ↦ ?_⟩
    · rw [hsym Pk q, hsym p Pk, hsym Pk p, hsym q Pk]; ring
    · have hfn : (fun p : S ↦ (1 / 2 : ℂ) * W Pk q * W p Pk) =
          ((1 / 2 : ℂ) * W Pk q) • (fun p : S ↦ W p Pk) := by
        funext p; rfl
      rw [hfn, map_smul, hper j, smul_zero]
  · intro x lam hne
    have hsub : HasDerivAt (fun t : ℂ ↦ t - lam) 1 x := (hasDerivAt_id x).sub_const lam
    have hinv := (hsub.inv hne).const_mul (1 / 2 : ℂ)
    refine hinv.congr_deriv ?_
    field_simp [hne]
