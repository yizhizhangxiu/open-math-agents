import RawHierarchy

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
open scoped InnerProductSpace
namespace YMR2Spectral

theorem vacuum_only_W0 : rawTheory.W0 where
  spectralRepresentation := by
    intro x p
    change charFun (ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac (0 : Spacetime)) p =
      inner ℂ x x
    rw [charFun_apply, integral_smul_measure, integral_dirac, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, inner_self_eq_norm_sq_to_K]
    simp
  positiveEnergy := by
    apply pointPVM_projection_of_notMem rawHilbert
    have hs : spatial (0 : Spacetime) = 0 := by
      ext i
      rfl
    simp [forwardCone, time_origin, hs]
  uniqueVacuum := by
    intro x _
    change ℂ at x
    change ∃ c : ℂ, c • (1 : ℂ) = x
    exact ⟨x, by simp⟩

private theorem raw_field_apply (a : rawLabels.carrier) (f : TestFunction)
    (u : rawTheory.fields.domain) : rawTheory.fields.field a f u = 0 := rfl

theorem vacuum_only_W1 : rawTheory.W1 where
  domain := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(1 : ℂ)‖ = 1
      simp
    · exact dense_univ
    · change (⊤ : Submodule ℂ rawHilbert.carrier) =
        Submodule.span ℂ (range fun w => (rawFields.vector w).1)
      symm
      apply top_le_iff.mp
      intro x _
      change ℂ at x
      let S := Submodule.span ℂ (range fun w => (rawFields.vector w).1)
      have h1 : (1 : ℂ) ∈ S :=
        Submodule.subset_span ⟨[], rfl⟩
      have hh := S.smul_mem x h1
      change (x * (1 : ℂ)) ∈ S at hh
      have hm : (x : ℂ) ∈ S := (mul_one x) ▸ hh
      exact hm
    · intro a u
      change Continuous (fun _ : TestFunction => (0 : rawHilbert.carrier))
      exact continuous_const
  adjoint := by
    intro a f u v
    simp only [raw_field_apply, Submodule.coe_zero, inner_zero_left, inner_zero_right]

theorem vacuum_only_W2 : rawTheory.W2 where
  labelIdentity := fun _ => rfl
  labelComposition := fun _ _ _ => rfl
  domainInvariant := by intro a x hx; exact hx
  vacuumInvariant := fun _ => rfl
  fieldCovariance := by
    intro g a f u
    simp only [raw_field_apply, Submodule.coe_zero, map_zero]

theorem vacuum_only_W3 : rawTheory.W3 := by
  refine ⟨?_⟩
  intro a b f g _ x
  simp only [raw_field_apply]

/-- Merely requiring Wightman axioms does not fix H2: this is a
one-dimensional vacuum-only Wightman theory. It is not faithful or nonfree. -/
theorem vacuum_only_axioms : rawTheory.Axioms :=
  ⟨vacuum_only_W0, vacuum_only_W1, vacuum_only_W2, vacuum_only_W3⟩

theorem vacuum_only_has_no_positive_cutoff :
    ¬ ∃ cutoff : ℝ, 0 < cutoff ∧
      rawTheory.energyMomentum.projection (YMRepair.energyBand cutoff) ≠ 0 := by
  rintro ⟨c, _, hc⟩
  apply hc
  exact pointPVM_projection_of_notMem rawHilbert 0 (by simp [YMRepair.energyBand, time_origin])

end YMR2Spectral

#print axioms YMR2Spectral.vacuum_only_axioms
#print axioms YMR2Spectral.vacuum_only_has_no_positive_cutoff
