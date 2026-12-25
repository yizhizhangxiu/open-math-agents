import OMAStatements.S_mo_472495

open OMA.S_mo_472495

theorem OMA.solution : type_of% @OMA.S_mo_472495.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ x _
  let f : G ⧸ MulAction.stabilizer G x → MulAction.orbit G x :=
    (MulAction.orbitEquivQuotientStabilizer G x).symm
  let x₀ : MulAction.orbit G x := ⟨x, MulAction.mem_orbit_self x⟩
  let act : MulAction G (MulAction.orbit G x) :=
    { smul := fun g y => ⟨g • (y : V), by
        rcases y.2 with ⟨h, hh⟩
        exact ⟨g * h, by dsimp at hh ⊢; rw [mul_smul, hh]⟩⟩
      one_smul := fun y => Subtype.ext (one_smul G (y : V))
      mul_smul := fun g h y => Subtype.ext (mul_smul g h (y : V)) }
  letI : MulAction G (MulAction.orbit G x) := act
  haveI : ContinuousSMul G (MulAction.orbit G x) :=
    ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _⟩
  haveI : MulAction.IsPretransitive G (MulAction.orbit G x) :=
    ⟨fun y z => by
      rcases y.2 with ⟨g, hg⟩
      rcases z.2 with ⟨h, hh⟩
      exact ⟨h * g⁻¹, Subtype.ext (by
        change (h * g⁻¹) • (y : V) = (z : V)
        rw [← hg, ← hh, mul_smul, inv_smul_smul])⟩⟩
  have hcomp : (fun g : G => f (QuotientGroup.mk g)) = (fun g : G => g • x₀) := by
    funext g
    apply Subtype.ext
    exact MulAction.orbitEquivQuotientStabilizer_symm_apply G x g
  have hopen_orbit : IsOpenMap (fun g : G => g • x₀) :=
    isOpenMap_smul_of_sigmaCompact x₀
  refine ⟨?_, ?_, (MulAction.orbitEquivQuotientStabilizer G x).symm.bijective⟩
  · refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
    change Continuous (fun g : G => f (QuotientGroup.mk g))
    rw [hcomp]
    exact continuous_id.smul continuous_const
  · intro U hU
    have himg : f '' U = (fun g : G => g • x₀) '' (QuotientGroup.mk ⁻¹' U) := by
      rw [← hcomp]
      change f '' U = (f ∘ QuotientGroup.mk) '' (QuotientGroup.mk ⁻¹' U)
      rw [Set.image_comp, Set.image_preimage_eq U QuotientGroup.mk_surjective]
    rw [himg]
    exact hopen_orbit _ (hU.preimage continuous_quotient_mk')
