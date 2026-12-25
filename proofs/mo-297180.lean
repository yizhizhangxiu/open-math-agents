import OMAStatements.S_mo_297180

open OMA.S_mo_297180 Complex Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace OMA.P_mo_297180

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma wirtinger (u v : E) :
    let e := (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2
    kahlerForm u v ≤ e ∧ (kahlerForm u v = e ↔ v = I • u) ∧
      -e ≤ kahlerForm u v ∧ (kahlerForm u v = -e ↔ v = -(I • u)) := by
  dsimp
  have hm := norm_sub_sq (𝕜 := ℂ) v (I • u)
  have hp := norm_add_sq (𝕜 := ℂ) v (I • u)
  rw [inner_re_symm (𝕜 := ℂ) v (I • u), norm_smul, norm_I, one_mul] at hm hp
  change ‖v - I • u‖ ^ 2 = _ - 2 * kahlerForm u v + _ at hm
  change ‖v + I • u‖ ^ 2 = _ + 2 * kahlerForm u v + _ at hp
  refine ⟨by nlinarith [sq_nonneg ‖v - I • u‖], ?_, by nlinarith [sq_nonneg ‖v + I • u‖], ?_⟩
  · rw [← sub_eq_zero (a := v) (b := I • u), ← norm_eq_zero, ← sq_eq_zero_iff]
    constructor <;> intro h <;> linarith
  · have hv : ‖v + I • u‖ ^ 2 = 0 ↔ v = -(I • u) := by
      rw [sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg]
    rw [← hv]
    constructor <;> intro h <;> linarith

lemma continuation {φ : ℂ → E} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hh : HarmonicOnNhd φ U) {a : ℂ} (ha : a ∈ U)
    (hz : ∃ᶠ z in nhdsWithin a {a}ᶜ, IsComplexPoint φ z) : DifferentiableOn ℂ φ U := by
  intro z hzU
  have hd : ∀ x ∈ U, DifferentiableAt ℝ φ x :=
    fun x hx => (hh x hx).1.differentiableAt (by decide)
  refine (differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd z hzU, ?_⟩).differentiableWithinAt
  let w := dY φ z - I • dX φ z
  change dY φ z = I • dX φ z
  suffices w = 0 from sub_eq_zero.mp this
  let L : E →L[ℂ] ℂ := innerSL ℂ w
  let A : E →L[ℝ] ℝ := reCLM.comp (L.restrictScalars ℝ)
  let B : E →L[ℝ] ℝ := imCLM.comp (L.restrictScalars ℝ)
  let part := fun (C : E →L[ℝ] ℝ) x =>
    (fderiv ℝ (C ∘ φ) x 1 : ℂ) - I * fderiv ℝ (C ∘ φ) x I
  have han (C : E →L[ℝ] ℝ) : AnalyticOnNhd ℂ (part C) U :=
    fun x hx => HarmonicAt.analyticAt_complex_partial ((hh x hx).comp_CLM C)
  let g := fun x => part A x - I * part B x
  have hg : AnalyticOnNhd ℂ g U := (han A).sub (analyticOnNhd_const.mul (han B))
  have he x (hx : x ∈ U) : g x = -I * (starRingEnd ℂ) (L (dY φ x - I • dX φ x)) := by
    apply Complex.ext <;>
      simp [g, part, fderiv_comp x A.differentiableAt (hd x hx),
        fderiv_comp x B.differentiableAt (hd x hx), A, B, dX, dY, Complex.mul_re,
        Complex.mul_im, smul_eq_mul] <;> ring
  have hU : ∀ᶠ x in nhdsWithin a {a}ᶜ, x ∈ U :=
    nhdsWithin_le_nhds (ho.mem_nhds ha)
  have hf : ∃ᶠ x in nhdsWithin a {a}ᶜ, g x = 0 :=
    (hz.and_eventually hU).mono fun x ⟨hx, hxU⟩ => by rw [he x hxU, hx, sub_self]; simp
  have hzero := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hc ha hf hzU
  change g z = 0 at hzero
  rw [he z hzU] at hzero
  change -I * (starRingEnd ℂ) (L w) = 0 at hzero
  have hs := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr I_ne_zero)
  have hw : L w = 0 := (starRingEnd ℂ).injective (hs.trans (map_zero _).symm)
  exact inner_self_eq_zero.mp hw


lemma planeCases {f : ℂ → ℂ} {z : ℂ} (h : IsConformalAt f z) :
    kahlerForm (dX f z) (dY f z) = energy f z ∨
      kahlerForm (dX f z) (dY f z) = -energy f z := by
  let c := inner ℂ (dX f z) (dY f z)
  have hr : c.re = 0 := h.2
  have hi : kahlerForm (dX f z) (dY f z) = c.im := by
    simp [kahlerForm, metric, c, inner_smul_left, Complex.mul_re] <;> ring
  have hs : c.im ^ 2 = energy f z ^ 2 := by
    have hn : normSq c = energy f z ^ 2 := by
      simp [c, RCLike.inner_apply, normSq_eq_norm_sq, norm_mul, energy, h.1] <;> ring
    rw [normSq_apply, hr] at hn
    nlinarith
  rw [hi]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hs

lemma continuousKahler {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hd : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun z => kahlerForm (dX f z) (dY f z)) U := by
  have hfd := hd.continuousOn_fderiv_of_isOpen ho le_rfl
  have hdx : ContinuousOn (dX f) U := hfd.clm_apply continuousOn_const
  have hdy : ContinuousOn (dY f) U := hfd.clm_apply continuousOn_const
  have hI : ContinuousOn (fun _ : ℂ => I) U := continuousOn_const
  have hi : ContinuousOn (fun z => I • dX f z) U := hI.smul hdx
  have hinner : ContinuousOn (fun z => inner ℂ (I • dX f z) (dY f z)) U := hi.inner hdy
  exact continuous_re.comp_continuousOn hinner

lemma antiHolomorphicAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (ha : IsAntiComplexPoint f z) : DifferentiableAt ℂ (fun x => (starRingEnd ℂ) (f x)) z := by
  let C : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap
  change DifferentiableAt ℂ (C ∘ f) z
  have hdC : HasFDerivAt (C ∘ f) (C.comp (fderiv ℝ f z)) z :=
    C.hasFDerivAt.comp z hf.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hdC.differentiableAt, ?_⟩
  rw [hdC.fderiv]
  change C (dY f z) = I • C (dX f z)
  change dY f z = -(I • dX f z) at ha
  rw [ha]
  simp [C, smul_eq_mul]

lemma plane {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ContDiffOn ℝ 1 f U) (hn : ∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U := by
  let k : ℂ → ℝ := fun z => kahlerForm (dX f z) (dY f z)
  have hp (z : ℂ) (hz : z ∈ U) : 0 < energy f z := by
    have hpos : 0 < ‖dX f z‖ := norm_pos_iff.mpr (hn z hz).2
    unfold energy
    positivity
  have hcase (z : ℂ) (hz : z ∈ U) : k z = energy f z ∨ k z = -energy f z :=
    planeCases (hn z hz).1
  have hne (z : ℂ) (hz : z ∈ U) : k z ≠ 0 := by
    rcases hcase z hz with h | h <;> rw [h] <;> linarith [hp z hz]
  have hreal (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    (hd.differentiableOn one_ne_zero z hz).differentiableAt (ho.mem_nhds hz)
  rcases hc.mapsTo_Ioi_or_Iio (continuousKahler ho hd : ContinuousOn k U) hne with h | h
  · left
    intro z hz
    have ht : 0 < k z := h hz
    have he := (hcase z hz).resolve_right (by linarith [hp z hz])
    have hcr : IsComplexPoint f z := (wirtinger (dX f z) (dY f z)).2.1.mp he
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hreal z hz, hcr⟩).differentiableWithinAt
  · right
    intro z hz
    have ht : k z < 0 := h hz
    have he := (hcase z hz).resolve_left (by linarith [hp z hz])
    have hcr : IsAntiComplexPoint f z := (wirtinger (dX f z) (dY f z)).2.2.2.mp he
    exact (antiHolomorphicAt (hreal z hz) hcr).differentiableWithinAt

noncomputable def zzMap : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ ℂ else conjCLE.toContinuousLinearMap)

lemma zzMap_apply (z : ℂ) : zzMap z = zzbar z := by
  ext i
  fin_cases i <;> rfl

lemma exampleResult : HarmonicOnNhd zzbar univ ∧
    ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
      ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z := by
  have he : (zzMap : ℂ → EuclideanSpace ℂ (Fin 2)) = zzbar := funext zzMap_apply
  have hx (z : ℂ) : dX zzbar z = zzbar 1 := by rw [dX, ← he, zzMap.fderiv]
  have hy (z : ℂ) : dY zzbar z = zzbar I := by rw [dY, ← he, zzMap.fderiv]
  refine ⟨?_, ?_⟩
  · rw [← he]
    intro z _
    refine ⟨zzMap.contDiff.contDiffAt, Eventually.of_forall fun x => ?_⟩
    have hf : fderiv ℝ zzMap = fun _ => zzMap := funext fun _ => zzMap.fderiv
    simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, hf]
  · intro z
    unfold IsConformalAt IsComplexPoint IsAntiComplexPoint
    rw [hx, hy]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [EuclideanSpace.norm_sq_eq, zzbar, Fin.sum_univ_two]
    · simp [metric, PiLp.inner_apply, RCLike.inner_apply, zzbar, Fin.sum_univ_two]
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simpa [zzbar] using this
    · intro h
      have hI : -I = I := by
        simpa [zzbar] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
      have := congrArg Complex.im hI
      norm_num at this
    · intro h
      have hI : I = -I := by
        simpa [zzbar] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      have := congrArg Complex.im hI
      norm_num at this

end OMA.P_mo_297180

open OMA.P_mo_297180

theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨?_, fun φ z => wirtinger (dX φ z) (dY φ z), ?_, fun _ _ => plane, exampleResult⟩
  · intro E _ _ _ φ U ho hd
    refine ⟨fun z hz => (hd.analyticOnNhd ho z hz).harmonicAt, fun z hz => ?_⟩
    have h := (differentiableAt_complex_iff_differentiableAt_real.mp
      ((hd z hz).differentiableAt (ho.mem_nhds hz))).2
    change dY φ z = I • dX φ z at h
    simp [IsConformalAt, h, metric, norm_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.mul_re, ← ofReal_pow]
  · intro E _ _ φ U ho hc hh
    refine ⟨fun ⟨a, ha, hz⟩ => continuation ho hc hh ha hz, ?_⟩
    rintro ⟨V, hv, ⟨a, ha⟩, hVU, hV⟩
    apply continuation ho hc hh (hVU ha)
    have hVn : ∀ᶠ z in nhdsWithin a {a}ᶜ, z ∈ V :=
      nhdsWithin_le_nhds (hv.mem_nhds ha)
    exact (hVn.mono fun z hz => (differentiableAt_complex_iff_differentiableAt_real.mp
      ((hV z hz).differentiableAt (hv.mem_nhds hz))).2).frequently
