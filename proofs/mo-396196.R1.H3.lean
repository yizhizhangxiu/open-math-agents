-- Credit: @GusEllerm
import OMAReductions.R_mo_396196_R1
import Mathlib

open OMA.S_mo_396196 OMA.R_mo_396196_R1
open Filter Topology
open scoped BigOperators Matrix

namespace OMA.P_mo_396196_R1_H3

/-- Inductive characterization of iterated Lie bracket words of length `d` in `X`. -/
private inductive IsBracketWord {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) :
    ℕ → ((Fin n → ℝ) → Fin n → ℝ) → Prop
  | gen (j : Fin m) : IsBracketWord X 1 (X j)
  | br {p q : ℕ} {U V : (Fin n → ℝ) → Fin n → ℝ} :
      IsBracketWord X p U → IsBracketWord X q V → IsBracketWord X (p + q) (bracket U V)

private lemma IsBracketWord.pos {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) : 0 < d := by
  induction h with
  | gen _ => exact Nat.zero_lt_one
  | br _ _ ihp ihq => omega

private lemma IsBracketWord.mem_closed {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y)
    (S : ℕ → Set ((Fin n → ℝ) → Fin n → ℝ))
    (hgen : ∀ j, X j ∈ S 1)
    (hbr : ∀ p q U V, U ∈ S p → V ∈ S q → bracket U V ∈ S (p + q)) :
    Y ∈ S d := by
  induction h with
  | gen j => exact hgen j
  | br _ _ ihp ihq => exact hbr _ _ _ _ ihp ihq

private lemma IsBracketWord.mem_lie {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    Y ∈ lieAlgebra X := by
  induction h with
  | gen j =>
    rw [lieAlgebra, Submodule.mem_sInf]
    rintro L ⟨hL, -⟩
    exact hL j
  | br _ _ ihp ihq =>
    rw [lieAlgebra, Submodule.mem_sInf]
    rintro L ⟨hL1, hL2⟩
    have hpL : _ ∈ L := (Submodule.mem_sInf.mp ihp) L ⟨hL1, hL2⟩
    have hqL : _ ∈ L := (Submodule.mem_sInf.mp ihq) L ⟨hL1, hL2⟩
    exact hL2 _ hpL _ hqL

private lemma contDiff_bracket {n : ℕ} {U V : (Fin n → ℝ) → Fin n → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (bracket U V) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ V x (U x)) :=
    (hV.fderiv_right (by simp)).clm_apply hU
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ U x (V x)) :=
    (hU.fderiv_right (by simp)).clm_apply hV
  exact h1.sub h2

private lemma IsBracketWord.contDiff {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    ContDiff ℝ (⊤ : ℕ∞) Y := by
  induction h with
  | gen j => exact hX j
  | br _ _ ihp ihq => exact contDiff_bracket ihp ihq

private def dilationLM {n : ℕ} (α : Fin n → ℕ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => t ^ α i • ContinuousLinearMap.proj i

private lemma dilationLM_apply {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    dilationLM α t x = dilation α t x := by
  ext i
  simp [dilationLM, dilation]

private lemma homogeneous_gen {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ} {α : Fin n → ℕ}
    (hHom : Homogeneous X α) (j : Fin m) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    t ^ 1 • X j (dilation α t x) = dilation α t (X j x) := by
  ext i
  have hcoord := hHom.2.2 t (fun y : Fin n → ℝ => y i) ht (contDiff_apply ℝ ℝ i) j x
  have hcomp : (fun y : Fin n → ℝ => y i) ∘ dilation α t =
      ⇑(t ^ α i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
    ext y
    simp [dilation]
  rw [hcomp, ContinuousLinearMap.fderiv] at hcoord
  have hproj : fderiv ℝ (fun y : Fin n → ℝ => y i) (dilation α t x) =
      ContinuousLinearMap.proj (R := ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).fderiv
  rw [hproj] at hcoord
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, pow_one, dilation] at hcoord ⊢
  exact hcoord.symm

private lemma homogeneous_bracket {n : ℕ} {α : Fin n → ℕ} {p q : ℕ}
    {U V : (Fin n → ℝ) → Fin n → ℝ}
    (hUdiff : Differentiable ℝ U) (hVdiff : Differentiable ℝ V)
    (hU : ∀ t : ℝ, 0 < t → ∀ x, t ^ p • U (dilation α t x) = dilation α t (U x))
    (hV : ∀ t : ℝ, 0 < t → ∀ x, t ^ q • V (dilation α t x) = dilation α t (V x)) :
    ∀ t : ℝ, 0 < t → ∀ x, t ^ (p + q) • bracket U V (dilation α t x) = dilation α t (bracket U V x) := by
  intro t ht x
  let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := dilationLM α t
  have hD : ∀ y, D y = dilation α t y := dilationLM_apply α t
  have hUV : ∀ (p' q' : ℕ) (A B : (Fin n → ℝ) → Fin n → ℝ),
      Differentiable ℝ B →
      (∀ y, t ^ p' • A (D y) = D (A y)) →
      (∀ y, t ^ q' • B (D y) = D (B y)) →
      t ^ (p' + q') • fderiv ℝ B (D x) (A (D x)) = D (fderiv ℝ B x (A x)) := by
    intro p' q' A B hBdiff hA hB
    have hEq : (fun y => t ^ q' • B (D y)) = (fun y => D (B y)) := funext hB
    have h1 : HasFDerivAt (fun y => t ^ q' • B (D y))
        (t ^ q' • ((fderiv ℝ B (D x)).comp D)) x :=
      ((hBdiff (D x)).hasFDerivAt.comp x D.hasFDerivAt).const_smul (t ^ q')
    have h2 : HasFDerivAt (fun y => D (B y)) (D.comp (fderiv ℝ B x)) x :=
      D.hasFDerivAt.comp x (hBdiff x).hasFDerivAt
    rw [hEq] at h1
    have hfd := h1.unique h2
    have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (A x)) hfd
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply] at happ
    rw [← hA x, map_smul, smul_smul, mul_comm (t ^ q') (t ^ p'), ← pow_add] at happ
    exact happ
  have h1 := hUV p q U V hVdiff (fun y => by rw [hD]; exact hU t ht y)
    (fun y => by rw [hD]; exact hV t ht y)
  have h2 := hUV q p V U hUdiff (fun y => by rw [hD]; exact hV t ht y)
    (fun y => by rw [hD]; exact hU t ht y)
  rw [add_comm q p] at h2
  rw [← hD x, ← hD (bracket U V x)]
  simp only [bracket, smul_sub, D.map_sub, h1, h2]

private lemma IsBracketWord.homogeneous {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {α : Fin n → ℕ} (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (hHom : Homogeneous X α)
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    ∀ t : ℝ, 0 < t → ∀ x, t ^ d • Y (dilation α t x) = dilation α t (Y x) := by
  induction h with
  | gen j => intro t ht x; exact homogeneous_gen hHom j ht x
  | br hU hV ihU ihV =>
    exact homogeneous_bracket ((hU.contDiff hX).differentiable (by simp))
      ((hV.contDiff hX).differentiable (by simp)) ihU ihV

private lemma bracket_zero_left {n : ℕ} (Z : (Fin n → ℝ) → Fin n → ℝ) :
    bracket (0 : (Fin n → ℝ) → Fin n → ℝ) Z = 0 := by
  ext x i
  simp [bracket]

private lemma bracket_zero_right {n : ℕ} (Y : (Fin n → ℝ) → Fin n → ℝ) :
    bracket Y (0 : (Fin n → ℝ) → Fin n → ℝ) = 0 := by
  ext x i
  simp [bracket]

private lemma bracket_add_left {n : ℕ} {Y₁ Y₂ Z : (Fin n → ℝ) → Fin n → ℝ}
    (h₁ : Differentiable ℝ Y₁) (h₂ : Differentiable ℝ Y₂) :
    bracket (Y₁ + Y₂) Z = bracket Y₁ Z + bracket Y₂ Z := by
  ext x i
  simp only [bracket, Pi.add_apply, map_add, fderiv_add (h₁ x) (h₂ x), Pi.sub_apply, add_apply]
  ring

private lemma bracket_smul_left {n : ℕ} (a : ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : Differentiable ℝ Y) :
    bracket (a • Y) Z = a • bracket Y Z := by
  ext x i
  simp only [bracket, Pi.smul_apply, map_smul, fderiv_const_smul (hY x),
    FunLike.coe_smul, Pi.sub_apply, smul_eq_mul]
  ring

private lemma bracket_add_right {n : ℕ} {Y Z₁ Z₂ : (Fin n → ℝ) → Fin n → ℝ}
    (h₁ : Differentiable ℝ Z₁) (h₂ : Differentiable ℝ Z₂) :
    bracket Y (Z₁ + Z₂) = bracket Y Z₁ + bracket Y Z₂ := by
  ext x i
  simp only [bracket, Pi.add_apply, map_add, fderiv_add (h₁ x) (h₂ x), Pi.sub_apply, add_apply]
  ring

private lemma bracket_smul_right {n : ℕ} (a : ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : Differentiable ℝ Z) :
    bracket Y (a • Z) = a • bracket Y Z := by
  ext x i
  simp only [bracket, Pi.smul_apply, map_smul, fderiv_const_smul (hZ x),
    FunLike.coe_smul, Pi.sub_apply, smul_eq_mul]
  ring

private lemma lieAlgebra_eq_span_bracketWords {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) :
    lieAlgebra X = Submodule.span ℝ {W | ∃ d, IsBracketWord X d W} := by
  set L := Submodule.span ℝ {W | ∃ d, IsBracketWord X d W}
  have hDiff : ∀ Y ∈ L, Differentiable ℝ Y := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro W ⟨d, hW⟩
      exact (hW.contDiff hX).differentiable (by simp)
    · exact differentiable_const 0
    · intro U V _ _ hU hV
      exact hU.add hV
    · intro a U _ hU
      exact hU.const_smul a
  apply le_antisymm
  · rw [lieAlgebra]
    apply sInf_le
    refine ⟨fun j => Submodule.subset_span ⟨1, IsBracketWord.gen j⟩, ?_⟩
    intro Y hY Z hZ
    refine Submodule.span_induction (p := fun Y _ => bracket Y Z ∈ L) ?_ ?_ ?_ ?_ hY
    · rintro W ⟨dW, hW⟩
      refine Submodule.span_induction (p := fun Z _ => bracket W Z ∈ L) ?_ ?_ ?_ ?_ hZ
      · rintro U ⟨dU, hU⟩
        exact Submodule.subset_span ⟨dW + dU, IsBracketWord.br hW hU⟩
      · rw [bracket_zero_right]; exact L.zero_mem
      · intro U₁ U₂ hU₁ hU₂ ih₁ ih₂
        rw [bracket_add_right (hDiff U₁ hU₁) (hDiff U₂ hU₂)]
        exact L.add_mem ih₁ ih₂
      · intro a U hU ih
        rw [bracket_smul_right a (hDiff U hU)]
        exact L.smul_mem a ih
    · rw [bracket_zero_left]; exact L.zero_mem
    · intro Y₁ Y₂ hY₁ hY₂ ih₁ ih₂
      rw [bracket_add_left (hDiff Y₁ hY₁) (hDiff Y₂ hY₂)]
      exact L.add_mem ih₁ ih₂
    · intro a Y' hY' ih
      rw [bracket_smul_left a (hDiff Y' hY')]
      exact L.smul_mem a ih
  · rw [Submodule.span_le]
    rintro W ⟨d, hW⟩
    exact hW.mem_lie

private def frameMat {n : ℕ} (Y : Fin n → (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i r => Y r x i

private lemma det_frameMat_dilation {n : ℕ} {α : Fin n → ℕ}
    {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ} {d : Fin n → ℕ}
    (hHom : ∀ r (t : ℝ), 0 < t → ∀ x, t ^ (d r) • Y r (dilation α t x) = dilation α t (Y r x))
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    t ^ (∑ r, d r) * (frameMat Y (dilation α t x)).det =
      t ^ (∑ i, α i) * (frameMat Y x).det := by
  have hMat : frameMat Y (dilation α t x) * Matrix.diagonal (fun r => t ^ d r) =
      Matrix.diagonal (fun i => t ^ α i) * frameMat Y x := by
    ext i r
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, frameMat, Matrix.of_apply]
    have h := congrFun (hHom r t ht x) i
    simp only [Pi.smul_apply, smul_eq_mul, dilation] at h
    linarith
  have hDet := congrArg Matrix.det hMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_comm (frameMat Y _).det] at hDet
  exact hDet

private lemma tendsto_dilation_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ => dilation α t x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Tendsto (fun t : ℝ => t ^ α i * x i) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α i * x i)) :=
    (((continuous_pow (α i) : Continuous fun t : ℝ => t ^ α i).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).mul tendsto_const_nhds
  rw [zero_pow (by have := hα i; omega), zero_mul] at h1
  exact h1

private lemma continuous_det_frameMat {n : ℕ} {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ}
    (hY : ∀ r, Continuous (Y r)) :
    Continuous (fun x => (frameMat Y x).det) := by
  refine Continuous.matrix_det ?_
  change Continuous (fun x (i r : Fin n) => Y r x i)
  exact continuous_pi fun i => continuous_pi fun r => (continuous_apply i).comp (hY r)

private lemma det_frameMat_ne_zero_iff {n : ℕ} {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ}
    (x : Fin n → ℝ) :
    (frameMat Y x).det ≠ 0 ↔ LinearIndependent ℝ (fun r => Y r x) := by
  have hmul : ∀ v : Fin n → ℝ, (frameMat Y x).mulVec v = ∑ r, v r • Y r x := by
    intro v
    ext i
    simp [Matrix.mulVec, dotProduct, frameMat, Finset.sum_apply, mul_comm]
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : (frameMat Y x).mulVec g = 0 := by
      rw [hmul]
      exact hg
    have hu : IsUnit (frameMat Y x).det := isUnit_iff_ne_zero.mpr hdet
    have hzero : g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
    intro r
    exact congrFun hzero r
  · intro hli hdet
    obtain ⟨v, hvne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hmul] at hmv
    have hv0 : ∀ r, v r = 0 := Fintype.linearIndependent_iff.mp hli v hmv
    exact hvne (funext hv0)

private theorem h3_proof : OMA.R_mo_396196_R1.H3 := by
  intro n m X α hn _ hX hHom hRank hDim
  have hα_pos : ∀ i : Fin n, 1 ≤ α i := by
    intro i
    let i0 : Fin n := ⟨0, hn⟩
    have h0 : α i0 = 1 := hHom.2.1 i0 rfl
    have hle : i0 ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have := hHom.1 hle
    omega
  -- Express `lieAlgebra X` as the span of bracket words
  have hLieSpan : lieAlgebra X = Submodule.span ℝ {W | ∃ d, IsBracketWord X d W} :=
    lieAlgebra_eq_span_bracketWords hX
  -- Evaluate at 0: bracket words at 0 span `Fin n → ℝ`
  let ev0 : ((Fin n → ℝ) → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun Y => Y 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSpan0 : Submodule.span ℝ (ev0 '' {W | ∃ d, IsBracketWord X d W}) = ⊤ := by
    rw [← Submodule.map_span, ← hLieSpan]
    have hmap : Submodule.map ev0 (lieAlgebra X) =
        Submodule.span ℝ (ev0 '' (lieAlgebra X : Set _)) := by
      rw [← Submodule.map_span, Submodule.span_eq]
    rw [hmap]
    exact hRank
  -- Extract a basis of `Fin n → ℝ` consisting of evaluations of bracket words at 0
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (ev0 '' {W | ∃ d, IsBracketWord X d W})
  rw [hSpan0] at hs_span
  let b0 : Module.Basis s ℝ (Fin n → ℝ) :=
    Module.Basis.mk hs_li (by simpa [Subtype.range_coe_subtype] using hs_span.ge)
  have _ : Finite s := Module.Finite.finite_basis b0
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = n := by
    have := Module.finrank_eq_card_basis b0
    rw [Module.finrank_pi, Fintype.card_fin] at this
    exact this.symm
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ r : Fin n, ∃ W : (Fin n → ℝ) → Fin n → ℝ,
      ∃ d : ℕ, IsBracketWord X d W ∧ W 0 = (e r).val := by
    intro r
    have hmem : (e r).val ∈ ev0 '' {W | ∃ d, IsBracketWord X d W} := hs_sub (e r).property
    rcases hmem with ⟨W, ⟨d, hW⟩, hWev⟩
    exact ⟨W, d, hW, hWev⟩
  choose Z dZ hZword hZ0 using hchoose
  have hZli0 : LinearIndependent ℝ (fun r => Z r 0) := by
    have hfun : (fun r : Fin n => Z r 0) = ((↑) : s → Fin n → ℝ) ∘ e := by
      ext r i; exact congrFun (hZ0 r) i
    rw [hfun]
    exact hs_li.comp e e.injective
  have hZdet0 : (frameMat Z 0).det ≠ 0 := (det_frameMat_ne_zero_iff 0).mpr hZli0
  have hZhom : ∀ r (t : ℝ), 0 < t → ∀ x,
      t ^ (dZ r) • Z r (dilation α t x) = dilation α t (Z r x) :=
    fun r => (hZword r).homogeneous hX hHom
  -- Deduce `∑ r, dZ r = ∑ i, α i` from determinant scaling at `x = 0`
  have hSumEq : ∑ r, dZ r = ∑ i, α i := by
    have hscale := det_frameMat_dilation hZhom (by norm_num : (0 : ℝ) < 2) 0
    have hdil0 : dilation α (2 : ℝ) 0 = 0 := by ext i; simp [dilation]
    rw [hdil0] at hscale
    have hpow : (2 : ℝ) ^ (∑ r, dZ r) = (2 : ℝ) ^ (∑ i, α i) :=
      mul_right_cancel₀ hZdet0 hscale
    exact StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hpow
  -- Deduce `det (frameMat Z x) = det (frameMat Z 0)` for all `x`
  have hZdet_const : ∀ x : Fin n → ℝ, (frameMat Z x).det = (frameMat Z 0).det := by
    intro x
    have hEq : ∀ t : ℝ, 0 < t → (frameMat Z (dilation α t x)).det = (frameMat Z x).det := by
      intro t ht
      have hscale := det_frameMat_dilation hZhom ht x
      rw [hSumEq] at hscale
      exact mul_left_cancel₀ (pow_pos ht _).ne' hscale
    have hcont : Continuous (fun y => (frameMat Z y).det) :=
      continuous_det_frameMat (fun r => ((hZword r).contDiff hX).continuous)
    have ht1 : Tendsto (fun t : ℝ => (frameMat Z (dilation α t x)).det)
        (𝓝[>] 0) (𝓝 (frameMat Z 0).det) :=
      (hcont.continuousAt.tendsto).comp (tendsto_dilation_zero hα_pos x)
    have ht2 : Tendsto (fun t : ℝ => (frameMat Z (dilation α t x)).det)
        (𝓝[>] 0) (𝓝 (frameMat Z x).det) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hEq t ht).symm)
    exact tendsto_nhds_unique ht2 ht1
  -- Proof by contradiction
  by_contra hContra
  -- Every bracket word `W` lies in `span {Z r}`
  have hWordInSpan : ∀ (d : ℕ) (W : (Fin n → ℝ) → Fin n → ℝ),
      IsBracketWord X d W → W ∈ Submodule.span ℝ (Set.range Z) := by
    intro d W hW
    -- For every `r`, `det (frameMat (update Z r W) x)` is constant equal to its value at `0`
    have hDetUpdate : ∀ (r : Fin n) (x : Fin n → ℝ),
        (frameMat (Function.update Z r W) x).det =
          (frameMat (Function.update Z r W) 0).det := by
      intro r x
      let Zr := Function.update Z r W
      let dr := Function.update dZ r d
      have hZr_word : ∀ k, IsBracketWord X (dr k) (Zr k) := by
        intro k
        by_cases hk : k = r
        · subst hk; simp [Zr, dr, hW]
        · simp [Zr, dr, hk, hZword k]
      have hZr_hom : ∀ k (t : ℝ), 0 < t → ∀ y,
          t ^ (dr k) • Zr k (dilation α t y) = dilation α t (Zr k y) :=
        fun k => (hZr_word k).homogeneous hX hHom
      have hSumUpdate : ∑ k, dr k + dZ r = ∑ i, α i + d := by
        have h1 : ∑ k, dr k = (∑ k, dZ k) - dZ r + d := by
          have := Finset.sum_update_of_mem (Finset.mem_univ r) dZ d
          -- Alternative clean computation via `Finset.add_sum_erase`
          have hA := Finset.add_sum_erase Finset.univ dr (Finset.mem_univ r)
          have hB := Finset.add_sum_erase Finset.univ dZ (Finset.mem_univ r)
          have hEr : ∑ k ∈ Finset.univ.erase r, dr k = ∑ k ∈ Finset.univ.erase r, dZ k := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            simp [dr, Finset.ne_of_mem_erase hk]
          have hdr : dr r = d := Function.update_self r d dZ
          omega
        have hle : dZ r ≤ ∑ k, dZ k :=
          Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ r)
        omega
      rcases lt_trichotomy d (dZ r) with hlt | heq | hgt
      · -- Case `d < dZ r`: sum of degrees `< ∑ α`, so `hContra` forces det = 0 everywhere
        have hSumLt : ∑ k, dr k < ∑ i, α i := by omega
        have hDetZero : ∀ y : Fin n → ℝ, (frameMat Zr y).det = 0 := by
          intro y
          by_contra hne
          have hli := (det_frameMat_ne_zero_iff y).mp hne
          exact hContra ⟨y, Zr, dr, fun k => (hZr_word k).pos,
            fun S h1 h2 k => (hZr_word k).mem_closed S h1 h2, hli, hSumLt⟩
        rw [hDetZero x, hDetZero 0]
      · -- Case `d = dZ r`: sum of degrees `= ∑ α`, so det is dilation-invariant hence constant
        have hSumEq' : ∑ k, dr k = ∑ i, α i := by omega
        have hEq : ∀ t : ℝ, 0 < t → (frameMat Zr (dilation α t x)).det = (frameMat Zr x).det := by
          intro t ht
          have hscale := det_frameMat_dilation hZr_hom ht x
          rw [hSumEq'] at hscale
          exact mul_left_cancel₀ (pow_pos ht _).ne' hscale
        have hcont : Continuous (fun y => (frameMat Zr y).det) :=
          continuous_det_frameMat (fun k => ((hZr_word k).contDiff hX).continuous)
        have ht1 : Tendsto (fun t : ℝ => (frameMat Zr (dilation α t x)).det)
            (𝓝[>] 0) (𝓝 (frameMat Zr 0).det) :=
          (hcont.continuousAt.tendsto).comp (tendsto_dilation_zero hα_pos x)
        have ht2 : Tendsto (fun t : ℝ => (frameMat Zr (dilation α t x)).det)
            (𝓝[>] 0) (𝓝 (frameMat Zr x).det) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact (hEq t ht).symm)
        exact tendsto_nhds_unique ht2 ht1
      · -- Case `d > dZ r`: positive power of `t` forces det = 0 everywhere as `t → 0⁺`
        have hDetZero : ∀ y : Fin n → ℝ, (frameMat Zr y).det = 0 := by
          intro y
          set k := d - dZ r
          have hkpos : 0 < k := by omega
          have hSumGt : ∑ j, dr j = ∑ i, α i + k := by omega
          have hEq : ∀ t : ℝ, 0 < t →
              (frameMat Zr y).det = t ^ k * (frameMat Zr (dilation α t y)).det := by
            intro t ht
            have hscale := det_frameMat_dilation hZr_hom ht y
            rw [hSumGt, pow_add, mul_assoc] at hscale
            exact (mul_left_cancel₀ (pow_pos ht _).ne' hscale).symm
          have hcont : Continuous (fun z => (frameMat Zr z).det) :=
            continuous_det_frameMat (fun j => ((hZr_word j).contDiff hX).continuous)
          have ht1 : Tendsto (fun t : ℝ => t ^ k * (frameMat Zr (dilation α t y)).det)
              (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ k * (frameMat Zr 0).det)) :=
            (((continuous_pow k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
              ((hcont.continuousAt.tendsto).comp (tendsto_dilation_zero hα_pos y)))
          rw [zero_pow hkpos.ne', zero_mul] at ht1
          have ht2 : Tendsto (fun t : ℝ => t ^ k * (frameMat Zr (dilation α t y)).det)
              (𝓝[>] 0) (𝓝 (frameMat Zr y).det) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact hEq t ht)
          exact tendsto_nhds_unique ht2 ht1
        rw [hDetZero x, hDetZero 0]
    -- Apply Cramer's rule with constant coefficients `c r / Δ`
    let Δ : ℝ := (frameMat Z 0).det
    let c : Fin n → ℝ := fun r => (frameMat (Function.update Z r W) 0).det
    have hW_eq : W = ∑ r : Fin n, (c r / Δ) • Z r := by
      ext x i
      have hcramer := Matrix.mulVec_cramer (frameMat Z x) (W x)
      have hc_eq : (frameMat Z x).cramer (W x) = c := by
        ext r
        rw [Matrix.cramer_apply]
        have hupd : (frameMat Z x).updateCol r (W x) = frameMat (Function.update Z r W) x := by
          ext j k
          by_cases hkr : k = r
          · subst hkr; simp [frameMat]
          · simp [frameMat, hkr]
        rw [hupd, hDetUpdate r x]
      rw [hc_eq, hZdet_const x] at hcramer
      have hcoord := congrFun hcramer i
      simp only [Matrix.mulVec, dotProduct, frameMat, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul] at hcoord
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hΔ : Δ ≠ 0 := hZdet0
      have hdiv : ∑ r : Fin n, c r / Δ * Z r x i = (∑ r : Fin n, c r * Z r x i) / Δ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hdiv, eq_div_iff hΔ]
      calc W x i * Δ = Δ * W x i := mul_comm _ _
        _ = ∑ r, Z r x i * c r := hcoord.symm
        _ = ∑ r, c r * Z r x i := Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hW_eq]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  -- Conclude `lieAlgebra X = span (range Z)` and hence `finrank (lieAlgebra X) = n`
  have hLieEq : lieAlgebra X = Submodule.span ℝ (Set.range Z) := by
    apply le_antisymm
    · rw [hLieSpan, Submodule.span_le]
      rintro W ⟨d, hW⟩
      exact hWordInSpan d W hW
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact (hZword r).mem_lie
  let Zsub : Fin n → lieAlgebra X := fun r => ⟨Z r, (hZword r).mem_lie⟩
  have hZsub_li : LinearIndependent ℝ Zsub := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ r, g r • Z r 0 = 0 := by
      have hval := congrArg (fun u : lieAlgebra X => u.val 0) hg
      simpa [Zsub] using hval
    exact Fintype.linearIndependent_iff.mp hZli0 g hg0
  have hZsub_span : ⊤ ≤ Submodule.span ℝ (Set.range Zsub) := by
    rintro ⟨W, hW⟩ _
    rw [hLieEq] at hW
    rw [Submodule.mem_span_range_iff_exists_fun] at hW ⊢
    obtain ⟨c, hc⟩ := hW
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Zsub] using hc
  let bLie : Module.Basis (Fin n) ℝ (lieAlgebra X) := Module.Basis.mk hZsub_li hZsub_span
  have hfin : Module.finrank ℝ (lieAlgebra X) = n := by
    rw [Module.finrank_eq_card_basis bLie, Fintype.card_fin]
  exact hDim hfin

end OMA.P_mo_396196_R1_H3

theorem OMA.solution : OMA.R_mo_396196_R1.H3 :=
  OMA.P_mo_396196_R1_H3.h3_proof
