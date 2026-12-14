import OMAReductions.R_mo_510489_R1_H2_R1
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyConstant.Basic

/- Extracted from the local MO-510489 project. The proof uses only disk
models for individual components, without any global polygon hypothesis. -/
namespace Mo510489
noncomputable section
open Set Metric
open scoped Topology NNReal InnerProductSpace
open OMA.S_mo_510489
/-- A crosscut's open-interval image is relatively closed in its open domain. -/
theorem crosscut_interior_relClosed {U : Set Plane} (hU : IsOpen U)
    {γ : Curve} (hγ : IsCrosscut U γ) :
    IsClosed ((Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1)) := by
  have hdisjoint := disjoint_frontier_iff_isOpen.mpr hU
  have hclosed : IsClosed (γ '' interval) := (isCompact_Icc.image_of_continuousOn hγ.1).isClosed
  have heq : (Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1) =
      (Subtype.val : U → Plane) ⁻¹' (γ '' interval) := by
    ext z
    constructor
    · rintro ⟨t, ht, eq⟩
      exact ⟨t, mem_Icc_of_Ioo ht, eq⟩
    · rintro ⟨t, ht, eq⟩
      change t ∈ Icc (0 : ℝ) 1 at ht
      have h0 : t ≠ 0 := by
        rintro rfl
        have hx : γ 0 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.1) hx
      have h1 : t ≠ 1 := by
        rintro rfl
        have hx : γ 1 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.2.1) hx
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, eq⟩
  rw [heq]
  exact hclosed.preimage continuous_subtype_val

/-- A family locally finite inside the domain has open remainder. -/
theorem isOpen_remainder_of_locallyFinite {U : Set Plane} (hU : IsOpen U)
    {cuts : Set Curve} (hcut : ∀ γ ∈ cuts, IsCrosscut U γ)
    (hloc : LocallyFinite
      (fun γ : cuts => (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1))) :
    IsOpen (remainder U cuts) := by
  let removed : Set U := ⋃ γ : cuts, (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)
  have hc : IsClosed removed := hloc.isClosed_iUnion fun γ =>
    crosscut_interior_relClosed hU (hcut γ.val γ.property)
  have heq : (Subtype.val : U → Plane) '' removedᶜ = remainder U cuts := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      intro hm
      rcases mem_iUnion.mp hm with ⟨γ, hγ⟩
      rcases mem_iUnion.mp hγ with ⟨hc, hzγ⟩
      exact hz (mem_iUnion.mpr ⟨⟨γ, hc⟩, hzγ⟩)
    · rintro ⟨hz, hnot⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      intro hz'
      rcases mem_iUnion.mp hz' with ⟨γ, hzγ⟩
      exact hnot (mem_iUnion.mpr ⟨γ.val, mem_iUnion.mpr ⟨γ.property, hzγ⟩⟩)
  rw [← heq]
  exact hU.isOpenMap_subtype_val _ hc.isOpen_compl

/-- The path length and clearance output (UP) of the polygonal input. -/
def UniformPath (G : Set Plane) (A : ℝ≥0) (x y : Plane) : Prop :=
  ∃ γ : Curve, IsPath G x y γ ∧
    LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) γ interval ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∉ G,
      dist x y / (A : ℝ) * min t (1 - t) ≤ dist (γ t) z
def cutInterior (γ : Curve) : Set Plane := γ '' Ioo 0 1

def cutsMeeting (K : Set Plane) (C : Set Curve) : Set Curve :=
  {γ ∈ C | (K ∩ cutInterior γ).Nonempty}

def cutUnion (C : Set Curve) : Set Plane := ⋃ γ ∈ C, cutInterior γ

/-- Crosscuts are separated on any region with a common interior ball radius. -/
def CutSeparation (P : Set Plane) (C : Set Curve) (b : ℝ) : Prop :=
  ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → ∀ x ∈ cutInterior γ, ∀ y ∈ cutInterior η,
    ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y

/-- The frontier of a component of an open set lies outside the open set. -/
theorem frontier_connectedComponentIn_subset_compl {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {W : Set α} (hW : IsOpen W) (x : α) :
    frontier (connectedComponentIn W x) ⊆ Wᶜ := by
  intro y hy hyW
  have hyCl := frontier_subset_closure hy
  have ho : IsOpen (connectedComponentIn W y) := hW.connectedComponentIn
  obtain ⟨z, hzY, hzX⟩ := mem_closure_iff_nhds.mp hyCl _
    (ho.mem_nhds (mem_connectedComponentIn hyW))
  have he := (connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzX).symm
  have hyV : y ∈ connectedComponentIn W x := he ▸ mem_connectedComponentIn hyW
  exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hW.connectedComponentIn) hy) hyV

private theorem inner_stereoInvFun {e : Plane} (he : ‖e‖ = 1) (w : (ℝ ∙ e)ᗮ) :
    ⟪e, (stereoInvFun he w : Plane)⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hw : ⟪e, (w : Plane)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [stereoInvFun_apply, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hw, real_inner_self_eq_norm_sq, he]
  ring

/-- A strict spherical cap cut by a plane lying between the poles is
path connected. Stereographic projection from the omitted pole
identifies the cap with a ball. -/
theorem isPathConnected_unitSphere_inner_lt {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hlo : -1 < c) (hhi : c < 1) :
    IsPathConnected (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) := by
  let S := sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}
  let R := Real.sqrt (4 * (1 + c) / (1 - c))
  let f (w : (ℝ ∙ e)ᗮ) : Plane := (stereoInvFun he w : Plane)
  have hq : 0 < 4 * (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr hq
  have hfit (w : (ℝ ∙ e)ᗮ) : ⟪e, f w⟫_ℝ < c ↔ w ∈ ball 0 R := by
    rw [inner_stereoInvFun he, mem_ball_zero_iff, div_lt_iff₀ (by positivity)]
    have hR2 : R ^ 2 = 4 * (1 + c) / (1 - c) := Real.sq_sqrt hq.le
    rw [← sq_lt_sq₀ (norm_nonneg w) hR.le, hR2, lt_div_iff₀ (sub_pos.mpr hhi)]
    constructor <;> intro h <;> nlinarith only [h]
  have hS : f '' ball 0 R = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(stereoInvFun he w).property, (hfit w).mpr hw⟩
    · rintro ⟨hz, hc⟩
      let z' : sphere (0 : Plane) 1 := ⟨z, hz⟩
      have hze : z ≠ e := by
        intro heq
        change ⟪e, z⟫_ℝ < c at hc
        rw [heq, real_inner_self_eq_norm_sq, he, one_pow] at hc
        exact hhi.not_ge hc.le
      let w := stereoToFun e z
      have hw : f w = z := congrArg Subtype.val (stereo_left_inv he (x := z') hze)
      exact ⟨w, (hfit w).mp (hw.symm ▸ hc), hw⟩
  change IsPathConnected S
  rw [← hS]
  exact (isPathConnected_ball hR).image (continuous_subtype_val.comp (continuous_stereoInvFun he))


/-- For a cap cut strictly between the poles, the weak inequality
describes the closure of the open cap. -/
theorem closure_unitSphere_inner_lt {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hlo : -1 < c) (hhi : c < 1) :
    closure (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) =
      sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ ≤ c} := by
  let S := sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}
  let R := Real.sqrt (4 * (1 + c) / (1 - c))
  let f (w : (ℝ ∙ e)ᗮ) : Plane := (stereoInvFun he w : Plane)
  have hc : Continuous f := continuous_subtype_val.comp (continuous_stereoInvFun he)
  have hq : 0 < 4 * (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr hq
  have hR2 : R ^ 2 = 4 * (1 + c) / (1 - c) := Real.sq_sqrt hq.le
  have hfit (w : (ℝ ∙ e)ᗮ) : ⟪e, f w⟫_ℝ ≤ c ↔ w ∈ closedBall 0 R := by
    rw [inner_stereoInvFun he, mem_closedBall_zero_iff, div_le_iff₀ (by positivity)]
    rw [← sq_le_sq₀ (norm_nonneg w) hR.le, hR2, le_div_iff₀ (sub_pos.mpr hhi)]
    constructor <;> intro h <;> nlinarith only [h]
  have hopen : f '' ball 0 R ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(stereoInvFun he w).property, ?_⟩
    change ⟪e, f w⟫_ℝ < c
    rw [inner_stereoInvFun he, div_lt_iff₀ (by positivity)]
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg w) hR.le, hR2,
      lt_div_iff₀ (sub_pos.mpr hhi)] at hw
    nlinarith only [hw]
  apply subset_antisymm
  · apply closure_minimal _ (isClosed_sphere.inter (isClosed_le (by fun_prop) continuous_const))
    exact fun z h => ⟨h.1, (show ⟪e, z⟫_ℝ < c from h.2).le⟩
  · rintro z ⟨hz, hzle⟩
    let z' : sphere (0 : Plane) 1 := ⟨z, hz⟩
    have hze : z ≠ e := by
      intro h
      change ⟪e, z⟫_ℝ ≤ c at hzle
      rw [h, real_inner_self_eq_norm_sq, he, one_pow] at hzle
      exact hhi.not_ge hzle
    let w := stereoToFun e z
    have hw : f w = z := congrArg Subtype.val (stereo_left_inv he (x := z') hze)
    have hwR : w ∈ closedBall 0 R := (hfit w).mp (hw.symm ▸ hzle)
    have hmem : z ∈ f '' closure (ball 0 R) :=
      ⟨w, (closure_ball (0 : (ℝ ∙ e)ᗮ) hR.ne').symm ▸ hwR, hw⟩
    exact closure_mono hopen ((image_closure_subset_closure_image hc) hmem)

/-- The part of the first circle inside a properly overlapping disk is
a single connected open cap. The three inequalities exclude tangency and
containment. -/
private theorem sphere_inter_ball_geometry {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    IsPathConnected (sphere x r ∩ ball y s) ∧
      closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s := by
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hne
  let e : Plane := d⁻¹ • (x - y)
  have he : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (x - y) by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd.ne'
  have hde : d • e = x - y := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  let c := (s ^ 2 - r ^ 2 - d ^ 2) / (2 * r * d)
  have hden : 0 < 2 * r * d := by positivity
  have hlo : -1 < c := by
    have hlt : |r - d| < s := abs_lt.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
    have hh := (sq_lt_sq₀ (abs_nonneg (r - d)) hs.le).mpr hlt
    rw [sq_abs] at hh
    exact (lt_div_iff₀ hden).mpr (by nlinarith only [hh])
  have hhi : c < 1 := by
    have hh := (sq_lt_sq₀ hs.le (add_nonneg hr.le hd.le)).mpr h₃
    exact (div_lt_iff₀ hden).mpr (by nlinarith only [hh])
  let f (z : Plane) := x + r • z
  have hnorm (z : Plane) (hz : ‖z‖ = 1) :
      dist (f z) y ^ 2 = r ^ 2 + d ^ 2 + 2 * r * d * ⟪e, z⟫_ℝ := by
    have heq : f z - y = r • z + d • e := by dsimp [f]; rw [hde]; abel
    rw [dist_eq_norm, heq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hd, he, hz, real_inner_comm z e]
    ring
  have hball (z : Plane) (hz : ‖z‖ = 1) : f z ∈ ball y s ↔ ⟪e, z⟫_ℝ < c := by
    rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, hnorm z hz, lt_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith only [h]
  have hsphere (z : Plane) : dist (f z) x = r * ‖z‖ := by
    dsimp [f]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have himg : f '' (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) = sphere x r ∩ ball y s := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      have hn := mem_sphere_zero_iff_norm.mp hw
      refine ⟨mem_sphere.mpr ?_, (hball w hn).mpr hw'⟩
      rw [hsphere, hn, mul_one]
    · rintro ⟨hz, hz'⟩
      let w : Plane := r⁻¹ • (z - x)
      have hw : f w = z := by
        dsimp [f, w]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      have hw' := hsphere w
      rw [hw, mem_sphere.mp hz] at hw'
      have hn : ‖w‖ = 1 := by nlinarith only [hw', hr]
      exact ⟨w, ⟨mem_sphere_zero_iff_norm.mpr hn, (hball w hn).mp (hw.symm ▸ hz')⟩, hw⟩
  have hc : Continuous f := by unfold f; fun_prop

  change IsPathConnected (sphere x r ∩ ball y s) ∧
    closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (isPathConnected_unitSphere_inner_lt he hlo hhi).image hc
  · apply subset_antisymm
    · exact closure_minimal (inter_subset_inter_right _ ball_subset_closedBall)
        (isClosed_sphere.inter isClosed_closedBall)
    · rintro z ⟨hz, hz'⟩
      let w : Plane := r⁻¹ • (z - x)
      have hw : f w = z := by
        dsimp [f, w]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      have hw' := hsphere w
      rw [hw, mem_sphere.mp hz] at hw'
      have hn : ‖w‖ = 1 := by nlinarith only [hw', hr]
      have hle : ⟪e, w⟫_ℝ ≤ c := by
        rw [le_div_iff₀ hden]
        have h := (sq_le_sq₀ dist_nonneg hs.le).mpr (mem_closedBall.mp hz')
        rw [← hw, hnorm w hn] at h
        linarith
      rw [← himg]
      apply image_closure_subset_closure_image hc
      exact ⟨w, (closure_unitSphere_inner_lt he hlo hhi).symm ▸
        ⟨mem_sphere_zero_iff_norm.mpr hn, hle⟩, hw⟩

/-- The open intersection of a circle with a properly overlapping disk is
a single path-connected cap. -/
theorem isPathConnected_sphere_inter_ball {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    IsPathConnected (sphere x r ∩ ball y s) :=
  (sphere_inter_ball_geometry hr hs hne h₁ h₂ h₃).1

/-- Every point in the corresponding weak cap is a limit of points of
the open cap. The strict overlap and non-containment hypotheses avoid
a cap consisting only of a tangent point. -/
theorem closure_sphere_inter_ball {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s :=
  (sphere_inter_ball_geometry hr hs hne h₁ h₂ h₃).2

/-- Two closed sets met by a segment have consecutive hits of opposite colors
whenever they are disjoint along that segment. Between these hits the segment
lies entirely in one complementary component. -/
private theorem exists_segment_gap {A B : Set Plane} (hA : IsClosed A) (hB : IsClosed B)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ B)
    (hoff : ∀ t ∈ interval, AffineMap.lineMap x y t ∉ A ∩ B) :
    let f : ℝ → Plane := AffineMap.lineMap x y
    ∃ a ∈ interval, ∃ b ∈ interval, a < b ∧ f a ∈ A ∧ f b ∈ B ∧
      ∃ w ∈ (A ∪ B)ᶜ, f a ∈ frontier (connectedComponentIn (A ∪ B)ᶜ w) ∧
        f b ∈ frontier (connectedComponentIn (A ∪ B)ᶜ w) := by
  intro f
  have hf : Continuous f := (lipschitzWith_lineMap x y).continuous
  obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right (hB.preimage hf)).exists_isLeast
    (show (interval ∩ f ⁻¹' B).Nonempty from ⟨1,⟨zero_le_one,le_rfl⟩,by simpa [f] using hy⟩)
  obtain ⟨a,ha⟩ := (isCompact_Icc.inter_right (hA.preimage hf)).exists_isGreatest
    (show (Icc 0 b ∩ f ⁻¹' A).Nonempty from ⟨0,⟨le_rfl,hb.1.1.1⟩,by simpa [f] using hx⟩)
  have hab : a < b := lt_of_le_of_ne ha.1.1.2 (by
    intro he
    exact hoff b hb.1.1 ⟨he ▸ ha.1.2,hb.1.2⟩)
  have hgap : f '' Ioo a b ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨s,hs,rfl⟩ (h | h)
    · exact hs.1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans hs.1.le,hs.2.le⟩,h⟩)
    · exact hs.2.not_ge (hb.2 ⟨⟨ha.1.1.1.trans hs.1.le,hs.2.le.trans hb.1.1.2⟩,h⟩)
  obtain ⟨u,hu⟩ := exists_between hab
  let W := connectedComponentIn (A ∪ B)ᶜ (f u)
  have hsub : f '' Ioo a b ⊆ W :=
    (isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hu) hgap
  have hfront (s : ℝ) (hs : s ∈ Icc a b) (hs' : f s ∈ A ∪ B) : f s ∈ frontier W := by
    refine ⟨?_,fun hi => (connectedComponentIn_subset _ _ (interior_subset hi)) hs'⟩
    apply closure_mono hsub
    apply image_closure_subset_closure_image hf
    exact ⟨s,by rwa [closure_Ioo hab.ne],rfl⟩
  exact ⟨a,⟨ha.1.1.1,ha.1.1.2.trans hb.1.1.2⟩,b,hb.1.1,hab,ha.1.2,hb.1.2,
    f u,hgap (mem_image_of_mem _ hu),hfront a ⟨le_rfl,hab.le⟩ (Or.inl ha.1.2),
    hfront b ⟨hab.le,le_rfl⟩ (Or.inr hb.1.2)⟩

/-- A quantitative bounded-turning condition on each component frontier
implies interior-scale separation for an already locally finite crosscut family.
The same estimate works for cuts on different supporting disks. -/
theorem cutSeparation_of_boundedTurning_frontiers {P : Set Plane} (hP : IsOpen P)
    {C : Set Curve} (hcross : ∀ γ ∈ C, IsCrosscut P γ)
    (hdis : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η))
    (hloc : LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val))
    {M : ℝ} (hM : 0 ≤ M)
    (hturn : ∀ w ∈ remainder P C, let F := frontier (connectedComponentIn (remainder P C) w)
      ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ F, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
        S ⊆ closedBall a (M * dist a b)) :
    CutSeparation P C (1 / (1 + M)) := by
  classical
  intro γ hγ η hη hne x hx y hy r hr hxP _
  let D := C \ {γ}
  let A := (remainder P {γ})ᶜ
  let B := (remainder P D)ᶜ
  have hopen (E : Set Curve) (hE : E ⊆ C) : IsOpen (remainder P E) := by
    apply isOpen_remainder_of_locallyFinite hP (fun σ hσ => hcross σ (hE hσ))
    exact hloc.comp_injective (g := Set.inclusion hE) (Set.inclusion_injective hE)
  have hA : IsClosed A := (hopen {γ} (singleton_subset_iff.mpr hγ)).isClosed_compl
  have hB : IsClosed B := (hopen D sdiff_subset).isClosed_compl
  have memR (E : Set Curve) (z : Plane) : z ∈ remainder P E ↔
      z ∈ P ∧ ∀ σ ∈ E, z ∉ cutInterior σ := by
    simp [remainder,cutInterior]
  have hcover : (A ∪ B)ᶜ = remainder P C := by
    ext z
    change ¬ (_ ∨ _) ↔ _
    simp only [not_or, A, B, mem_compl_iff, not_not, memR]
    constructor
    · rintro ⟨⟨hz,h₁⟩,_,h₂⟩
      refine ⟨hz,fun σ hσ => ?_⟩
      by_cases he : σ = γ
      · exact h₁ σ he
      · exact h₂ σ ⟨hσ,he⟩
    · exact fun ⟨hz,h⟩ => ⟨⟨hz,fun σ hσ => h σ (hσ ▸ hγ)⟩,hz,fun σ hσ => h σ hσ.1⟩
  have hsep {z : Plane} (hz : z ∈ P) : z ∉ A ∩ B := by
    rintro ⟨ha,hb⟩
    have hγz : z ∈ cutInterior γ := by
      by_contra h
      exact ha ((memR _ _).mpr ⟨hz,by simpa using h⟩)
    apply hb ((memR _ _).mpr ⟨hz,?_⟩)
    exact fun σ hσ => disjoint_left.mp (hdis γ hγ σ hσ.1 (Ne.symm hσ.2)) hγz
  have hxA : x ∈ A := fun h => (memR _ _).mp h |>.2 γ (mem_singleton _) hx
  have hyB : y ∈ B := fun h => (memR _ _).mp h |>.2 η ⟨hη,hne.symm⟩ hy
  have hpos : 0 < 1 + M := by linarith
  by_contra! hshort
  have hdist : (1+M) * dist x y < r := by
    rw [one_div_mul_eq_div,lt_div_iff₀ hpos] at hshort
    linarith only [hshort]
  have hxy : dist x y < r := by linarith [mul_nonneg hM (dist_nonneg (x := x) (y := y))]
  let f : ℝ → Plane := AffineMap.lineMap x y
  have hfx (t : ℝ) (ht : t ∈ interval) : dist (f t) x ≤ dist x y := by
    rw [show dist (f t) x = _ from dist_lineMap_left x y t, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  obtain ⟨a,ha,b,hb,hab,haA,hbB,w,hw,haF,hbF⟩ := exists_segment_gap hA hB hxA hyB
    (fun t ht => hsep (hxP (mem_ball.mpr ((hfx t ht).trans_lt hxy))))
  rw [hcover] at hw haF hbF
  obtain ⟨S,hSF,hconn,haS,hbS,hSball⟩ := hturn w hw _ haF _ hbF
  have hab' : dist (f a) (f b) ≤ dist x y := by
    rw [show dist (f a) (f b) = _ from dist_lineMap_lineMap x y a b,Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hab.le)]
    apply mul_le_of_le_one_left dist_nonneg
    linarith [ha.1,hb.2]
  have hSP {z : Plane} (hz : z ∈ S) : z ∈ P := by
    apply hxP
    apply mem_ball.mpr
    have hlead := hfx a ha
    have hzlen := (mem_closedBall.mp (hSball hz)).trans (mul_le_mul_of_nonneg_left hab' hM)
    linarith only [hzlen,hlead,hdist,dist_triangle z (f a) x]
  have hSC : S ⊆ A ∪ B := by
    have hfront := frontier_connectedComponentIn_subset_compl (hopen C Subset.rfl) w
    intro z hz
    by_contra hz'
    exact hfront (hSF hz) (hcover ▸ (show z ∈ (A ∪ B)ᶜ from hz'))
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA hB hSC
    (eq_empty_iff_forall_notMem.mpr fun _ hz => hsep (hSP hz.1) hz.2)
  exact hsplit.elim (fun h => hsep (hSP hbS) ⟨h hbS,hbB⟩) (fun h => hsep (hSP haS) ⟨haA,h haS⟩)

/-- A chord based at a point of the unit circle cuts out a connected closed cap. -/
private theorem unit_circle_chord_cap {a b : Plane}
    (ha : a ∈ sphere (0 : Plane) 1) (hb : b ∈ sphere (0 : Plane) 1) :
    ∃ S ⊆ sphere (0 : Plane) 1, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      S ⊆ closedBall a (dist a b) := by
  have hcen : dist (0 : Plane) a = 1 := (dist_comm _ _).trans (mem_sphere.mp ha)
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨{a},singleton_subset_iff.mpr ha,isPreconnected_singleton,mem_singleton _,
      mem_singleton _,singleton_subset_iff.mpr (mem_closedBall.mpr le_rfl)⟩
  have hd := dist_pos.mpr hab
  by_cases h : dist a b < 2
  · have h₁ : dist (0 : Plane) a < 1 + dist a b := by linarith
    have h₂ : (1:ℝ) < dist a b + dist (0 : Plane) a := by linarith
    have h₃ : dist a b < 1 + dist (0 : Plane) a := by linarith
    have hne : (0 : Plane) ≠ a := dist_pos.mp (by linarith)
    have hc := (isPathConnected_sphere_inter_ball zero_lt_one hd hne h₁ h₂ h₃).isConnected.isPreconnected.closure
    rw [closure_sphere_inter_ball zero_lt_one hd hne h₁ h₂ h₃] at hc
    exact ⟨_,inter_subset_left,hc,⟨ha,mem_closedBall_self hd.le⟩,
      ⟨hb,mem_closedBall.mpr (dist_comm b a).le⟩,inter_subset_right⟩
  · have hconn := isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [Plane])
      (0 : Plane) (show (0:ℝ) ≤ 1 from zero_le_one)
    refine ⟨_,Subset.rfl,hconn.isConnected.isPreconnected,ha,hb,fun z hz => mem_closedBall.mpr ?_⟩
    linarith [dist_triangle z 0 a,mem_sphere.mp hz]

/-- A plane bi-Lipschitz disk model controls bounded turning on its boundary
by the product of its forward and inverse Lipschitz constants. -/
theorem boundedTurning_frontier_of_disk_model (F : Plane ≃ₜ Plane) {L J : ℝ≥0}
    (hF : LipschitzWith L F) (hI : LipschitzWith J F.symm)
    {a b : Plane} (ha : a ∈ frontier (F '' ball 0 1)) (hb : b ∈ frontier (F '' ball 0 1)) :
    ∃ S ⊆ frontier (F '' ball 0 1), IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      S ⊆ closedBall a (((L * J : ℝ≥0) : ℝ) * dist a b) := by
  have hfront : F '' sphere 0 1 = frontier (F '' ball 0 1) := by
    rw [← F.image_frontier,frontier_ball _ one_ne_zero]
  rw [← hfront] at ha hb
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  obtain ⟨S,hS,hconn,hxS,hyS,hB⟩ := unit_circle_chord_cap hx hy
  refine ⟨F '' S,hfront ▸ image_mono hS,hconn.image _ F.continuous.continuousOn,
    mem_image_of_mem _ hxS,mem_image_of_mem _ hyS,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hinv := hI.dist_le_mul (F x) (F y)
  rw [F.symm_apply_apply,F.symm_apply_apply] at hinv
  exact mem_closedBall.mpr ((hF.dist_le_mul z x).trans (by
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp (hB hz)).trans hinv) L.coe_nonneg))
/-- A radially contracted chord supplies a uniform path with constant two
for all endpoints of the open unit disk. -/
theorem uniformPath_unitDisk {x y : Plane} (hx : x ∈ ball (0 : Plane) 1)
    (hy : y ∈ ball (0 : Plane) 1) : UniformPath (ball 0 1) 2 x y := by
  let d := dist x y
  let m (t : ℝ) := min t (1 - t)
  let k (t : ℝ) := 1 - (d / 2) * m t
  let p : ℝ → Plane := AffineMap.lineMap x y
  let γ : Curve := fun t => k t • p t
  have hd : 0 ≤ d := dist_nonneg
  have hd₂ : d ≤ 2 := by
    have := dist_triangle x 0 y
    rw [dist_zero_right, dist_zero_left] at this
    dsimp [d]
    linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
  have hp (t : ℝ) (ht : t ∈ interval) : ‖p t‖ < 1 :=
    mem_ball_zero_iff.mp ((convex_ball (0 : Plane) 1).mapsTo_lineMap hx hy ht)
  have hk (t : ℝ) (ht : t ∈ interval) : 0 ≤ k t ∧ k t ≤ 1 := by
    have hm₀ : 0 ≤ m t := le_min ht.1 (sub_nonneg.mpr ht.2)
    have hm₁ : m t ≤ 1 := (min_le_left _ _).trans ht.2
    have := mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ d / 2 by positivity)
    dsimp [k]
    constructor <;> nlinarith [mul_nonneg hd hm₀]
  have hmn : LipschitzWith 1 m := by
    have hrev : LipschitzWith 1 (fun t : ℝ => 1 - t) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
    simpa [m, Function.id_def] using LipschitzWith.id.min hrev
  have hkdist (s t : ℝ) : |k s - k t| ≤ d / 2 * dist s t := by
    have h := hmn.dist_le_mul s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [show k s - k t = -(d / 2) * (m s - m t) by dsimp [k]; ring, abs_mul,
      abs_neg, abs_of_nonneg (show 0 ≤ d / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hlip : LipschitzOnWith (2 * ⟨dist x y, dist_nonneg⟩) γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := dist_smul_le (k s) (p s) (p t)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk _ hs).1] at h₁
    have h₂ : dist (k s • p t) (k t • p t) ≤ d / 2 * dist s t := calc
      _ = |k s - k t| * ‖p t‖ := by rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ |k s - k t| := mul_le_of_le_one_right (abs_nonneg _) (hp _ ht).le
      _ ≤ _ := hkdist s t
    have h₃ := mul_le_of_le_one_left (dist_nonneg (x := p s) (y := p t)) (hk _ hs).2
    have hchord : dist (p s) (p t) = dist s t * d := dist_lineMap_lineMap _ _ _ _
    change dist (k s • p s) (k t • p t) ≤ 2 * d * dist s t
    nlinarith [dist_triangle (k s • p s) (k s • p t) (k t • p t),
      mul_nonneg hd (dist_nonneg (x := s) (y := t))]
  have hγnorm (t : ℝ) (ht : t ∈ interval) : ‖γ t‖ = k t * ‖p t‖ := by
    change ‖k t • p t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk _ ht).1]
  refine ⟨γ, ⟨hlip.continuousOn, ?_, ?_, ?_⟩, hlip, ?_⟩
  · intro t ht
    apply mem_ball_zero_iff.mpr
    rw [hγnorm t ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk _ ht).2).trans_lt (hp _ ht)
  · simp [γ, k, m, p]
  · simp [γ, k, m, p]
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hγ : ‖γ t‖ ≤ k t := by
      rw [hγnorm _ ht']
      exact mul_le_of_le_one_right (hk t ht').1 (hp _ ht').le
    have hz' : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
    have htri := dist_triangle z (γ t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm z] at htri
    change d / 2 * m t ≤ _
    dsimp only [k] at hγ
    linarith

/-- An ambient bi-Lipschitz change of coordinates preserves uniform paths.
The multiplier is the product of the forward and inverse Lipschitz bounds,
so changes of scale alone have no effect on the resulting constant. -/
theorem uniformPath_image_bilipschitz (e : Plane ≃ₜ Plane) {G : Set Plane}
    {A L K : ℝ≥0} (hA : 0 < A) (hL : 0 < L) (hK : 0 < K)
    (he : LipschitzWith L e) (hi : LipschitzWith K e.symm)
    {x y : Plane} (hp : UniformPath G A x y) :
    UniformPath (e '' G) (A * L * K) (e x) (e y) := by
  obtain ⟨γ, hγ, hlip, hclear⟩ := hp
  have hi' (u v : Plane) : dist u v ≤ (K : ℝ) * dist (e u) (e v) := by
    simpa only [e.symm_apply_apply] using hi.dist_le_mul (e u) (e v)
  refine ⟨fun t => e (γ t), ⟨e.continuous.comp_continuousOn hγ.1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun t ht => mem_image_of_mem e (hγ.2.1 ht)
  · exact congrArg e hγ.2.2.1
  · exact congrArg e hγ.2.2.2
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := he.dist_le_mul (γ s) (γ t)
    have h₂ := hlip.dist_le_mul s hs t ht
    change dist (γ s) (γ t) ≤ (A : ℝ) * dist x y * dist s t at h₂
    change dist (e (γ s)) (e (γ t)) ≤ (A : ℝ) * L * K * dist (e x) (e y) * dist s t
    calc
      _ ≤ (L : ℝ) * ((A : ℝ) * dist x y * dist s t) := h₁.trans
        (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)
      _ ≤ (L : ℝ) * ((A : ℝ) * ((K : ℝ) * dist (e x) (e y)) * dist s t) := by
        gcongr
        exact hi' x y
      _ = _ := by ring
  · intro t ht z hz
    have hz' : e.symm z ∉ G := fun h => hz ⟨_, h, e.apply_symm_apply _⟩
    have ht₀ : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
    have ha : 0 < (A : ℝ) := by exact_mod_cast hA
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK
    have hbound := (hclear t ht (e.symm z) hz').trans
      (show dist (γ t) (e.symm z) ≤ (K : ℝ) * dist (e (γ t)) z by
        simpa only [e.apply_symm_apply] using hi' (γ t) (e.symm z))
    rw [div_mul_eq_mul_div] at hbound
    have hmul := (div_le_iff₀ ha).mp hbound
    change dist (e x) (e y) / ((A : ℝ) * L * K) * min t (1 - t) ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos ha hl) hk)]
    calc
      _ ≤ ((L : ℝ) * dist x y) * min t (1 - t) :=
        mul_le_mul_of_nonneg_right (he.dist_le_mul x y) ht₀
      _ = (L : ℝ) * (dist x y * min t (1 - t)) := by ring
      _ ≤ (L : ℝ) * ((K : ℝ) * dist (e (γ t)) z * A) :=
        mul_le_mul_of_nonneg_left hmul hl.le
      _ = _ := by ring

/-- In every ambient bi-Lipschitz image of the disk, all pairs of points
have uniform paths with the same quantitative bound. -/
theorem uniformPath_bilipschitz_disk (e : Plane ≃ₜ Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (he : LipschitzWith L e) (hi : LipschitzWith K e.symm)
    {x y : Plane} (hx : x ∈ e '' ball (0 : Plane) 1) (hy : y ∈ e '' ball (0 : Plane) 1) :
    UniformPath (e '' ball 0 1) (2 * L * K) x y := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact uniformPath_image_bilipschitz e (by norm_num) hL hK he hi (uniformPath_unitDisk hx hy)

private theorem uniformPath_in_larger_domain {G W : Set Plane} (hsub : G ⊆ W)
    {A B : ℝ≥0} (hA : 0 < A) (hAB : A ≤ B) {x y : Plane} (h : UniformPath G A x y) :
    UniformPath W B x y := by
  obtain ⟨γ,⟨hc,hm,hx,hy⟩,hlip,hclear⟩ := h
  refine ⟨γ,⟨hc,hm.mono_right hsub,hx,hy⟩,hlip.weaken (by
    change (A:ℝ) * dist x y ≤ (B:ℝ) * dist x y
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) dist_nonneg),?_⟩
  intro t ht z hz
  apply le_trans _ (hclear t ht z (fun h => hz (hsub h)))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left dist_nonneg (by exact_mod_cast hA)
    (by exact_mod_cast hAB)) (le_min ht.1.le (sub_nonneg.mpr ht.2.le))

/-- Given disk models for the actual components, their common distortion bound
supplies both separation and uniform paths for the same family. The models may
have arbitrarily different sizes. -/
theorem separation_and_paths_of_disk_models {P : Set Plane} (hP : IsOpen P) {C : Set Curve}
    (hcross : ∀ γ ∈ C, IsCrosscut P γ)
    (hdis : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η))
    (hloc : LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val))
    {D : ℝ≥0} (hmodels : ∀ w ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
      0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
      F '' ball 0 1 = connectedComponentIn (remainder P C) w) :
    CutSeparation P C (1 / (1 + D)) ∧
      ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) → UniformPath (remainder P C) (2*D) x y := by
  constructor
  · apply cutSeparation_of_boundedTurning_frontiers hP hcross hdis hloc D.coe_nonneg
    intro w hw F₀ a ha b hb
    obtain ⟨F,L,J,_,_,hL,hJ,hD,hF⟩ := hmodels w hw
    change a ∈ frontier (connectedComponentIn (remainder P C) w) at ha
    change b ∈ frontier (connectedComponentIn (remainder P C) w) at hb
    rw [← hF] at ha hb
    obtain ⟨S,hS,hconn,haS,hbS,hbound⟩ := boundedTurning_frontier_of_disk_model F hL hJ ha hb
    have hSF : S ⊆ F₀ := by
      change S ⊆ frontier (connectedComponentIn (remainder P C) w)
      rwa [← hF]
    refine ⟨S,hSF,hconn,haS,hbS,hbound.trans (closedBall_subset_closedBall ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) dist_nonneg
  · rintro x y ⟨γ,hc,hm,hx,hy⟩
    have h₀ : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
    have h₁ : (1:ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩
    have hxW : x ∈ remainder P C := hx ▸ hm h₀
    have hxI : x ∈ γ '' interval := ⟨0,h₀,hx⟩
    have hyI : y ∈ γ '' interval := ⟨1,h₁,hy⟩
    have hsubset := (isPreconnected_Icc.image γ hc).subset_connectedComponentIn hxI hm.image_subset
    obtain ⟨F,L,J,hLp,hJp,hL,hJ,hD,hF⟩ := hmodels x hxW
    have hp := uniformPath_bilipschitz_disk F hLp hJp hL hJ (hF.symm ▸ hsubset hxI) (hF.symm ▸ hsubset hyI)
    have hconst : 2 * L * J ≤ 2 * D := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    rw [hF] at hp
    exact uniformPath_in_larger_domain (connectedComponentIn_subset _ _) (by positivity) hconst hp


end
end Mo510489

theorem OMA.solution : OMA.R_mo_510489_R1_H2_R1.H2 := by
  intro P G D hP hc hd hl hm
  exact Mo510489.separation_and_paths_of_disk_models hP hc hd hl hm
