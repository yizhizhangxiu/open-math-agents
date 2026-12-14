import OMAReductions.R_mo_510489_R1
import Mathlib.Tactic

namespace OMA.R_mo_510489_R1_H2_R1

open Set Metric
open scoped NNReal InnerProductSpace
open OMA.S_mo_510489

/-- One root lens admits a uniform model. All other components are bounded
Möbius images of graph bands with common cap and slope bounds. -/
def H1 : Prop :=
  let cap (c s : ℝ) := Real.sqrt (c ^ 2 + s * (1 - s)) - c
  let E := Complex.orthonormalBasisOneI.repr
  let chart (a b : ℝ) (K : ℝ≥0) (W : Set Plane) :=
    ∃ (f : ℝ → ℝ) (u v w z : ℂ), LipschitzOnWith K f interval ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ s ∈ interval, f s ≤ cap b s) ∧ u*z-v*w ≠ 0 ∧
      (fun p : Plane => E ((u * E.symm p + v) / (w * E.symm p + z))) ''
        {p | ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, E ⟨s, f s + t * (cap a s - f s)⟩ = p} = W

  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  ∃ (a b : ℝ) (K D : ℝ≥0) (M k : ℝ), 0 < a ∧ a < b ∧ 1 ≤ D ∧ 0 < M ∧ 0 < k ∧
    ∀ P : Set Plane, polygon P → ∃ G : Set Curve,
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint (g '' Ioo 0 1) (h '' Ioo 0 1)) ∧
      LocallyFinite (fun g : G => (Subtype.val : P → Plane) ⁻¹' (g.val '' Ioo 0 1)) ∧
      ∃ W₀ : Set Plane,
        (∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧
          LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧ F '' ball 0 1 = W₀) ∧
        ∀ p ∈ remainder P G, connectedComponentIn (remainder P G) p = W₀ ∨
          chart a b K (connectedComponentIn (remainder P G) p)

/-- Separation and quantitative paths for a cut family with controlled disk models. -/
def H2 : Prop :=
  ∀ (P : Set Plane) (G : Set Curve) (D : ℝ≥0),
    IsOpen P → (∀ g ∈ G, IsCrosscut P g) → (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint (g '' Ioo 0 1) (h '' Ioo 0 1)) →
    LocallyFinite (fun g : G => (Subtype.val : P → Plane) ⁻¹' (g.val '' Ioo 0 1)) →
    (∀ w ∈ remainder P G, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
          0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
          F '' ball 0 1 = connectedComponentIn (remainder P G) w) →
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ (g '' Ioo 0 1), ∀ y ∈ (h '' Ioo 0 1),
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → (1 / (1 + (D : ℝ))) * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith ((2 * D) * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / ((2 * D : ℝ≥0) : ℝ) * min t (1-t) ≤ dist (g t) z

/-- A uniform ambient bi-Lipschitz disk model, independent of the Möbius coefficients. -/
def H3 : Prop :=
  let cap (c s : ℝ) := Real.sqrt (c ^ 2 + s * (1 - s)) - c
  let E := Complex.orthonormalBasisOneI.repr
  let chart (a b : ℝ) (K : ℝ≥0) (W : Set Plane) :=
    ∃ (f : ℝ → ℝ) (u v w z : ℂ), LipschitzOnWith K f interval ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ s ∈ interval, f s ≤ cap b s) ∧ u*z-v*w ≠ 0 ∧
      (fun p : Plane => E ((u * E.symm p + v) / (w * E.symm p + z))) ''
        {p | ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, E ⟨s, f s + t * (cap a s - f s)⟩ = p} = W
  ∀ a b : ℝ, 0 < a → a < b → ∀ K : ℝ≥0,
    ∃ D : ℝ≥0, 0 < D ∧ ∀ W : Set Plane, Bornology.IsBounded W → chart a b K W →
      ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧
        LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧ F '' ball 0 1 = W

theorem main : H1 → H2 → H3 → OMA.R_mo_510489_R1.H2 := by
  intro hgeom hpaths hmodel
  obtain ⟨a,b,K,D,M,k,ha,hab,hD,hM,hk,h⟩ := hgeom
  obtain ⟨B,_,hc⟩ := hmodel a b ha hab K
  let A := max D B
  have hA : 1 ≤ A := hD.trans (le_max_left ..)
  refine ⟨2 * A, 1 / (1 + (A : ℝ)), M, k, by linarith, by positivity, hM, hk, ?_⟩
  intro P hp
  obtain ⟨G,hg,hd,hl,W,⟨F,L,J,hL,hJ,hF,hI,hD',he⟩,hw⟩ := h P hp
  refine ⟨G,hg,hpaths P G A hp.1 (fun g hx => (hg g hx).1) hd hl ?_⟩
  intro p hmem
  rcases hw p hmem with eq | hchart
  · exact ⟨F,L,J,hL,hJ,hF,hI,hD'.trans (le_max_left ..),he.trans eq.symm⟩
  · have hs : connectedComponentIn (remainder P G) p ⊆ P :=
      (connectedComponentIn_subset _ _).trans (fun _ hx => hx.1)
    obtain ⟨e,l,j,hl',hj,he',hi,hb,him⟩ := hc _ (hp.2.1.subset hs) hchart
    exact ⟨e,l,j,hl',hj,he',hi,hb.trans (le_max_right ..),him⟩
end OMA.R_mo_510489_R1_H2_R1
