import OMAReductions.R_mo_510489_R2_H2_R1_H1_R1

namespace OMA.R_mo_510489_R2_H2_R1_H1_R1_H2_R1
open Set Metric OMA.S_mo_510489

/-- Polygonal Jordan–Schoenflies for the boundary of a bounded domain. -/
def H1 : Prop :=
  ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V → IsConnected Vᶜ →
    (∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ)))) →
    ∃ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = frontier V

/-- A homeomorphic image of the unit sphere bounds a simply connected bounded side. -/
def H2 : Prop :=
  ∀ V : Set Plane, IsOpen V → IsCompact (closure V) → V.Nonempty →
    ∀ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = frontier V →
      OMA.S_mo_510489.IsSimplyConnected V

theorem main : H1 → H2 → OMA.R_mo_510489_R2_H2_R1_H1_R1.H2 := by
  intro extend transfer V ho hb hc he hp
  obtain ⟨F, hF⟩ := extend V ho hb hc he hp
  exact transfer V ho hb.isCompact_closure hc.nonempty F hF
end OMA.R_mo_510489_R2_H2_R1_H1_R1_H2_R1
