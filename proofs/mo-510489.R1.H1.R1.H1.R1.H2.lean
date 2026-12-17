import OMAReductions.R_mo_510489_R1_H1_R1_H1_R1
import Mathlib.Tactic
open Set Metric OMA.S_mo_510489
namespace RadialDisk
noncomputable section
abbrev S := ↥(sphere (0 : Plane) 1)
def dir (x : Plane) (h : x ≠ 0) : S :=
  ⟨‖x‖⁻¹ • x, by rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
def extD (e : S ≃ₜ S) (x : Plane) : Plane :=
  if h : x = 0 then 0 else ‖x‖ • (e (dir x h)).val
theorem normD (e : S ≃ₜ S) (x : Plane) : ‖extD e x‖ = ‖x‖ := by
  unfold extD
  split
  · subst x; simp
  · rename_i h
    have hy := (e (dir x h)).property
    rw [mem_sphere,dist_zero_right] at hy
    rw [norm_smul,hy,Real.norm_of_nonneg (norm_nonneg _),mul_one]
theorem invD (e : S ≃ₜ S) (x : Plane) : extD e.symm (extD e x) = x := by
  by_cases hx : x = 0
  · subst x; simp [extD]
  have hn := norm_ne_zero_iff.mpr hx
  have hy : extD e x ≠ 0 := norm_ne_zero_iff.mp (by rwa [normD])
  have hd : dir (extD e x) hy = e (dir x hx) := by
    apply Subtype.ext
    change ‖extD e x‖⁻¹ • extD e x = _
    rw [normD,extD,dif_neg hx,inv_smul_smul₀ hn]
  rw [extD,dif_neg hy,normD,hd,e.symm_apply_apply]
  exact smul_inv_smul₀ hn x
theorem contD (e : S ≃ₜ S) : Continuous (extD e) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,fun {y} hy => ?_⟩
    have hz : extD e 0 = 0 := by simp [extD]
    rwa [hz,dist_zero_right,normD,← dist_zero_right]
  let U := {z : Plane | z ≠ 0}
  have hu : U ∈ nhds x := isOpen_ne.mem_nhds hx
  let g : U → S := fun z => dir z.val z.property
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val
  have hc : Continuous (fun z : U => extD e z.val) := by
    have eq : (fun z : U => extD e z.val) = fun z : U => ‖z.val‖ • (e (g z)).val := by
      funext z
      exact dif_neg z.property
    rw [eq]
    exact continuous_subtype_val.norm.smul (continuous_subtype_val.comp (e.continuous.comp hg))
  exact (continuousOn_iff_continuous_domRestrict.mpr hc x hx).continuousAt hu
end
end RadialDisk
open RadialDisk
theorem OMA.solution : OMA.R_mo_510489_R1_H1_R1_H1_R1.H2 := by
  intro e
  let f : Plane ≃ₜ Plane := ⟨⟨extD e,extD e.symm,invD e,invD e.symm⟩,contD e,contD e.symm⟩
  have hm : ∀ x, x ∈ closedBall (0 : Plane) 1 ↔ f x ∈ closedBall (0 : Plane) 1 := by
    intro x
    simp only [mem_closedBall,dist_zero_right,show f x = extD e x from rfl,normD]
  refine ⟨f.subtype hm,fun x => Subtype.ext ?_⟩
  have hn := x.property
  rw [mem_sphere,dist_zero_right] at hn
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  have hd : dir x.val hx = x := Subtype.ext (by simp [dir,hn])
  change extD e x.val = (e x).val
  rw [extD,dif_neg hx,hd,hn,one_smul]


