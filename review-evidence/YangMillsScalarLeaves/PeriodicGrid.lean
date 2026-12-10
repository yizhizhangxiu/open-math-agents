import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib

open Filter Set MeasureTheory
open scoped Topology BigOperators Pointwise Classical

namespace ArchiveWilson

variable {ι : Type} [Fintype ι]

def region (ι : Type) (L : ℕ+) : Set (ι → ℝ) :=
  univ.pi fun _ => Ioc (-(L : ℝ)/2) ((L : ℝ)/2)

noncomputable def sample (L d : ℕ+) (x : ι → ZMod (L*d).val) : ι → ℝ :=
  fun i => ((x i).valMinAbs : ℝ) / (d : ℝ)

private abbrev grid (ι : Type) [Fintype ι] (L : ℕ+) (d : ℕ) : Set (ι → ℝ) :=
  region ι L ∩ (d : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))

private theorem valid_rep (L d : ℕ+) (k : ℤ) :
    k * 2 ∈ Ioc (-((L*d).val : ℤ)) ((L*d).val : ℤ) ↔
    (k : ℝ) / (d : ℝ) ∈ Ioc (-(L : ℝ)/2) ((L : ℝ)/2) := by
  have hd : (0:ℝ) < d.val := by exact_mod_cast d.2
  change -((L.val : ℤ) * d.val) < k * 2 ∧ k * 2 ≤ L.val * (d.val : ℤ) ↔ _
  rw [Set.mem_Ioc, lt_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · rintro ⟨h,h'⟩
    have ha : -((L.val : ℝ) * d.val) < k * (2:ℝ) := by exact_mod_cast h
    have hb : (k:ℝ) * 2 ≤ L.val * (d.val:ℝ) := by exact_mod_cast h'
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    constructor
    · exact_mod_cast (by linarith : -((L.val : ℝ)*d.val) < k*(2:ℝ))
    · exact_mod_cast (by linarith : (k:ℝ)*2 ≤ L.val*(d.val:ℝ))

private noncomputable def gridEquiv (L d : ℕ+) :
    (ι → ZMod (L*d).val) ≃ grid ι L d.val := by
  have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  let f (x : ι → ZMod (L*d).val) : grid ι L d.val :=
    ⟨sample L d x, (mem_univ_pi.mpr fun i => (valid_rep L d _).mp (x i).valMinAbs_mem_Ioc),
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun i => ⟨(x i).valMinAbs, by
        change ((x i).valMinAbs : ℝ) = d.val * (((x i).valMinAbs : ℝ) / d.val)
        field_simp⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    funext i
    apply ZMod.injective_valMinAbs
    have he := congrArg (fun (v : grid ι L d.val) => v.val i) h
    change ((x i).valMinAbs : ℝ) / d.val = ((y i).valMinAbs : ℝ) / d.val at he
    exact_mod_cast (div_left_inj' hd).mp he
  · rintro ⟨v,hv,hl⟩
    have hc := BoxIntegral.unitPartition.mem_smul_span_iff.mp hl
    choose k hk using hc
    have eqv (i : ι) : (k i : ℝ) / d.val = v i := (div_eq_iff hd).mpr (by
      simpa only [eq_intCast, mul_comm] using hk i)
    refine ⟨fun i => (k i : ZMod (L*d).val), Subtype.ext (funext fun i => ?_)⟩
    change (((k i : ZMod (L*d).val).valMinAbs : ℤ) : ℝ) / d.val = v i
    rw [(ZMod.valMinAbs_spec _ _).mpr ⟨rfl, (valid_rep L d _).mpr ((eqv i).symm ▸ mem_univ_pi.mp hv i)⟩, eqv]

theorem real_grid_limit (L : ℕ+) (ds : ℕ → ℕ+) (hd : StrictMono fun N => (ds N).val)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun N => (∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)) /
      ((ds N).val : ℝ) ^ Fintype.card ι) atTop (𝓝 (∫ x in region ι L, f x)) := by
  classical
  have hb : Bornology.IsBounded (region ι L) := (Metric.isBounded_Icc
    (fun _ : ι => -(L : ℝ)/2) (fun _ : ι => (L : ℝ)/2)).subset fun x hx =>
      ⟨fun i => (mem_univ_pi.mp hx i).1.le, fun i => (mem_univ_pi.mp hx i).2⟩
  have hm : MeasurableSet (region ι L) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hc : Convex ℝ (region ι L) := convex_pi fun _ _ => convex_Ioc _ _
  have lim := (tendsto_tsum_div_pow_atTop_integral (region ι L) f hf hb hm
    (hc.addHaar_frontier volume)).comp hd.tendsto_atTop
  apply lim.congr'
  filter_upwards with N
  change (∑' x : grid ι L (ds N).val, f x.val) / _ = _
  rw [← (gridEquiv (ι := ι) L (ds N)).tsum_eq (fun x => f x.val), tsum_fintype]
  rfl

theorem complex_grid_limit (L : ℕ+) (ds : ℕ → ℕ+) (hd : StrictMono fun N => (ds N).val)
    (f : (ι → ℝ) → ℂ) (hf : Continuous f) (hi : IntegrableOn f (region ι L)) :
    Tendsto (fun N => (((ds N).val : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)) atTop
      (𝓝 (∫ x in region ι L, f x)) := by
  let u (N : ℕ) := (((ds N).val : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ x : ι → ZMod (L * ds N).val, f (sample L (ds N) x)
  have hpart (A : ℂ →L[ℝ] ℝ) :
      Tendsto (fun N => A (u N)) atTop (𝓝 (A (∫ x in region ι L, f x))) := by
    rw [← A.integral_comp_comm hi]
    simpa only [u, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul] using
      (real_grid_limit L ds hd (fun x => A (f x)) (A.continuous.comp hf))
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
    ((hpart Complex.reCLM).prodMk_nhds (hpart Complex.imCLM))

end ArchiveWilson
