import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators

namespace ArchiveScalar

private theorem volume_uncurry (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → Axis → ℝ) (ij : Σ _ : Fin n, Axis) => x ij.1 ij.2) := by
  classical
  let f := fun (x : Fin n → Axis → ℝ) (ij : Σ _ : Fin n, Axis) => x ij.1 ij.2
  have hf : Measurable f := measurable_pi_lambda _ fun ij =>
    (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have hpre : f ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin n => univ.pi (fun j : Axis => s ⟨i,j⟩)) := by
    ext x
    simp [f, Sigma.forall]
  change volume (f ⁻¹' _) = _
  rw [hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_sigma (fun ij => volume (s ij))).symm

/-- Ordinary product coordinates have exactly the Euclidean volume of the statement. -/
theorem points_volume (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → Spacetime)) := by
  let curry := LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)
  have h := volume_preserving_pi (ι := Fin n) (fun _ => PiLp.volume_preserving_ofLp Axis)
  exact curry.measurePreserving.comp ((PiLp.volume_preserving_toLp (Σ _ : Fin n, Axis)).comp
    ((volume_uncurry n).comp h))

/-- The tensor-test integral in the actual Points n measure, including n = 0. -/
theorem integral_tensorTest {n : ℕ} (tests : Fin n → TestFunction) :
    (∫ x : Points n, Hierarchy.tensorTest tests x) = ∏ i, ∫ x, tests i x := by
  rw [← (points_volume n).integral_comp (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).measurableEmbedding]
  exact integral_fin_nat_prod_volume_eq_prod (fun i x => tests i x)

end ArchiveScalar
