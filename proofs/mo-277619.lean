import OMAStatements.S_mo_277619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277619.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A B C _ _ _ _ _ _ _ _ _ _ f g hinf hsurj hexact
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    have hrngA : Module.finrank K (LinearMap.range f) = Module.finrank K A :=
      LinearMap.finrank_range_of_inj hinf
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hexact, hrngA, add_comm] at hrk
    exact ⟨hrk.symm, by omega⟩
  · intro f hconst h0 hcont x hx
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Filter.Tendsto (fun n : ℕ ↦ f ((1 : ℝ) / (n + 2 : ℝ))) Filter.atTop (nhds 0) := by
      simpa [h0, Function.comp_def] using hcont.tendsto.comp hlim
    have heq : (fun n : ℕ ↦ f ((1 : ℝ) / (n + 2 : ℝ))) = fun _ ↦ f x := by
      funext n
      have hpos : (0 : ℝ) < (1 : ℝ) / (n + 2 : ℝ) := by positivity
      have hlt : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmem : (1 : ℝ) / (n + 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
      exact hconst _ ⟨hpos.le, hlt.le⟩ x hx hmem
    rw [heq] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  · refine ⟨fun _ ↦ 1, fun _ _ _ _ ↦ rfl, 1 / 2, by constructor <;> norm_num, one_ne_zero⟩
