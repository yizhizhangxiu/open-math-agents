import OMAStatements.S_mo_203763
import Mathlib

open OMA.S_mo_203763

theorem OMA.solution : type_of% @OMA.S_mo_203763.main := by
  refine ⟨fun n hn => by simpa using hn, ?_, ?_, by norm_num⟩
  · -- (1) Homological non-triviality of core S^1 and all nonzero multiples
    intro H1 _ f ⟨g, hg⟩ n hn hfn
    have hgn : g (f n) = n := by
      have hf : f n = n • f 1 := by
        simpa [zsmul_eq_mul] using map_zsmul f n (1 : ℤ)
      rw [hf, map_zsmul, hg, zsmul_eq_mul, mul_one, Int.cast_id]
    rw [hfn, map_zero] at hgn
    exact hn hgn.symm
  · -- (2) Alexander duality linking dimension condition
    intro p q d hp hq hlt
    exact ⟨by omega, by rintro ⟨rfl, rfl, rfl⟩; norm_num, by rintro ⟨rfl, rfl, rfl⟩; norm_num⟩
