import OMAStatements.S_mo_117065
import Mathlib

open OMA.S_mo_117065

theorem OMA.solution : type_of% @OMA.S_mo_117065.main := by
  refine ⟨fun g => by ring, ?_, ?_, fun g => by ring⟩
  · -- (2) Carrier map surjection implies generating set of size <= r
    intro r G _ f hsurj
    classical
    refine ⟨Finset.univ.image (fun i : Fin r => f (FreeGroup.of i)), ?_, ?_⟩
    · exact le_trans (Finset.card_image_le) (by simp)
    · rw [eq_top_iff]
      intro g _
      obtain ⟨w, rfl⟩ := hsurj g
      induction w using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact one_mem _
      | of i =>
        exact Subgroup.subset_closure (by simp)
      | inv_of i ih =>
        rw [map_inv]; exact inv_mem (ih (Subgroup.mem_top _))
      | mul x y ihx ihy =>
        rw [map_mul]; exact mul_mem (ihx (Subgroup.mem_top _)) (ihy (Subgroup.mem_top _))
  · -- (3) 2-cell complement Euler formula for embedded carrier graph
    intro V E F g r _ _ hr hchi
    omega
