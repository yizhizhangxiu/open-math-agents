import OMAStatements.S_mo_348046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348046.main := by
  constructor
  · intro E ι _ _ T hsym v₁ v₂ χ₁ χ₂ h1 h2 hne
    have hex : ∃ a : ι, χ₁ a ≠ χ₂ a := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨a, ha⟩ := hex
    have heq := hsym a v₁ v₂
    rw [h1 a, h2 a, real_inner_smul_left, real_inner_smul_right] at heq
    have hdiff : (χ₁ a - χ₂ a) * inner ℝ v₁ v₂ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ha)
  · intro K V ι _ _ _ T m v χ hnz heig hχinj
    have hli : ∀ s : Finset (Fin m), LinearIndependent K (fun i : s ↦ v i.1) := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        rw [Fintype.linearIndependent_iff]
        intro g hg
        by_cases hne_s : s.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hne_s
          by_cases hcard1 : ∀ j ∈ s, j = i₀
          · have hg0 : g ⟨i₀, hi₀⟩ = 0 := by
              rw [Finset.sum_eq_single ⟨i₀, hi₀⟩] at hg
              · exact (smul_eq_zero.mp hg).resolve_right (hnz i₀)
              · intro j _ hne'
                exact absurd (Subtype.ext (hcard1 j.1 j.2)) hne'
              · intro h; exact absurd (Finset.mem_univ _) h
            intro j
            have : j = ⟨i₀, hi₀⟩ := Subtype.ext (hcard1 j.1 j.2)
            rw [this]; exact hg0
          · push Not at hcard1
            obtain ⟨j₀, hj₀, hji⟩ := hcard1
            have hex : ∃ a : ι, χ j₀ a ≠ χ i₀ a := by
              by_contra hall; push Not at hall
              exact hji (hχinj (funext hall))
            obtain ⟨a, ha⟩ := hex
            have hT := congrArg (T a) hg
            rw [map_sum, map_zero] at hT
            have hdiff : (∑ k : s, (g k * (χ k.1 a - χ i₀ a)) • v k.1) = 0 := by
              calc (∑ k : s, (g k * (χ k.1 a - χ i₀ a)) • v k.1)
                  = (∑ k : s, g k • T a (v k.1)) - χ i₀ a • (∑ k : s, g k • v k.1) := by
                      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      rw [heig k.1 a, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
                _ = 0 := by
                      have hT' : (∑ k : s, g k • T a (v k.1)) = 0 := by
                        simpa only [map_smul] using hT
                      rw [hT', hg, smul_zero, sub_self]
            let s' := s.erase i₀
            have hli' := Fintype.linearIndependent_iff.mp (ih s' (Finset.erase_ssubset hi₀))
            have hsum' : (∑ k : s', (g ⟨k.1, Finset.mem_of_mem_erase k.2⟩ *
                (χ k.1 a - χ i₀ a)) • v k.1) = 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨i₀, hi₀⟩)] at hdiff
              simp only [sub_self, mul_zero, zero_smul, zero_add] at hdiff
              rw [← hdiff]
              refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_of_mem_erase k.2⟩) ?_ ?_ ?_ ?_
              · intro k _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact fun heq ↦ (Finset.ne_of_mem_erase k.2) (congrArg (Subtype.val : s → Fin m) heq)
              · intro a' _ b' _ hab
                exact Subtype.ext (congrArg (Subtype.val : s → Fin m) hab)
              · intro b hb
                have hne' : b.1 ≠ i₀ := fun heq ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext heq)
                exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne', b.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hj0_mem : j₀ ∈ s' := Finset.mem_erase.mpr ⟨hji, hj₀⟩
            have hz := hli' (fun k : s' ↦ g ⟨k.1, Finset.mem_of_mem_erase k.2⟩ *
              (χ k.1 a - χ i₀ a)) hsum' ⟨j₀, hj0_mem⟩
            have hgj0 : g ⟨j₀, hj₀⟩ = 0 :=
              (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ha)
            have hred : (∑ k : s.erase j₀, g ⟨k.1, Finset.mem_of_mem_erase k.2⟩ • v k.1) = 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨j₀, hj₀⟩)] at hg
              rw [hgj0, zero_smul, zero_add] at hg
              rw [← hg]
              refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_of_mem_erase k.2⟩) ?_ ?_ ?_ ?_
              · intro k _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact fun heq ↦ (Finset.ne_of_mem_erase k.2) (congrArg (Subtype.val : s → Fin m) heq)
              · intro a' _ b' _ hab
                exact Subtype.ext (congrArg (Subtype.val : s → Fin m) hab)
              · intro b hb
                have hne' : b.1 ≠ j₀ := fun heq ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext heq)
                exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne', b.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hli_j := Fintype.linearIndependent_iff.mp (ih (s.erase j₀) (Finset.erase_ssubset hj₀))
            intro k
            by_cases hk : k.1 = j₀
            · have : k = ⟨j₀, hj₀⟩ := Subtype.ext hk
              rw [this]; exact hgj0
            · exact hli_j (fun r ↦ g ⟨r.1, Finset.mem_of_mem_erase r.2⟩) hred
                ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩
        · intro k; exact absurd ⟨k.1, k.2⟩ hne_s
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hli_u := Fintype.linearIndependent_iff.mp (hli Finset.univ)
    exact hli_u (fun k : Finset.univ ↦ g k.1) (by
      rw [← hg]
      exact Finset.sum_bij (fun k _ ↦ k.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b _ ↦ ⟨⟨b, Finset.mem_univ b⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)) ⟨i, Finset.mem_univ i⟩
