import OMAStatements.S_mo_497902
import Mathlib

open OMA.S_mo_497902

namespace OMA497902

lemma main_proof (G : Type u) [Group G] [Fintype G] [DecidableEq G]
    (H K : Subgroup G) [Fintype H] [Fintype K]
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)]
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] :
    (∀ (χ₁ χ₂ : ClassFun H), ind H (addCF χ₁ χ₂) = addCF (ind H χ₁) (ind H χ₂)) ∧
    (∀ (c : ℂ) (χ : ClassFun H), ind H (smulCF c χ) = smulCF c (ind H χ)) ∧
    (∀ (χ : ClassFun H) (ψ : ClassFun G), charInner (ind H χ) ψ = charInner χ (res H ψ)) ∧
    (∀ (χ : ClassFun H) (ψ : ClassFun G), ind H (mulCF χ (res H ψ)) = mulCF (ind H χ) ψ) ∧
    (∀ (g : G), (ind H (oneCF H)).1 g =
      ((Finset.univ.filter fun q : G ⧸ H => g • q = q).card : ℂ)) ∧
    ((ind H (oneCF H)).1 1 = (H.index : ℂ)) ∧
    (∀ (hle : H ≤ K) [Fintype (H.subgroupOf K)] [DecidablePred (· ∈ H.subgroupOf K)] (χ : ClassFun H),
      ind K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) = ind H χ) ∧
    (∀ (χ : ClassFun H) (k : K) (R : Finset G),
      (∀ g : G, ∃! r ∈ R, ∃ a ∈ K, ∃ b ∈ H, g = a * r * b) →
      ∀ (instF : ∀ s : G, Fintype (mackeySub K H s))
        (instD : ∀ s : G, DecidablePred (· ∈ mackeySub K H s)),
        (res K (ind H χ)).1 k =
          ∑ s ∈ R, (@ind K _ _ (mackeySub K H s) (instF s) (instD s) (conjCF K H s χ)).1 k) := by
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- additivity
    intro χ₁ χ₂; apply Subtype.ext; funext g
    change (Fintype.card H : ℂ)⁻¹ * _ = (Fintype.card H : ℂ)⁻¹ * _ + (Fintype.card H : ℂ)⁻¹ * _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro x _
    by_cases hx : x⁻¹ * g * x ∈ H <;> simp [hx, addCF]
  · -- scalar multiplication
    intro c χ; apply Subtype.ext; funext g
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G, (if hx : x⁻¹ * g * x ∈ H then c * χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) =
      c * ((Fintype.card H : ℂ)⁻¹ * ∑ x : G, if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0)
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : x⁻¹ * g * x ∈ H <;> simp [hx]
  · -- Frobenius reciprocity
    intro χ ψ
    unfold charInner ind res
    dsimp only
    calc (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ((Fintype.card H : ℂ)⁻¹ *
            ∑ x : G, if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * star (ψ.1 g)
        = (Fintype.card G : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
            ∑ x : G, ∑ g : G, (if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * star (ψ.1 g) := by
          rw [mul_assoc]; congr 1
          have : ∑ g : G, (Fintype.card H : ℂ)⁻¹ *
              (∑ x : G, if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * star (ψ.1 g) =
              (Fintype.card H : ℂ)⁻¹ * ∑ g : G, ∑ x : G,
                (if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * star (ψ.1 g) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro g _
            rw [mul_assoc, Finset.sum_mul]
          rw [this, Finset.sum_comm]
      _ = (Fintype.card G : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
            ∑ _x : G, ∑ h : H, χ.1 h * star (ψ.1 h.1) := by
          congr 1; apply Finset.sum_congr rfl; intro x _
          let e : G ≃ G :=
            { toFun := fun g => x⁻¹ * g * x
              invFun := fun y => x * y * x⁻¹
              left_inv := fun g => by group
              right_inv := fun y => by group }
          have hsub : ∑ g : G, (if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * star (ψ.1 g) =
              ∑ y : G, (if hy : y ∈ H then χ.1 ⟨y, hy⟩ * star (ψ.1 y) else 0) := by
            refine Fintype.sum_equiv e _ _ fun g => ?_
            have hψ : ψ.1 g = ψ.1 (x⁻¹ * g * x) := by
              have h := ψ.2 (x⁻¹ * g * x) x
              rw [show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at h
              exact h
            by_cases hy : x⁻¹ * g * x ∈ H <;> simp [e, hy, hψ]
          rw [hsub]
          have hsplit : ∑ y : G, (if hy : y ∈ H then χ.1 ⟨y, hy⟩ * star (ψ.1 y) else 0) =
              ∑ y ∈ Finset.univ.filter (fun y : G => y ∈ H),
                (if hy : y ∈ H then χ.1 ⟨y, hy⟩ * star (ψ.1 y) else 0) := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro y _ hnot
            rw [Finset.mem_filter] at hnot
            exact dif_neg (fun hy => hnot ⟨Finset.mem_univ _, hy⟩)
          rw [hsplit]
          refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun h _ => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
            (fun y hy => by rw [dif_pos (Finset.mem_filter.mp hy).2])
      _ = (Fintype.card H : ℂ)⁻¹ * ∑ h : H, χ.1 h * star (ψ.1 h.1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hGne, hHne]
  · -- projection formula
    intro χ ψ; apply Subtype.ext; funext g
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G,
        (if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ * ψ.1 (x⁻¹ * g * x) else 0) =
      ((Fintype.card H : ℂ)⁻¹ * ∑ x : G,
        if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0) * ψ.1 g
    rw [mul_assoc, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro x _
    have hψ : ψ.1 (x⁻¹ * g * x) = ψ.1 g := by
      have := ψ.2 g x⁻¹; simpa [mul_assoc] using this
    by_cases hx : x⁻¹ * g * x ∈ H <;> simp [hx, hψ]
  · -- permutation character
    intro g
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) = _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun x : G => x⁻¹ * g * x ∈ H).card =
        (Finset.univ.filter fun q : G ⧸ H => g • q = q).card * Fintype.card H := by
      let S := Finset.univ.filter fun x : G => x⁻¹ * g * x ∈ H
      let T := Finset.univ.filter fun q : G ⧸ H => g • q = q
      have hfib : ∀ q ∈ T, (S.filter fun x => (QuotientGroup.mk x : G ⧸ H) = q).card = Fintype.card H := by
        intro q hq
        induction q using QuotientGroup.induction_on with | H x₀ =>
        have hx₀ : x₀⁻¹ * g * x₀ ∈ H := by
          have := (Finset.mem_filter.mp hq).2
          have hrel : (QuotientGroup.mk (g * x₀) : G ⧸ H) = QuotientGroup.mk x₀ := this
          rw [QuotientGroup.eq] at hrel
          have : (g * x₀)⁻¹ * x₀ ∈ H := hrel
          simpa [mul_assoc] using H.inv_mem this
        refine Finset.card_bij (fun x hx => ⟨x₀⁻¹ * x, ?_⟩) ?_ ?_ ?_
        · have heq : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk x₀ := (Finset.mem_filter.mp hx).2
          exact QuotientGroup.eq.mp heq.symm
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          have : x₀⁻¹ * x₁ = x₀⁻¹ * x₂ := congrArg Subtype.val h
          exact mul_left_cancel this
        · intro h _
          refine ⟨x₀ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · have : (x₀ * h.1)⁻¹ * g * (x₀ * h.1) = h.1⁻¹ * (x₀⁻¹ * g * x₀) * h.1 := by group
            rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hx₀) h.2
          · exact QuotientGroup.eq.mpr (by rw [show (x₀ * h.1)⁻¹ * x₀ = h.1⁻¹ by group]; exact H.inv_mem h.2)
          · apply Subtype.ext; change x₀⁻¹ * (x₀ * h.1) = h.1; group
      have hmap : ∀ x ∈ S, (QuotientGroup.mk x : G ⧸ H) ∈ T := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (QuotientGroup.mk (g * x) : G ⧸ H) = QuotientGroup.mk x
        rw [QuotientGroup.eq]
        have hmem := (Finset.mem_filter.mp hx).2
        have : (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
        rw [this]; exact H.inv_mem hmem
      calc S.card = ∑ q ∈ T, (S.filter fun x => (QuotientGroup.mk x : G ⧸ H) = q).card := by
            rw [Finset.card_eq_sum_card_fiberwise hmap]
        _ = ∑ _q ∈ T, Fintype.card H := Finset.sum_congr rfl hfib
        _ = T.card * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
    rw [hcard, Nat.cast_mul]
    field_simp [hHne]
  · -- (ind H 1) 1 = H.index
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G, (if x⁻¹ * 1 * x ∈ H then (1 : ℂ) else 0) = (H.index : ℂ)
    have hsimp : ∀ x : G, x⁻¹ * 1 * x ∈ H := fun x => by simp
    rw [Finset.sum_congr rfl fun x _ => if_pos (hsimp x),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hlag : H.index * Fintype.card H = Fintype.card G := by
      have := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
      linarith
    rw [← hlag, Nat.cast_mul]
    field_simp [hHne]
  · -- transitivity: ind K (ind (H.subgroupOf K) χ) = ind H χ
    intro hle instFH instDH χ
    apply Subtype.ext; funext g
    change (Fintype.card K : ℂ)⁻¹ * ∑ x : G,
        (if hx : x⁻¹ * g * x ∈ K then
          (Fintype.card (H.subgroupOf K) : ℂ)⁻¹ * ∑ y : K,
            (if hy : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∈ H.subgroupOf K then
              χ.1 ⟨(y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y).1, by exact hy⟩ else 0)
         else 0) =
      (Fintype.card H : ℂ)⁻¹ * ∑ z : G,
        if hz : z⁻¹ * g * z ∈ H then χ.1 ⟨z⁻¹ * g * z, hz⟩ else 0
    have hcard_eq : Fintype.card (H.subgroupOf K) = Fintype.card H :=
      Fintype.card_congr
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun h => ⟨⟨h.1, hle h.2⟩, h.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq]
    calc (Fintype.card K : ℂ)⁻¹ * ∑ x : G,
            (if hx : x⁻¹ * g * x ∈ K then
              (Fintype.card H : ℂ)⁻¹ * ∑ y : K,
                (if hy : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∈ H.subgroupOf K then
                  χ.1 ⟨(y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y).1, by exact hy⟩ else 0)
             else 0)
        = (Fintype.card K : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
            ∑ x : G, ∑ y : K,
              if hxy : (x * y.1)⁻¹ * g * (x * y.1) ∈ H then χ.1 ⟨(x * y.1)⁻¹ * g * (x * y.1), hxy⟩ else 0 := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          by_cases hx : x⁻¹ * g * x ∈ K
          · simp only [dif_pos hx]; congr 1
            apply Finset.sum_congr rfl; intro y _
            have hconj : (y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y).1 = (x * y.1)⁻¹ * g * (x * y.1) := by
              change y.1⁻¹ * (x⁻¹ * g * x) * y.1 = _; group
            by_cases hy : (x * y.1)⁻¹ * g * (x * y.1) ∈ H
            · have hy' : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∈ H.subgroupOf K := by
                change (y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y).1 ∈ H; rwa [hconj]
              rw [dif_pos hy', dif_pos hy]
              congr 1; exact congrArg (fun z : H => χ.1 z) (Subtype.ext hconj)
            · have hy' : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∉ H.subgroupOf K := by
                change (y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y).1 ∉ H; rwa [hconj]
              rw [dif_neg hy', dif_neg hy]
          · simp only [dif_neg hx]
            symm; rw [mul_eq_zero]; right
            apply Finset.sum_eq_zero; intro y _
            have hnot : (x * y.1)⁻¹ * g * (x * y.1) ∉ H := by
              intro hmem
              apply hx
              have : x⁻¹ * g * x = y.1 * ((x * y.1)⁻¹ * g * (x * y.1)) * y.1⁻¹ := by group
              rw [this]; exact K.mul_mem (K.mul_mem y.2 (hle hmem)) (K.inv_mem y.2)
            rw [dif_neg hnot]
      _ = (Fintype.card K : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
            ∑ _y : K, ∑ z : G, if hz : z⁻¹ * g * z ∈ H then χ.1 ⟨z⁻¹ * g * z, hz⟩ else 0 := by
          congr 1
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
          exact Fintype.sum_equiv (Equiv.mulRight y.1) _ _ fun _ => rfl
      _ = (Fintype.card H : ℂ)⁻¹ * ∑ z : G, if hz : z⁻¹ * g * z ∈ H then χ.1 ⟨z⁻¹ * g * z, hz⟩ else 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hKne, hHne]
  · -- Mackey double-coset formula
    intro χ k R hR instF instD
    -- Each g ∈ G decomposes uniquely as a * s * b? No, g ranges over G, rewrite ∑_{g ∈ G} as ∑_{s ∈ R} ∑_{g ∈ KsH}!
    change (Fintype.card H : ℂ)⁻¹ * ∑ x : G,
        (if hx : x⁻¹ * k.1 * x ∈ H then χ.1 ⟨x⁻¹ * k.1 * x, hx⟩ else 0) =
      ∑ s ∈ R, (Fintype.card (mackeySub K H s) : ℂ)⁻¹ * ∑ y : K,
        if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0
    have hpart : ∑ x : G, (if hx : x⁻¹ * k.1 * x ∈ H then χ.1 ⟨x⁻¹ * k.1 * x, hx⟩ else 0) =
        ∑ s ∈ R, ∑ x ∈ Finset.univ.filter (fun x : G => ∃ a ∈ K, ∃ b ∈ H, x = a * s * b),
          if hx : x⁻¹ * k.1 * x ∈ H then χ.1 ⟨x⁻¹ * k.1 * x, hx⟩ else 0 := by
      have hdisj : (R : Set G).PairwiseDisjoint
          (fun s => Finset.univ.filter (fun x : G => ∃ a ∈ K, ∃ b ∈ H, x = a * s * b)) := by
        intro s₁ hs₁ s₂ hs₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        obtain ⟨_, _, huniq⟩ := hR x
        exact hne ((huniq s₁ ⟨hs₁, h1⟩).trans (huniq s₂ ⟨hs₂, h2⟩).symm)
      rw [← Finset.sum_biUnion hdisj]
      congr 1; ext x; constructor
      · intro _
        obtain ⟨s, ⟨hs, hrep⟩, _⟩ := hR x
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩⟩
      · intro _; exact Finset.mem_univ _
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    -- Compare the sum over the double coset K * s * H with the sum over K × H divided by |K ∩ s H s⁻¹|!
    classical
    let D := Finset.univ.filter (fun x : G => ∃ a ∈ K, ∃ b ∈ H, x = a * s * b)
    let f : G → ℂ := fun x => if hx : x⁻¹ * k.1 * x ∈ H then χ.1 ⟨x⁻¹ * k.1 * x, hx⟩ else 0
    have hmul_sum : (Fintype.card (mackeySub K H s) : ℂ) * ∑ x ∈ D, f x =
        ∑ y : K, ∑ h : H, f (y.1 * s * h.1) := by
      rw [← Fintype.sum_prod_type']
      have hmap : ∀ p : K × H, p.1.1 * s * p.2.1 ∈ D := fun ⟨y, h⟩ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, y.2, h.1, h.2, rfl⟩
      rw [← Finset.sum_fiberwise_of_maps_to (fun p _ => hmap p), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x hx
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := (Finset.mem_filter.mp hx).2
      have hcard : (Finset.univ.filter fun p : K × H => p.1.1 * s * p.2.1 = a₀ * s * b₀).card =
          Fintype.card (mackeySub K H s) := by
        refine Finset.card_bij (fun p hp => ⟨⟨a₀⁻¹ * p.1.1, K.mul_mem (K.inv_mem ha₀) p.1.2⟩, ?_⟩)
          ?_ ?_ ?_
        · have heq := (Finset.mem_filter.mp hp).2
          have hmem : s⁻¹ * (a₀⁻¹ * p.1.1) * s ∈ H := by
            have : s⁻¹ * (a₀⁻¹ * p.1.1) * s = b₀ * p.2.1⁻¹ := by
              have h1 : p.1.1 * s = a₀ * s * b₀ * p.2.1⁻¹ := by
                have := congrArg (· * p.2.1⁻¹) heq; simpa [mul_assoc] using this
              calc s⁻¹ * (a₀⁻¹ * p.1.1) * s = s⁻¹ * a₀⁻¹ * (p.1.1 * s) := by group
                _ = s⁻¹ * a₀⁻¹ * (a₀ * s * b₀ * p.2.1⁻¹) := by rw [h1]
                _ = b₀ * p.2.1⁻¹ := by group
            rw [this]; exact H.mul_mem hb₀ (H.inv_mem p.2.2)
          refine ⟨s⁻¹ * (a₀⁻¹ * p.1.1) * s, hmem, ?_⟩
          change s * (s⁻¹ * (a₀⁻¹ * p.1.1) * s) * s⁻¹ = a₀⁻¹ * p.1.1; group
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ hEq
          have h1 : a₀⁻¹ * p₁.1.1 = a₀⁻¹ * p₂.1.1 := congrArg (fun t => t.1.1) hEq
          have ha_eq : p₁.1 = p₂.1 := Subtype.ext (mul_left_cancel h1)
          have hb_eq : p₁.2 = p₂.2 := Subtype.ext (by
            have e1 := (Finset.mem_filter.mp hp₁).2
            have e2 := (Finset.mem_filter.mp hp₂).2
            rw [ha_eq] at e1
            exact mul_left_cancel (e1.trans e2.symm))
          exact Prod.ext ha_eq hb_eq
        · intro z _
          obtain ⟨h, hh, hEq⟩ := z.2
          have hEq' : s * h * s⁻¹ = z.1.1 := hEq
          refine ⟨(⟨a₀ * z.1.1, K.mul_mem ha₀ z.1.2⟩, ⟨h⁻¹ * b₀, H.mul_mem (H.inv_mem hh) hb₀⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change a₀ * z.1.1 * s * (h⁻¹ * b₀) = a₀ * s * b₀
            rw [← hEq']; group
          · apply Subtype.ext; apply Subtype.ext
            change a₀⁻¹ * (a₀ * z.1.1) = z.1.1; group
      exact congrArg (Nat.cast (R := ℂ)) hcard.symm
    have hinner : ∑ y : K, ∑ h : H, f (y.1 * s * h.1) =
        (Fintype.card H : ℂ) * ∑ y : K,
          if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      have hterm : ∀ h : H, f (y.1 * s * h.1) =
          if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0 := by
        intro h
        have hconj : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) =
            h.1⁻¹ * (s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s) * h.1 := by group
        have hiff : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) ∈ H ↔ y⁻¹ * k * y ∈ mackeySub K H s := by
          constructor
          · intro hmem
            have hbase : s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s ∈ H := by
              rw [hconj] at hmem
              have : s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s =
                  h.1 * (h.1⁻¹ * (s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s) * h.1) * h.1⁻¹ := by group
              rw [this]; exact H.mul_mem (H.mul_mem h.2 hmem) (H.inv_mem h.2)
            refine ⟨s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s, hbase, ?_⟩
            change s * (s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s) * s⁻¹ = y.1⁻¹ * k.1 * y.1; group
          · rintro ⟨w, hw, hwEq⟩
            have hbase : s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s = w := by
              have : y.1⁻¹ * k.1 * y.1 = s * w * s⁻¹ := hwEq.symm
              rw [this]; group
            rw [hconj, hbase]; exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hw) h.2
        by_cases hy : y⁻¹ * k * y ∈ mackeySub K H s
        · have hx : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) ∈ H := hiff.mpr hy
          simp only [f, dif_pos hx, dif_pos hy]
          have hbase : s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s ∈ H := by
            obtain ⟨w, hw, hwEq⟩ := hy
            have : s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s = w := by
              have : y.1⁻¹ * k.1 * y.1 = s * w * s⁻¹ := hwEq.symm
              rw [this]; group
            rwa [this]
          have hχeq := χ.2 ⟨s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s, hbase⟩ h⁻¹
          have hval : ⟨(y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1), hx⟩ =
              h⁻¹ * ⟨s⁻¹ * (y.1⁻¹ * k.1 * y.1) * s, hbase⟩ * h⁻¹⁻¹ :=
            Subtype.ext (by change _ = h.1⁻¹ * _ * h.1⁻¹⁻¹; simpa using hconj)
          rw [hval, hχeq]; rfl
        · have hx : (y.1 * s * h.1)⁻¹ * k.1 * (y.1 * s * h.1) ∉ H := fun hm => hy (hiff.mp hm)
          simp only [f, dif_neg hx, dif_neg hy]
      rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hMne : (Fintype.card (mackeySub K H s) : ℂ) ≠ 0 := by
      let : Fintype (mackeySub K H s) := instF s
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq_sum : (Fintype.card (mackeySub K H s) : ℂ) * ∑ x ∈ D, f x =
        (Fintype.card H : ℂ) * ∑ y : K,
          if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0 :=
      hmul_sum.trans hinner
    have hcard_eq_inst : @Fintype.card (mackeySub K H s) (instF s) = Fintype.card (mackeySub K H s) := by
      exact congrArg (fun inst => @Fintype.card (mackeySub K H s) inst) (Subsingleton.elim _ _)
    rw [hcard_eq_inst]
    have hfin : (Fintype.card H : ℂ)⁻¹ * ∑ x ∈ D, f x =
        (Fintype.card (mackeySub K H s) : ℂ)⁻¹ * ∑ y : K,
          if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0 := by
      have h1 : (Fintype.card (mackeySub K H s) : ℂ) * ((Fintype.card H : ℂ) *
          ((Fintype.card H : ℂ)⁻¹ * ∑ x ∈ D, f x)) =
          (Fintype.card (mackeySub K H s) : ℂ) * ((Fintype.card H : ℂ) *
            ((Fintype.card (mackeySub K H s) : ℂ)⁻¹ * ∑ y : K,
              if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0)) := by
        calc _ = (Fintype.card (mackeySub K H s) : ℂ) * ∑ x ∈ D, f x := by field_simp [hHne]
          _ = (Fintype.card H : ℂ) * ∑ y : K,
                if hy : y⁻¹ * k * y ∈ mackeySub K H s then (conjCF K H s χ).1 ⟨y⁻¹ * k * y, hy⟩ else 0 := heq_sum
          _ = _ := by field_simp [hMne]
      exact mul_left_cancel₀ hHne (mul_left_cancel₀ hMne h1)
    exact hfin

end OMA497902

theorem OMA.solution : type_of% @OMA.S_mo_497902.main :=
  OMA497902.main_proof
