-- Credit: @GusEllerm
import OMAReductions.R_mo_468040_R1
import Mathlib

open MvPolynomial Finset
open OMA.S_mo_468040 (graphPolynomial completeMultipartite)
open scoped BigOperators Matrix

namespace OMA.P_mo_468040_R1_H2

private lemma toLex_ne_of_fst_ne {k : ℕ} {i₁ i₂ : Fin k} {j₁ j₂ : Fin 2} (h : i₁ ≠ i₂) :
    toLex (i₁, j₁) ≠ toLex (i₂, j₂) := fun he =>
  h (by simpa using congrArg (fun z => (ofLex z).1) he)

private lemma toLex_ne_of_snd_ne {k : ℕ} {i₁ i₂ : Fin k} {j₁ j₂ : Fin 2} (h : j₁ ≠ j₂) :
    toLex (i₁, j₁) ≠ toLex (i₂, j₂) := fun he =>
  h (by simpa using congrArg (fun z => (ofLex z).2) he)

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma equivFun_symm_apply {α : Type*} [Finite α] (f : α → ℕ) (u : α) :
    Finsupp.equivFunOnFinite.symm f u = f u :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) u

/-- Order-preserving bijection between `Fin k ×ₗ Fin 2` and `Fin (2 * k)`. -/
private def colEquiv (k : ℕ) : (Fin k ×ₗ Fin 2) ≃ Fin (2 * k) where
  toFun v := ⟨2 * (ofLex v).1.val + (ofLex v).2.val, by omega⟩
  invFun c := toLex (⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩)
  left_inv v := by
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v
    apply ofLex.injective
    simp only [ofLex_toLex]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv c := by
    apply Fin.ext
    simp
    omega

private lemma colEquiv_lt_iff {k : ℕ} (u v : Fin k ×ₗ Fin 2) :
    u < v ↔ colEquiv k u < colEquiv k v := by
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := toLex.surjective v
  simp only [colEquiv, Equiv.coe_fn_mk, Fin.lt_def, Prod.Lex.lt_iff, ofLex_toLex]
  omega

/-- Polynomial identity `x^c + (y - x) * ∑_{r < c} x^r y^{c - 1 - r} = y^c`. -/
private lemma geom_row_identity {R : Type*} [CommRing R] (x y : R) (c : ℕ) :
    x ^ c + (y - x) * (∑ r ∈ Finset.range c, x ^ r * y ^ (c - 1 - r)) = y ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ r ∈ Finset.range c, x ^ r * y ^ (c - r) =
        (∑ r ∈ Finset.range c, x ^ r * y ^ (c - 1 - r)) * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : r < c := Finset.mem_range.mp hr
      rw [mul_assoc, ← pow_succ, show c - 1 - r + 1 = c - r by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hsplit]
    linear_combination y * ih

/-- Lifting a permutation of `Fin k` to both halves of `Fin k ×ₗ Fin 2` is always even. -/
private def pairPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k ×ₗ Fin 2) where
  toFun v := toLex (π (ofLex v).1, (ofLex v).2)
  invFun v := toLex (π.symm (ofLex v).1, (ofLex v).2)
  left_inv v := by obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v; simp
  right_inv v := by obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v; simp

private lemma pairPerm_one (k : ℕ) : pairPerm (1 : Equiv.Perm (Fin k)) = 1 := by
  ext v; obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v; simp [pairPerm]

private lemma pairPerm_mul {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k)) :
    pairPerm (π₁ * π₂) = pairPerm π₁ * pairPerm π₂ := by
  ext v; obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v; simp [pairPerm]

private lemma pairPerm_swap {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    pairPerm (Equiv.swap i j) =
      Equiv.swap (toLex (i, (0 : Fin 2))) (toLex (j, (0 : Fin 2))) *
      Equiv.swap (toLex (i, (1 : Fin 2))) (toLex (j, (1 : Fin 2))) := by
  ext v
  obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective v
  rcases fin2_cases b with rfl | rfl
  · simp only [pairPerm, Equiv.coe_fn_mk, ofLex_toLex, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne
      (toLex_ne_of_snd_ne (by decide)) (toLex_ne_of_snd_ne (by decide))]
    by_cases hai : a = i
    · subst hai; simp
    · by_cases haj : a = j
      · subst haj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj,
          Equiv.swap_apply_of_ne_of_ne (toLex_ne_of_fst_ne hai) (toLex_ne_of_fst_ne haj)]
  · simp only [pairPerm, Equiv.coe_fn_mk, ofLex_toLex, Equiv.Perm.mul_apply]
    by_cases hai : a = i
    · subst hai
      simp only [Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne
        (toLex_ne_of_snd_ne (by decide)) (toLex_ne_of_snd_ne (by decide))]
    · by_cases haj : a = j
      · subst haj
        simp only [Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne
          (toLex_ne_of_snd_ne (by decide)) (toLex_ne_of_snd_ne (by decide))]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj,
          Equiv.swap_apply_of_ne_of_ne (toLex_ne_of_fst_ne hai) (toLex_ne_of_fst_ne haj),
          Equiv.swap_apply_of_ne_of_ne
            (toLex_ne_of_snd_ne (by decide)) (toLex_ne_of_snd_ne (by decide))]

private lemma sign_pairPerm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (pairPerm π) = 1 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [pairPerm_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one, pairPerm_swap hxy, map_mul,
      Equiv.Perm.sign_swap (toLex_ne_of_fst_ne hxy),
      Equiv.Perm.sign_swap (toLex_ne_of_fst_ne hxy)]
    rfl

private lemma pairPerm_injective {k : ℕ} :
    Function.Injective (pairPerm (k := k)) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro i
  have := congrArg (fun σ : Equiv.Perm (Fin k ×ₗ Fin 2) => (ofLex (σ (toLex (i, (0 : Fin 2))))).1) h
  simpa [pairPerm] using this

/-- The base valid permutation `σ₀` sending `(i, 0) ↦ i` and `(i, 1) ↦ 2k - 1 - i`
in column-index coordinates. -/
private def basePerm (k : ℕ) : Equiv.Perm (Fin k ×ₗ Fin 2) :=
  let e : (Fin k ×ₗ Fin 2) ≃ Fin (2 * k) :=
    { toFun := fun v =>
        if (ofLex v).2 = 0 then ⟨(ofLex v).1.val, by omega⟩
        else ⟨2 * k - 1 - (ofLex v).1.val, by omega⟩
      invFun := fun c =>
        if h : c.val < k then toLex (⟨c.val, h⟩, (0 : Fin 2))
        else toLex (⟨2 * k - 1 - c.val, by omega⟩, (1 : Fin 2))
      left_inv := fun v => by
        obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v
        rcases fin2_cases j with rfl | rfl
        · simp [i.isLt]
        · have hnot : ¬ (2 * k - 1 - i.val < k) := by omega
          simp only [ofLex_toLex, fin2_one_ne_zero, ↓reduceIte, hnot, ↓reduceDIte]
          apply ofLex.injective
          simp only [ofLex_toLex]
          apply Prod.ext
          · apply Fin.ext; simp; omega
          · rfl
      right_inv := fun c => by
        by_cases h : c.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte, ofLex_toLex, fin2_one_ne_zero, ↓reduceIte]
          apply Fin.ext; simp; omega }
  e.trans (colEquiv k).symm

private lemma colEquiv_basePerm_zero {k : ℕ} (i : Fin k) :
    (colEquiv k (basePerm k (toLex (i, (0 : Fin 2))))).val = i.val := by
  simp [basePerm]

private lemma colEquiv_basePerm_one {k : ℕ} (i : Fin k) :
    (colEquiv k (basePerm k (toLex (i, (1 : Fin 2))))).val = 2 * k - 1 - i.val := by
  simp [basePerm]

/-- The row-reduced Vandermonde matrix `M` whose determinant equals `± graphPolynomial`. -/
private noncomputable def redMat (k : ℕ) :
    Matrix (Fin k ×ₗ Fin 2) (Fin k ×ₗ Fin 2) (MvPolynomial (Fin k ×ₗ Fin 2) ℤ) :=
  Matrix.of fun u v =>
    let c := (colEquiv k v).val
    if (ofLex u).2 = 0 then
      X (toLex ((ofLex u).1, (0 : Fin 2))) ^ c
    else
      ∑ r ∈ Finset.range c,
        X (toLex ((ofLex u).1, (0 : Fin 2))) ^ r *
        X (toLex ((ofLex u).1, (1 : Fin 2))) ^ (c - 1 - r)

/-- Relating `det (redMat k)` to `graphPolynomial (completeMultipartite k 2)`. -/
private lemma det_redMat_eq (k : ℕ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (redMat k).det = s * graphPolynomial (completeMultipartite k 2) := by
  classical
  let R := MvPolynomial (Fin k ×ₗ Fin 2) ℤ
  let V : Matrix (Fin k ×ₗ Fin 2) (Fin k ×ₗ Fin 2) R :=
    Matrix.of fun u v => X u ^ (colEquiv k v).val
  let B : Matrix (Fin k ×ₗ Fin 2) (Fin k ×ₗ Fin 2) R :=
    Matrix.of fun u w =>
      if u = w then
        if (ofLex u).2 = 0 then 1
        else X (toLex ((ofLex u).1, (1 : Fin 2))) - X (toLex ((ofLex u).1, (0 : Fin 2)))
      else if (ofLex u).1 = (ofLex w).1 ∧ (ofLex u).2 = 1 ∧ (ofLex w).2 = 0 then 1
      else 0
  have hBM : B * redMat k = V := by
    apply Matrix.ext
    intro u v
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective u
    simp only [Matrix.mul_apply, B, redMat, V, Matrix.of_apply]
    rcases fin2_cases j with rfl | rfl
    · rw [Finset.sum_eq_single (toLex (i, (0 : Fin 2)))]
      · simp
      · intro w _ hw
        simp [hw.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let u0 : Fin k ×ₗ Fin 2 := toLex (i, (0 : Fin 2))
      let u1 : Fin k ×ₗ Fin 2 := toLex (i, (1 : Fin 2))
      have hu01 : u0 ≠ u1 := toLex_ne_of_snd_ne (by decide)
      have hsupp : ∀ w ∈ (Finset.univ : Finset (Fin k ×ₗ Fin 2)),
          w ∉ ({u0, u1} : Finset (Fin k ×ₗ Fin 2)) →
          (if toLex (i, (1 : Fin 2)) = w then
            if (ofLex (toLex (i, (1 : Fin 2)))).2 = 0 then (1 : R)
            else X (toLex ((ofLex (toLex (i, (1 : Fin 2)))).1, (1 : Fin 2))) -
              X (toLex ((ofLex (toLex (i, (1 : Fin 2)))).1, (0 : Fin 2)))
          else if (ofLex (toLex (i, (1 : Fin 2)))).1 = (ofLex w).1 ∧
              (ofLex (toLex (i, (1 : Fin 2)))).2 = 1 ∧ (ofLex w).2 = 0 then 1 else 0) *
          (if (ofLex w).2 = 0 then X (toLex ((ofLex w).1, (0 : Fin 2))) ^ (colEquiv k v).val
          else ∑ r ∈ Finset.range (colEquiv k v).val,
            X (toLex ((ofLex w).1, (0 : Fin 2))) ^ r *
            X (toLex ((ofLex w).1, (1 : Fin 2))) ^ ((colEquiv k v).val - 1 - r)) = 0 := by
        intro w _ hw
        obtain ⟨⟨iw, jw⟩, rfl⟩ := toLex.surjective w
        have hne0 : toLex (iw, jw) ≠ u0 := fun h => hw (by simp [h])
        have hne1 : toLex (iw, jw) ≠ u1 := fun h => hw (by simp [h])
        have hif1 : toLex (i, (1 : Fin 2)) ≠ toLex (iw, jw) := hne1.symm
        have hif2 : ¬ (i = iw ∧ True ∧ jw = 0) := by
          rintro ⟨rfl, _, rfl⟩; exact hne0 rfl
        simp only [ofLex_toLex, hif1, ↓reduceIte, hif2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {u0, u1}) hsupp,
        Finset.sum_pair hu01]
      simp only [u0, u1, hu01.symm, ↓reduceIte, ofLex_toLex, fin2_one_ne_zero, one_mul, and_self]
      exact geom_row_identity (X (toLex (i, (0 : Fin 2)))) (X (toLex (i, (1 : Fin 2))))
        (colEquiv k v).val
  have hB_tri : B.IsLowerTriangular := by
    intro u w huw
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := toLex.surjective u
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := toLex.surjective w
    have huw' : toLex (i₁, j₁) < toLex (i₂, j₂) := OrderDual.toDual_lt_toDual.mp huw
    dsimp [B]
    have hne : toLex (i₁, j₁) ≠ toLex (i₂, j₂) := ne_of_lt huw'
    have hnot : ¬ (i₁ = i₂ ∧ j₁ = 1 ∧ j₂ = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      rw [Prod.Lex.lt_iff] at huw'
      rcases huw' with hlt | ⟨_, hlt⟩
      · exact lt_irrefl _ hlt
      · simp only [ofLex_toLex] at hlt
        exact absurd hlt (by decide)
    simp [hne, hnot]
  have hB_det : B.det =
      ∏ i : Fin k, (X (toLex (i, (1 : Fin 2))) - X (toLex (i, (0 : Fin 2))) : R) := by
    rw [Matrix.det_of_isLowerTriangular B hB_tri]
    have hprod_split : (∏ u : Fin k ×ₗ Fin 2, B u u) =
        ∏ i : Fin k, (B (toLex (i, (0 : Fin 2))) (toLex (i, (0 : Fin 2))) *
          B (toLex (i, (1 : Fin 2))) (toLex (i, (1 : Fin 2)))) := by
      rw [Fintype.prod_equiv (ofLex : (Fin k ×ₗ Fin 2) ≃ Fin k × Fin 2)
          (fun u => B u u) (fun p => B (toLex p) (toLex p)) (fun u => by simp),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
    rw [hprod_split]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [B]
  -- Compute `V.det` via `Matrix.det_vandermonde`
  let S_lex : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2)) :=
    Finset.univ.filter fun p => p.1 < p.2
  have hV_det : V.det = ∏ p ∈ S_lex, (X p.2 - X p.1 : R) := by
    let e := colEquiv k
    have hsub : Matrix.submatrix V e.symm e.symm =
        Matrix.vandermonde (fun c : Fin (2 * k) => (X (e.symm c) : R)) := by
      ext c₁ c₂
      simp [V, Matrix.vandermonde, e]
    have hdet1 : V.det = (Matrix.vandermonde (fun c : Fin (2 * k) => (X (e.symm c) : R))).det := by
      rw [← hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet1, Matrix.det_vandermonde]
    let S_fin : Finset (Fin (2 * k) × Fin (2 * k)) :=
      Finset.univ.filter fun p => p.1 < p.2
    have hprod_fin : (∏ i : Fin (2 * k), ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (X (e.symm j) - X (e.symm i) : R)) =
        ∏ p ∈ S_fin, (X (e.symm p.2) - X (e.symm p.1) : R) := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · intro x₁ _ x₂ _ h
        cases x₁; cases x₂
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
      · intro _ _; rfl
    have hioi : (∏ i : Fin (2 * k), ∏ j ∈ Finset.Ioi i, (X (e.symm j) - X (e.symm i) : R)) =
        ∏ i : Fin (2 * k), ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (X (e.symm j) - X (e.symm i) : R) := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr ?_ fun _ _ => rfl
      ext j; simp
    rw [hioi, hprod_fin]
    refine Finset.prod_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [colEquiv_lt_iff]
      simpa [e] using hlt
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
    · intro q hq
      have hlt := (Finset.mem_filter.mp hq).2
      refine ⟨(e q.1, e q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (colEquiv_lt_iff q.1 q.2).mp hlt⟩, ?_⟩
      simp [e]
    · intro _ _; rfl
  -- Split `p.1 < p.2` into adjacent pairs (`E1`) and same-part pairs (`E2`)
  let E1 : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2)) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ (completeMultipartite k 2).Adj p.1 p.2
  let E2 : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2)) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ (completeMultipartite k 2).Adj p.1 p.2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2.2
  have hunion : E1 ∪ E2 = S_lex := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E1, E2, S_lex]
    tauto
  have hE1_prod : (∏ p ∈ E1, (X p.2 - X p.1 : R)) =
      ((-1 : ℤ) ^ E1.card : ℤ) * graphPolynomial (completeMultipartite k 2) := by
    have hneg : (∏ p ∈ E1, (X p.2 - X p.1 : R)) = ∏ p ∈ E1, (-(1 : R) * (X p.1 - X p.2)) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hcast : (-(1 : R)) ^ E1.card = ((((-1 : ℤ) ^ E1.card : ℤ) : R)) := by
      push_cast; rfl
    rw [hcast]
    rfl
  have hE2_prod : (∏ p ∈ E2, (X p.2 - X p.1 : R)) =
      ∏ i : Fin k, (X (toLex (i, (1 : Fin 2))) - X (toLex (i, (0 : Fin 2))) : R) := by
    symm
    refine Finset.prod_bij (fun i _ => (toLex (i, (0 : Fin 2)), toLex (i, (1 : Fin 2)))) ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only
        rw [Prod.Lex.lt_iff]
        right
        exact ⟨rfl, by simp only [ofLex_toLex]; decide⟩
      · simp [completeMultipartite]
    · intro i₁ _ i₂ _ h
      have := congrArg (fun z => (ofLex z.1).1) h
      simpa using this
    · intro p hp
      obtain ⟨hlt, hnadj⟩ := (Finset.mem_filter.mp hp).2
      rcases p with ⟨u, v⟩
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := toLex.surjective u
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := toLex.surjective v
      have hi : i₁ = i₂ := by
        by_contra hne
        exact hnadj (by simp [completeMultipartite, hne, toLex_ne_of_fst_ne hne])
      subst hi
      dsimp only at hlt
      rw [Prod.Lex.lt_iff] at hlt
      rcases hlt with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · simp only [ofLex_toLex] at hlt
        rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl
        · exact absurd hlt (by decide)
        · exact ⟨i₁, Finset.mem_univ _, rfl⟩
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
    · intro _ _; rfl
  have hdet_mul : B.det * (redMat k).det = V.det := by rw [← Matrix.det_mul, hBM]
  rw [hB_det, hV_det, ← hunion, Finset.prod_union hdisj, hE1_prod, hE2_prod] at hdet_mul
  have hfac_ne : (∏ i : Fin k, (X (toLex (i, (1 : Fin 2))) - X (toLex (i, (0 : Fin 2))) : R)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ hzero
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (toLex (i, (1 : Fin 2))) 1)) hzero
    have hne : toLex (i, (0 : Fin 2)) ≠ toLex (i, (1 : Fin 2)) := toLex_ne_of_snd_ne (by decide)
    have hX : ∀ u : Fin k ×ₗ Fin 2, (X u : R) = MvPolynomial.monomial (Finsupp.single u 1) 1 :=
      fun u => by rw [← pow_one (X u), MvPolynomial.X_pow_eq_monomial]
    have hsing : Finsupp.single (toLex (i, (0 : Fin 2))) 1 ≠ Finsupp.single (toLex (i, (1 : Fin 2))) 1 := by
      intro hs
      simp [Finsupp.single_eq_single_iff, hne] at hs
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero, hX, hX, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, if_pos rfl, if_neg hsing] at hc
    omega
  have hEq : (redMat k).det = (((-1 : ℤ) ^ E1.card : ℤ) : R) * graphPolynomial (completeMultipartite k 2) := by
    apply mul_left_cancel₀ hfac_ne
    rw [hdet_mul, mul_comm]
  refine ⟨(-1 : ℤ) ^ E1.card, neg_one_pow_eq_or ℤ E1.card, ?_⟩
  simpa using hEq

/-- For a permutation `σ`, the balanced coefficient of `∏ u, redMat k u (σ u)` is `1` iff
for every `i`, `colEquiv k (σ (i, 0)) < k` and `colEquiv k (σ (i, 0)) + colEquiv k (σ (i, 1)) = 2k - 1`,
and `0` otherwise. -/
private lemma coeff_prod_redMat {k : ℕ} (hk : 2 ≤ k) (σ : Equiv.Perm (Fin k ×ₗ Fin 2)) :
    let d : (Fin k ×ₗ Fin 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => k - 1)
    MvPolynomial.coeff d (∏ u : Fin k ×ₗ Fin 2, redMat k u (σ u)) =
      if (∀ i : Fin k, (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val < k ∧
        (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val +
        (colEquiv k (σ (toLex (i, (1 : Fin 2))))).val = 2 * k - 1) then 1 else 0 := by
  classical
  intro d
  let a : Fin k → ℕ := fun i => (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val
  let b : Fin k → ℕ := fun i => (colEquiv k (σ (toLex (i, (1 : Fin 2))))).val
  let expFn : (i : Fin k) → ℕ → ((Fin k ×ₗ Fin 2) →₀ ℕ) := fun i r =>
    Finsupp.single (toLex (i, (0 : Fin 2))) (a i + r) +
    Finsupp.single (toLex (i, (1 : Fin 2))) (b i - 1 - r)
  have hprod_eq' : (∏ u : Fin k ×ₗ Fin 2, redMat k u (σ u)) =
      ∑ r ∈ Fintype.piFinset (fun i : Fin k => Finset.range (b i)),
        MvPolynomial.monomial (∑ i : Fin k, expFn i (r i)) (1 : ℤ) := by
    have hfac : ∀ i : Fin k,
        redMat k (toLex (i, (0 : Fin 2))) (σ (toLex (i, (0 : Fin 2)))) *
        redMat k (toLex (i, (1 : Fin 2))) (σ (toLex (i, (1 : Fin 2)))) =
        ∑ r ∈ Finset.range (b i), MvPolynomial.monomial (expFn i r) (1 : ℤ) := by
      intro i
      simp only [redMat, Matrix.of_apply, ofLex_toLex, ↓reduceIte, fin2_one_ne_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [expFn, a, b]
      rw [← mul_assoc, ← pow_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
    rw [Fintype.prod_equiv (ofLex : (Fin k ×ₗ Fin 2) ≃ Fin k × Fin 2)
        (fun u => redMat k u (σ u)) (fun p => redMat k (toLex p) (σ (toLex p))) (fun u => by simp),
      Fintype.prod_prod_type]
    have h1 : (∏ i : Fin k, ∏ j : Fin 2, redMat k (toLex (i, j)) (σ (toLex (i, j)))) =
        ∏ i : Fin k, ∑ r ∈ Finset.range (b i), MvPolynomial.monomial (expFn i r) (1 : ℤ) :=
      Finset.prod_congr rfl fun i _ => by rw [Fin.prod_univ_two, hfac i]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpm : (∏ i : Fin k, MvPolynomial.monomial (expFn i (r i)) (1 : ℤ)) =
        MvPolynomial.monomial (∑ i : Fin k, expFn i (r i)) (∏ _i : Fin k, (1 : ℤ)) := by
      clear * -
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his, ih,
          MvPolynomial.monomial_mul]
    rw [hpm, Finset.prod_const_one]
  rw [hprod_eq', MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hexp_apply : ∀ (r : Fin k → ℕ) (i : Fin k) (j : Fin 2),
      (∑ l : Fin k, expFn l (r l)) (toLex (i, j)) =
        if j = 0 then a i + r i else b i - 1 - r i := by
    intro r i j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · dsimp [expFn]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      rcases fin2_cases j with rfl | rfl
      · simp [toLex_ne_of_snd_ne fin2_one_ne_zero]
      · simp [toLex_ne_of_snd_ne fin2_one_ne_zero.symm]
    · intro l _ hli
      dsimp [expFn]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      simp [toLex_ne_of_fst_ne hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hexp_iff : ∀ r : Fin k → ℕ,
      (∑ i : Fin k, expFn i (r i)) = d ↔
        ∀ i : Fin k, a i + r i = k - 1 ∧ b i - 1 - r i = k - 1 := by
    intro r
    constructor
    · intro h i
      have h0 := congrArg (fun f : (Fin k ×ₗ Fin 2) →₀ ℕ => f (toLex (i, (0 : Fin 2)))) h
      have h1 := congrArg (fun f : (Fin k ×ₗ Fin 2) →₀ ℕ => f (toLex (i, (1 : Fin 2)))) h
      rw [hexp_apply, equivFun_symm_apply] at h0 h1
      simp only [↓reduceIte, fin2_one_ne_zero] at h0 h1
      exact ⟨h0, h1⟩
    · intro h
      ext u
      obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective u
      rw [hexp_apply, equivFun_symm_apply]
      rcases fin2_cases j with rfl | rfl
      · simpa using (h i).1
      · simpa using (h i).2
  by_cases hcond : ∀ i : Fin k, a i < k ∧ a i + b i = 2 * k - 1
  · rw [if_pos hcond]
    let r₀ : Fin k → ℕ := fun i => k - 1 - a i
    have hr₀_mem : r₀ ∈ Fintype.piFinset (fun i : Fin k => Finset.range (b i)) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have := hcond i
      dsimp [r₀]; omega
    rw [Finset.sum_eq_single r₀]
    · have hmatch : (∑ i : Fin k, expFn i (r₀ i)) = d :=
        (hexp_iff r₀).mpr fun i => by have := hcond i; dsimp [r₀]; omega
      simp [hmatch]
    · intro r _ hne
      have hnot : (∑ i : Fin k, expFn i (r i)) ≠ d := by
        intro heq
        apply hne
        ext i
        have h1 := ((hexp_iff r).mp heq i).1
        have := hcond i
        dsimp [r₀]; omega
      simp [hnot]
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Fintype.mem_piFinset] at hr
    have hnot : (∑ i : Fin k, expFn i (r i)) ≠ d := by
      intro heq
      apply hcond
      intro i
      have h1 := (hexp_iff r).mp heq i
      have hrb : r i < b i := Finset.mem_range.mp (hr i)
      omega
    simp [hnot]

private theorem h2_proof : OMA.R_mo_468040_R1.H2 := by
  classical
  intro k hk _
  let d : (Fin k ×ₗ Fin 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => k - 1)
  obtain ⟨s, _, hdet_eq⟩ := det_redMat_eq k
  have hcoeff_det : MvPolynomial.coeff d (redMat k).det =
      (Equiv.Perm.sign (basePerm k) : ℤ) * (k.factorial : ℤ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, MvPolynomial.coeff_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin k ×ₗ Fin 2),
        MvPolynomial.coeff d (Equiv.Perm.sign σ • ∏ u, (redMat k)ᵀ (σ u) u) =
          (Equiv.Perm.sign σ : ℤ) *
            (if (∀ i : Fin k, (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val < k ∧
              (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val +
              (colEquiv k (σ (toLex (i, (1 : Fin 2))))).val = 2 * k - 1) then (1 : ℤ) else 0) := by
      intro σ
      have htr : (∏ u : Fin k ×ₗ Fin 2, (redMat k)ᵀ (σ u) u) = ∏ u, redMat k u (σ u) :=
        Finset.prod_congr rfl fun _ _ => rfl
      rw [htr, Units.smul_def, zsmul_eq_mul,
        show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k ×ₗ Fin 2) ℤ) * (∏ u, redMat k u (σ u)) =
          (Equiv.Perm.sign σ : ℤ) • (∏ u, redMat k u (σ u)) from by simp [Algebra.smul_def],
        MvPolynomial.coeff_smul, smul_eq_mul, coeff_prod_redMat hk]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    let valid : Finset (Equiv.Perm (Fin k ×ₗ Fin 2)) :=
      Finset.univ.filter fun σ =>
        ∀ i : Fin k, (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val < k ∧
          (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val +
          (colEquiv k (σ (toLex (i, (1 : Fin 2))))).val = 2 * k - 1
    have hsum_valid : (∑ σ : Equiv.Perm (Fin k ×ₗ Fin 2),
        (Equiv.Perm.sign σ : ℤ) *
          (if (∀ i : Fin k, (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val < k ∧
            (colEquiv k (σ (toLex (i, (0 : Fin 2))))).val +
            (colEquiv k (σ (toLex (i, (1 : Fin 2))))).val = 2 * k - 1) then (1 : ℤ) else 0)) =
        ∑ σ ∈ valid, (Equiv.Perm.sign σ : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    rw [hsum_valid]
    have hbij : (∑ σ ∈ valid, (Equiv.Perm.sign σ : ℤ)) =
        ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign (basePerm k * pairPerm π) : ℤ) := by
      symm
      refine Finset.sum_bij (fun π _ => basePerm k * pairPerm π) ?_ ?_ ?_ ?_
      · intro π _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        simp only [Equiv.Perm.mul_apply, pairPerm, Equiv.coe_fn_mk, ofLex_toLex,
          colEquiv_basePerm_zero, colEquiv_basePerm_one]
        have hlt : (π i).val < k := (π i).isLt
        omega
      · intro π₁ _ π₂ _ h
        exact pairPerm_injective (mul_left_cancel h)
      · intro σ hσ
        have hcond := (Finset.mem_filter.mp hσ).2
        let f : Fin k → Fin k := fun i => ⟨(colEquiv k (σ (toLex (i, (0 : Fin 2))))).val, (hcond i).1⟩
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ h
          have hval : (f i₁).val = (f i₂).val := congrArg Fin.val h
          dsimp [f] at hval
          have hfin : colEquiv k (σ (toLex (i₁, (0 : Fin 2)))) =
              colEquiv k (σ (toLex (i₂, (0 : Fin 2)))) := Fin.ext hval
          have hlex := σ.injective ((colEquiv k).injective hfin)
          simpa using congrArg (fun z => (ofLex z).1) hlex
        let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨π, Finset.mem_univ _, ?_⟩
        ext v
        obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective v
        apply (colEquiv k).injective
        apply Fin.ext
        rcases fin2_cases j with rfl | rfl
        · simp [Equiv.Perm.mul_apply, pairPerm, colEquiv_basePerm_zero, π, f]
        · simp only [Equiv.Perm.mul_apply, pairPerm, Equiv.coe_fn_mk, ofLex_toLex,
            colEquiv_basePerm_one, π, Equiv.ofBijective_apply, f]
          have := hcond i
          omega
      · intro _ _; rfl
    rw [hbij]
    have hconst : ∀ π : Equiv.Perm (Fin k),
        (Equiv.Perm.sign (basePerm k * pairPerm π) : ℤ) = (Equiv.Perm.sign (basePerm k) : ℤ) := by
      intro π
      rw [map_mul, sign_pairPerm, mul_one]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  intro hzero
  have hdet_zero : MvPolynomial.coeff d (redMat k).det = 0 := by
    rw [hdet_eq, show (s : MvPolynomial (Fin k ×ₗ Fin 2) ℤ) * graphPolynomial (completeMultipartite k 2) =
      s • graphPolynomial (completeMultipartite k 2) from by simp [Algebra.smul_def],
      MvPolynomial.coeff_smul, hzero, smul_zero]
  rw [hcoeff_det] at hdet_zero
  have hsign_ne : (Equiv.Perm.sign (basePerm k) : ℤ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (basePerm k)) with h | h <;> simp [h]
  have hfac_ne : (k.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact mul_ne_zero hsign_ne hfac_ne hdet_zero

end OMA.P_mo_468040_R1_H2

theorem OMA.solution : OMA.R_mo_468040_R1.H2 :=
  OMA.P_mo_468040_R1_H2.h2_proof
