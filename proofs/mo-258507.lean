import OMAStatements.S_mo_258507

open OMA.S_mo_258507
open Polynomial Matrix
open scoped BigOperators

universe u

private theorem compat (Ctx : BundleCtx.{u}) (C₁ C₂ : Ctx.Obj → Type u)
    [∀ X, CommRing (C₁ X)] [∀ X, CommRing (C₂ X)]
    (p₁ : ∀ {X Y}, Ctx.Hom X Y → C₁ Y →+* C₁ X)
    (p₂ : ∀ {X Y}, Ctx.Hom X Y → C₂ Y →+* C₂ X)
    (T₁ : ChernTheory Ctx C₁ p₁) (T₂ : ChernTheory Ctx C₂ p₂)
    (cyc : ∀ X, C₁ X →+* C₂ X)
    (hs : IsSplitFor Ctx C₂ p₂)
    (hn : ∀ {X Y} (f : Ctx.Hom X Y) (x : C₁ Y), cyc X (p₁ f x) = p₂ f (cyc Y x))
    (hl : ∀ {X} (L : Ctx.Bun X), Ctx.isLine L → cyc X ((T₁.c L).coeff 1) = (T₂.c L).coeff 1)
    (X : Ctx.Obj) (E : Ctx.Bun X) (k : ℕ) :
    cyc X ((T₁.c E).coeff k) = (T₂.c E).coeff k := by
  obtain ⟨Y, f, hi, hf⟩ := hs X E
  have eq (D : Ctx.Bun Y) (hD : HasLineFiltration Ctx D) :
      (T₁.c D).map (cyc Y) = T₂.c D := by
    induction hD with
    | zero => simp [T₁.c_zero_obj, T₂.c_zero_obj]
    | line L h =>
      ext n
      rw [coeff_map]
      rcases n with _ | _ | n
      · simp [T₁.c_coeff_zero, T₂.c_coeff_zero]
      · exact hl L h
      · rw [T₁.c_coeff_gt_rank, T₂.c_coeff_gt_rank, map_zero] <;>
          rw [Ctx.rank_line L h] <;> omega
    | ext A B D h _ _ ha hd =>
      rw [T₁.c_exact A B D h, T₂.c_exact A B D h, Polynomial.map_mul, ha, hd]
  have eqk := congrArg (fun p : Polynomial (C₂ Y) => p.coeff k) (eq _ hf)
  apply hi
  simpa only [coeff_map, T₁.c_pull, T₂.c_pull, hn] using eqk

private noncomputable def toyPoly (f : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (L : List (ℤ × ℤ)) :
    Polynomial (TrivSqZeroExt ℤ ℤ) := (L.map fun x => 1 + X * C (f x)).prod

private theorem toyDeg (f : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (L : List (ℤ × ℤ)) :
    (toyPoly f L).natDegree ≤ L.length := by
  induction L with
  | nil => simp [toyPoly]
  | cons a L ih =>
    simp only [toyPoly, List.map_cons, List.prod_cons, List.length_cons] at *
    have h : (1 + X * C (f a)).natDegree ≤ 1 := by
      apply natDegree_add_le_of_le (m := 1) (n := 1) (by simp)
      exact (natDegree_mul_C_le _ _).trans natDegree_X_le
    exact le_trans natDegree_mul_le (by omega)

private theorem toyZero (f : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (L : List (ℤ × ℤ)) :
    (toyPoly f L).coeff 0 = 1 := by
  induction L with
  | nil => simp [toyPoly]
  | cons a L ih =>
    change ((1 + X * C (f a)) * toyPoly f L).coeff 0 = 1
    simp [ih]

private noncomputable def toyT (f : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) :
    ChernTheory toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _) where
  c := fun {_} => toyPoly f
  c_zero_obj _ := rfl
  c_coeff_zero := fun {_} => toyZero f
  c_coeff_gt_rank := fun {_} E k h => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (toyDeg f E) h)
  c_pull := fun {_ _} _ _ => by simp [toyCtx]
  c_exact := fun {_} A E B h => by
    change List (ℤ × ℤ) at A E B
    change E = A ++ B at h
    change toyPoly f E = toyPoly f A * toyPoly f B
    simp [h, toyPoly]

private theorem matrixFacts (R : Type u) [CommRing R] (ι ι₂ : Type u)
    [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι ι R) (B : Matrix ι₂ ι₂ R)
    (g : GeneralLinearGroup ι R) (d : ι → R) (a : R) :
    chernWeilPoly (g.val * A * (g⁻¹).val) = chernWeilPoly A ∧
    chernWeilClass A 0 = 1 ∧
    (∀ k, Fintype.card ι < k → chernWeilClass A k = 0) ∧
    chernWeilPoly (fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B ∧
    (∀ k, chernWeilClass (fromBlocks A 0 0 B) k =
      ∑ i ∈ Finset.range (k + 1), chernWeilClass A i * chernWeilClass B (k - i)) ∧
    (∀ k, chernWeilClass (diagonal d) k =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, d i) ∧
    chernWeilClass (fun (_ _ : PUnit.{u+1}) => a) 0 = 1 ∧
    chernWeilClass (fun (_ _ : PUnit.{u+1}) => a) 1 = a ∧
    (∀ k, 2 ≤ k → chernWeilClass (fun (_ _ : PUnit.{u+1}) => a) k = 0) := by
  have hconj : chernWeilPoly (g.val * A * (g⁻¹).val) = chernWeilPoly A := by
    have hg : g.val.map (C : R →+* Polynomial R) * (g⁻¹).val.map (C : R →+* Polynomial R) = 1 := by
      rw [← Matrix.map_mul]
      simp
    unfold chernWeilPoly
    rw [Matrix.map_mul, Matrix.map_mul]
    rw [show 1 + X • (g.val.map C * A.map C * (g⁻¹).val.map C) =
        g.val.map C * (1 + X • A.map C) * (g⁻¹).val.map C by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hg,
            Matrix.mul_smul _ (X : Polynomial R), Matrix.smul_mul]]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hg, Matrix.det_one, one_mul]
  have hz : ∀ M : Matrix ι ι R, chernWeilClass M 0 = 1 := by
    intro M
    change constantCoeff (chernWeilPoly M) = 1
    unfold chernWeilPoly
    rw [RingHom.map_det]
    have he : constantCoeff.mapMatrix (1 + (X : Polynomial R) • M.map C) = 1 := by
      ext i j
      simp [Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      split <;> simp
    rw [he, Matrix.det_one]
  have hd : ∀ k, Fintype.card ι < k → chernWeilClass A k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt _ hk
    unfold chernWeilPoly
    rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ hσ
    apply le_trans (natDegree_smul_le _ _)
    calc
      _ ≤ ∑ i : ι, ((1 + X • A.map C : Matrix ι ι (Polynomial R)) (σ i) i).natDegree :=
        natDegree_prod_le Finset.univ _
      _ ≤ ∑ _ : ι, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        apply natDegree_add_le_of_le (m := 1) (n := 1)
        · rw [Matrix.one_apply]
          split <;> simp
        · exact (natDegree_mul_C_le _ _).trans natDegree_X_le
      _ = _ := by simp
  have hb : chernWeilPoly (fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B := by
    unfold chernWeilPoly
    have he : (1 : Matrix (ι ⊕ ι₂) (ι ⊕ ι₂) (Polynomial R)) +
        (X : Polynomial R) • (fromBlocks A 0 0 B).map (C : R →+* Polynomial R) =
        fromBlocks (1 + (X : Polynomial R) • A.map C) 0 0 (1 + (X : Polynomial R) • B.map C) := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply]
    rw [he, Matrix.det_fromBlocks_zero₁₂]
  have hl : chernWeilPoly (fun (_ _ : PUnit.{u+1}) => a) = 1 + X * C a := by
    unfold chernWeilPoly
    rw [Matrix.det_unique] <;> rfl
  refine ⟨hconj, hz A, hd, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [chernWeilClass, hb, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  · intro k
    unfold chernWeilClass chernWeilPoly
    rw [show 1 + (X : Polynomial R) • (diagonal d).map C = diagonal (fun i => 1 + X * C (d i)) by
      ext i j
      by_cases h : i = j
      · subst j
        simp [smul_eq_mul]
      · simp [Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]]
    rw [Matrix.det_diagonal, Finset.prod_one_add, finsetSum_coeff]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod C,
      mul_comm (X ^ _), coeff_C_mul_X_pow, eq_comm (a := k)]
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  · simp [chernWeilClass, hl]
  · simp [chernWeilClass, hl, coeff_X_mul, coeff_one]
  · intro k hk
    change (chernWeilPoly _).coeff k = 0
    rw [hl]
    rw [coeff_add, coeff_one, mul_comm X, coeff_C_mul_X]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

theorem OMA.solution : type_of% @OMA.S_mo_258507.main := by
  refine ⟨matrixFacts, compat, ?_, ?_⟩
  · intro Ctx Coh _ pull T₁ T₂ hs hl
    exact compat Ctx Coh Coh pull pull T₁ T₂ (fun _ => RingHom.id _) hs (fun _ _ => rfl) hl
  let z : TrivSqZeroExt ℤ ℤ := TrivSqZeroExt.inr 1
  have hz : z.snd = 1 := rfl
  have hc (x : TrivSqZeroExt ℤ ℤ) : (toyCycleMap x).snd = 0 := rfl
  let f : ℤ × ℤ → TrivSqZeroExt ℤ ℤ := fun x => TrivSqZeroExt.inl x.1 + TrivSqZeroExt.inr x.2
  let T₁ := toyT f
  let T₂ := toyT (toyCycleMap ∘ f)
  have hall (E : toyCtx.Bun PUnit.unit) (k : ℕ) :
      toyCycleMap ((T₁.c E).coeff k) = (T₂.c E).coeff k := by
    rw [← coeff_map]
    congr 1
    change (toyPoly f E).map toyCycleMap = toyPoly (toyCycleMap ∘ f) E
    induction E with
    | nil => simp [toyPoly]
    | cons a E ih =>
      change ((1 + X * C (f a)) * toyPoly f E).map toyCycleMap =
        (1 + X * C (toyCycleMap (f a))) * toyPoly (toyCycleMap ∘ f) E
      rw [Polynomial.map_mul, ih]
      simp
  refine ⟨?_, ?_, T₁, T₂, fun L _ => hall L 1, ?_, hall⟩
  · intro h
    have he : z = 0 := h (by rfl)
    have hs := congrArg TrivSqZeroExt.snd he
    simpa [hz] using hs
  · intro h
    obtain ⟨x, hx⟩ := h z
    have hs := congrArg TrivSqZeroExt.snd hx
    simpa [hc, hz] using hs
  · refine ⟨[(0, 1)], rfl, ?_⟩
    change (toyPoly f [(0, 1)]).coeff 1 ≠ (toyPoly (toyCycleMap ∘ f) [(0, 1)]).coeff 1
    intro h
    have hx := congrArg TrivSqZeroExt.snd h
    simpa [toyPoly, coeff_X_mul, f, hc, Function.comp_def] using hx
