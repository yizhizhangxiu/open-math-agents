import OMAStatements.S_mo_397451
import Mathlib

open OMA.S_mo_397451

namespace OMA397451

lemma elemUnit_add (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (r s : R) :
    elemUnit R n i j hij r * elemUnit R n i j hij s = elemUnit R n i j hij (r + s) := by
  apply Units.ext
  change elemMat R n i j r * elemMat R n i j s = elemMat R n i j (r + s)
  simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, ← add_assoc]
  rw [add_assoc, ← Matrix.single_add]

lemma elemUnit_inv (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (r : R) :
    (elemUnit R n i j hij r)⁻¹ = elemUnit R n i j hij (-r) := by
  apply Units.ext; rfl

lemma elemUnit_comm (R : Type u) [CommRing R] (n : ℕ) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    elemUnit R n i j hij r * elemUnit R n j k hjk s *
      (elemUnit R n i j hij r)⁻¹ * (elemUnit R n j k hjk s)⁻¹ = elemUnit R n i k hik (r * s) := by
  apply Units.ext
  change elemMat R n i j r * elemMat R n j k s * elemMat R n i j (-r) * elemMat R n j k (-s) =
    elemMat R n i k (r * s)
  have h1 : elemMat R n i j r * elemMat R n j k s =
      1 + Matrix.single i j r + Matrix.single j k s + Matrix.single i k (r * s) := by
    simp only [elemMat, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same]
    abel
  have h2 : (1 + Matrix.single i j r + Matrix.single j k s + Matrix.single i k (r * s)) *
      elemMat R n i j (-r) =
      1 + Matrix.single j k s + Matrix.single i k (r * s) := by
    simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, add_zero]
    rw [show 1 + Matrix.single i j r + Matrix.single j k s + Matrix.single i k (r * s) + Matrix.single i j (-r) =
        1 + (Matrix.single i j r + Matrix.single i j (-r)) + Matrix.single j k s + Matrix.single i k (r * s) from by abel,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  rw [h1, h2]
  simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, add_zero]
  rw [show 1 + Matrix.single j k s + Matrix.single i k (r * s) + Matrix.single j k (-s) =
      1 + (Matrix.single j k s + Matrix.single j k (-s)) + Matrix.single i k (r * s) from by abel,
    ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

lemma elem_comm_sl (R : Type u) [CommRing R] (n : ℕ) (hn : 3 ≤ n) :
    elemSubgroup R n ≤ commutator (Matrix.GeneralLinearGroup (Fin n) R) ∧
    commutator (Matrix.GeneralLinearGroup (Fin n) R) ≤ slSubgroup R n := by
  constructor
  · rw [elemSubgroup, Subgroup.closure_le]
    rintro g ⟨i, k, hik, r, rfl⟩
    have hex : ∃ j : Fin n, j ≠ i ∧ j ≠ k := by
      have hcard : ({i, k} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hlt : ({i, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    obtain ⟨j, hji, hjk⟩ := hex
    have hc := elemUnit_comm R n i j k hji.symm hjk hik r 1
    rw [mul_one] at hc
    rw [← hc]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro g ⟨a, b, rfl⟩
    change (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R))
      (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    have hcomm : ∀ x y : Rˣ, x * y * (x⁻¹ * y⁻¹) = 1 := fun x y => by
      rw [mul_comm x y, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    have := hcomm ((Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)) a)
      ((Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)) b)
    simpa [mul_assoc] using this

lemma det_diag0 (R : Type u) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.det (diag0Unit R n hn u).val = u.val := by
  change Matrix.det (Matrix.diagonal fun i : Fin n => if i.val = 0 then u.val else 1) = u.val
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hne
    have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma det_split (R : Type u) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (∀ u : Rˣ, Matrix.det (diag0Unit R n hn u).val = u.val) ∧
    Nonempty ((Matrix.GeneralLinearGroup (Fin n) R ⧸ slSubgroup R n) ≃* Rˣ) := by
  refine ⟨det_diag0 R n hn, ?_⟩
  let detHom : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ :=
    Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)
  have hsurj : Function.Surjective detHom := fun u =>
    ⟨diag0Unit R n hn u, Units.ext (det_diag0 R n hn u)⟩
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective detHom hsurj⟩

lemma det_elemUnit (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (r : R) :
    Matrix.det (elemUnit R n i j hij r).val = 1 := by
  change Matrix.det (1 + Matrix.single i j r) = 1
  have h := Matrix.det_updateRow_add_smul_self (1 : Matrix (Fin n) (Fin n) R) hij r
  have heq : Matrix.updateRow (1 : Matrix (Fin n) (Fin n) R) i
      ((1 : Matrix (Fin n) (Fin n) R) i + r • (1 : Matrix (Fin n) (Fin n) R) j) =
      1 + Matrix.single i j r := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.single_apply, true_and, Matrix.one_apply]
      by_cases hb : b = j
      · subst hb; simp [hij]
      · simp [Ne.symm hb]
    · simp [Matrix.updateRow_ne ha, Ne.symm ha]
  rw [← heq, h, Matrix.det_one]

lemma sl2_eq_e2 (F : Type u) [Field F] : slSubgroup F 2 = elemSubgroup F 2 := by
  apply le_antisymm
  · intro A hA
    have hdet : Matrix.det A.val = 1 := congrArg Units.val hA
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hcase : ∀ (B : Matrix.GeneralLinearGroup (Fin 2) F), Matrix.det B.val = 1 →
        B.val 1 0 ≠ 0 → B ∈ elemSubgroup F 2 := by
      intro B hBdet hc
      let a := B.val 0 0
      let b := B.val 0 1
      let c := B.val 1 0
      let d := B.val 1 1
      have hdet_eq : a * d - b * c = 1 := by
        simpa [Matrix.det_fin_two, a, b, c, d] using hBdet
      let u1 := elemUnit F 2 0 1 h01 ((1 - a) / c)
      let u2 := elemUnit F 2 1 0 h10 (-c)
      let u3 := elemUnit F 2 0 1 h01 (-(b + (1 - a) / c * d))
      have hprod : u1 * B = (u2)⁻¹ * (u3)⁻¹ := by
        apply Units.ext; ext i j
        simp only [Units.val_mul]
        dsimp only [u1, u2, u3]
        rw [elemUnit_inv, elemUnit_inv, neg_neg, neg_neg]
        change (elemMat F 2 0 1 ((1 - a) / c) * B.val) i j =
          (elemMat F 2 1 0 c * elemMat F 2 0 1 (b + (1 - a) / c * d)) i j
        simp only [elemMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply]
        fin_cases i <;> fin_cases j
        · simp [a, b, c, d]; field_simp [hc]; ring
        · simp [a, b, c, d]
        · simp [a, b, c, d]
        · simp [a, b, c, d]; field_simp [hc]
          dsimp only [a, b, c, d] at hdet_eq
          calc B.val 1 1 = 1 + B.val 1 1 - 1 := by ring
            _ = 1 + B.val 1 1 - (B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0) := by rw [hdet_eq]
            _ = B.val 1 0 * B.val 0 1 + B.val 1 1 * (1 - B.val 0 0) + 1 := by ring
      have hBeq : B = u1⁻¹ * u2⁻¹ * u3⁻¹ := by
        calc B = u1⁻¹ * (u1 * B) := by group
          _ = u1⁻¹ * (u2⁻¹ * u3⁻¹) := by rw [hprod]
          _ = u1⁻¹ * u2⁻¹ * u3⁻¹ := by group
      rw [hBeq]
      have hm1 : u1 ∈ elemSubgroup F 2 := Subgroup.subset_closure ⟨0, 1, h01, _, rfl⟩
      have hm2 : u2 ∈ elemSubgroup F 2 := Subgroup.subset_closure ⟨1, 0, h10, _, rfl⟩
      have hm3 : u3 ∈ elemSubgroup F 2 := Subgroup.subset_closure ⟨0, 1, h01, _, rfl⟩
      exact (elemSubgroup F 2).mul_mem ((elemSubgroup F 2).mul_mem
        ((elemSubgroup F 2).inv_mem hm1) ((elemSubgroup F 2).inv_mem hm2))
        ((elemSubgroup F 2).inv_mem hm3)
    by_cases hc : A.val 1 0 ≠ 0
    · exact hcase A hdet hc
    · push Not at hc
      have ha_ne : A.val 0 0 ≠ 0 := by
        have hdet_eq : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hdet
        rw [hc, mul_zero, sub_zero] at hdet_eq
        intro ha0; rw [ha0, zero_mul] at hdet_eq; exact zero_ne_one hdet_eq
      let e0 := elemUnit F 2 1 0 h10 1
      let B := e0 * A
      have hBdet : Matrix.det B.val = 1 := by
        change Matrix.det (e0.val * A.val) = 1
        rw [Matrix.det_mul, det_elemUnit, one_mul, hdet]
      have hBc : B.val 1 0 ≠ 0 := by
        change (elemMat F 2 1 0 1 * A.val) 1 0 ≠ 0
        simp only [elemMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, hc]
        simpa using ha_ne
      have hBmem : B ∈ elemSubgroup F 2 := hcase B hBdet hBc
      have he0 : e0 ∈ elemSubgroup F 2 := Subgroup.subset_closure ⟨1, 0, h10, 1, rfl⟩
      have hAeq : A = e0⁻¹ * B := by dsimp only [B]; group
      rw [hAeq]
      exact (elemSubgroup F 2).mul_mem ((elemSubgroup F 2).inv_mem he0) hBmem
  · rw [elemSubgroup, Subgroup.closure_le]
    rintro g ⟨i, j, hij, r, rfl⟩
    apply Units.ext
    exact det_elemUnit F 2 i j hij r

end OMA397451

theorem OMA.solution : type_of% @OMA.S_mo_397451.main :=
  ⟨OMA397451.elemUnit_add, OMA397451.elemUnit_comm, OMA397451.elem_comm_sl,
   OMA397451.det_split, OMA397451.sl2_eq_e2⟩
