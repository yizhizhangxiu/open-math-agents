import OMAReductions.R_oeis_a190213_R1

/-!
# Counting simultaneous roots in a prime-power interval

Over the residue field use the degree of X^g - 1. Roots lift uniquely
since g divides q-1, so every root is fixed by the q-th power map.
Products of powers of 2 and of an odd x > 1 are pairwise distinct
as integers. Below the modulus they remain distinct as residues.
-/

namespace MTest

/-- Distinct representatives in the prime field give distinct roots of X^g − 1. -/
theorem rootCount {q g : ℕ} (hp : q.Prime) (hg : 0 < g) (s : Finset ℕ)
    (bound : ∀ n ∈ s, n < q) (roots : ∀ n ∈ s, n^g ≡ 1 [MOD q]) : s.card ≤ g := by
  let _ : Fact q.Prime := ⟨hp⟩
  let f : ℕ → ZMod q := fun n => n
  have inj : Set.InjOn f ↑s := by
    intro a ha b hb e
    have eq := congrArg ZMod.val e
    simpa only [f, ZMod.val_natCast_of_lt (bound a ha), ZMod.val_natCast_of_lt (bound b hb)] using eq
  let P := (Polynomial.X : Polynomial (ZMod q)) ^ g - Polynomial.C 1
  have hs : (s.image f).val ⊆ P.roots := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (show x ∈ s.image f from hx)
    have he : (n : ZMod q) ^ g = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (roots n hn)
    apply (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hg (1 : ZMod q))).mpr
    simp [Polynomial.IsRoot.def, f, he]
  have h := Polynomial.card_le_degree_of_subset_roots hs
  simpa only [P, Polynomial.natDegree_X_pow_sub_C, Finset.card_image_iff.mpr inj] using h

end MTest
namespace MTest

/-- Each root is fixed by the q-th power map modulo q^a.
    Iterating that map lifts equality modulo q to equality modulo q^a. -/
theorem liftCount {q a g : ℕ} (hp : q.Prime) (ha : 0 < a) (hg : 0 < g) (gd : g ∣ q-1)
    (s : Finset ℕ) (bound : ∀ n ∈ s, n < q^a)
    (roots : ∀ n ∈ s, n^g ≡ 1 [MOD q^a]) : s.card ≤ g := by
  have fixpow (n : ℕ) (hn : n ∈ s) (k : ℕ) : n ^ (q ^ k) ≡ n [MOD q ^ a] := by
    have e : n ^ q ≡ n [MOD q ^ a] := by
      obtain ⟨u, hu⟩ := gd
      have h := ((roots n hn).pow u).mul_right n
      rwa [← pow_mul, ← hu, ← pow_succ, Nat.sub_add_cancel hp.one_le, one_pow, one_mul] at h
    induction k with
    | zero => rw [pow_zero, pow_one]
    | succ k ih =>
      rw [pow_succ, pow_mul]
      exact (ih.pow q).trans e
  let f : ℕ → ℕ := fun n => n % q
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy hxy
    have h := dvd_sub_pow_of_dvd_sub (Nat.modEq_iff_dvd.mp (show x ≡ y [MOD q] from hxy)) (a - 1)
    have lift : x ^ (q ^ (a - 1)) ≡ y ^ (q ^ (a - 1)) [MOD q ^ a] := by
      rw [Nat.modEq_iff_dvd]
      simpa only [Nat.cast_pow, Nat.sub_add_cancel ha] using h
    have e := (fixpow x hx (a - 1)).symm.trans (lift.trans (fixpow y hy (a - 1)))
    exact e.eq_of_lt_of_lt (bound x hx) (bound y hy)
  rw [← Finset.card_image_iff.mpr inj]
  apply rootCount hp hg
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mod_lt _ hp.pos
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact ((Nat.mod_modEq x q).pow g).trans
      ((roots x hx).of_dvd (dvd_pow_self _ ha.ne'))

end MTest

namespace MTest

/-- The grid of products of powers of 2 and of an odd integer greater than
one has no collisions. Below Q all grid points are distinct roots modulo Q. -/
theorem box {Q g x u v : ℕ} (rc : ∀ s : Finset ℕ, (∀ n ∈ s, n < Q) →
      (∀ n ∈ s, n^g ≡ 1 [MOD Q]) → s.card ≤ g)
    (odd : Odd x) (big : 1 < x)
    (h2 : 2^g ≡ 1 [MOD Q]) (hx : x^g ≡ 1 [MOD Q]) (h : 2^u*x^v < Q) :
    (u+1)*(v+1) ≤ g := by
  let f : ℕ × ℕ → ℕ := fun z => 2^z.1 * x^z.2
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change 2^i * x^j = 2^k * x^l at eq
    have strip {a b c d : ℕ} (e : 2^a * x^b = 2^c * x^d) : 2^a ∣ 2^c := by
      apply (odd.coprime_two_left.pow a d).dvd_of_dvd_mul_right
      rw [← e]
      exact dvd_mul_right _ _
    have e2 : i = k := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.dvd_antisymm (strip eq) (strip eq.symm))
    subst k
    have ex : j = l := Nat.pow_right_injective big (Nat.eq_of_mul_eq_mul_left (by positivity) eq)
    subst l
    rfl
  let grid := (Finset.range (u+1)) ×ˢ (Finset.range (v+1))
  let s := grid.image f
  have bound : ∀ n ∈ s, n < Q := by
    intro n hn
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hn
    simp only [grid, Finset.mem_product, Finset.mem_range] at hij
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ hij.1)) (Nat.pow_le_pow_right (by omega : 0 < x)
      (Nat.le_of_lt_succ hij.2))) h
  have roots : ∀ n ∈ s, n^g ≡ 1 [MOD Q] := by
    intro n hn
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hn
    change (2^i * x^j)^g ≡ 1 [MOD Q]
    rw [mul_pow, pow_right_comm 2 i g, pow_right_comm x j g]
    simpa using (h2.pow i).mul (hx.pow j)
  have ans := rc s bound roots
  simpa only [s, grid, Finset.card_image_of_injective _ inj, Finset.card_product,
    Finset.card_range] using ans

end MTest

theorem OMA.solution : OMA.R_oeis_a190213_R1.H1 := by
  intro q a g x u v hp ha hg gd odd big h2 hx h
  exact MTest.box (MTest.liftCount hp ha hg gd) odd big h2 hx h
