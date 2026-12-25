import Arche.Lessons.First.W7Extensions.AlgebraicMatrices

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "Two proofs of one theorem". The products `a ^ i * b ^ j` may be dependent.
-/

open Polynomial Matrix
open Arche.Lessons.First.W7Extensions

/-- The second proof, for coefficients in any commutative ring `S` with a map to the field `L`. -/
theorem second_proof {S L : Type*} [CommRing S] [Nontrivial S] [Field L] [Algebra S L] {m n : ℕ}
    (m1 : 1 ≤ m) (n1 : 1 ≤ n) {f g : S[X]} (hf : f.Monic) (hg : g.Monic) (hm : f.natDegree = m)
    (hn : g.natDegree = n) {a b : L} (ha : aeval a f = 0) (hb : aeval b g = 0) :
    ∃ (R : Matrix (Fin m × Fin n) (Fin m × Fin n) S) (v : Fin m × Fin n → L),
      (∀ p, v p = a ^ p.1.val * b ^ p.2.val) ∧ v ≠ 0 ∧
      (a + b) • v = R.map (algebraMap S L) *ᵥ v ∧
      ((a + b) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) L) - R.map (algebraMap S L)).det = 0 ∧
      R.charpoly.Monic ∧ R.charpoly.natDegree = m * n ∧ aeval (a + b) R.charpoly = 0 := by
  obtain ⟨hP, hQ⟩ := AlgebraicMatrices.step1 hf hg hm hn ha hb
  let R := AlgebraicMatrices.P m n f + AlgebraicMatrices.Q m n g
  let v := AlgebraicMatrices.column m n a b
  have one : v (⟨0, m1⟩, ⟨0, n1⟩) = 1 := by simp [v, AlgebraicMatrices.column]
  have v0 : v ≠ 0 := fun h => by simp [h] at one
  have key : R.map (algebraMap S L) *ᵥ v = (a + b) • v := by
    rw [Matrix.map_add _ (map_add _), add_mulVec, hP, hQ, add_smul]
  refine ⟨R, v, fun _ => rfl, v0, key.symm, ?_, R.charpoly_monic,
    by simp [charpoly_natDegree_eq_dim], AlgebraicMatrices.eigenvalue R one key⟩
  -- the matrix sends the column `v ≠ 0` to 0
  refine exists_mulVec_eq_zero_iff.mp ⟨v, v0, ?_⟩
  rw [sub_mulVec, key, smul_mulVec, one_mulVec, sub_self]

/-- The claim `m5`. -/
theorem certificate {L : Type*} [Field L] (a b : L) (m n : ℕ) (m1 : 1 ≤ m) (n1 : 1 ≤ n) :
    -- coefficients in a subring `S` of `L`
    (∀ (S : Subring L) (f g : S[X]), f.Monic → g.Monic → f.natDegree = m → g.natDegree = n →
      aeval a f = 0 → aeval b g = 0 →
      ∃ (R : Matrix (Fin m × Fin n) (Fin m × Fin n) S) (v : Fin m × Fin n → L),
        -- the column of the products is not 0, and `(a + b) v = R v`
        (∀ p, v p = a ^ p.1.val * b ^ p.2.val) ∧ v ≠ 0 ∧
        (a + b) • v = R.map (fun x => (x : L)) *ᵥ v ∧
        ((a + b) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) L) -
          R.map (fun x => (x : L))).det = 0 ∧
        -- and this is a monic equation of degree `mn`
        R.charpoly.Monic ∧ R.charpoly.natDegree = m * n ∧ aeval (a + b) R.charpoly = 0) ∧
    -- in particular for integers as coefficients
    ∀ f g : ℤ[X], f.Monic → g.Monic → f.natDegree = m → g.natDegree = n →
      aeval a f = 0 → aeval b g = 0 →
      ∃ (R : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ) (v : Fin m × Fin n → L),
        (∀ p, v p = a ^ p.1.val * b ^ p.2.val) ∧ v ≠ 0 ∧
        (a + b) • v = R.map (fun x => (x : L)) *ᵥ v ∧
        ((a + b) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) L) -
          R.map (fun x => (x : L))).det = 0 ∧
        R.charpoly.Monic ∧ R.charpoly.natDegree = m * n ∧ aeval (a + b) R.charpoly = 0 :=
  ⟨fun _ _ _ hf hg hm hn ha hb => second_proof m1 n1 hf hg hm hn ha hb,
    fun _ _ hf hg hm hn ha hb => second_proof m1 n1 hf hg hm hn ha hb⟩

end Arche.Developments.SumOfTwoRoots.Claim5
