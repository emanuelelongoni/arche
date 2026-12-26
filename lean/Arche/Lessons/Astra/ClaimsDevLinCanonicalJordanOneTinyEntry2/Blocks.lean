import Arche.Lessons.Operator.Jordan

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Blocks
open Module LinearMap Polynomial Arche.Lessons.Operator.Chains Arche.Lessons.Operator.Jordan
open scoped Classical
noncomputable section

abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ
abbrev V := Fin 6 → ℂ

def shift (A : Mat) (a : ℂ) := A - a • (1 : Mat)

lemma ranks (A : Mat) (a : ℂ) (k : ℕ) :
    finrank ℂ (range (D (A.mulVecLin) a ^ k)) = ((shift A a) ^ k).rank := by
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_pow, shift,
    ← Matrix.toLin'_apply' (A - a • 1), map_sub, map_smul, Matrix.toLin'_apply' A,
    Matrix.toLin'_apply', Matrix.mulVecLin_one]
  rfl

variable {I : Type} [Fintype I]

def tick (z : I → ℂ) (m : I → ℕ) (a : ℂ) (k : ℕ) (i : I) : ℕ :=
  if z i = a ∧ k ≤ m i then 1 else 0

def Answer (z : I → ℂ) (m : I → ℕ) : Prop :=
  Fintype.card I = 3 ∧ IsGreatest (Set.range m) 3 ∧
  (∀ i, z i = 2 ∧ (m i = 1 ∨ m i = 3) ∨ z i = 5 ∧ m i = 2) ∧
  (∑ i, tick z m 2 1 i) = 2 ∧ (∑ i, tick z m 2 2 i) = 1 ∧
  (∑ i, tick z m 2 3 i) = 1 ∧ (∑ i, tick z m 5 1 i) = 1

lemma solve (z : I → ℂ) (m : I → ℕ) (pos : ∀ i, 0 < m i)
    (all : ∑ i, m i = 6)
    (other : (∑ i, (m i - if z i = 5 then 6 else 0)) = 4)
    (a : (∑ i, tick z m 2 1 i) = 2) (b : (∑ i, tick z m 2 2 i) = 1)
    (c : (∑ i, tick z m 2 3 i) = 1) (d : (∑ i, tick z m 5 1 i) = 1) :
    Answer z m := by
  have bound (i : I) : m i ≤ 6 :=
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans all.le
  let f (i : I) := tick z m 2 1 i + tick z m 2 2 i + tick z m 2 3 i
  let g (i : I) := m i - if z i = 5 then 6 else 0
  have fg : ∀ i ∈ Finset.univ, f i ≤ g i := by
    intro i _
    by_cases h : z i = 2
    · simp [f, g, tick, h]
      split_ifs <;> omega
    · simp [f, tick, h]
  have eq (i : I) : f i = g i := by
    apply (Finset.sum_eq_sum_iff_of_le fg).mp _ i (Finset.mem_univ i)
    simp only [f, g, Finset.sum_add_distrib, a, b, c, other]
  have five : ∃ j, ∀ i, z i = 5 ↔ i = j := by
    simp only [tick, Finset.sum_boole, Nat.cast_id] at d
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp d
    exact ⟨j, fun i => by simpa [show 1 ≤ m i from pos i] using
      (show i ∈ Finset.univ.filter (fun i => z i = 5 ∧ 1 ≤ m i) ↔ i ∈ ({j} : Finset I) by rw [hj])⟩
  obtain ⟨j, hj⟩ := five
  have mj : m j = 2 := by
    have parts : (∑ i, (g i + if i = j then m i else 0)) = 6 := by
      rw [← all]
      apply Finset.sum_congr rfl
      intro i _
      have := bound i
      simp only [g, hj i]
      split <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at parts
    change ∑ i, g i = 4 at other
    omega
  have bc (i : I) : tick z m 2 3 i = tick z m 2 2 i := by
    refine (Finset.sum_eq_sum_iff_of_le (f := tick z m 2 3) (g := tick z m 2 2)
      (s := Finset.univ) ?_).mp (c.trans b.symm) i (Finset.mem_univ _)
    intro k _
    unfold tick
    split_ifs <;> grind
  have sizes (i : I) : z i = 2 ∧ (m i = 1 ∨ m i = 3) ∨ z i = 5 ∧ m i = 2 := by
    by_cases hi : z i = 5
    · exact .inr ⟨hi, (hj i).mp hi ▸ mj⟩
    have e := eq i
    have p := pos i
    have r := bc i
    simp only [f, g, hi, ite_false, Nat.sub_zero, tick] at e r
    left
    by_cases hz : z i = 2
    · refine ⟨hz, ?_⟩
      simp only [hz, true_and] at e r
      split_ifs at * <;> omega
    · simp [hz] at e
      omega
  have card : Fintype.card I = 3 := by
    have tot : (∑ i, (tick z m 2 1 i + tick z m 5 1 i)) = ∑ _i : I, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases sizes i with h | h <;> norm_num [tick, h.1, show 1 ≤ m i from pos i]
    simpa [Finset.sum_add_distrib, a, d] using tot.symm
  refine ⟨card, ⟨?_, ?_⟩, sizes, a, b, c, d⟩
  · by_contra hn
    have no (i : I) : m i ≠ 3 := fun e => hn ⟨i, e⟩
    have zero : ∑ i, tick z m 2 3 i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have := no i
      have := sizes i
      have lt : m i < 3 := by grind
      simp [tick, not_le.mpr lt]
    omega
  · rintro _ ⟨i, rfl⟩
    have := sizes i
    grind

/-- The basis consists of the chains of the indicated lengths and eigenvalues. -/
def Decomposition (A : Mat) (z : I → ℂ) (m : I → ℕ) : Prop :=
  (∀ i, 0 < m i) ∧ ∃ (v : I → V) (b : Basis (Idx m) ℂ V),
    (∀ i, (D A.mulVecLin (z i) ^ m i) (v i) = 0) ∧
    ∀ i j, b ⟨i,j⟩ = (D A.mulVecLin (z i) ^ j.val) (v i)

theorem count_blocks (A : Mat)
    (hp : A.charpoly = (X - C 2) ^ 4 * (X - C 5) ^ 2)
    (h1 : (shift A 2).rank = 4) (h2 : ((shift A 2) ^ 2).rank = 3)
    (h3 : ((shift A 2) ^ 3).rank = 2) (h5 : (shift A 5).rank = 5) :
    (∃ (J : Type) (_ : Fintype J) (z : J → ℂ) (m : J → ℕ), Decomposition A z m) ∧
    ∀ {J : Type} [Fintype J] (z : J → ℂ) (m : J → ℕ), Decomposition A z m → Answer z m := by
  constructor
  · obtain ⟨J, fj, z, m, v, pos, stop, b, hb⟩ :=
      blocks A.mulVecLin (IsAlgClosed.splits _)
    exact ⟨J, fj, z, m, pos, v, b, stop, fun i j => (hb i j).1⟩
  rintro J fj z m ⟨pos, v, basis, stop, hb⟩
  have dimension : finrank ℂ V = 6 := by simp [V]
  have zero (a : ℂ) : finrank ℂ (range (D A.mulVecLin a ^ 0)) = 6 := by
    rw [pow_zero, show range (1 : End ℂ V) = ⊤ from range_eq_top.mpr (fun x => ⟨x, rfl⟩)]
    simp
  have five : finrank ℂ (ker (D A.mulVecLin 5 ^ 6)) = 2 := by
    have e := LinearMap.finrank_maxGenEigenspace_eq A.mulVecLin 5
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, dimension,
      Module.End.genEigenspace_nat, Matrix.charpoly_mulVecLin, hp,
      rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero _ (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot.def])] at e
    exact e
  have full : finrank ℂ (range (D A.mulVecLin 5 ^ 6)) = 4 := by
    have e := LinearMap.finrank_range_add_finrank_ker (D A.mulVecLin 5 ^ 6)
    rw [five, dimension] at e
    omega
  have counts (a : ℂ) (k : ℕ) := blockCount A.mulVecLin z m v stop basis hb a k
  apply solve z m pos
  · have e := blockRanks A.mulVecLin z m v stop basis hb 2 0
    rw [zero] at e
    simpa using e.symm
  · exact (blockRanks A.mulVecLin z m v stop basis hb 5 6).symm.trans full
  · simpa only [tick, zero, Nat.zero_add, ranks A 2 1, pow_one, h1] using counts 2 0
  · simpa only [tick, ranks, pow_one, h1, h2, Nat.reduceAdd] using counts 2 1
  · simpa only [tick, ranks, h2, h3, Nat.reduceAdd] using counts 2 2
  · simpa only [tick, zero, Nat.zero_add, ranks A 5 1, pow_one, h5] using counts 5 0

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Blocks
