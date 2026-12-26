import Arche.Lessons.Next.LinCanonical.Square

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Pairing

open Module Arche.Lessons.Operator.Chains Arche.Lessons.Next.LinCanonical.Square

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- At every positive threshold, count the chains reaching it. These counts
determine each positive multiplicity by subtraction. Zero lengths are invisible. -/
def lengthsOf {I : Type*} [Fintype I] (T : End K V) (m : I → ℕ) : Prop :=
  ∀ j, 1 ≤ j → fall T j = count m j

lemma pair_sizes (a b : ℕ) : b ≤ a ∧ a ≤ b + 1 ↔
    a = (a + b + 1) / 2 ∧ b = (a + b) / 2 := by omega

def halves {I : Type*} (m : I → ℕ) (p : I × Bool) : ℕ :=
  if p.2 then (m p.1 + 1) / 2 else m p.1 / 2

lemma splitChains {I : Type*} [Fintype I] (S : End K V) (m : I → ℕ)
    (h : lengthsOf S m) : lengthsOf (S ^ 2) (halves m) := by
  intro j hj
  rw [fall_sq S hj, h _ (by omega), h _ (by omega), count, count, count,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, halves, ↓reduceIte, Bool.false_eq_true]
  split_ifs <;> omega

omit [FiniteDimensional K V] in
lemma ofBasis {I : Type*} [Fintype I] (S : End K V) (m : I → ℕ)
    (v : I → V) (hv : ∀ i, (S ^ m i) (v i) = 0)
    (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (S ^ j.val) (v i)) :
    lengthsOf S m := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (lengths S m v hv b hb k).1.symm

/-- Each pair is indexed by its total m. Its longer and shorter members
are forced to be ⌈m/2⌉ and ⌊m/2⌋ when their difference is at most one. -/
theorem m2 (T : End K V) (hn : IsNilpotent T) :
    (∀ m : ℕ, lengthsOf T (fun _ : Unit => m) →
      lengthsOf (T ^ 2) (halves (fun _ : Unit => m))) ∧
    ((∃ S : End K V, T = S ^ 2) ↔
      ∃ (I : Type) (_ : Fintype I) (m : I → ℕ), (∀ i, 0 < m i) ∧
        lengthsOf T (halves m)) := by
  refine ⟨fun _ h => splitChains T _ h, ?_, ?_⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨n, hn⟩ := hn
    have hs : IsNilpotent S := ⟨2 * n, by rw [pow_mul, hn]⟩
    obtain ⟨I, f, m, v, hp, hv, b, hb⟩ := throughImage S hs
    exact ⟨I, f, m, hp, splitChains S m (ofBasis S m v hv b hb)⟩
  · rintro ⟨I, f, m, hp, h⟩
    have hd : ∑ i, m i = finrank K V := by
      obtain ⟨n, hn⟩ := hn
      let N := n + ∑ i, m i
      have hz : rk T N = 0 := by
        rw [rk, pow_eq_zero_of_le (show n ≤ N by unfold N; omega) hn,
          LinearMap.range_zero, finrank_bot]
      have ht := fall_sum T N
      rw [hz, add_zero, Finset.sum_congr rfl (fun j _ => h (j+1) (by omega))] at ht
      simp only [count, Fintype.sum_prod_type] at ht
      rw [Finset.sum_comm] at ht
      rw [← ht]
      apply Finset.sum_congr rfl
      intro i _
      have hi : m i ≤ N := le_trans (Finset.single_le_sum (f := m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)
      have one (a : ℕ) (ha : a ≤ N) :
          (∑ j ∈ Finset.range N, if j+1 ≤ a then 1 else 0) = a := by
        rw [← Finset.sum_filter, show (Finset.range N).filter (fun j => j+1 ≤ a) =
          Finset.range a by ext j; simp; omega]
        simp
      simp only [Fintype.sum_bool, halves, ↓reduceIte, Bool.false_eq_true,
        Finset.sum_add_distrib]
      rw [one _ (by omega), one _ (by omega)]
      omega
    obtain ⟨R, v, b, hv, hb⟩ := exists_rows (K := K) (V := V) m hp hd
    have hr := splitChains R m (ofBasis R m v hv b hb)
    have ranks := rk_of_fall (T := R ^ 2) (N := T) rfl
      (fun j hj => (hr j hj).trans (h j hj).symm)
    have hn' : IsNilpotent (R ^ 2) := by
      obtain ⟨n, he⟩ := hn
      refine ⟨n, LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
      change rk (R ^ 2) n = 0
      rw [ranks, rk, he, LinearMap.range_zero, finrank_bot]
    obtain ⟨P, hP⟩ := similar_of_ranks hn' hn ranks
    exact ⟨_, root_of_similar P hP rfl⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Pairing
