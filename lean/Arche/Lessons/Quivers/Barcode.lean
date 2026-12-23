import Arche.Lessons.Quivers.Reduction

/-! Bar codes: the summands of the homology of a growing complex are read off from a reduced
boundary matrix. -/

namespace Arche.Lessons.Quivers.Barcode

open Finset Rep Homology Reduction Ranks IntervalOrder

universe u
variable {K : Type u} [Field K] {W : Type} [LinearOrder W] {N : ℕ}

/-- The bars of a matrix `R`: the pairs `(i, j)` where the last nonzero entry of the column `j` is
in the row `i`, and the zero columns `i` that do not occur as such a row. -/
abbrev Bar (R : Matrix (Fin N) (Fin N) K) : Type :=
  {p : Fin N × Fin N // IsLow R p.1 p.2} ⊕ {i : Fin N // (∀ l, R l i = 0) ∧ ∀ j, ¬ IsLow R i j}

noncomputable instance (R : Matrix (Fin N) (Fin N) K) : Fintype (Bar R) := by
  classical exact inferInstance

/-- The first stage of a bar: the row `i`. -/
def birth (R : Matrix (Fin N) (Fin N) K) : Bar R → Fin N
  | .inl p => p.1.1
  | .inr i => i.1

/-- The last stage of a bar: `j - 1` for the pair `(i, j)`, and the last one for the others. -/
def last (R : Matrix (Fin N) (Fin N) K) : Bar R → Fin N
  | .inl p => ⟨p.1.2 - 1, by have := p.1.2.2; omega⟩
  | .inr i => ⟨N - 1, by have := i.1.2; omega⟩

lemma birth_inj {R : Matrix (Fin N) (Fin N) K} (hr : Reduced R) : Function.Injective (birth R) := by
  rintro (⟨⟨i, j⟩, h⟩ | ⟨i, h⟩) (⟨⟨i', j'⟩, h'⟩ | ⟨i', h'⟩) e
  · have e : i = i' := e
    subst e
    have : j = j' := hr _ _ _ h h'
    subst this; rfl
  · have e : i = i' := e
    subst e; exact absurd h (h'.2 j)
  · have e : i = i' := e
    subst e; exact absurd h' (h.2 j')
  · have e : i = i' := e
    subst e; rfl

/-- `ring.quivers.barcode.proof`, step 3: the chain complexes of the stages are a direct sum of
parts with one or two basis vectors, and each part gives one bar or none. -/
theorem homology_iso {σ : Fin N → Finset W} (hσ : Filtration σ) {R : Matrix (Fin N) (Fin N) K}
    (hR : Reach (bdMatrix K σ) R) (hr : Reduced R) :
    (homRep K (stage σ) (stage_mono σ)).Iso
      (dsum fun x : Bar R => interval (up N) (birth R x) (last R x)) := by
  classical
  obtain ⟨u, hu, hb⟩ := exists_chains hσ hR
  obtain ⟨w, hw, hw1, hw2, hw3⟩ := exists_basis hσ hr hu hb
  have low_lt {i j : Fin N} (h : IsLow R i j) : i < j := low_lt hσ hr hu hb h
  have zero {i j : Fin N} (h : IsLow R i j) : ∀ l, R l i = 0 := col_low_zero hσ hr hu hb h
  let Live (x : Bar R) (k : Fin N) : Prop := birth R x ≤ k ∧ k ≤ last R x
  -- the cycles among the new basis vectors
  have cyc {i k : Fin N} (hi : ∀ l, R l i = 0) (hik : i ≤ k) : w i ∈ Z K (stage σ k) :=
    ⟨Ch_mono (stage_mono σ _ _ hik) (hw i).1, hw2 i hi⟩
  have birth_zero (x : Bar R) : ∀ l, R l (birth R x) = 0 := by
    rcases x with ⟨p, h⟩ | ⟨i, h⟩
    exacts [zero h, h.1]
  -- the class of a member of a pair `(i, j)` vanishes from the stage `j` on
  have dies {i j k : Fin N} (h : IsLow R i j) (hjk : j ≤ k) :
      cl (Z K (stage σ k)) (B K (stage σ k)) (w i) = 0 := by
    rw [cl_eq_zero (cyc (zero h) ((low_lt h).le.trans hjk)), hw1 i j h]
    exact ⟨u j, Ch_mono (stage_mono σ _ _ hjk) (hu j).1, rfl⟩
  -- the boundary map in the new basis
  have hbd (d : Fin N → K) : bd K (∑ i, d i • w i) =
      ∑ l, (∑ i, if IsLow R l i then d i else 0) • w l := by
    have h1 (i : Fin N) : bd K (w i) = ∑ l, (if IsLow R l i then (1 : K) else 0) • w l := by
      by_cases h : ∀ l, R l i = 0
      · rw [hw2 i h, eq_comm]
        exact sum_eq_zero fun l _ => by rw [ite_eq_right fun h' => h'.1 (h l), zero_smul]
      · push Not at h
        obtain ⟨l, hl⟩ := h
        obtain ⟨m, -, hm⟩ := exists_low hl
        rw [hw3 m i hm, sum_eq_single m]
        · rw [ite_eq_left hm, one_smul]
        · intro l' _ hl'
          rw [ite_eq_right, zero_smul]
          intro h'
          rcases lt_or_gt_of_ne hl' with h2 | h2
          · exact hm.1 (h'.2 m h2)
          · exact h'.1 (hm.2 l' h2)
        · simp
    simp only [map_sum, map_smul, h1, smul_sum, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by split_ifs <;> simp
  refine Adapted.iso_dsum (v := fun x k => if Live x k then
    cl (Z K (stage σ k)) (B K (stage σ k)) (w (birth R x)) else 0) ⟨?_, ?_, ?_, ?_⟩
  · intro x k hx
    exact ite_eq_right hx
  · -- a combination of living classes that is a boundary has the coefficients `0`
    intro k _ c hc x₀ hx₀
    let c' (x : Bar R) : K := if Live x k then c x else 0
    have hc' : ∑ x, c' x • cl (Z K (stage σ k)) (B K (stage σ k)) (w (birth R x)) = 0 := by
      rw [← hc]
      exact sum_congr rfl fun x _ => by simp only [c']; split_ifs <;> simp
    obtain ⟨hz, h1⟩ := cl_sum (B := B K (stage σ k)) univ c' (fun x => w (birth R x))
      (Z := Z K (stage σ k)) fun x _ h0 => cyc (birth_zero x) (by
        have : Live x k := by by_contra h; exact h0 (ite_eq_right h)
        exact this.1)
    rw [hc', cl_eq_zero hz] at h1
    obtain ⟨y, hy, e⟩ := h1
    obtain ⟨d, hd, rfl⟩ := lead_span hw k hy
    have h2 : ∑ x, c' x • w (birth R x) =
        ∑ l, (∑ x, if birth R x = l then c' x else 0) • w l := by
      simp only [sum_smul]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by simp [ite_smul]
    rw [hbd, h2, ← sub_eq_zero, ← sum_sub_distrib] at e
    simp only [← sub_smul] at e
    have h3 := lead_indep hσ hw _ e (birth R x₀)
    have h4 : ∑ i, (if IsLow R (birth R x₀) i then d i else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases h : IsLow R (birth R x₀) i
      · rw [ite_eq_left h]
        refine hd i ?_
        rcases x₀ with ⟨⟨i₀, j₀⟩, h'⟩ | ⟨i₀, h'⟩
        · have : i = j₀ := hr _ _ _ h h'
          subst this
          have h5 : (k : ℕ) ≤ (i : ℕ) - 1 := hx₀.2
          have h6 : (i₀ : ℕ) < i := low_lt h
          rw [Fin.lt_def]; omega
        · exact absurd h (h'.2 i)
      · exact ite_eq_right h
    have h5 : ∑ x, (if birth R x = birth R x₀ then c' x else 0) = c x₀ := by
      rw [sum_eq_single x₀]
      · simp only [c', ite_true]; exact ite_eq_left hx₀
      · intro x _ hx
        exact ite_eq_right fun h => hx (birth_inj hr h)
      · simp
    rw [h4, h5, zero_sub, neg_eq_zero] at h3
    exact h3
  · -- the classes of the living bars span the homology
    intro k _ y
    obtain ⟨z, hz, rfl⟩ := exists_cl y
    obtain ⟨d, hd, rfl⟩ := lead_span hw k hz.1
    have h1 : bd K (∑ i, d i • w i) = 0 := hz.2
    rw [hbd] at h1
    have hd' {l i : Fin N} (h : IsLow R l i) : d i = 0 := by
      have := lead_indep hσ hw _ h1 l
      rw [sum_eq_single i, ite_eq_left h] at this
      · exact this
      · intro i' _ hi'
        exact ite_eq_right fun h' => hi' (hr _ _ _ h' h)
      · simp
    have hd2 {i : Fin N} (h0 : d i ≠ 0) : (∀ l, R l i = 0) ∧ i ≤ k := by
      constructor
      · intro l
        by_contra h
        obtain ⟨m, -, hm⟩ := exists_low h
        exact h0 (hd' hm)
      · by_contra h; exact h0 (hd i (not_le.1 h))
    refine ⟨fun x => d (birth R x), ?_⟩
    rw [(cl_sum univ d w fun i _ h0 => cyc (hd2 h0).1 (hd2 h0).2).2]
    have h2 (i : Fin N) : d i • cl (Z K (stage σ k)) (B K (stage σ k)) (w i) =
        ∑ x, if birth R x = i then d i • (if Live x k then
          cl (Z K (stage σ k)) (B K (stage σ k)) (w (birth R x)) else 0) else 0 := by
      by_cases h0 : d i = 0
      · simp [h0]
      obtain ⟨h3, h4⟩ := hd2 h0
      have hk := k.2
      -- there is a bar for `i`, and it lives at `k` or the class of `w i` is `0`
      have h5 : ∃ x, birth R x = i ∧
          (Live x k ∨ cl (Z K (stage σ k)) (B K (stage σ k)) (w i) = 0) := by
        by_cases h : ∃ j, IsLow R i j
        · obtain ⟨j, hj⟩ := h
          refine ⟨.inl ⟨(i, j), hj⟩, rfl, ?_⟩
          by_cases h6 : j ≤ k
          · exact .inr (dies hj h6)
          · rw [Fin.le_def] at h6
            exact .inl ⟨h4, by change (k : ℕ) ≤ (j : ℕ) - 1; omega⟩
        · push Not at h
          exact ⟨.inr ⟨i, h3, h⟩, rfl, .inl ⟨h4, by change (k : ℕ) ≤ N - 1; omega⟩⟩
      obtain ⟨x, rfl, hx⟩ := h5
      rw [sum_eq_single x]
      · rw [ite_eq_left rfl]
        by_cases hl : Live x k
        · rw [ite_eq_left hl]
        · rw [ite_eq_right hl, hx.resolve_left hl]
      · intro x' _ hx'
        exact ite_eq_right fun e => hx' (birth_inj hr e)
      · simp
    rw [sum_congr rfl fun i _ => h2 i, sum_comm]
    exact sum_congr rfl fun x _ => by simp
  · -- the maps of the stages send a class to the class of the same chain
    intro a _ _ x hx
    have hst : stage σ ((up N).src a) ⊆ stage σ ((up N).tgt a) :=
      stage_mono σ _ _ (Nat.le_succ a)
    refine (congrArg (Hmap hst) (ite_eq_left hx)).trans
      ((Hqmap_cl _ _ (cyc (birth_zero x) hx.1)).trans ?_)
    by_cases ht : Live x ((up N).tgt a)
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      have h1 : (birth R x : ℕ) ≤ a := hx.1
      have h2 : (a : ℕ) ≤ last R x := hx.2
      have h3 : ¬ ((birth R x : ℕ) ≤ a + 1 ∧ (a : ℕ) + 1 ≤ last R x) := ht
      have ha := a.2
      rcases x with ⟨⟨i, j⟩, h⟩ | ⟨i, h⟩
      · refine dies h ?_
        have h4 : (last R (.inl ⟨(i, j), h⟩) : ℕ) = j - 1 := rfl
        change (j : ℕ) ≤ a + 1
        omega
      · have h4 : (last R (.inr ⟨i, h⟩) : ℕ) = N - 1 := rfl
        omega

/-- Certifies `ring.quivers.barcode.proof`.

(a) For `V 1 → ⋯ → V n` the number of the summands `[i, j]` in any decomposition is
`r(i, j) - r(i-1, j) - r(i, j+1) + r(i-1, j+1)`.

(b) Column operations lead from the boundary matrix to a reduced matrix. For every reduced matrix
that is reached, `i < j` if the last nonzero entry of the column `j` is in the row `i`, and the
homology of the stages is the direct sum of the intervals `[i, j - 1]` for these pairs and `[i, N]`
for the zero columns `i` that do not occur as such a row. -/
theorem barcode :
    (∀ (n : ℕ) (V : Rep K (up n)) (r : ℕ) (lo hi : Fin r → Fin n),
      V.Iso (dsum fun x => interval (up n) (lo x) (hi x)) → (∀ x, lo x ≤ hi x) →
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n →
        ((univ.filter fun x => (lo x : ℕ) + 1 = i ∧ (hi x : ℕ) + 1 = j).card : ℤ) =
          rk V i j - rk V (i - 1) j - rk V i (j + 1) + rk V (i - 1) (j + 1)) ∧
    ∀ (N : ℕ) (σ : Fin N → Finset W), Filtration σ →
      (∃ R, Reach (bdMatrix K σ) R ∧ Reduced R) ∧
      ∀ R, Reach (bdMatrix K σ) R → Reduced R →
        (∀ i j, IsLow R i j → i < j) ∧
        (homRep K (stage σ) (stage_mono σ)).Iso
          (dsum fun x : Bar R => interval (up N) (birth R x) (last R x)) := by
  refine ⟨fun n V r lo hi hV hlo i j h1 h2 _ => number_of_bars V lo hi hV hlo i j h1 h2,
    fun N σ hσ => ⟨exists_reduced _, fun R hR hr => ⟨?_, homology_iso hσ hR hr⟩⟩⟩
  obtain ⟨u, hu, hb⟩ := exists_chains hσ hR
  exact fun i j h => low_lt hσ hr hu hb h

end Arche.Lessons.Quivers.Barcode
