import Arche.Lessons.Next.N8Order.Crossed

/-! `set.order.eg-six-numbers`: six numbers that do not fit on a sheet of paper. -/

namespace Arche.Lessons.Next.N8Order.SixNumbers

open Rankings Scales Crossed

/-- The six numbers. -/
abbrev Six := ↥({2, 3, 5, 6, 10, 15} : Finset ℕ)

/-- The five numbers without the `5`. -/
abbrev Five := ↥({2, 3, 6, 10, 15} : Finset ℕ)

/-- Divisibility on a set of numbers. -/
abbrev Div {S : Finset ℕ} (x y : S) : Prop := x.1 ∣ y.1

lemma div_order (S : Finset ℕ) : IsPartialOrder S Div where
  refl _ := dvd_rfl
  trans _ _ _ := dvd_trans
  antisymm _ _ h1 h2 := Subtype.ext (Nat.dvd_antisymm h1 h2)

/-- `2, 3, 5`. -/
def a : Fin 3 → Six := ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]

/-- `15, 10, 6`. -/
def b : Fin 3 → Six := ![⟨15, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩]

lemma a_div_b : ∀ i j, Div (a i) (b j) ↔ i ≠ j := by decide

/-- The exponents of `2`, `3` and `5` are scales. -/
lemma exponents : AreScales (Div (S := {2, 3, 5, 6, 10, 15}))
    fun (i : Fin 3) (x : Six) => x.1.factorization (![2, 3, 5] i) := by
  have div30 : ∀ x : Six, x.1 ∣ 30 := by decide
  have primes : Nat.primeFactors 30 = {2, 3, 5} := by
    ext p
    rw [show 30 = 2 * (3 * 5) from rfl, Nat.primeFactors_mul (by simp) (by simp),
      Nat.primeFactors_mul (by simp) (by simp), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      Nat.prime_five.primeFactors]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  intro x y
  refine (dvd_iff_exponents (by simp) (div30 x) (div30 y)).trans ?_
  simp [primes, Fin.forall_fin_succ]

/-- A list as a ranking: `x` is equal to `y` or has an earlier place. -/
abbrev ByPlace {S : Finset ℕ} (l : List ℕ) (x y : S) : Prop := l.idxOf x.1 ≤ l.idxOf y.1

lemma byPlace_total {S : Finset ℕ} {l : List ℕ} (h : ∀ x ∈ S, x ∈ l) :
    IsLinearOrder S (ByPlace l) where
  refl _ := le_rfl
  trans _ _ _ := le_trans
  antisymm x _ h1 h2 := Subtype.ext ((List.idxOf_inj (h _ x.2)).mp (le_antisymm h1 h2))
  total _ _ := le_total _ _

/-- The two rankings of the five numbers. -/
def first : List ℕ := [2, 10, 3, 6, 15]
@[inherit_doc first] def second : List ℕ := [3, 15, 2, 6, 10]

lemma two_rankings : Determine (Div (S := {2, 3, 6, 10, 15})) ![ByPlace first, ByPlace second] where
  ranking := by
    rw [Fin.forall_fin_two]
    have h1 : ∀ x y : Five, Div x y → ByPlace first x y := by decide
    have h2 : ∀ x y : Five, Div x y → ByPlace second x y := by decide
    exact ⟨⟨byPlace_total (by decide), h1⟩, ⟨byPlace_total (by decide), h2⟩⟩
  iff := by
    have h : ∀ x y : Five, Div x y ↔ ByPlace first x y ∧ ByPlace second x y := by decide
    exact fun x y => (h x y).trans
      (Fin.forall_fin_two (p := fun i => ![ByPlace first, ByPlace second] i x y)).symm

/-- `set.order.eg-six-numbers`. -/
theorem six_numbers :
    -- each `a i` divides the two `b j` with `j ≠ i` and not `b i`; so at least three rankings are needed
    ((∀ i j, Div (a i) (b j) ↔ i ≠ j) ∧
      (∀ k (R : Fin k → Six → Six → Prop), Determine Div R → 3 ≤ k) ∧
      ¬ InPlane (Div (S := {2, 3, 5, 6, 10, 15}))) ∧
    -- three coordinates are enough: the exponents of `2`, `3` and `5`
    (AreScales (Div (S := {2, 3, 5, 6, 10, 15}))
        (fun (i : Fin 3) (x : Six) => x.1.factorization (![2, 3, 5] i)) ∧
      HasDimension (Div (S := {2, 3, 5, 6, 10, 15})) 3) ∧
    -- the two rankings determine the order of the five numbers
    Determine (Div (S := {2, 3, 6, 10, 15})) ![ByPlace first, ByPlace second] ∧
    -- `2` before `6` and `10`, and `3` before `6` and `15`: in both rankings, and these are the pairs in
    -- which one number divides the other
    (∀ x y : Five, x ≠ y → (Div x y ↔ (x.1, y.1) ∈ [(2, 6), (2, 10), (3, 6), (3, 15)])) ∧
    (∀ x y : Five, (x.1, y.1) ∈ [(2, 6), (2, 10), (3, 6), (3, 15)] →
      Before (ByPlace first) x y ∧ Before (ByPlace second) x y) ∧
    -- the other pairs are six, and the two rankings put them in opposite orders
    (Finset.univ.filter fun p : Five × Five => p.1.1 < p.2.1 ∧ ¬ Div p.1 p.2).card = 6 ∧
    (∀ x y : Five, ¬ Div x y → ¬ Div y x →
      (Before (ByPlace first) x y ↔ Before (ByPlace second) y x)) ∧
    -- the places in the two rankings are coordinates in the plane
    (∀ x y : Five, Div x y ↔
      ((first.idxOf x.1 : ℕ) : ℝ) ≤ first.idxOf y.1 ∧ ((second.idxOf x.1 : ℕ) : ℝ) ≤ second.idxOf y.1) ∧
    InPlane (Div (S := {2, 3, 6, 10, 15})) ∧
    -- in a ranking of the six numbers `10` may come before `3`, or `15` before `2`, but not both
    (∃ r, IsRanking Div r ∧ Before r (⟨10, by decide⟩ : Six) ⟨3, by decide⟩) ∧
    (∃ r, IsRanking Div r ∧ Before r (⟨15, by decide⟩ : Six) ⟨2, by decide⟩) ∧
    ¬ ∃ r, IsRanking Div r ∧ Before r (⟨10, by decide⟩ : Six) ⟨3, by decide⟩ ∧
      Before r (⟨15, by decide⟩ : Six) ⟨2, by decide⟩ := by
  have three : ∀ k (R : Fin k → Six → Six → Prop), Determine Div R → 3 ≤ k := fun k R hR => by
    simpa using card_le a_div_b hR
  have places : ∀ x y : Five, Div x y ↔
      ((first.idxOf x.1 : ℕ) : ℝ) ≤ first.idxOf y.1 ∧
        ((second.idxOf x.1 : ℕ) : ℝ) ≤ second.idxOf y.1 := fun x y => by
    rw [Nat.cast_le, Nat.cast_le, two_rankings.iff, Fin.forall_fin_two]
    rfl
  refine ⟨⟨a_div_b, three, fun h => ?_⟩, ⟨exponents, ?_⟩, two_rankings, by decide, ?_, by decide, ?_,
    places, ⟨fun x => (first.idxOf x.1, second.idxOf x.1), places⟩, ?_, ?_, ?_⟩
  · -- two coordinates would give two rankings
    obtain ⟨R, hR⟩ := two_rankings_of_plane (div_order _) h
    exact absurd (three 2 R hR) (by decide)
  · exact dimension_eq (div_order _) (by decide) (by simp) exponents a_div_b
  · unfold Before; decide
  · unfold Before; decide
  · exact exists_ranking_before (div_order _) (by decide)
  · exact exists_ranking_before (div_order _) (by decide)
  · -- the circle `2, 10, 3, 15, 2`
    rintro ⟨r, hr, h1, h2⟩
    have := hr.total
    have h3 : r (⟨2, by decide⟩ : Six) ⟨10, by decide⟩ := hr.contains _ _ (by decide)
    have h4 : r (⟨3, by decide⟩ : Six) ⟨15, by decide⟩ := hr.contains _ _ (by decide)
    exact h2.2 (antisymm_of r h2.1 (trans_of r h3 (trans_of r h1.1 h4)))

end Arche.Lessons.Next.N8Order.SixNumbers
