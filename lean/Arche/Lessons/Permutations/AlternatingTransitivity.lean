import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

/-! How transitive the alternating group is. The points `1, …, n` are the elements of `Fin n`, so the
point called `1` in the prose is `0` here, `2` is `1`, and `n` is `n - 1`. -/

namespace Arche.Lessons.Permutations.AlternatingTransitivity

open Equiv Equiv.Perm Finset

/-- `grp.permutations.k-transitive`, for a subgroup of the symmetric group on `n` points. -/
def KTransitive {n : ℕ} (H : Subgroup (Perm (Fin n))) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ ∀ i j : Fin k → Fin n, Function.Injective i → Function.Injective j →
    ∃ σ ∈ H, ∀ u, σ (i u) = j u

/-- A list of `n - 2` distinct points leaves exactly two points free. -/
theorem two_left {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2) → Fin n) (hi : Function.Injective i) :
    ∃ a b, a ≠ b ∧ (∀ u, i u ≠ a) ∧ ∀ u, i u ≠ b := by
  have size : (univ.image i)ᶜ.card = 2 := by
    rw [card_compl, card_image_of_injective _ hi, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨a, b, ab, h⟩ := card_eq_two.mp size
  have free (c : Fin n) (hc : c ∈ (univ.image i)ᶜ) (u : Fin (n - 2)) : i u ≠ c := fun e =>
    mem_compl.mp hc (mem_image.mpr ⟨u, mem_univ u, e⟩)
  exact ⟨a, b, ab, free a (by simp [h]), free b (by simp [h])⟩

/-- The list followed by its two free points names every point exactly once. -/
theorem names_all {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2) → Fin n) (hi : Function.Injective i)
    (a b : Fin n) (ab : a ≠ b) (ha : ∀ u, i u ≠ a) (hb : ∀ u, i u ≠ b) :
    Function.Bijective (Sum.elim i fun t : Bool => if t then a else b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · refine hi.sumElim ?_ ?_
    · intro s t h
      cases s <;> cases t <;> simp_all [ab.symm]
    · intro u t
      cases t
      · simpa using hb u
      · simpa using ha u
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega

/-- Part 1: correct the parity with the two targets that are left over. -/
theorem carries_lists {n : ℕ} (hn : 3 ≤ n) (i j : Fin (n - 2) → Fin n)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ σ ∈ alternatingGroup (Fin n), ∀ u, σ (i u) = j u := by
  obtain ⟨a, b, ab, ha, hb⟩ := two_left (by omega) i hi
  obtain ⟨c, d, cd, hc, hd⟩ := two_left (by omega) j hj
  -- Step 1: the permutation i_u ↦ j_u, a ↦ c, b ↦ d.
  have extend : ∃ π : Perm (Fin n), (∀ u, π (i u) = j u) ∧ π a = c ∧ π b = d := by
    let e := ofBijective _ (names_all (by omega) i hi a b ab ha hb)
    let f := ofBijective _ (names_all (by omega) j hj c d cd hc hd)
    have value (x) : (e.symm.trans f) (e x) = f x := by simp
    exact ⟨e.symm.trans f, fun u => value (Sum.inl u), value (Sum.inr true),
      value (Sum.inr false)⟩
  obtain ⟨π, hπ, -, -⟩ := extend
  -- Step 2: (c d)π still carries the list, and has the other sign.
  have carries (u) : (swap c d * π) (i u) = j u := by
    rw [mul_apply, hπ, swap_apply_of_ne_of_ne (hc u) (hd u)]
  have changes : sign (swap c d * π) = -sign π := by
    rw [map_mul, sign_swap cd, neg_one_mul]
  rcases Int.units_eq_one_or (sign π) with even | odd
  · exact ⟨π, mem_alternatingGroup.mpr even, hπ⟩
  · exact ⟨swap c d * π, mem_alternatingGroup.mpr (by rw [changes, odd, neg_neg]), carries⟩

/-- Parts 2 and 3: a permutation that carries `1, 2, 3, …, n-1` to `2, 1, 3, …, n-1` is `(1 2)`. -/
theorem forced {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin n))
    (h0 : ρ ⟨0, by omega⟩ = ⟨1, by omega⟩) (h1 : ρ ⟨1, by omega⟩ = ⟨0, by omega⟩)
    (h : ∀ x : Fin n, 2 ≤ x.val → x.val < n - 1 → ρ x = x) :
    ρ = swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  -- The point n is the only one left over in both lists, so it is fixed.
  have last (x : Fin n) (hx : x.val = n - 1) : ρ x = x := by
    by_contra moved
    have below : (ρ x).val < n - 1 := by
      have : (ρ x).val ≠ x.val := fun e => moved (Fin.ext e)
      omega
    rcases (by omega : (ρ x).val = 0 ∨ (ρ x).val = 1 ∨ 2 ≤ (ρ x).val) with v | v | v
    · have := congrArg Fin.val (ρ.injective ((Fin.ext v : ρ x = ⟨0, by omega⟩).trans h1.symm))
      simp only at this
      omega
    · have := congrArg Fin.val (ρ.injective ((Fin.ext v : ρ x = ⟨1, by omega⟩).trans h0.symm))
      simp only at this
      omega
    · exact moved (ρ.injective (h _ v below))
  ext1 x
  by_cases x0 : x = ⟨0, by omega⟩
  · rw [x0, h0, swap_apply_left]
  by_cases x1 : x = ⟨1, by omega⟩
  · rw [x1, h1, swap_apply_right]
  rw [swap_apply_of_ne_of_ne x0 x1]
  have v0 : x.val ≠ 0 := fun e => x0 (Fin.ext e)
  have v1 : x.val ≠ 1 := fun e => x1 (Fin.ext e)
  by_cases hx : x.val < n - 1
  · exact h x (by omega) hx
  · exact last x (by omega)

/-- Part 2 as printed: no even permutation carries `1, 2, 3, …, n-1` to `2, 1, 3, …, n-1`. -/
theorem no_even {n : ℕ} (hn : 3 ≤ n) : ¬∃ ρ ∈ alternatingGroup (Fin n),
    ρ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ ρ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ x : Fin n, 2 ≤ x.val → x.val < n - 1 → ρ x = x := by
  rintro ⟨ρ, even, h0, h1, h⟩
  have odd : sign ρ = -1 := by
    rw [forced hn ρ h0 h1 h]
    exact sign_swap fun e => absurd (congrArg Fin.val e) (by simp)
  rw [mem_alternatingGroup.mp even] at odd
  exact absurd odd (by decide)

/-- Part 3 as printed: the longer list contains the shorter one. -/
theorem no_even_full {n : ℕ} (hn : 3 ≤ n) : ¬∃ ρ ∈ alternatingGroup (Fin n),
    ρ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ ρ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ x : Fin n, 2 ≤ x.val → ρ x = x := by
  rintro ⟨ρ, even, h0, h1, h⟩
  exact no_even hn ⟨ρ, even, h0, h1, fun x hx _ => h x hx⟩

/-- The two lists refute `k`-transitivity for `k = n - 1` and for `k = n`. -/
theorem not_transitive {n k : ℕ} (hn : 3 ≤ n) (hk : n - 1 ≤ k) :
    ¬KTransitive (alternatingGroup (Fin n)) k := by
  rintro ⟨-, kn, h⟩
  let i : Fin k → Fin n := Fin.castLE kn
  let j : Fin k → Fin n := fun u => swap ⟨0, by omega⟩ ⟨1, by omega⟩ (i u)
  have hi : Function.Injective i := Fin.castLE_injective kn
  obtain ⟨ρ, even, hρ⟩ := h i j hi ((Equiv.injective _).comp hi)
  refine no_even hn ⟨ρ, even, ?_, ?_, fun x x2 hx => ?_⟩
  · exact (hρ ⟨0, by omega⟩).trans (swap_apply_left _ _)
  · exact (hρ ⟨1, by omega⟩).trans (swap_apply_right _ _)
  · refine (hρ ⟨x.val, by omega⟩).trans (swap_apply_of_ne_of_ne ?_ ?_)
    · exact fun e => by have := congrArg Fin.val e; simp [i] at this; omega
    · exact fun e => by have := congrArg Fin.val e; simp [i] at this; omega

/-- `grp.permutations.alternating-exact-transitivity`, all three parts, and the answer to
`x.grp.permutations.alternating-transitivity`. -/
theorem exact_transitivity (n : ℕ) (hn : 3 ≤ n) :
    KTransitive (alternatingGroup (Fin n)) (n - 2) ∧
    (¬KTransitive (alternatingGroup (Fin n)) (n - 1) ∧
      ¬∃ ρ ∈ alternatingGroup (Fin n),
        ρ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ ρ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
          ∀ x : Fin n, 2 ≤ x.val → x.val < n - 1 → ρ x = x) ∧
    (¬KTransitive (alternatingGroup (Fin n)) n ∧
      ¬∃ ρ ∈ alternatingGroup (Fin n),
        ρ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ ρ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
          ∀ x : Fin n, 2 ≤ x.val → ρ x = x) :=
  ⟨⟨by omega, by omega, carries_lists hn⟩, ⟨not_transitive hn le_rfl, no_even hn⟩,
    not_transitive hn (by omega), no_even_full hn⟩

/-- `grp.permutations.alternating-moves-large-subsets`, by listing the points of both sets. -/
theorem moves_large_subsets (n : ℕ) (hn : 2 ≤ n) (S T : Finset (Fin n))
    (hS : S.card = n - 2) (hT : T.card = n - 2) :
    ∃ σ ∈ alternatingGroup (Fin n), S.image σ = T := by
  rcases hn.eq_or_lt with two | three
  · -- For n = 2 both sets are empty, and the identity works.
    have hS' : S = ∅ := card_eq_zero.mp (by omega)
    have hT' : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨1, one_mem _, by rw [hS', hT', image_empty]⟩
  · -- List the points of S and of T, and carry one list to the other.
    let i := S.orderEmbOfFin hS
    let j := T.orderEmbOfFin hT
    have listS : univ.image i = S := by
      apply coe_injective; rw [coe_image, coe_univ, Set.image_univ]; exact S.range_orderEmbOfFin hS
    have listT : univ.image j = T := by
      apply coe_injective; rw [coe_image, coe_univ, Set.image_univ]; exact T.range_orderEmbOfFin hT
    obtain ⟨-, -, transitive⟩ := (exact_transitivity n three).1
    obtain ⟨σ, even, hσ⟩ := transitive i j i.injective j.injective
    refine ⟨σ, even, ?_⟩
    calc
      S.image σ = (univ.image i).image σ := by rw [listS]
      _ = univ.image j := by rw [image_image]; exact image_congr fun u _ => hσ u
      _ = T := listT

end Arche.Lessons.Permutations.AlternatingTransitivity
