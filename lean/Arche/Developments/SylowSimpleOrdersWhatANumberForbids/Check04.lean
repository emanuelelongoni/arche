import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

namespace Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check04

open Shared

/-- `p` divides the order `n`, and `k` is one of the numbers of Sylow `p`-subgroups that Sylow's
theorem allows for that order, and it is not one. For a prime that does not divide `n` this never
holds: `6` is not counted for `p = 5` and `n = 36`. -/
abbrev Several (p n k : ℕ) : Prop := p ∣ n ∧ 1 < k ∧ k ∣ n ∧ k % p = 1

/-- The prime `p` divides `n` exactly once. -/
abbrev Once (p n : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ ¬ p * p ∣ n

/-- The prime `5` divides the order, and only one Sylow `5`-subgroup is allowed. -/
abbrev OnlyOne (n : ℕ) : Prop := 5 ∣ n ∧ ∀ k ∈ Finset.range (n + 1), ¬ Several 5 n k

/-- The prime `3` divides the order and several Sylow `3`-subgroups are allowed, but then the group has more elements than there are
permutations of them. -/
abbrev TooFew (n : ℕ) : Prop :=
  3 ∣ n ∧ (∃ k ∈ Finset.range (n + 1), Several 3 n k) ∧
    ∀ k ∈ Finset.range (n + 1), Several 3 n k → k.factorial < n

/-- Two primes, each dividing `n` once and each allowed several Sylow subgroups, need together more
elements than there are. -/
abbrev TooMany (n : ℕ) : Prop :=
  ∃ p ∈ Finset.range (n + 1), Once p n ∧ ∃ q ∈ Finset.range (n + 1), Once q n ∧ p ≠ q ∧
    (∃ k ∈ Finset.range (n + 1), Several p n k) ∧ (∃ l ∈ Finset.range (n + 1), Several q n l) ∧
    ∀ k ∈ Finset.range (n + 1), Several p n k → ∀ l ∈ Finset.range (n + 1), Several q n l →
      n < 1 + k * (p - 1) + l * (q - 1)

/-- A prime `p` that divides `n` once is allowed several Sylow subgroups, and when their elements of
order `p` are taken away exactly `q ^ a` places are left, where `q ^ a` is the order of a Sylow
subgroup for another prime `q`. -/
abbrev OneRoom (n : ℕ) : Prop :=
  ∃ p ∈ Finset.range (n + 1), Once p n ∧ (∃ k ∈ Finset.range (n + 1), Several p n k) ∧
    ∃ q ∈ Finset.range (n + 1), q.Prime ∧ p ≠ q ∧ ∃ a ∈ Finset.range (n + 1), 0 < a ∧
      q ^ a ∣ n ∧ ¬ q ^ (a + 1) ∣ n ∧
      ∀ k ∈ Finset.range (n + 1), Several p n k → k * (p - 1) + q ^ a = n

def order : Fin 4 → ℕ := ![30, 36, 40, 56]
def key : Fin 4 → Fin 4 := ![2, 1, 0, 3]
def Reason : Fin 4 → ℕ → Prop := ![OnlyOne, TooFew, TooMany, OneRoom]

section
variable {G : Type*} [Group G]

lemma cases {n p : ℕ} [Fact p.Prime] [Finite G] (hG : Nat.card G = n) (hn : 0 < n)
    {S : List ℕ} (h : ∀ k ∈ List.range (n + 1), k ∣ n → k % p = 1 → k ∈ S) :
    Nat.card (Sylow p G) ∈ S := by
  have a := allowed (p := p) (G := G)
  rw [hG] at a
  exact h _ (List.mem_range.mpr (by have := Nat.le_of_dvd hn a.1; omega)) a.1 a.2

lemma notSimple {p c n : ℕ} [Fact p.Prime] [Finite G] (hG : Nat.card G = n) (d : p ∣ n)
    (hc : ∀ P : Sylow p G, Nat.card P = c) (hne : c ≠ n) (one : Nat.card (Sylow p G) = 1) :
    ¬ IsSimpleGroup G := by
  intro s
  have := severalOfSimple (G := G) (p := p) (hG ▸ d) fun P e => hne (by rw [← hc P, e, hG])
  omega

/-- Order `30`: the primes `5` and `3` cannot both have several Sylow subgroups. -/
theorem thirty (hG : Nat.card G = 30) :
    (1 < Nat.card (Sylow 5 G) → {g : G | orderOf g = 5}.ncard = 24) ∧
    (1 < Nat.card (Sylow 3 G) → {g : G | orderOf g = 3}.ncard = 20) ∧
    (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 3 G) = 1) ∧ ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have n5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    simpa using cases (p := 5) (S := [1, 6]) hG (by decide) (by decide +kernel)
  have n3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 10 := by
    simpa using cases (p := 3) (S := [1, 10]) hG (by decide) (by decide +kernel)
  have c5 : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 6) (by rw [hG]; rfl) (by decide) P
  have c3 : ∀ P : Sylow 3 G, Nat.card P = 3 := fun P => by
    simpa using sylowCard (p := 3) (n := 1) (m := 10) (by rw [hG]; rfl) (by decide) P
  have e5 : 1 < Nat.card (Sylow 5 G) → {g : G | orderOf g = 5}.ncard = 24 := fun h => by
    rw [elementsOfOrder c5, n5.resolve_left (by omega)]
  have e3 : 1 < Nat.card (Sylow 3 G) → {g : G | orderOf g = 3}.ncard = 20 := fun h => by
    rw [elementsOfOrder c3, n3.resolve_left (by omega)]
  have either : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 3 G) = 1 := by
    by_contra! h
    have a := e5 (by omega)
    have b := e3 (by omega)
    have dis : Disjoint {g : G | orderOf g = 5} {g : G | orderOf g = 3} := by
      rw [Set.disjoint_left]
      intro g h5 h3
      have h5' : orderOf g = 5 := h5
      have h3' : orderOf g = 3 := h3
      omega
    have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ({g : G | orderOf g = 5} ∪ {g : G | orderOf g = 3})
    rw [u, a, b, hG] at le
    omega
  exact ⟨e5, e3, either, either.elim (notSimple hG (by decide) c5 (by decide))
    (notSimple hG (by decide) c3 (by decide))⟩

/-- Order `36`: if there are several Sylow `3`-subgroups, there are four, with `24` permutations. -/
theorem thirtySix (hG : Nat.card G = 36) :
    (1 < Nat.card (Sylow 3 G) → Nat.card (Sylow 3 G) = 4 ∧
      Nat.card (Equiv.Perm (Sylow 3 G)) = 24 ∧ Nat.card (Equiv.Perm (Sylow 3 G)) < Nat.card G ∧
      ¬ Function.Injective (MulAction.toPermHom G (Sylow 3 G))) ∧
    ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have n3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    simpa using cases (p := 3) (S := [1, 4]) hG (by decide) (by decide +kernel)
  have c3 : ∀ P : Sylow 3 G, Nat.card P = 9 := fun P => by
    simpa using sylowCard (p := 3) (n := 2) (m := 4) (by rw [hG]; rfl) (by decide) P
  constructor
  · intro h
    have four := n3.resolve_left (by omega)
    have perm : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by rw [Nat.card_perm, four]; rfl
    refine ⟨four, perm, by omega, fun inj => ?_⟩
    have := Nat.card_le_card_of_injective _ inj
    omega
  · intro s
    have h := severalOfSimple (G := G) (p := 3) (hG ▸ by decide) fun P e => by
      rw [c3 P, hG] at e; omega
    have d := sylowDvdFactorial h
    rw [hG, n3.resolve_left (by omega)] at d
    exact absurd d (by decide)

/-- Order `40`: there is one Sylow `5`-subgroup. -/
theorem forty (hG : Nat.card G = 40) : Nat.card (Sylow 5 G) = 1 ∧ ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have n5 : Nat.card (Sylow 5 G) = 1 := by
    simpa using cases (p := 5) (S := [1]) hG (by decide) (by decide +kernel)
  have c5 : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 8) (by rw [hG]; rfl) (by decide) P
  exact ⟨n5, notSimple hG (by decide) c5 (by decide) n5⟩

/-- Order `56`: several Sylow `7`-subgroups leave eight places, which are the only Sylow
`2`-subgroup. -/
theorem fiftySix (hG : Nat.card G = 56) :
    (1 < Nat.card (Sylow 7 G) → Nat.card (Sylow 7 G) = 8 ∧
      {g : G | orderOf g = 7}.ncard = 48 ∧ {g : G | orderOf g ≠ 7}.ncard = 8 ∧
      (∀ P : Sylow 2 G, (P : Set G) = {g : G | orderOf g ≠ 7}) ∧ Nat.card (Sylow 2 G) = 1) ∧
    ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have n7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    simpa using cases (p := 7) (S := [1, 8]) hG (by decide) (by decide +kernel)
  have c7 : ∀ P : Sylow 7 G, Nat.card P = 7 := fun P => by
    simpa using sylowCard (p := 7) (n := 1) (m := 8) (by rw [hG]; rfl) (by decide) P
  have c2 : ∀ P : Sylow 2 G, Nat.card P = 8 := fun P => by
    simpa using sylowCard (p := 2) (n := 3) (m := 7) (by rw [hG]; rfl) (by decide) P
  have main : 1 < Nat.card (Sylow 7 G) → Nat.card (Sylow 7 G) = 8 ∧
      {g : G | orderOf g = 7}.ncard = 48 ∧ {g : G | orderOf g ≠ 7}.ncard = 8 ∧
      (∀ P : Sylow 2 G, (P : Set G) = {g : G | orderOf g ≠ 7}) ∧ Nat.card (Sylow 2 G) = 1 := by
    intro h
    have eight := n7.resolve_left (by omega)
    have e7 : {g : G | orderOf g = 7}.ncard = 48 := by rw [elementsOfOrder c7, eight]
    have rest : {g : G | orderOf g ≠ 7}.ncard = 8 := by
      have h := Set.ncard_add_ncard_compl {g : G | orderOf g = 7}
      rw [e7, hG] at h
      have : {g : G | orderOf g ≠ 7} = {g : G | orderOf g = 7}ᶜ := rfl
      rw [this]; omega
    have whole : ∀ P : Sylow 2 G, (P : Set G) = {g : G | orderOf g ≠ 7} := by
      intro P
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · intro g hg h7
        have d : orderOf (⟨g, hg⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
        rw [c2 P, ← Subgroup.orderOf_coe] at d
        have h : orderOf g = 7 := h7
        exact absurd (h ▸ d) (by decide)
      · rw [rest, ← Nat.card_coe_set_eq]
        exact (c2 P).ge
    exact ⟨eight, e7, rest, whole, Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun P Q => SetLike.coe_injective ((whole P).trans (whole Q).symm)⟩, Sylow.nonempty⟩⟩
  refine ⟨main, fun s => ?_⟩
  have h := severalOfSimple (G := G) (p := 7) (hG ▸ by decide) fun P e => by
    rw [c7 P, hG] at e; omega
  exact notSimple hG (by decide) c2 (by decide) (main h).2.2.2.2 s
end

/-- Each reason, read as a condition on the order alone, holds at its keyed order and at none of the
other three. Every prime a reason speaks of has to divide the order. In its keyed place it is moreover proved for every group of that order: for `30`, that
several Sylow `5`-subgroups hold `24` elements of order `5` and several Sylow `3`-subgroups hold
`20` of order `3`, so that one of the two numbers is one; for `36`, that several Sylow `3`-subgroups
are four, with `24` permutations, fewer than the group has elements; for `40`, that there is one
Sylow `5`-subgroup; for `56`, that eight Sylow `7`-subgroups leave exactly eight elements, which are
the only Sylow `2`-subgroup. No group of any of the four orders is simple. -/
theorem certificate :
    (∀ i j, Reason j (order i) ↔ j = key i) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 30 →
      (1 < Nat.card (Sylow 5 G) → {g : G | orderOf g = 5}.ncard = 24) ∧
      (1 < Nat.card (Sylow 3 G) → {g : G | orderOf g = 3}.ncard = 20) ∧
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 3 G) = 1) ∧ ¬ IsSimpleGroup G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 36 →
      (1 < Nat.card (Sylow 3 G) → Nat.card (Sylow 3 G) = 4 ∧
        Nat.card (Equiv.Perm (Sylow 3 G)) = 24 ∧
        Nat.card (Equiv.Perm (Sylow 3 G)) < Nat.card G ∧
        ¬ Function.Injective (MulAction.toPermHom G (Sylow 3 G))) ∧
      ¬ IsSimpleGroup G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 40 →
      Nat.card (Sylow 5 G) = 1 ∧ ¬ IsSimpleGroup G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 56 →
      (1 < Nat.card (Sylow 7 G) → Nat.card (Sylow 7 G) = 8 ∧
        {g : G | orderOf g = 7}.ncard = 48 ∧ {g : G | orderOf g ≠ 7}.ncard = 8 ∧
        (∀ P : Sylow 2 G, (P : Set G) = {g : G | orderOf g ≠ 7}) ∧ Nat.card (Sylow 2 G) = 1) ∧
      ¬ IsSimpleGroup G) := by
  refine ⟨?_, fun G _ h => thirty h, fun G _ h => thirtySix h, fun G _ h => forty h,
    fun G _ h => fiftySix h⟩
  have a : ∀ n ∈ [30, 36, 40, 56], (OnlyOne n ↔ n = 40) := by decide +kernel
  have b : ∀ n ∈ [30, 36, 40, 56], (TooFew n ↔ n = 36) := by decide +kernel
  have c : ∀ n ∈ [30, 36, 40, 56], (TooMany n ↔ n = 30) := by decide +kernel
  have d : ∀ n ∈ [30, 36, 40, 56], (OneRoom n ↔ n = 56) := by decide +kernel
  intro i j
  have mem : order i ∈ [30, 36, 40, 56] := by revert i; decide
  fin_cases j
  · exact (a _ mem).trans (by revert i; decide)
  · exact (b _ mem).trans (by revert i; decide)
  · exact (c _ mem).trans (by revert i; decide)
  · exact (d _ mem).trans (by revert i; decide)

end Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check04
