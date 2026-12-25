import Arche.Developments.WhichDoesNothing.Claim2
import Arche.Developments.WhichDoesNothing.Claim3
import Arche.Lessons.Category.OneObjectMonoids
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichDoesNothing

/-!
Certificates for the drills of
`library/drills/dev.cat.maps.isomorphisms-torsor.which-does-nothing.yaml`.

In a category `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text. For permutations `σ * τ` is
first `τ`, then `σ`. `Nat.card S` is the number of elements of a finite `S`.
-/

open CategoryTheory
open Arche.Lessons.First.W3Maps.Groupoids (Arrows Point right_bijective)
open Arche.Developments.WhichDoesNothing.Claim2 (Cell Reach go go_add go_injective reach_iff Period)
open Arche.Developments.WhichDoesNothing.Claim3 (homEquiv card_arrows)

universe u v

/-! ### How many ways to match? -/

/-- The divisors of `n`. -/
abbrev Divisors (n : ℕ) : Type := {d : ℕ // d ∈ Nat.divisors n}

/-- The ways to match the divisors of `m` with those of `n` so that divisibility is respected in both
directions. -/
abbrev DivisorIso (m n : ℕ) : Type :=
  {e : Divisors m ≃ Divisors n // ∀ x y, (e x).1 ∣ (e y).1 ↔ x.1 ∣ y.1}

/-- A group with two elements is a copy of the residues modulo `2`. -/
theorem two_copy {A : Type*} [Group A] (h : Nat.card A = 2) :
    Nonempty (A ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq (p := 2) h (Nat.card_zmod 2)⟩

/-- If there is one isomorphism `j`, the isomorphisms are as many as the symmetries of the first group. -/
theorem card_isos {A B : Type*} [Group A] [Group B] (j : A ≃* B) :
    Nat.card (A ≃* B) = Nat.card (A ≃* A) :=
  Nat.card_congr ⟨fun f => f.trans j.symm, fun f => f.trans j, fun f => by ext; simp,
    fun f => by ext; simp⟩

/-- `C₂ × C₂` with isomorphisms, for the residues modulo `2`. -/
theorem card_klein : Nat.card ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 6 := by
  let K := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let F : {e : K ≃ K // ∀ x y, e (x * y) = e x * e y} ≃ (K ≃* K) :=
    ⟨fun e => MulEquiv.mk' e.1 e.2, fun e => ⟨e.toEquiv, map_mul e⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr F, Nat.card_eq_fintype_card]
  decide +kernel

/-- A cyclic group with four elements has an element of order `4`. -/
theorem four (G : Type*) [Group G] [IsCyclic G] (h : Nat.card G = 4) : ∃ g : G, orderOf g = 4 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact ⟨g, (orderOf_eq_card_of_forall_mem_zpowers hg).trans h⟩

/-- `C₂ × C₂` has no element of order `4`. -/
theorem none_four (A B : Type*) [Group A] [Group B] (hA : Nat.card A = 2) (hB : Nat.card B = 2)
    (x : A × B) : orderOf x ≠ 4 := by
  intro h
  have sq : x ^ 2 = 1 := Prod.ext (hA ▸ pow_card_eq_one') (hB ▸ pow_card_eq_one')
  have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one sq)
  omega

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/count-matchings`. The numbers are `4`, `6`,
`0` and `2`, for all cyclic groups with `5`, `2` and `4` elements. Then the reasons of the explanation: in
every category, if there is one isomorphism from `A` to `B`, there are as many as symmetries of `A`; a
cyclic group with `5` elements has `4` generators; every permutation of a product of two groups with two
elements that keeps the neutral element respects products; `C₄` has an element of order `4` and `C₂ × C₂`
has none; and the two lists of divisors. -/
theorem count_matchings :
    (∀ (A B : Type*) [Group A] [Group B] [IsCyclic A] [IsCyclic B], Nat.card A = 5 → Nat.card B = 5 →
      Nat.card (A ≃* B) = 4) ∧
    (∀ (A B C D : Type*) [Group A] [Group B] [Group C] [Group D], Nat.card A = 2 → Nat.card B = 2 →
      Nat.card C = 2 → Nat.card D = 2 → Nat.card (A × B ≃* C × D) = 6) ∧
    (∀ (G A B : Type*) [Group G] [IsCyclic G] [Group A] [Group B], Nat.card G = 4 → Nat.card A = 2 →
      Nat.card B = 2 → IsEmpty (G ≃* A × B) ∧ Nat.card (G ≃* A × B) = 0) ∧
    Nat.card (DivisorIso 6 10) = 2 ∧
    -- the reasons
    (∀ (Ob : Type u) [Category.{v} Ob] (A B : Ob), Nonempty (A ≅ B) →
      Nat.card (A ≅ B) = Nat.card (Aut A)) ∧
    (∀ (A : Type*) [Group A] [IsCyclic A], Nat.card A = 5 →
      Nat.card {g : A // ∀ x, x ∈ Subgroup.zpowers g} = 4) ∧
    (∀ (A B : Type*) [Group A] [Group B], Nat.card A = 2 → Nat.card B = 2 →
      ∀ e : A × B ≃ A × B, e 1 = 1 → ∀ x y, e (x * y) = e x * e y) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 4 → ∃ g : G, orderOf g = 4) ∧
    (∀ (A B : Type*) [Group A] [Group B], Nat.card A = 2 → Nat.card B = 2 →
      ∀ x : A × B, orderOf x ≠ 4) ∧
    Nat.divisors 6 = {1, 2, 3, 6} ∧ Nat.divisors 10 = {1, 2, 5, 10} := by
  refine ⟨fun A B _ _ _ _ hA hB => ?_, fun A B C D _ _ _ _ hA hB hC hD => ?_,
    fun G A B _ _ _ _ hG hA hB => ?_, ?_, fun Ob _ A B ⟨j⟩ => ?_, fun A _ _ hA => ?_,
    fun A B _ _ hA hB e he x y => ?_, fun G _ _ => four G, fun A B _ _ => none_four A B, by decide, by decide⟩
  · have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    rw [card_isos (mulEquivOfCyclicCardEq (hA.trans hB.symm))]
    refine (IsCyclic.card_mulAut A).trans ?_
    rw [hA]
    decide
  · obtain ⟨a⟩ := two_copy hA
    obtain ⟨b⟩ := two_copy hB
    obtain ⟨c⟩ := two_copy hC
    obtain ⟨d⟩ := two_copy hD
    rw [← card_klein]
    exact Nat.card_congr
      ⟨fun f => ((a.prodCongr b).symm.trans f).trans (c.prodCongr d),
        fun f => ((a.prodCongr b).trans f).trans (c.prodCongr d).symm,
        fun f => by ext x <;> simp, fun f => by ext x <;> simp⟩
  · have : IsEmpty (G ≃* A × B) := ⟨fun f => by
      obtain ⟨g, hg⟩ := four G hG
      exact none_four A B hA hB (f g) ((f.orderOf_eq g).trans hg)⟩
    exact ⟨this, Nat.card_of_isEmpty⟩
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · exact (Nat.card_congr (Equiv.ofBijective _ (right_bijective j))).symm
  · classical
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite A
    have gen (g : A) : (∀ x, x ∈ Subgroup.zpowers g) ↔ orderOf g = 5 :=
      ⟨fun h => (orderOf_eq_card_of_forall_mem_zpowers h).trans hA, fun h x => by
        rw [(Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h, hA]) :
          Subgroup.zpowers g = ⊤)]
        exact Subgroup.mem_top x⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight gen), Nat.card_eq_fintype_card, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, hA])]
    decide
  · obtain ⟨a⟩ := two_copy hA
    obtain ⟨b⟩ := two_copy hB
    let j := a.prodCongr b
    have key : ∀ e : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), e 1 = 1 →
        ∀ x y, e (x * y) = e x * e y := by decide +kernel
    have := key ((j.symm.toEquiv.trans e).trans j.toEquiv)
      (by change j (e (j.symm 1)) = 1; rw [map_one, he, map_one]) (j x) (j y)
    change j (e (j.symm (j x * j y))) = j (e (j.symm (j x))) * j (e (j.symm (j y))) at this
    rw [← map_mul j x y, j.symm_apply_apply, j.symm_apply_apply, j.symm_apply_apply, ← map_mul] at this
    exact j.injective this

/-- The way in which the cups stand: the cup `a = 0` on the saucer `2`, `b = 1` on `3`, `c = 2` on `1`. The
saucers `1, 2, 3` are the numbers `0, 1, 2`. -/
def stand : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/which-exchange`. After the exchange of the
names of `a` and `b` each cup goes to the place of its new name. The exchange of the saucers `2` and `3`
(option 2) gives the same result; the exchanges of `1` and `2` and of `1` and `3` (options 0 and 1) do not,
and so option 3 is wrong. The new way has `a` on `3`, `b` on `2`, `c` on `1`. For every way `j` to put the
cups on the saucers, the exchange that does it is that of `j(a)` and `j(b)`, it is `j ∘ s ∘ j⁻¹`, and no
other rearrangement of saucers does it. So the exchange of `1` and `2` is right if `a` and `b` stand on `1`
and `2`. -/
theorem which_exchange :
    (stand ∘ Equiv.swap 0 1 ≠ Equiv.swap 0 1 ∘ stand ∧
      stand ∘ Equiv.swap 0 1 ≠ Equiv.swap 0 2 ∘ stand ∧
      stand ∘ Equiv.swap 0 1 = Equiv.swap 1 2 ∘ stand ∧
      ¬ ¬ ∃ s t : Fin 3, s ≠ t ∧ stand ∘ Equiv.swap 0 1 = Equiv.swap s t ∘ stand) ∧
    stand ∘ Equiv.swap 0 1 = ![2, 1, 0] ∧
    (∀ (j : Fin 3 ≃ Fin 3) (t : Equiv.Perm (Fin 3)), j ∘ Equiv.swap 0 1 = t ∘ j ↔
      t = Equiv.swap (j 0) (j 1)) ∧
    (∀ j : Fin 3 ≃ Fin 3, Equiv.swap (j 0) (j 1) = (j.symm.trans (Equiv.swap 0 1)).trans j) ∧
    ∀ j : Fin 3 ≃ Fin 3, j 0 = 0 → j 1 = 1 → j ∘ Equiv.swap 0 1 = Equiv.swap 0 1 ∘ j := by
  refine ⟨⟨by decide, by decide, by decide, not_not.2 ⟨1, 2, by decide, by decide⟩⟩, by decide, ?_,
    by decide, by decide⟩
  decide +kernel

/-! ### Can every arrow be undone? -/

/-- In the category with a single object whose arrows are the elements of `M`, with `U ∘ V = U * V`, every
arrow is an isomorphism. -/
def AllIso (M : Type u) [Monoid M] : Prop :=
  letI := Arche.Lessons.Category.OneObjectMonoids.ofMonoid PUnit.{1} M
  ∀ (a b : PUnit.{1}) (f : a ⟶ b), IsIso f

theorem allIso_iff (M : Type u) [Monoid M] : AllIso M ↔ ∀ f : M, ∃ g : M, g * f = 1 ∧ f * g = 1 := by
  let := Arche.Lessons.Category.OneObjectMonoids.ofMonoid PUnit.{1} M
  constructor
  · intro h f
    obtain ⟨g, h1, h2⟩ := (h ⟨⟩ ⟨⟩ f).out
    exact ⟨g, h1, h2⟩
  · intro h a b f
    obtain ⟨g, h1, h2⟩ := h f
    exact ⟨⟨g, h1, h2⟩⟩

/-- The fractions other than `0`, with multiplication. -/
def fractions : Submonoid ℚ where
  carrier := {q | q ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- The subsets of `S`. -/
def Subsets (S : Type u) : Type u := Set S

/-- The elements of a subset. -/
def Subsets.set {S : Type u} (U : Subsets S) : Set S := U

/-- `U ∘ V` consists of what lies in exactly one of `U` and `V`. -/
instance (S : Type u) : Monoid (Subsets S) where
  mul U V := {x : S | (x ∈ U.set ∧ x ∉ V.set) ∨ (x ∈ V.set ∧ x ∉ U.set)}
  one := (∅ : Set S)
  mul_assoc U V W := by
    refine Set.ext fun x => ?_
    change ((((x ∈ U.set ∧ x ∉ V.set) ∨ (x ∈ V.set ∧ x ∉ U.set)) ∧ x ∉ W.set) ∨
        (x ∈ W.set ∧ ¬ ((x ∈ U.set ∧ x ∉ V.set) ∨ (x ∈ V.set ∧ x ∉ U.set)))) ↔
      ((x ∈ U.set ∧ ¬ ((x ∈ V.set ∧ x ∉ W.set) ∨ (x ∈ W.set ∧ x ∉ V.set))) ∨
        (((x ∈ V.set ∧ x ∉ W.set) ∨ (x ∈ W.set ∧ x ∉ V.set)) ∧ x ∉ U.set))
    tauto
  one_mul U := by
    refine Set.ext fun x => ?_
    change ((False ∧ x ∉ U.set) ∨ (x ∈ U.set ∧ ¬ False)) ↔ x ∈ U.set
    tauto
  mul_one U := by
    refine Set.ext fun x => ?_
    change ((x ∈ U.set ∧ ¬ False) ∨ (False ∧ x ∉ U.set)) ↔ x ∈ U.set
    tauto

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/which-are-groups`. Every arrow is an
isomorphism for the integers with addition, for the fractions other than `0` with multiplication and for the
subsets of any set `S` (options 0, 3 and 4), and not for the integers with multiplication and for the maps
from a set with two elements to itself (options 1 and 2). Then the reasons: negatives, reciprocals, nothing
undoes `2`, nothing undoes the map that sends both to the first, and each subset undoes itself. -/
theorem which_are_groups :
    (AllIso (Multiplicative ℤ) ∧ ¬ AllIso ℤ ∧ ¬ AllIso (Function.End (Fin 2)) ∧ AllIso fractions ∧
      ∀ S : Type u, AllIso (Subsets S)) ∧
    (∀ n : ℤ, -n + n = 0) ∧ (∀ q : ℚ, q ≠ 0 → q⁻¹ ≠ 0 ∧ q⁻¹ * q = 1) ∧ (¬ ∃ n : ℤ, n * 2 = 1) ∧
    (¬ ∃ g : Fin 2 → Fin 2, g ∘ (fun _ => 0) = id) ∧
    ∀ (S : Type u) (U V : Subsets S),
      (U * V).set = {x | (x ∈ U.set ∧ x ∉ V.set) ∨ (x ∈ V.set ∧ x ∉ U.set)} ∧
      (1 : Subsets S).set = ∅ ∧ U * U = 1 := by
  have two : ¬ ∃ n : ℤ, n * 2 = 1 := by
    rintro ⟨n, h⟩
    omega
  have const : ¬ ∃ g : Fin 2 → Fin 2, g ∘ (fun _ => 0) = id := by decide
  have self (S : Type u) (U : Subsets S) : U * U = 1 := by
    refine Set.ext fun x => ?_
    change ((x ∈ U.set ∧ x ∉ U.set) ∨ (x ∈ U.set ∧ x ∉ U.set)) ↔ False
    tauto
  refine ⟨⟨(allIso_iff _).2 fun f => ⟨f⁻¹, inv_mul_cancel f, mul_inv_cancel f⟩, fun h => ?_, fun h => ?_,
    (allIso_iff _).2 fun q => ⟨⟨q.1⁻¹, inv_ne_zero q.2⟩, Subtype.ext (inv_mul_cancel₀ q.2),
      Subtype.ext (mul_inv_cancel₀ q.2)⟩, fun S => (allIso_iff _).2 fun U => ⟨U, self S U, self S U⟩⟩,
    neg_add_cancel, fun q h => ⟨inv_ne_zero h, inv_mul_cancel₀ h⟩, two, const,
    fun S U _ => ⟨rfl, rfl, self S U⟩⟩
  · obtain ⟨n, hn, -⟩ := (allIso_iff _).1 h 2
    exact two ⟨n, hn⟩
  · obtain ⟨g, hg, -⟩ := (allIso_iff _).1 h (fun _ => 0)
    exact const ⟨g, hg⟩

/-! ### Which orders can be reached? -/

/-- An arrangement: each of the four tiles `some 0, …, some 3` lies in exactly one of the five cells of the
ring, and one cell is empty, that is, it holds `none`. -/
abbrev Arrangement : Type := Cell 5 ≃ Option (Fin 4)

/-- One move: the cell `c` is empty, the tile in the cell `d` slides into `c`, then `d` is empty, and
nothing else changes. Whether `d` is next to `c` is said apart. -/
def Slide (c d : Cell 5) (s t : Arrangement) : Prop :=
  s c = none ∧ t c = s d ∧ t d = none ∧ ∀ x, x ≠ c → x ≠ d → t x = s x

/-- What can be reached from `s` by moves. -/
inductive Reachable (s : Arrangement) : Arrangement → Prop
  | start : Reachable s s
  | move {t t' : Arrangement} {c d : Cell 5} :
      Reachable s t → (d = c + 1 ∨ d = c - 1) → Slide c d t t' → Reachable s t'

/-- A sequence of moves in one direction, beginning at `s`: in each move the empty cell goes from `c` to
`c + e`, where `e` is `1` or `-1`. -/
def OneWay (e : Cell 5) (s : Arrangement) (f : ℕ → Arrangement) : Prop :=
  f 0 = s ∧ ∀ k, ∃ c, Slide c (c + e) (f k) (f (k + 1))

theorem ringPeriod : Period 5 20 :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- A move exchanges the contents of the two cells. -/
theorem slide_iff {c d : Cell 5} {s t : Arrangement} :
    Slide c d s t ↔ s c = none ∧ t = (Equiv.swap c d).trans s := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, Equiv.ext fun x => ?_⟩
    rw [Equiv.trans_apply]
    by_cases hc : x = c
    · rw [hc, Equiv.swap_apply_left, h2]
    · by_cases hd : x = d
      · rw [hd, Equiv.swap_apply_right, h3, h1]
      · rw [Equiv.swap_apply_of_ne_of_ne hc hd, h4 x hc hd]
  · rintro ⟨h1, rfl⟩
    refine ⟨h1, ?_, ?_, fun x hc hd => ?_⟩ <;> rw [Equiv.trans_apply]
    · rw [Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_right, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne hc hd]

/-- The arrangement after the contents of the cells were rearranged by `σ`. -/
def after (s : Arrangement) (σ : Equiv.Perm (Cell 5)) : Arrangement := σ⁻¹.trans s

theorem after_injective (s : Arrangement) : Function.Injective (after s) := fun σ τ h => by
  refine inv_injective (Equiv.ext fun x => s.injective ?_)
  exact Equiv.congr_fun h x

theorem after_swap (s : Arrangement) (σ : Equiv.Perm (Cell 5)) (c d : Cell 5) :
    (Equiv.swap c d).trans (after s σ) = after s (Equiv.swap c d * σ) := by
  refine Equiv.ext fun x => ?_
  simp [after, mul_inv_rev]

theorem after_empty {s : Arrangement} {p : Cell 5} (hp : s p = none) (σ : Equiv.Perm (Cell 5))
    (c : Cell 5) : after s σ c = none ↔ c = σ p := by
  change s (σ⁻¹ c) = none ↔ _
  rw [← hp, s.injective.eq_iff, Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- The moves on arrangements are the moves of `Claim2`. -/
theorem reachable_iff {s : Arrangement} {p : Cell 5} (hp : s p = none) (t : Arrangement) :
    Reachable s t ↔ ∃ σ q, Reach p σ q ∧ t = after s σ := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨1, p, .stay, rfl⟩
    | @move t t' c d _ e m ih =>
      obtain ⟨σ, q, r, rfl⟩ := ih
      obtain ⟨h, rfl⟩ := slide_iff.1 m
      have hc := ((after_empty hp σ c).1 h).trans r.empty
      subst hc
      exact ⟨_, d, r.move e, after_swap ..⟩
  · rintro ⟨σ, q, r, rfl⟩
    induction r with
    | stay => exact .start
    | @move σ q r h e ih =>
      refine ih.move e (slide_iff.2 ⟨(after_empty hp σ q).2 h.empty.symm, (after_swap ..).symm⟩)

/-- Moves in one direction, step by step. -/
theorem oneWay_eq {e : Cell 5} (he : e = 1 ∨ e = -1) {s : Arrangement} {p : Cell 5} (hp : s p = none)
    {f : ℕ → Arrangement} (h : OneWay e s f) (k : ℕ) :
    f k = after s (go e p k) ∧ ∀ c, f k c = none ↔ c = p + k * e := by
  have place (k : ℕ) : go e p k p = p + k * e :=
    (Arche.Developments.WhichDoesNothing.Claim2.reach_go he p k).empty
  have main : f k = after s (go e p k) := by
    induction k with
    | zero => exact h.1
    | succ k ih =>
      obtain ⟨c, m⟩ := h.2 k
      obtain ⟨h1, h2⟩ := slide_iff.1 m
      rw [ih, after_empty hp, place] at h1
      rw [h2, ih, h1, after_swap, go]
  exact ⟨main, fun c => by rw [main, after_empty hp, place]⟩

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/ring-of-five`, from every arrangement `s`
with the empty cell at `p`. In either direction (`e` is `1` or `-1`) the empty cell is back for the first
time after `5` moves, and everything is back for the first time after `20` moves; `4` arrangements with the
empty cell at `p` can be reached, and `20` in all. In each direction there is exactly one sequence of moves.
After `5` moves the tile that was moved first and last has gone two cells on, from `p + e` to `p - e`, and
each other tile one, from `c` to `c - e`; every tile is home after four rounds, not earlier. -/
theorem ring_of_five (s : Arrangement) (p : Cell 5) (hp : s p = none) :
    (∀ e : Cell 5, e = 1 ∨ e = -1 → (∃! f, OneWay e s f) ∧ ∀ f, OneWay e s f →
      IsLeast {k | 0 < k ∧ f k p = none} 5 ∧ IsLeast {k | 0 < k ∧ f k = s} 20 ∧
      f 5 (p - e) = s (p + e) ∧ ∀ c, c ≠ p → c ≠ p + e → f 5 (c - e) = s c) ∧
    Nat.card {t // Reachable s t ∧ t p = none} = 4 ∧
    Nat.card {t // Reachable s t} = 20 := by
  have reached (t : Arrangement) : Reachable s t ↔ ∃ k : Fin 20, t = after s (go 1 p k) := by
    rw [reachable_iff hp]
    constructor
    · rintro ⟨σ, q, r, rfl⟩
      obtain ⟨k, rfl, -⟩ := (reach_iff ringPeriod).1 r
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, _, (reach_iff ringPeriod).2 ⟨k, rfl, rfl⟩, rfl⟩
  have inj : Function.Injective fun k : Fin 20 => after s (go 1 p k) :=
    (after_injective s).comp (go_injective ringPeriod (.inl rfl) p)
  refine ⟨fun e he => ⟨?_, fun f h => ⟨⟨⟨by decide, ?_⟩, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩, ?_⟩⟩, ?_, ?_⟩
  · refine ⟨fun k => after s (go e p k), ⟨rfl, fun k => ⟨p + k * e, slide_iff.2 ⟨?_, ?_⟩⟩⟩, ?_⟩
    · exact (after_empty hp _ _).2
        (Arche.Developments.WhichDoesNothing.Claim2.reach_go he p k).empty.symm
    · exact (after_swap ..).symm
    · exact fun f h => funext fun k => (oneWay_eq he hp h k).1
  · rw [(oneWay_eq he hp h 5).2]
    have : ((5 : ℕ) : Cell 5) = 0 := by decide
    rw [this, zero_mul, add_zero]
  · rintro k ⟨pos, hk⟩
    rw [(oneWay_eq he hp h k).2] at hk
    by_contra less
    have less : k < 5 := not_le.1 less
    have : ∀ (p : Cell 5) (k : Fin 5), 0 < k.val →
        p ≠ p + (k.val : Cell 5) * 1 ∧ p ≠ p + (k.val : Cell 5) * -1 := by decide
    rcases he with rfl | rfl
    · exact (this p ⟨k, less⟩ pos).1 hk
    · exact (this p ⟨k, less⟩ pos).2 hk
  · rw [(oneWay_eq he hp h 20).1]
    have : go e p 20 = 1 := by
      rcases he with rfl | rfl
      · exact (ringPeriod.back p).1
      · exact (ringPeriod.back p).2
    rw [this]
    rfl
  · rintro k ⟨pos, hk⟩
    by_contra less
    have less : k < 20 := not_le.1 less
    rw [(oneWay_eq he hp h k).1] at hk
    have one := after_injective s (hk.trans (show s = after s 1 from rfl))
    have := ringPeriod.first p ⟨k, less⟩ (Nat.pos_iff_ne_zero.1 pos)
    rcases he with rfl | rfl
    · exact this.1 one
    · exact this.2 one
  · have move (c : Cell 5) : f 5 (go e p 5 c) = s c := by
      rw [(oneWay_eq he hp h 5).1]
      exact congrArg s (Equiv.symm_apply_apply _ _)
    have table : ∀ e : Cell 5, e = 1 ∨ e = -1 → ∀ p : Cell 5, go e p 5 (p + e) = p - e ∧
        ∀ c, c ≠ p → c ≠ p + e → go e p 5 c = c - e := by
      rintro e (rfl | rfl) <;> decide +kernel
    obtain ⟨h1, h2⟩ := table e he p
    exact ⟨by rw [← h1, move], fun c a b => by rw [← h2 c a b, move]⟩
  · have F : {k : Fin 20 // go 1 p k p = p} ≃ {t // Reachable s t ∧ t p = none} :=
      Equiv.ofBijective (fun k => ⟨after s (go 1 p k.1),
        (reached _).2 ⟨k.1, rfl⟩, (after_empty hp _ _).2 k.2.symm⟩)
        ⟨fun k l h => Subtype.ext (inj (congrArg Subtype.val h)), fun ⟨t, h1, h2⟩ => by
          obtain ⟨k, rfl⟩ := (reached t).1 h1
          exact ⟨⟨k, ((after_empty hp _ _).1 h2).symm⟩, rfl⟩⟩
    rw [← Nat.card_congr F, Nat.card_eq_fintype_card]
    have : ∀ p : Cell 5, Fintype.card {k : Fin 20 // go 1 p k p = p} = 4 := by decide +kernel
    exact this p
  · have F : Fin 20 ≃ {t // Reachable s t} :=
      Equiv.ofBijective (fun k => ⟨after s (go 1 p k), (reached _).2 ⟨k, rfl⟩⟩)
        ⟨fun k l h => inj (congrArg Subtype.val h), fun ⟨t, h⟩ => by
          obtain ⟨k, rfl⟩ := (reached t).1 h
          exact ⟨k, rfl⟩⟩
    rw [← Nat.card_congr F, Nat.card_fin]

/-! ### How many arrows? -/

/-- The four rotations: `k` is the rotation by `k · 90` degrees. -/
abbrev Rotation : Type := Multiplicative (ZMod 4)

/-- The five points of the square: `some i` are the corners, one after the other, and `none` is the
centre. -/
def Spot : Type := Option (ZMod 4)

/-- The corner number `i`. -/
def corner (i : ZMod 4) : Spot := some i

/-- The centre. -/
def centre : Spot := none

/-- A rotation moves the corners round and leaves the centre where it is. -/
instance : MulAction Rotation Spot where
  smul g x := Option.map (g.toAdd + ·) x
  one_smul x := by
    cases x with
    | none => rfl
    | some i => exact congrArg some (zero_add i)
  mul_smul g h x := by
    cases x with
    | none => rfl
    | some i => exact congrArg some (add_assoc g.toAdd h.toAdd i)

/-- The coordinates of the five points, for the square with the corners `(±1, ±1)`. -/
def coordinates : Spot → ℤ × ℤ
  | none => (0, 0)
  | some i => ![(1, 1), (-1, 1), (-1, -1), (1, -1)] i

/-- The rotation of the plane by `90` degrees. -/
def quarter (P : ℤ × ℤ) : ℤ × ℤ := (-P.2, P.1)

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/square-and-centre`. The first two conjuncts
say that the action is the one of the question: the five points have different coordinates, and `k` acts as
`k` rotations of the plane by `90` degrees. In all there are `20` arrows; from any corner to the next one,
and in fact to any corner, there is `1`; from the centre to itself there are `4`, and from the centre to a
corner none. Between corners there are `16` arrows. -/
theorem square_and_centre :
    (Function.Injective coordinates ∧ ∀ (k : ZMod 4) (x : Spot),
      coordinates (Multiplicative.ofAdd k • x) = quarter^[k.val] (coordinates x)) ∧
    Nat.card (Arrows (Point Rotation Spot)) = 20 ∧
    (∀ i : ZMod 4, Nat.card ((⟨corner i⟩ : Point Rotation Spot) ⟶ ⟨corner (i + 1)⟩) = 1) ∧
    Nat.card ((⟨centre⟩ : Point Rotation Spot) ⟶ ⟨centre⟩) = 4 ∧
    (∀ i : ZMod 4, Nat.card ((⟨centre⟩ : Point Rotation Spot) ⟶ ⟨corner i⟩) = 0) ∧
    (∀ i j : ZMod 4, Nat.card ((⟨corner i⟩ : Point Rotation Spot) ⟶ ⟨corner j⟩) = 1) ∧
    Nat.card (Σ c : ZMod 4 × ZMod 4,
      ((⟨corner c.1⟩ : Point Rotation Spot) ⟶ ⟨corner c.2⟩)) = 16 := by
  let : DecidableEq Spot := inferInstanceAs (DecidableEq (Option (ZMod 4)))
  let : Fintype Spot := inferInstanceAs (Fintype (Option (ZMod 4)))
  have corners (i j : ZMod 4) :
      Nat.card ((⟨corner i⟩ : Point Rotation Spot) ⟶ ⟨corner j⟩) = 1 := by
    rw [Nat.card_congr (homEquiv _ _), Nat.card_eq_fintype_card]
    revert i j
    decide
  refine ⟨⟨by decide, by decide⟩, ?_, fun i => corners i _, ?_, fun i => ?_, corners, ?_⟩
  · rw [card_arrows, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (homEquiv _ _), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (homEquiv _ _), Nat.card_eq_fintype_card]
    revert i
    decide
  · have (c : ZMod 4 × ZMod 4) :
        Finite ((⟨corner c.1⟩ : Point Rotation Spot) ⟶ ⟨corner c.2⟩) :=
      Nat.finite_of_card_ne_zero (by rw [corners]; decide)
    rw [Nat.card_sigma, Finset.sum_congr rfl fun c _ => corners c.1 c.2]
    decide

/-! ### Do the symmetries decide? -/

/-- The empty set has one permutation, and so has a set with one element. -/
theorem small (A : Type u) (B : Type v) (hA : Nat.card A = 0) (_ : Finite A) (hB : Nat.card B = 1) :
    Nat.card (Equiv.Perm A) = 1 ∧ Nat.card (Equiv.Perm B) = 1 ∧
      Nonempty (Equiv.Perm A ≃* Equiv.Perm B) := by
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have a : Nat.card (Equiv.Perm A) = 1 := by rw [Nat.card_perm, hA, Nat.factorial_zero]
  have b : Nat.card (Equiv.Perm B) = 1 := by rw [Nat.card_perm, hB, Nat.factorial_one]
  have := (Nat.card_eq_one_iff_unique.1 a).1
  have := (Nat.card_eq_one_iff_unique.1 b).1
  exact ⟨a, b, ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩⟩

/-- Drill `dev.cat.maps.isomorphisms-torsor.which-does-nothing/smallest-sets`. The answer is no: the empty
set and a set with one element have isomorphic groups of permutations, with one element each. For finite sets
that are not empty the answer is yes. A set with `n` elements has `n!` permutations, the first numbers are
`1, 2, 6, 24`, and for `n ≥ 1` they are all different. -/
theorem smallest_sets :
    (¬ ∀ (A B : Type u) [Finite A] [Finite B],
      Nonempty (Equiv.Perm A ≃* Equiv.Perm B) → Nat.card A = Nat.card B) ∧
    (∀ (A : Type u) (B : Type v), Nat.card A = 0 → Finite A → Nat.card B = 1 →
      Nat.card (Equiv.Perm A) = 1 ∧ Nat.card (Equiv.Perm B) = 1 ∧
        Nonempty (Equiv.Perm A ≃* Equiv.Perm B)) ∧
    (∀ (A : Type u) (B : Type v) [Finite A] [Finite B] [Nonempty A] [Nonempty B],
      Nonempty (Equiv.Perm A ≃* Equiv.Perm B) → Nat.card A = Nat.card B) ∧
    (∀ (A : Type u) [Finite A], Nat.card (Equiv.Perm A) = (Nat.card A).factorial) ∧
    (Nat.factorial 1 = 1 ∧ Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧ Nat.factorial 4 = 24) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.factorial = n.factorial → m = n := by
  have different (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m.factorial = n.factorial) : m = n := by
    rcases lt_trichotomy m n with l | l | l
    · exact absurd h ((Nat.factorial_lt hm).2 l).ne
    · exact l
    · exact absurd h ((Nat.factorial_lt hn).2 l).ne'
  refine ⟨fun h => ?_, small, fun A B _ _ _ _ ⟨e⟩ => ?_, fun A _ => Nat.card_perm,
    by decide, different⟩
  · have zero : Nat.card PEmpty.{u + 1} = 0 := Nat.card_of_isEmpty
    have one : Nat.card PUnit.{u + 1} = 1 := Nat.card_unique
    have := h _ _ (small PEmpty PUnit zero inferInstance one).2.2
    omega
  · refine different _ _ Nat.card_pos Nat.card_pos ?_
    rw [← Nat.card_perm, ← Nat.card_perm, Nat.card_congr e.toEquiv]

end Arche.Drills.Items.WhichDoesNothing
