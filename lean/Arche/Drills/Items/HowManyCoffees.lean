import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.HowManyCoffees

/-!
Certificates for the drills of
`library/drills/dev.alg.closure.adjoint-exists.how-many-coffees.yaml`.

"The greatest `x` with a property" is Mathlib's `IsGreatest`: it has the property, and every other `x`
with the property is at most as large. For sets, "largest" is the same with inclusion as the order.
-/

/-! ### Is there a greatest one? -/

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/best-below-fifty`. Among the natural numbers
the greatest `x` with `3x ≤ 50` is `16`, the greatest with `x² ≤ 50` is `7`, and the greatest with
`2^x ≤ 50` is `5`. Then the values that the explanation names, on both sides of `50`. -/
theorem best_below_fifty :
    (IsGreatest {x : ℕ | 3 * x ≤ 50} 16 ∧ IsGreatest {x : ℕ | x ^ 2 ≤ 50} 7 ∧
      IsGreatest {x : ℕ | 2 ^ x ≤ 50} 5) ∧
    ((3 * 16 = 48 ∧ 3 * 17 = 51) ∧ (7 ^ 2 = 49 ∧ 8 ^ 2 = 64) ∧ (2 ^ 5 = 32 ∧ 2 ^ 6 = 64)) := by
  refine ⟨⟨⟨by simp, fun x hx => ?_⟩, ⟨by simp, fun x hx => ?_⟩, ⟨by simp, fun x hx => ?_⟩⟩,
    by norm_num⟩
  · simp only [Set.mem_ofPred_eq] at hx
    omega
  · simp only [Set.mem_ofPred_eq] at hx
    by_contra h
    nlinarith
  · simp only [Set.mem_ofPred_eq] at hx
    by_contra h
    have h6 : 2 ^ 6 ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- For every `y = 0, 1, 2, …` there is a greatest `x` with `f(x) ≤ y`. -/
def HasBestAnswers (f : ℕ → ℕ) : Prop := ∀ y, ∃ x, IsGreatest {x | f x ≤ y} x

/-- If every `x` is allowed, there is no greatest one. -/
theorem no_greatest {f : ℕ → ℕ} {y : ℕ} (h : ∀ x, f x ≤ y) : ¬ ∃ x, IsGreatest {x | f x ≤ y} x := by
  rintro ⟨x, -, hx⟩
  have := hx (h (x + 1))
  omega

theorem sqrt_greatest (y : ℕ) : IsGreatest {x | x ^ 2 ≤ y} (Nat.sqrt y) :=
  ⟨Nat.sqrt_le' y, fun _ hx => Nat.le_sqrt'.2 hx⟩

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/one-for-every-y`. Of the six maps exactly the
options 0 and 3, `x²` and half of `x` rounded down, have a greatest `x` with `f(x) ≤ y` for every `y`.
Then the reasons: for `x²` the answer is the root of `y`, rounded down; half of `x`, rounded down, is
at most `y` exactly when `x ≤ 2y + 1`; for `x + 1` and `2^x` nothing is allowed if `y = 0`; for the
map `0` all `x` are allowed for each `y`, and for the smaller of `x` and `5` all `x` are allowed if
`y ≥ 5`, so that there is no greatest one. -/
theorem one_for_every_y :
    (HasBestAnswers (fun x => x ^ 2) ∧ ¬ HasBestAnswers (fun x => x + 1) ∧
      ¬ HasBestAnswers (fun x => 2 ^ x) ∧ HasBestAnswers (fun x => ⌊(x : ℝ) / 2⌋₊) ∧
      ¬ HasBestAnswers (fun _ => 0) ∧ ¬ HasBestAnswers (fun x => min x 5)) ∧
    (∀ y : ℕ, IsGreatest {x : ℕ | x ^ 2 ≤ y} ⌊√(y : ℝ)⌋₊) ∧
    (∀ x y : ℕ, ⌊(x : ℝ) / 2⌋₊ ≤ y ↔ x ≤ 2 * y + 1) ∧
    (∀ x : ℕ, ¬ x + 1 ≤ 0) ∧ (∀ x : ℕ, ¬ 2 ^ x ≤ 0) ∧
    (∀ y : ℕ, (∀ _x : ℕ, 0 ≤ y) ∧ ¬ ∃ x : ℕ, IsGreatest {_x : ℕ | 0 ≤ y} x) ∧
    (∀ y : ℕ, 5 ≤ y → (∀ x : ℕ, min x 5 ≤ y) ∧ ¬ ∃ x : ℕ, IsGreatest {x : ℕ | min x 5 ≤ y} x) := by
  have half : ∀ x y : ℕ, ⌊(x : ℝ) / 2⌋₊ ≤ y ↔ x ≤ 2 * y + 1 := by
    intro x y
    rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity), div_lt_iff₀ (by norm_num)]
    norm_cast
    omega
  have two : ∀ x : ℕ, ¬ 2 ^ x ≤ 0 := fun x => by simp
  have five : ∀ y : ℕ, 5 ≤ y → ∀ x : ℕ, min x 5 ≤ y := fun y hy x => (min_le_right x 5).trans hy
  refine ⟨⟨fun y => ⟨_, sqrt_greatest y⟩, fun h => ?_, fun h => ?_, fun y => ⟨2 * y + 1, ?_, ?_⟩,
    fun h => no_greatest (fun _ => le_rfl) (h 0), fun h => no_greatest (five 5 le_rfl) (h 5)⟩,
    fun y => ?_, half, fun x => by omega, two,
    fun y => ⟨fun _ => y.zero_le, no_greatest (f := fun _ => 0) fun _ => y.zero_le⟩,
    fun y hy => ⟨five y hy, no_greatest (five y hy)⟩⟩
  · obtain ⟨x, hx, -⟩ := h 0
    exact absurd hx (Nat.not_succ_le_zero x)
  · obtain ⟨x, hx, -⟩ := h 0
    exact two x hx
  · exact (half _ _).2 le_rfl
  · exact fun x hx => (half x y).1 hx
  · rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact sqrt_greatest y

/-! ### Does it respect suprema? -/

/-- The map `f` turns the union of any collection of sets, finite or infinite, into the union of
the images, and the empty set into the empty set. The first part is asked for collections with at
least one member; the second part is the case of no member. -/
def RespectsUnions (f : Set ℕ → Set ℕ) : Prop :=
  (∀ 𝒜 : Set (Set ℕ), 𝒜.Nonempty → f (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, f A) ∧ f ∅ = ∅

/-- All `2a` with `a` in `A`. -/
def doubles (A : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, n = 2 * a}

/-- The even numbers in `A`. -/
def evens (A : Set ℕ) : Set ℕ := {n | n ∈ A ∧ Even n}

/-- `A ∪ {0}`. -/
def withZero (A : Set ℕ) : Set ℕ := A ∪ {0}

/-- `ℕ \ A`. -/
def outside (A : Set ℕ) : Set ℕ := Set.univ \ A

open Classical in
/-- `∅` if `A` is finite, and `ℕ` otherwise. -/
noncomputable def ifInfinite (A : Set ℕ) : Set ℕ := if A.Finite then ∅ else Set.univ

/-- All numbers that are at most as large as some number in `A`. -/
def below (A : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, n ≤ a}

/-- If each element of `f(A)` is there because of one element of `A`, then `f` respects unions. -/
theorem respects_of_pointwise {f : Set ℕ → Set ℕ} (h : ∀ A, f A = ⋃ a ∈ A, f {a}) :
    RespectsUnions f := by
  refine ⟨fun 𝒜 _ => ?_, by rw [h]; simp⟩
  ext n
  rw [h]
  simp only [Set.mem_iUnion, Set.mem_sUnion, exists_prop]
  constructor
  · rintro ⟨a, ⟨A, hA, ha⟩, hn⟩
    refine ⟨A, hA, ?_⟩
    rw [h]
    exact Set.mem_biUnion ha hn
  · rintro ⟨A, hA, hn⟩
    rw [h] at hn
    obtain ⟨a, ha, hn⟩ := Set.mem_iUnion₂.1 hn
    exact ⟨a, ⟨A, hA, ha⟩, hn⟩

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/unions-into-unions`. Exactly the options 0, 1
and 5 respect all unions and the empty set. Then the reasons: for these three, `f(A)` is the union of
the `f({a})` with `a` in `A`; the third map gives `{0}` for the empty set and the fourth gives `ℕ`; the
fifth sends each set with one element to `∅`, and the union of all these sets, which is `ℕ`, to `ℕ`.
The fifth passes the tests with the empty set and with two sets. -/
theorem unions_into_unions :
    (RespectsUnions doubles ∧ RespectsUnions evens ∧ ¬ RespectsUnions withZero ∧
      ¬ RespectsUnions outside ∧ ¬ RespectsUnions ifInfinite ∧ RespectsUnions below) ∧
    ((∀ A, doubles A = ⋃ a ∈ A, doubles {a}) ∧ (∀ A, evens A = ⋃ a ∈ A, evens {a}) ∧
      (∀ A, below A = ⋃ a ∈ A, below {a})) ∧
    (withZero ∅ = {0} ∧ outside ∅ = Set.univ) ∧
    ((∀ n, ifInfinite {n} = ∅) ∧ (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ ∧
      ifInfinite Set.univ = Set.univ) ∧
    (ifInfinite ∅ = ∅ ∧ ∀ A B, ifInfinite (A ∪ B) = ifInfinite A ∪ ifInfinite B) := by
  have h0 : ∀ A, doubles A = ⋃ a ∈ A, doubles {a} := fun A => by ext n; simp [doubles]
  have h1 : ∀ A, evens A = ⋃ a ∈ A, evens {a} := fun A => by ext n; simp [evens]
  have h5 : ∀ A, below A = ⋃ a ∈ A, below {a} := fun A => by ext n; simp [below]
  have z : withZero ∅ = {0} := by simp [withZero]
  have o : outside ∅ = Set.univ := by simp [outside]
  have s : ∀ n, ifInfinite {n} = ∅ := fun n => by simp [ifInfinite]
  have u : ifInfinite Set.univ = Set.univ := by simp [ifInfinite, Set.infinite_univ.not_finite]
  have c : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := Set.iUnion_of_singleton ℕ
  refine ⟨⟨respects_of_pointwise h0, respects_of_pointwise h1, fun h => ?_, fun h => ?_, fun h => ?_,
    respects_of_pointwise h5⟩, ⟨h0, h1, h5⟩, ⟨z, o⟩, ⟨s, c, u⟩, by simp [ifInfinite], fun A B => ?_⟩
  · exact (Set.singleton_nonempty 0).ne_empty (z.symm.trans h.2)
  · exact Set.univ_nonempty.ne_empty (o.symm.trans h.2)
  · have h' := h.1 (Set.range fun n : ℕ => ({n} : Set ℕ)) (Set.range_nonempty _)
    rw [Set.sUnion_range, c, u] at h'
    simp [s] at h'
  · by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [ifInfinite, Set.finite_union, hA, hB]

/-- There is a map `g` such that `f(x) ≤ y` holds exactly when `x ≤ g(y)`. -/
def HasPartner {L Q : Type*} [LE L] [LE Q] (f : L → Q) : Prop :=
  ∃ g : Q → L, ∀ x y, f x ≤ y ↔ x ≤ g y

/-- `f` sends the supremum of each subset to the supremum of its image. -/
def RespectsSuprema {L Q : Type*} [Preorder L] [Preorder Q] (f : L → Q) : Prop :=
  ∀ (S : Set L) (s : L), IsLUB S s → IsLUB (f '' S) (f s)

/-- In `{0, …, m}` every subset has a supremum. -/
theorem exists_sup {m : ℕ} (S : Set (Fin (m + 1))) : ∃ s, IsLUB S s := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, by simp [IsLUB, IsLeast, lowerBounds]⟩
  · obtain ⟨s, hs⟩ := S.toFinite.exists_maximal hS
    exact ⟨s, IsGreatest.isLUB ⟨hs.1, fun x hx => (le_total x s).elim id fun h => hs.2 hx h⟩⟩

theorem partner_suprema {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)} (h : HasPartner f) :
    RespectsSuprema f := by
  obtain ⟨g, hg⟩ := h
  exact fun S s hs => GaloisConnection.isLUB_l_image (u := g) hg hs

theorem suprema_order {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)} (h : RespectsSuprema f) :
    f 0 = 0 ∧ Monotone f := by
  constructor
  · have h0 := h ∅ 0 (by simp [IsLUB, IsLeast, lowerBounds])
    rw [Set.image_empty] at h0
    exact le_antisymm (h0.2 (by simp)) (Fin.zero_le _)
  · intro x x' hx
    have h1 := h {x, x'} x' ⟨by simp [hx], fun b hb => hb (by simp)⟩
    exact h1.1 ⟨x, by simp, rfl⟩

theorem order_partner {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)} (h : f 0 = 0 ∧ Monotone f) :
    HasPartner f := by
  have best : ∀ y, ∃ s, IsGreatest {x | f x ≤ y} s := fun y => by
    obtain ⟨s, hs⟩ := Set.Finite.exists_maximal (Set.toFinite {x | f x ≤ y})
      ⟨0, by simp [h.1]⟩
    exact ⟨s, hs.1, fun x hx => (le_total x s).elim id fun h => hs.2 hx h⟩
  choose g hg using best
  exact ⟨g, fun x y => ⟨fun hx => (hg y).2 hx, fun hx => (h.2 hx).trans (hg y).1⟩⟩

theorem partner_iff {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    HasPartner f ↔ f 0 = 0 ∧ Monotone f :=
  ⟨fun h => suprema_order (partner_suprema h), order_partner⟩

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/count-the-maps`. `Fin 2` is `{0, 1}` and `Fin 3`
is `{0, 1, 2}`, with the usual order. Of the maps from `{0, 1}` to `{0, 1, 2}` exactly `3` have such a
partner `g`, and of the maps from `{0, 1, 2}` to itself exactly `6`.
Then the reasons, for any two sets `{0, …, m}` and `{0, …, k}`: every subset has a supremum; `f` has a
partner exactly when it respects suprema, and exactly when `f(0) = 0` and `f` respects the order. In
the first case every value of `f(1)` occurs with exactly one such map; in the second the condition is
`f(0) = 0` and `f(1) ≤ f(2)`, and there are `6` pairs `a ≤ b`. -/
theorem count_the_maps :
    ({f : Fin 2 → Fin 3 | HasPartner f}.ncard = 3 ∧
      {f : Fin 3 → Fin 3 | HasPartner f}.ncard = 6) ∧
    (∀ (m : ℕ) (S : Set (Fin (m + 1))), ∃ s, IsLUB S s) ∧
    (∀ (m k : ℕ) (f : Fin (m + 1) → Fin (k + 1)), (HasPartner f ↔ RespectsSuprema f) ∧
      (RespectsSuprema f ↔ f 0 = 0 ∧ Monotone f)) ∧
    (∀ a : Fin 3, ∃! f : Fin 2 → Fin 3, HasPartner f ∧ f 1 = a) ∧
    (∀ f : Fin 3 → Fin 3, HasPartner f ↔ f 0 = 0 ∧ f 1 ≤ f 2) ∧
    {p : Fin 3 × Fin 3 | p.1 ≤ p.2}.ncard = 6 := by
  have a2 : ∀ f : Fin 2 → Fin 3, HasPartner f ↔ f 0 = 0 := fun f => by
    rw [partner_iff, Fin.monotone_iff_le_succ]
    simp +contextual
  have a3 : ∀ f : Fin 3 → Fin 3, HasPartner f ↔ f 0 = 0 ∧ f 1 ≤ f 2 := fun f => by
    rw [partner_iff, Fin.monotone_iff_le_succ]
    simp +contextual [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, fun m S => exists_sup S, fun m k f =>
    ⟨⟨partner_suprema, fun h => order_partner (suprema_order h)⟩,
      ⟨suprema_order, fun h => partner_suprema (order_partner h)⟩⟩, ?_, a3, ?_⟩
  · simp only [a2]
    rw [Set.ncard_eq_toFinset_card']
    decide
  · simp only [a3]
    rw [Set.ncard_eq_toFinset_card']
    decide
  · simp only [a2]
    intro a
    refine ⟨![0, a], by simp, fun f hf => ?_⟩
    ext i
    fin_cases i <;> simp [hf.1, hf.2]
  · rw [Set.ncard_eq_toFinset_card']
    decide

/-! ### The largest set -/

/-- The four elements `p, q, r, s`. -/
inductive Four | p | q | r | s
  deriving DecidableEq, Fintype

/-- The map `h` with `h(1) = h(2) = p`, `h(3) = h(4) = q` and `h(5) = r`. Only its values at `1, …, 5` are
ever used. -/
def h (x : ℕ) : Four := if x ≤ 2 then .p else if x ≤ 4 then .q else .r

/-- The set `h⁻¹(C)`, as a subset of `{1, 2, 3, 4, 5}`. -/
def preimage (C : Finset Four) : Finset ℕ := (Finset.Icc 1 5).filter fun x => h x ∈ C

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/largest-with-small-preimage`. The largest `C`
with `h⁻¹(C) ⊆ A` is `{p, s}`, `{s}` and `{p, r, s}` in the three cases, with `2`, `1` and `3` elements.
Then the values of `h`, the rule for every `A`, that `C` is allowed exactly when everything that is sent
to an element of `C` lies in `A`, and that nothing is sent to `s`. -/
theorem largest_with_small_preimage :
    (IsGreatest {C | preimage C ⊆ {1, 2, 3}} {.p, .s} ∧ ({.p, .s} : Finset Four).card = 2) ∧
    (IsGreatest {C | preimage C ⊆ ∅} {.s} ∧ ({.s} : Finset Four).card = 1) ∧
    (IsGreatest {C | preimage C ⊆ {1, 2, 5}} {.p, .r, .s} ∧
      ({.p, .r, .s} : Finset Four).card = 3) ∧
    (h 1 = .p ∧ h 2 = .p ∧ h 3 = .q ∧ h 4 = .q ∧ h 5 = .r) ∧
    (∀ (A : Finset ℕ) (C : Finset Four),
      preimage C ⊆ A ↔ ∀ y ∈ C, ∀ x ∈ Finset.Icc 1 5, h x = y → x ∈ A) ∧
    (∀ x ∈ Finset.Icc 1 5, h x ≠ .s) := by
  refine ⟨⟨⟨?_, ?_⟩, rfl⟩, ⟨⟨?_, ?_⟩, rfl⟩, ⟨⟨?_, ?_⟩, rfl⟩, by decide, fun A C => ?_, by decide⟩
  · change preimage _ ⊆ _; decide
  · change ∀ C, preimage C ⊆ _ → C ⊆ _; decide
  · change preimage _ ⊆ _; decide
  · change ∀ C, preimage C ⊆ _ → C ⊆ _; decide
  · change preimage _ ⊆ _; decide
  · change ∀ C, preimage C ⊆ _ → C ⊆ _; decide
  · simp only [preimage, Finset.subset_iff, Finset.mem_filter]
    exact ⟨fun k y hy x hx e => k ⟨hx, e ▸ hy⟩, fun k x hx => k _ hx.2 x hx.1 rfl⟩

/-- The subsets `C` of `{1, …, 6}` with `C ∩ A ⊆ B`. -/
def Allowed (A B : Finset ℕ) : Set (Finset ℕ) := {C | C ⊆ Finset.Icc 1 6 ∧ C ∩ A ⊆ B}

/-- The largest `C` consists of the elements that are outside `A` or in `B`. -/
theorem allowed_greatest (A : Finset ℕ) {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 6) :
    IsGreatest (Allowed A B) (Finset.Icc 1 6 \ A ∪ B) := by
  refine ⟨⟨Finset.union_subset Finset.sdiff_subset hB, fun x hx => ?_⟩, fun C hC x hx => ?_⟩
  · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
    tauto
  · by_cases hA : x ∈ A
    · exact Finset.mem_union_right _ (hC.2 (Finset.mem_inter.2 ⟨hx, hA⟩))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hC.1 hx, hA⟩)

/-- Drill `dev.alg.closure.adjoint-exists.how-many-coffees/largest-with-small-overlap`. In the three cases
the largest subset `C` of `{1, …, 6}` with `C ∩ A ⊆ B` is `{3, 4, 5, 6}`, the whole set, and `{2} = B`,
with `4`, `6` and `1` elements. Then the rule for all subsets `A` and `B`: the largest `C` consists of the
elements that are outside `A` or in `B`. If `A` is empty, there is no condition on `C`; if `A` is the
whole set, nothing is outside `A`, and the largest `C` is `B`. -/
theorem largest_with_small_overlap :
    (IsGreatest (Allowed {1, 2, 3, 4} {3, 4, 5}) {3, 4, 5, 6} ∧
      ({3, 4, 5, 6} : Finset ℕ).card = 4) ∧
    (IsGreatest (Allowed ∅ ∅) {1, 2, 3, 4, 5, 6} ∧ ({1, 2, 3, 4, 5, 6} : Finset ℕ).card = 6) ∧
    (IsGreatest (Allowed {1, 2, 3, 4, 5, 6} {2}) {2} ∧ ({2} : Finset ℕ).card = 1) ∧
    (∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 6 → B ⊆ Finset.Icc 1 6 →
      IsGreatest (Allowed A B) (Finset.Icc 1 6 \ A ∪ B)) ∧
    (∀ B C : Finset ℕ, C ∩ ∅ ⊆ B) ∧
    (Finset.Icc 1 6 \ {1, 2, 3, 4, 5, 6} = ∅ ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 6 → IsGreatest (Allowed {1, 2, 3, 4, 5, 6} B) B) := by
  have e : Finset.Icc 1 6 \ {1, 2, 3, 4, 5, 6} = ∅ := by decide
  have full : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 6 →
      IsGreatest (Allowed {1, 2, 3, 4, 5, 6} B) B := fun B hB => by
    have := allowed_greatest {1, 2, 3, 4, 5, 6} hB
    rwa [e, Finset.empty_union] at this
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨full _ (by decide), rfl⟩, fun A B _ hB => allowed_greatest A hB,
    fun B C => by simp, e, full⟩
  · have := allowed_greatest {1, 2, 3, 4} (B := {3, 4, 5}) (by decide)
    rwa [show Finset.Icc 1 6 \ {1, 2, 3, 4} ∪ {3, 4, 5} = ({3, 4, 5, 6} : Finset ℕ) by decide] at this
  · have := allowed_greatest ∅ (B := ∅) (by decide)
    rwa [show Finset.Icc 1 6 \ ∅ ∪ ∅ = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide] at this

end Arche.Drills.Items.HowManyCoffees
