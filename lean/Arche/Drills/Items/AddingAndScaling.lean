import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AddingAndScaling

/-!
Certificates for the drills of `library/drills/dev.lin.spaces.laws.adding-and-scaling.yaml`.

Vector spaces, subspaces and linear maps are Mathlib's `Module` over a `Field`, `Submodule` and
`IsLinearMap`.
-/

/-! ### Two lists instead of all -/

/-- A list `a 1, a 2, a 3, …` in which each term, from the third on, is the sum of the two before it.
The value `a 0` plays no part. -/
def IsGood {M : Type*} [Add M] (a : ℕ → M) : Prop :=
  ∀ n, 1 ≤ n → a (n + 2) = a (n + 1) + a n

/-- The list of this kind that starts with `x, y`: its terms number `1` and `2` are `x` and `y`. -/
def start {M : Type*} [AddCommGroup M] (x y : M) : ℕ → M
  | 0 => y - x
  | 1 => x
  | n + 2 => start x y (n + 1) + start x y n

theorem start_good {M : Type*} [AddCommGroup M] (x y : M) : IsGood (start x y) :=
  fun _ _ => rfl

theorem start_two {M : Type*} [AddCommGroup M] (x y : M) : start x y 2 = y := by
  simp [start]

/-- The first two terms decide all others, so every list of this kind is `x` times the list
`1, 0, 1, 1, 2, …` plus `y` times the list `0, 1, 1, 2, 3, …`. -/
theorem good_eq {a : ℕ → ℝ} (h : IsGood a) :
    ∀ n, 1 ≤ n → a n = a 1 * start 1 0 n + a 2 * start 0 1 n := by
  have key : ∀ n, a (n + 1) = a 1 * start 1 0 (n + 1) + a 2 * start 0 1 (n + 1) ∧
      a (n + 2) = a 1 * start 1 0 (n + 2) + a 2 * start 0 1 (n + 2) := by
    intro n
    induction n with
    | zero => constructor <;> simp [start]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : a (n + 3) = a (n + 2) + a (n + 1) := h (n + 1) (by omega)
      have e1 : start (1 : ℝ) 0 (n + 3) = start 1 0 (n + 2) + start 1 0 (n + 1) := rfl
      have e2 : start (0 : ℝ) 1 (n + 3) = start 0 1 (n + 2) + start 0 1 (n + 1) := rfl
      change a (n + 3) = a 1 * start 1 0 (n + 3) + a 2 * start 0 1 (n + 3)
      rw [e, e1, e2, ih.1, ih.2]
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1

/-- From the sixth place on, three times the term of `1, 0, 1, 1, 2, …` is less than twice the term of
`0, 1, 1, 2, 3, …`. -/
theorem ratio_late (n : ℕ) :
    3 * start (1 : ℝ) 0 (n + 6) < 2 * start 0 1 (n + 6) ∧
      3 * start (1 : ℝ) 0 (n + 7) < 2 * start 0 1 (n + 7) := by
  induction n with
  | zero => constructor <;> norm_num [start]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : start (1 : ℝ) 0 (n + 8) = start 1 0 (n + 7) + start 1 0 (n + 6) := rfl
    have e2 : start (0 : ℝ) 1 (n + 8) = start 0 1 (n + 7) + start 0 1 (n + 6) := rfl
    change 3 * start (1 : ℝ) 0 (n + 8) < 2 * start 0 1 (n + 8)
    rw [e1, e2]
    linarith [ih.1, ih.2]

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/first-six`. In every list of real numbers of this kind
the sum of the first six terms is `4` times the fifth term (and so in every commutative group). For no
other real factor `c` and no other place `k`, early or late, is the sum always `c` times the term at the
place `k`. The two test lists have the sums `8` and `12` and the fifth terms `2` and `3`, every list is
made of these two, and only at the fifth place do their terms stand in the ratio `8 : 12`. -/
theorem first_six :
    (∀ (c : ℝ) (k : ℕ), 1 ≤ k →
      ((∀ a : ℕ → ℝ, IsGood a → a 1 + a 2 + a 3 + a 4 + a 5 + a 6 = c * a k) ↔ c = 4 ∧ k = 5)) ∧
    (∀ (M : Type*) [AddCommGroup M] (a : ℕ → M), IsGood a →
      a 1 + a 2 + a 3 + a 4 + a 5 + a 6 = 4 • a 5) ∧
    ([1, 2, 3, 4, 5, 6].map (start (1 : ℤ) 0) = [1, 0, 1, 1, 2, 3] ∧
      ([1, 2, 3, 4, 5, 6].map (start (1 : ℤ) 0)).sum = 8) ∧
    ([1, 2, 3, 4, 5, 6].map (start (0 : ℤ) 1) = [0, 1, 1, 2, 3, 5] ∧
      ([1, 2, 3, 4, 5, 6].map (start (0 : ℤ) 1)).sum = 12) ∧
    (∀ a : ℕ → ℝ, IsGood a → ∀ n, 1 ≤ n → a n = a 1 * start 1 0 n + a 2 * start 0 1 n) ∧
    (∀ k, 1 ≤ k → (12 * start (1 : ℝ) 0 k = 8 * start 0 1 k ↔ k = 5)) := by
  have general : ∀ (M : Type _) [AddCommGroup M] (a : ℕ → M), IsGood a →
      a 1 + a 2 + a 3 + a 4 + a 5 + a 6 = 4 • a 5 := by
    intro M _ a h
    have h3 : a 3 = a 2 + a 1 := h 1 le_rfl
    have h4 : a 4 = a 3 + a 2 := h 2 (by omega)
    have h5 : a 5 = a 4 + a 3 := h 3 (by omega)
    have h6 : a 6 = a 5 + a 4 := h 4 (by omega)
    rw [h6, h5, h4, h3]
    abel
  have real : ∀ a : ℕ → ℝ, IsGood a → a 1 + a 2 + a 3 + a 4 + a 5 + a 6 = 4 * a 5 := by
    intro a h
    have h3 : a 3 = a 2 + a 1 := h 1 le_rfl
    have h4 : a 4 = a 3 + a 2 := h 2 (by omega)
    have h5 : a 5 = a 4 + a 3 := h 3 (by omega)
    have h6 : a 6 = a 5 + a 4 := h 4 (by omega)
    linarith
  have ratio : ∀ k, 1 ≤ k → (12 * start (1 : ℝ) 0 k = 8 * start 0 1 k ↔ k = 5) := by
    intro k hk
    constructor
    · intro e
      by_contra hne
      rcases Nat.lt_or_ge k 6 with h | h
      · interval_cases k <;> first | exact hne rfl | norm_num [start] at e
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
        linarith [(ratio_late m).1]
    · rintro rfl
      norm_num [start]
  refine ⟨fun c k hk => ⟨fun h => ?_, ?_⟩, general, by decide, by decide, fun a h => good_eq h, ratio⟩
  · have hE := h _ (start_good 1 0)
    have hF := h _ (start_good 0 1)
    have sE : start (1 : ℝ) 0 1 + start (1 : ℝ) 0 2 + start (1 : ℝ) 0 3 + start (1 : ℝ) 0 4 +
        start (1 : ℝ) 0 5 + start (1 : ℝ) 0 6 = 8 := by norm_num [start]
    have sF : start (0 : ℝ) 1 1 + start (0 : ℝ) 1 2 + start (0 : ℝ) 1 3 + start (0 : ℝ) 1 4 +
        start (0 : ℝ) 1 5 + start (0 : ℝ) 1 6 = 12 := by norm_num [start]
    rw [sE] at hE
    rw [sF] at hF
    have k5 : k = 5 := (ratio k hk).1 (by rw [hE, hF]; ring)
    subst k5
    have e5 : start (1 : ℝ) 0 5 = 2 := by norm_num [start]
    rw [e5] at hE
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact real

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/goes-along`. The four claims are true for the lists
`1, 0, 1, 1, 2, …` and `0, 1, 1, 2, 3, …`. The first and the last are true for every list of real numbers
of this kind. The claim `a₁a₂ = 0` fails for the list that starts with `1, 1`, and it and the claim with
absolute values fail for the list `1, -1, 0, -1, …`. -/
theorem goes_along :
    (∀ a : ℕ → ℝ, a = start 1 0 ∨ a = start 0 1 →
      a 1 + a 4 = 2 * a 3 ∧ a 1 * a 2 = 0 ∧ |a 3| = |a 1| + |a 2| ∧
        a 1 + a 2 + a 3 + a 4 + a 5 = a 7 - a 2) ∧
    (∀ a : ℕ → ℝ, IsGood a → a 1 + a 4 = 2 * a 3) ∧
    (¬ ∀ a : ℕ → ℝ, IsGood a → a 1 * a 2 = 0) ∧
    (¬ ∀ a : ℕ → ℝ, IsGood a → |a 3| = |a 1| + |a 2|) ∧
    (∀ a : ℕ → ℝ, IsGood a → a 1 + a 2 + a 3 + a 4 + a 5 = a 7 - a 2) ∧
    (start (1 : ℝ) 1 1 * start (1 : ℝ) 1 2 = 1) ∧
    ([1, 2, 3, 4].map (start (1 : ℤ) (-1)) = [1, -1, 0, -1]) ∧
    (∀ a : ℕ → ℝ, a = start 1 (-1) → a 1 * a 2 = -1 ∧ |a 3| = 0 ∧ |a 1| + |a 2| = 2) := by
  have bad : ∀ a : ℕ → ℝ, a = start 1 (-1) → a 1 * a 2 = -1 ∧ |a 3| = 0 ∧ |a 1| + |a 2| = 2 := by
    rintro a rfl
    norm_num [start]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, ?_, by norm_num [start], by decide, bad⟩
  · rintro a (rfl | rfl) <;> norm_num [start]
  · intro a h
    have h3 : a 3 = a 2 + a 1 := h 1 le_rfl
    have h4 : a 4 = a 3 + a 2 := h 2 (by omega)
    linarith
  · have := h _ (start_good 1 (-1))
    linarith [(bad _ rfl).1]
  · have := h _ (start_good 1 (-1))
    linarith [(bad _ rfl).2.1, (bad _ rfl).2.2]
  · intro a h
    have h3 : a 3 = a 2 + a 1 := h 1 le_rfl
    have h4 : a 4 = a 3 + a 2 := h 2 (by omega)
    have h5 : a 5 = a 4 + a 3 := h 3 (by omega)
    have h6 : a 6 = a 5 + a 4 := h 4 (by omega)
    have h7 : a 7 = a 6 + a 5 := h 5 (by omega)
    linarith

/-! ### One place at a time -/

/-- The five numbers `1, 2, 3, 4, 5`. -/
abbrev Five : Type := Finset.Icc 1 5

/-- A subset of `X` as a function with values in the field with two elements: `1` on the subset and `0`
elsewhere. -/
def ind {X : Type*} [DecidableEq X] (S : Finset X) : X → ZMod 2 := fun x => if x ∈ S then 1 else 0

/-- The subset of the five numbers with the elements in the list `S`. -/
def sub (S : Finset ℕ) : Finset Five := Finset.univ.filter fun x => x.1 ∈ S

/-- The number of elements of the subset that a function describes. -/
def size (f : Five → ZMod 2) : ℕ := (Finset.univ.filter fun x => f x = 1).card

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/sets-as-functions`. With `A = {1, 2, 3}`,
`B = {2, 3, 4}` and `C = {1, 4, 5}` the sums `A + B`, `A + A` and `A + B + C` have `2`, `0` and `1`
elements: they are `{1, 4}`, the empty set and `{5}`. For finite subsets of any set: a sum of finitely many has
the value `1` exactly at the places that lie in an odd number of them, the sum of two consists of the
elements in exactly one of them, every subset is its own negative, and every function with values in this
field on a finite set comes from exactly one subset. -/
theorem sets_as_functions :
    (size (ind (sub {1, 2, 3}) + ind (sub {2, 3, 4})) = 2 ∧
      size (ind (sub {1, 2, 3}) + ind (sub {1, 2, 3})) = 0 ∧
      size (ind (sub {1, 2, 3}) + ind (sub {2, 3, 4}) + ind (sub {1, 4, 5})) = 1) ∧
    (ind (sub {1, 2, 3}) + ind (sub {2, 3, 4}) = ind (sub {1, 4}) ∧
      ind (sub {1, 2, 3}) + ind (sub {1, 2, 3}) = ind (sub ∅) ∧
      ind (sub {1, 4}) + ind (sub {1, 4, 5}) = ind (sub {5})) ∧
    (∀ (X I : Type*) [DecidableEq X] [Fintype I] (S : I → Finset X) (x : X),
      (∑ i, ind (S i)) x = 1 ↔ Odd (Finset.univ.filter fun i => x ∈ S i).card) ∧
    (∀ (X : Type*) [DecidableEq X] (S T : Finset X) (x : X),
      (ind S + ind T) x = 1 ↔ (x ∈ S ∧ x ∉ T ∨ x ∈ T ∧ x ∉ S)) ∧
    (∀ (X : Type*) [DecidableEq X] (S : Finset X), ind S + ind S = 0 ∧ -ind S = ind S) ∧
    (∀ (X : Type*) [DecidableEq X] [Fintype X] (f : X → ZMod 2), ∃! S : Finset X, ind S = f) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro X I _ _ S x
    rw [Finset.sum_apply]
    simp only [ind]
    rw [Finset.sum_boole]
    exact ZMod.natCast_eq_one_iff_odd
  · intro X _ S T x
    by_cases h : x ∈ S <;> by_cases k : x ∈ T <;> simp [ind, h, k]
  · intro X _ S
    constructor
    · funext x
      by_cases h : x ∈ S <;> simp [ind, h]
      decide
    · funext x
      by_cases h : x ∈ S <;> simp [ind, h]
  · intro X _ _ f
    have two : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
    refine ⟨Finset.univ.filter fun x => f x = 1, ?_, ?_⟩
    · funext x
      by_cases h : f x = 1
      · simp [ind, h]
      · simp [ind, two _ h]
    · rintro S rfl
      ext x
      by_cases h : x ∈ S <;> simp [ind, h]

/-! ### Closed or not -/

/-- A subset of a vector space is a subspace. -/
def IsSubspace (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Set V) : Prop :=
  ∃ W : Submodule K V, (W : Set V) = S

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/which-subspaces`. Among the functions from the real
numbers to the real numbers, those with `f 0 = 0`, the even ones and the bounded ones are subspaces.
Those with `f 0 = 1` are not, and the zero function is not among them. The increasing ones are not: they
contain `x ↦ x` but not `x ↦ -x`. Bounds `c` and `d` for `f` and `g` give the bound `c + |r|d` for
`f + rg`. -/
theorem which_subspaces :
    IsSubspace ℝ {f : ℝ → ℝ | f 0 = 0} ∧
    ¬ IsSubspace ℝ {f : ℝ → ℝ | f 0 = 1} ∧
    IsSubspace ℝ {f : ℝ → ℝ | ∀ x, f (-x) = f x} ∧
    ¬ IsSubspace ℝ {f : ℝ → ℝ | ∀ x y, x ≤ y → f x ≤ f y} ∧
    IsSubspace ℝ {f : ℝ → ℝ | ∃ a b, ∀ x, a ≤ f x ∧ f x ≤ b} ∧
    (0 : ℝ → ℝ) ∉ {f : ℝ → ℝ | f 0 = 1} ∧
    ((fun x => x) ∈ {f : ℝ → ℝ | ∀ x y, x ≤ y → f x ≤ f y} ∧
      (-1 : ℝ) • (fun x => x) ∉ {f : ℝ → ℝ | ∀ x y, x ≤ y → f x ≤ f y}) ∧
    (∀ (f g : ℝ → ℝ) (c d r : ℝ), (∀ x, |f x| ≤ c) → (∀ x, |g x| ≤ d) →
      ∀ x, |(f + r • g) x| ≤ c + |r| * d) := by
  have bound : ∀ (f g : ℝ → ℝ) (c d r : ℝ), (∀ x, |f x| ≤ c) → (∀ x, |g x| ≤ d) →
      ∀ x, |(f + r • g) x| ≤ c + |r| * d := by
    intro f g c d r hf hg x
    calc |f x + r * g x| ≤ |f x| + |r * g x| := abs_add_le _ _
      _ = |f x| + |r| * |g x| := by rw [abs_mul]
      _ ≤ c + |r| * d := add_le_add (hf x) (mul_le_mul_of_nonneg_left (hg x) (abs_nonneg r))
  have abs_form : ∀ f : ℝ → ℝ, (∃ a b, ∀ x, a ≤ f x ∧ f x ≤ b) ↔ ∃ c, ∀ x, |f x| ≤ c := by
    intro f
    constructor
    · rintro ⟨a, b, h⟩
      exact ⟨max |a| |b|, fun x => abs_le_max_abs_abs (h x).1 (h x).2⟩
    · rintro ⟨c, h⟩
      exact ⟨-c, c, fun x => abs_le.1 (h x)⟩
  have up : (fun x => x) ∈ {f : ℝ → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := fun _ _ h => h
  have down : (-1 : ℝ) • (fun x => x) ∉ {f : ℝ → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    intro h
    have := h 0 1 zero_le_one
    norm_num at this
  have zero : (0 : ℝ → ℝ) ∉ {f : ℝ → ℝ | f 0 = 1} := by simp
  refine ⟨⟨{ carrier := {f | f 0 = 0}, zero_mem' := rfl, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩, ?_,
    ⟨{ carrier := {f | ∀ x, f (-x) = f x}, zero_mem' := fun _ => rfl, add_mem' := ?_,
       smul_mem' := ?_ }, rfl⟩, ?_,
    ⟨{ carrier := {f | ∃ a b, ∀ x, a ≤ f x ∧ f x ≤ b}, zero_mem' := ⟨0, 0, fun _ => by simp⟩,
       add_mem' := ?_, smul_mem' := ?_ }, rfl⟩, zero, ⟨up, down⟩, bound⟩
  · intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg
    simp [hf, hg]
  · intro r f hf
    simp only [Set.mem_ofPred_eq] at hf
    simp [hf]
  · rintro ⟨W, hW⟩
    exact zero (hW ▸ W.zero_mem)
  · intro f g hf hg x
    simp [hf x, hg x]
  · intro r f hf x
    simp [hf x]
  · rintro ⟨W, hW⟩
    rw [← hW] at up down
    exact down (W.smul_mem _ up)
  · rintro f g ⟨a, b, hf⟩ ⟨a', b', hg⟩
    exact ⟨a + a', b + b', fun x => ⟨add_le_add (hf x).1 (hg x).1, add_le_add (hf x).2 (hg x).2⟩⟩
  · intro r f hf
    obtain ⟨c, hc⟩ := (abs_form f).1 hf
    refine (abs_form _).2 ⟨0 + |r| * c, fun x => ?_⟩
    have := bound 0 f 0 c r (fun x => by simp) hc x
    simpa using this

/-- Over the remainders by a prime `p` the multiple by the remainder `r` is a sum of `r` equal summands,
and `v + (p - 1)v = 0`. -/
theorem mult (p : ℕ) [hp : Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (v : V) :
    (∀ r : ZMod p, r • v = r.val • v) ∧ v + (p - 1) • v = 0 := by
  refine ⟨fun r => ?_, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  · have h : v + (p - 1) • v = p • v := by
      conv_rhs => rw [← Nat.sub_add_cancel hp.out.one_le, succ_nsmul']
    rw [h, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/only-sums`. Let `K` be the field of the remainders on
division by a prime number `p`. In every vector space over `K` a non-empty subset that is closed under
sums is a subspace. The multiple by the remainder `r` is a sum of `r` equal summands, and
`v + (p - 1)v = 0`. Over the rational numbers this is false: the numbers `1, 2, 3, …` are non-empty and
closed under sums, and are not a subspace. -/
theorem only_sums :
    (∀ (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (S : Set V),
      S.Nonempty → (∀ v ∈ S, ∀ w ∈ S, v + w ∈ S) → IsSubspace (ZMod p) S) ∧
    (∀ (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (v : V),
      (∀ r : ZMod p, r • v = ∑ _i ∈ Finset.range r.val, v) ∧ v + (p - 1) • v = 0) ∧
    (∃ S : Set ℚ, S = {q : ℚ | ∃ n : ℕ, 1 ≤ n ∧ q = (n : ℚ)} ∧ S.Nonempty ∧
      (∀ v ∈ S, ∀ w ∈ S, v + w ∈ S) ∧ ¬ IsSubspace ℚ S) := by
  refine ⟨?_, fun p _ V _ _ v => ⟨fun r => ?_, (mult p V v).2⟩, ?_⟩
  · intro p hp V _ _ S ⟨v₀, h₀⟩ add
    have pos : ∀ v ∈ S, ∀ n : ℕ, (n + 1) • v ∈ S := by
      intro v hv n
      induction n with
      | zero => simpa using hv
      | succ n ih => rw [succ_nsmul]; exact add _ ih _ hv
    have zero : (0 : V) ∈ S := by
      have h := pos v₀ h₀ (p - 1)
      rwa [succ_nsmul', (mult p V v₀).2] at h
    refine ⟨{ carrier := S, zero_mem' := zero, add_mem' := fun hv hw => add _ hv _ hw,
              smul_mem' := fun r v hv => ?_ }, rfl⟩
    rw [(mult p V v).1 r]
    rcases Nat.eq_zero_or_pos r.val with h | h
    · rw [h, zero_smul]
      exact zero
    · obtain ⟨n, hn⟩ : ∃ n, r.val = n + 1 := ⟨r.val - 1, by omega⟩
      rw [hn]
      exact pos v hv n
  · rw [(mult p V v).1 r, Finset.sum_const, Finset.card_range]
  · refine ⟨_, rfl, ⟨1, 1, le_rfl, by simp⟩, ?_, ?_⟩
    · rintro v ⟨m, hm, rfl⟩ w ⟨n, hn, rfl⟩
      exact ⟨m + n, by omega, by push_cast; rfl⟩
    · rintro ⟨W, hW⟩
      have h : (0 : ℚ) ∈ {q : ℚ | ∃ n : ℕ, 1 ≤ n ∧ q = n} := hW ▸ W.zero_mem
      obtain ⟨n, hn, h0⟩ := h
      have : n = 0 := by exact_mod_cast h0.symm
      omega

/-! ### Divide with care -/

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/cancel-the-vector`. In every vector space each line but
the third follows from the line before it. The third does not: in every vector space over every field
there are `r`, `s` and `v` with `rv = sv` and `(r - s)v = 0`, but `r - s ≠ 0`, namely with `v = 0`, and
this also refutes the claim. From `(r - s)v = 0` follows only that `r - s = 0` or `v = 0`. If `v = 0`,
then `rv = sv` for all `r` and `s`, and for `v ≠ 0` the claim is true. -/
theorem cancel_the_vector (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ (r s : K) (v : V), r • v = s • v → r • v - s • v = 0) ∧
    (∀ (r s : K) (v : V), r • v - s • v = 0 → (r - s) • v = 0) ∧
    (∃ (r s : K) (v : V), r • v = s • v ∧ (r - s) • v = 0 ∧ r - s ≠ 0 ∧ r ≠ s) ∧
    (∀ r s : K, r - s = 0 → r = s) ∧
    (∀ (r s : K) (v : V), (r - s) • v = 0 ↔ r - s = 0 ∨ v = 0) ∧
    (∀ (r s : K) (v : V), v = 0 → r • v = s • v) ∧
    (∀ (r s : K) (v : V), v ≠ 0 → r • v = s • v → r = s) := by
  refine ⟨fun r s v h => sub_eq_zero.2 h, fun r s v h => by rw [sub_smul, h],
    ⟨1, 0, 0, by simp, by simp, by simp, one_ne_zero⟩, fun r s h => sub_eq_zero.1 h,
    fun r s v => smul_eq_zero, ?_, ?_⟩
  · rintro r s v rfl
    simp
  · intro r s v hv h
    have h0 : (r - s) • v = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv)

/-! ### What the addition allows -/

universe u

/-- There are a field (in the universe `u`) and a scaling that make the commutative group `A`, with its
own addition, a vector space. -/
def Scalable (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (K : Type u) (_ : Field K), Nonempty (Module K A)

/-- Whatever the field and the scaling are, twice `v` is `v + v` and three times `v` is `v + v + v`. -/
theorem two_three (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (v : A) :
    (2 : K) • v = v + v ∧ (3 : K) • v = v + v + v := by
  refine ⟨two_smul K v, ?_⟩
  rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/which-can-be-scaled`. A field and a scaling exist for
the remainders by `5` and for the pairs of remainders by `3`, and none exist for the remainders by `6`
and by `9`, in whatever universe one looks for the field. If a field did scale the remainders by `6`,
then `2 = 0` in it, against `1 + 1 ≠ 0`; if one scaled the remainders by `9`, then `3 = 0` in it, against
`1 + 1 + 1 ≠ 0`. -/
theorem which_can_be_scaled :
    Scalable.{u} (ZMod 5) ∧
    ¬ Scalable.{u} (ZMod 6) ∧
    ¬ Scalable.{u} (ZMod 9) ∧
    Scalable.{u} (ZMod 3 × ZMod 3) ∧
    (∀ (K : Type u) [Field K] [Module K (ZMod 6)], (2 : K) = 0) ∧
    ((3 : ZMod 6) + 3 = 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (1 : ZMod 6) + 1 ≠ 0) ∧
    (∀ (K : Type u) [Field K] [Module K (ZMod 9)], (3 : K) = 0) ∧
    ((3 : ZMod 9) + 3 + 3 = 0 ∧ (3 : ZMod 9) ≠ 0 ∧ (1 : ZMod 9) + 1 + 1 ≠ 0) := by
  have six : ∀ (K : Type u) [Field K] [Module K (ZMod 6)], (2 : K) = 0 := by
    intro K _ _
    have h : (2 : K) • (3 : ZMod 6) = 0 := by rw [(two_three K _ _).1]; decide
    exact (smul_eq_zero.1 h).resolve_right (by decide)
  have nine : ∀ (K : Type u) [Field K] [Module K (ZMod 9)], (3 : K) = 0 := by
    intro K _ _
    have h : (3 : K) • (3 : ZMod 9) = 0 := by rw [(two_three K _ _).2]; decide
    exact (smul_eq_zero.1 h).resolve_right (by decide)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨⟨ULift.{u} (ZMod 5), inferInstance, ⟨inferInstance⟩⟩, ?_, ?_,
    ⟨ULift.{u} (ZMod 3), inferInstance, ⟨inferInstance⟩⟩, six, by decide, nine, by decide⟩
  · rintro ⟨K, _, ⟨_⟩⟩
    have h := (two_three K (ZMod 6) 1).1
    rw [six K, zero_smul] at h
    exact absurd h (by decide)
  · rintro ⟨K, _, ⟨_⟩⟩
    have h := (two_three K (ZMod 9) 1).2
    rw [nine K, zero_smul] at h
    exact absurd h (by decide)

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/scale-the-integers`. No field, in whatever universe,
scales the whole numbers with their usual addition. If `2 ≠ 0` in the field, then `w = 2⁻¹ · 1` would be a
whole number with `w + w = 1`; if `2 = 0`, then `1 + 1 = 0`; and both are false. -/
theorem scale_the_integers :
    ¬ Scalable.{u} ℤ ∧
    (∀ (K : Type u) [Field K] [Module K ℤ],
      ((2 : K) ≠ 0 → ((2 : K)⁻¹ • (1 : ℤ)) + ((2 : K)⁻¹ • (1 : ℤ)) = 1) ∧
      ((2 : K) = 0 → (1 : ℤ) + 1 = 0)) ∧
    (¬ ∃ w : ℤ, w + w = 1) ∧ (1 : ℤ) + 1 ≠ 0 := by
  have steps : ∀ (K : Type u) [Field K] [Module K ℤ],
      ((2 : K) ≠ 0 → ((2 : K)⁻¹ • (1 : ℤ)) + ((2 : K)⁻¹ • (1 : ℤ)) = 1) ∧
      ((2 : K) = 0 → (1 : ℤ) + 1 = 0) := by
    intro K _ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← (two_three K ℤ _).1, smul_smul, mul_inv_cancel₀ h, one_smul]
    · rw [← (two_three K ℤ 1).1, h, zero_smul]
  have odd : ¬ ∃ w : ℤ, w + w = 1 := by
    rintro ⟨w, h⟩
    omega
  refine ⟨?_, steps, odd, by decide⟩
  rintro ⟨K, _, ⟨_⟩⟩
  by_cases h : (2 : K) = 0
  · exact absurd ((steps K).2 h) (by decide)
  · exact odd ⟨_, (steps K).1 h⟩

/-! ### Real or complex -/

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/conjugate-and-others`. The conjugate and the real part
are linear over the real numbers and not over the complex numbers. Multiplication by `2 + i` is linear
over both, and `z ↦ z + 1` over neither, since it sends `0` to `1`. A map `T` that is linear over the
complex numbers has `T(i) = iT(1)`; the conjugate and the real part send `i` to `-i` and `0`, and `1` to
`1`. -/
theorem conjugate_and_others :
    (IsLinearMap ℝ (fun z : ℂ => (⟨z.re, -z.im⟩ : ℂ)) ∧
      ¬ IsLinearMap ℂ (fun z : ℂ => (⟨z.re, -z.im⟩ : ℂ))) ∧
    (IsLinearMap ℝ (fun z : ℂ => (2 + Complex.I) * z) ∧
      IsLinearMap ℂ (fun z : ℂ => (2 + Complex.I) * z)) ∧
    (IsLinearMap ℝ (fun z : ℂ => (z.re : ℂ)) ∧ ¬ IsLinearMap ℂ (fun z : ℂ => (z.re : ℂ))) ∧
    (¬ IsLinearMap ℝ (fun z : ℂ => z + 1) ∧ ¬ IsLinearMap ℂ (fun z : ℂ => z + 1)) ∧
    (∀ T : ℂ → ℂ, IsLinearMap ℂ T → T Complex.I = Complex.I * T 1) ∧
    ((⟨Complex.I.re, -Complex.I.im⟩ : ℂ) = -Complex.I ∧
      (⟨(1 : ℂ).re, -(1 : ℂ).im⟩ : ℂ) = 1 ∧ (Complex.I.re : ℂ) = 0 ∧ ((1 : ℂ).re : ℂ) = 1) := by
  have key : ∀ T : ℂ → ℂ, IsLinearMap ℂ T → T Complex.I = Complex.I * T 1 := by
    intro T h
    have := h.map_smul Complex.I 1
    simpa using this
  refine ⟨⟨⟨?_, ?_⟩, fun h => ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩, key, ?_⟩
  · intro z w
    apply Complex.ext <;> simp
    ring
  · intro r z
    apply Complex.ext <;> simp
  · have := congrArg Complex.im (key _ h)
    norm_num at this
  · intro z w
    ring
  · intro r z
    simp only [Complex.real_smul]
    ring
  · intro z w
    ring
  · intro r z
    simp only [smul_eq_mul]
    ring
  · intro z w
    simp
  · intro r z
    simp
  · have := congrArg Complex.im (key _ h)
    norm_num at this
  · simpa using h.map_zero
  · simpa using h.map_zero
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp

/-- The norm `a² - 2b²` of a number `a + b√2` that is not zero is not zero. -/
theorem norm_ne {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 ≠ 0 := by
  intro e
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  by_cases hb : b = 0
  · subst hb
    have : (a : ℝ) = 0 := by simpa using e
    exact (h.resolve_right (by simp)) (by exact_mod_cast this)
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have e2 : ((a / b : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast
      field_simp
      linarith
    have := irrational_sqrt_two
    apply this
    refine ⟨|a / b|, ?_⟩
    rw [← e2, Real.sqrt_sq_eq_abs]
    push_cast
    rfl

/-- The numbers `a + b√2` with rational `a` and `b` are a field `L`. -/
noncomputable def L : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    exact ⟨a * c + 2 * b * d, a * d + b * c, by push_cast; linear_combination (b * d : ℝ) * hs⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    by_cases h : a ≠ 0 ∨ b ≠ 0
    · have hn := norm_ne h
      refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
      apply inv_eq_of_mul_eq_one_right
      push_cast
      calc ((a : ℝ) + b * √2) * (a / (a ^ 2 - 2 * b ^ 2) + -b / (a ^ 2 - 2 * b ^ 2) * √2)
          = (a ^ 2 - (√2 * √2) * b ^ 2) / (a ^ 2 - 2 * b ^ 2) := by ring
        _ = 1 := by rw [hs, div_self hn]
    · push Not at h
      exact ⟨0, 0, by simp [h.1, h.2]⟩

/-- The element `a + b√2` of `L`. -/
noncomputable def el (a b : ℚ) : L := ⟨a + b * √2, a, b, rfl⟩

/-- Every element of `L` is `a + b√2` for exactly one pair of rational numbers. -/
theorem el_bijective : Function.Bijective fun p : ℚ × ℚ => el p.1 p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h' : (a : ℝ) + b * √2 = c + d * √2 := congrArg Subtype.val h
    have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    by_contra hne
    have h0 : a - c ≠ 0 ∨ d - b ≠ 0 := by
      by_contra h1
      push Not at h1
      exact hne (Prod.ext (sub_eq_zero.1 h1.1) (sub_eq_zero.1 h1.2).symm)
    apply norm_ne h0
    have e : (a : ℝ) - c = (d - b) * √2 := by linarith
    push_cast
    rw [e]
    linear_combination ((d : ℝ) - b) ^ 2 * hs
  · rintro ⟨_, a, b, rfl⟩
    exact ⟨(a, b), rfl⟩

theorem el_add (a b c d : ℚ) : el a b + el c d = el (a + c) (b + d) := by
  apply Subtype.ext
  simp only [el, Subfield.coe_add]
  push_cast
  ring

theorem el_smul (r a b : ℚ) : r • el a b = el (r * a) (r * b) := by
  apply Subtype.ext
  rw [Rat.smul_def]
  simp only [el, Subfield.coe_mul, SubfieldClass.coe_ratCast]
  push_cast
  ring

/-- Drill `dev.lin.spaces.laws.adding-and-scaling/root-two`. Let `L` be the field of the numbers `a + b√2`
with rational `a` and `b`. There is exactly one map `s` from `L` to `L` with `s(a + b√2) = a - b√2` for all
rational `a` and `b`; it is linear over the rational numbers and not over `L`, since `s(√2 · 1) = -√2` and
`√2 · s(1) = √2`. Multiplication by `√2`, and by any other element of `L`, is linear over both. Squaring
and adding `1` are linear over neither: `(1 + 1)² ≠ 1² + 1²`, and `0 + 1 ≠ 0`. -/
theorem root_two :
    (IsLinearMap ℚ (fun z : L => el 0 1 * z) ∧ IsLinearMap L (fun z : L => el 0 1 * z)) ∧
    (∃! s : L → L, ∀ a b : ℚ, s (el a b) = el a (-b)) ∧
    (∀ s : L → L, (∀ a b : ℚ, s (el a b) = el a (-b)) →
      IsLinearMap ℚ s ∧ ¬ IsLinearMap L s ∧
        s (el 0 1 * 1) = -el 0 1 ∧ el 0 1 * s 1 = el 0 1 ∧ -el 0 1 ≠ el 0 1) ∧
    (¬ IsLinearMap ℚ (fun z : L => z ^ 2) ∧ ¬ IsLinearMap L (fun z : L => z ^ 2) ∧
      ((1 : L) + 1) ^ 2 ≠ 1 ^ 2 + 1 ^ 2) ∧
    (¬ IsLinearMap ℚ (fun z : L => z + 1) ∧ ¬ IsLinearMap L (fun z : L => z + 1)) ∧
    (∀ c : L, IsLinearMap L (fun z : L => c * z)) ∧
    ((el 0 1 : ℝ) = √2) := by
  have mulL : ∀ c : L, IsLinearMap L (fun z : L => c * z) := fun c =>
    ⟨fun z w => mul_add c z w, fun r z => by simp only [smul_eq_mul]; ring⟩
  have root : (el 0 1 : ℝ) = √2 := by simp [el]
  have one : (1 : L) = el 1 0 := Subtype.ext (by simp [el])
  have neg : -el 0 1 = el 0 (-1) := Subtype.ext (by simp [el])
  have ne : -el 0 1 ≠ el 0 1 := by
    intro h
    rw [neg] at h
    have := congrArg Prod.snd (el_bijective.1 (a₁ := (0, -1)) (a₂ := (0, 1)) h)
    norm_num at this
  have sq : ((1 : L) + 1) ^ 2 ≠ 1 ^ 2 + 1 ^ 2 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  refine ⟨⟨⟨fun z w => mul_add _ z w, fun r z => mul_smul_comm r _ z⟩, mulL _⟩, ?_, ?_,
    ⟨fun h => sq (h.map_add 1 1), fun h => sq (h.map_add 1 1), sq⟩,
    ⟨fun h => ?_, fun h => ?_⟩, mulL, root⟩
  · let e := Equiv.ofBijective _ el_bijective
    refine ⟨fun z => el (e.symm z).1 (-(e.symm z).2), fun a b => ?_, fun t ht => ?_⟩
    · have : e.symm (el a b) = (a, b) := e.symm_apply_apply (a, b)
      simp only [this]
    · funext z
      obtain ⟨⟨a, b⟩, rfl⟩ := el_bijective.2 z
      have : e.symm (el a b) = (a, b) := e.symm_apply_apply (a, b)
      simp only [this]
      exact ht a b
  · intro s hs
    have h1 : s (el 0 1 * 1) = -el 0 1 := by rw [mul_one, hs, neg]
    have h2 : el 0 1 * s 1 = el 0 1 := by rw [one, hs, neg_zero, ← one, mul_one]
    refine ⟨⟨fun z w => ?_, fun r z => ?_⟩, fun h => ?_, h1, h2, ne⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := el_bijective.2 z
      obtain ⟨⟨c, d⟩, rfl⟩ := el_bijective.2 w
      simp only [el_add, hs]
      congr 1
      ring
    · obtain ⟨⟨a, b⟩, rfl⟩ := el_bijective.2 z
      simp only [el_smul, hs]
      congr 1
      ring
    · have h3 := h.map_smul (el 0 1) 1
      rw [smul_eq_mul, smul_eq_mul, h1, h2] at h3
      exact ne h3
  · simpa using h.map_zero
  · simpa using h.map_zero

end Arche.Drills.Items.AddingAndScaling
