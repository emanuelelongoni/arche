import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Certificates for `set.numbers.recursion.proof`, `set.numbers.unique.proof`,
`set.numbers.exists.proof` and `set.numbers.false-induction-suffices.witness`.

The natural numbers are an arbitrary type with the postulates of `cat.numbers.postulates`. Lean's own
recursor is not used for them. -/

namespace Arche.Lessons.First.W1Numbers.Recursion

open Function

universe u v

/-- Induction for subsets, the form 5′ of `cat.numbers.postulates`. -/
def SubsetInduction {N : Type u} (zero : N) (s : N → N) : Prop :=
  ∀ A : Set N, zero ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ

/-- The Dedekind–Peano postulates 3, 4 and 5′. The first two are the types of `zero` and `s`. -/
structure Postulates {N : Type u} (zero : N) (s : N → N) : Prop where
  succ_ne_zero : ∀ n, s n ≠ zero
  succ_cancel : ∀ m n, s m = s n → m = n
  subset_induction : SubsetInduction zero s

/-- From 5′ to 5: take the set of all numbers that have the property. -/
theorem SubsetInduction.prop {N : Type u} {zero : N} {s : N → N} (h : SubsetInduction zero s)
    {P : N → Prop} (h0 : P zero) (hs : ∀ n, P n → P (s n)) (n : N) : P n := by
  have h1 : {n | P n} = Set.univ := h {n | P n} h0 hs
  exact (h1 ▸ Set.mem_univ n : n ∈ {n | P n})

/-! ### Definition by recursion -/

section Recursion
variable {N : Type u} {Y : Type v} {zero : N} {s : N → N}

/-- A set of pairs is closed if it contains `(0, c)` and with `(n, y)` also `(s n, g (n, y))`. -/
def Closed (zero : N) (s : N → N) (c : Y) (g : N × Y → Y) (S : Set (N × Y)) : Prop :=
  (zero, c) ∈ S ∧ ∀ n y, (n, y) ∈ S → (s n, g (n, y)) ∈ S

/-- The intersection `R` of all closed sets of pairs. -/
def Forced (zero : N) (s : N → N) (c : Y) (g : N × Y → Y) : Set (N × Y) :=
  ⋂₀ {S | Closed zero s c g S}

variable {c : Y} {g : N × Y → Y}

/-- set.numbers.recursion.proof, step 1. `R` is the smallest closed set. -/
theorem forced_least : IsLeast {S | Closed zero s c g S} (Forced zero s c g) :=
  ⟨⟨fun _ hS => hS.1, fun n y h S hS => hS.2 n y (h S hS)⟩, fun _ hS => Set.sInter_subset_of_mem hS⟩

/-- set.numbers.recursion.proof, step 2. Only induction is used. -/
theorem forced_exists (ind : SubsetInduction zero s) (n : N) : ∃ y, (n, y) ∈ Forced zero s c g :=
  ind.prop (P := fun n => ∃ y, (n, y) ∈ Forced zero s c g) ⟨c, forced_least.1.1⟩
    (fun n ⟨y, hy⟩ => ⟨g (n, y), forced_least.1.2 n y hy⟩) n

/-- If `R` without the pair `p` is still closed, then `p` was not in `R`. -/
theorem not_forced {p : N × Y} (h : Closed zero s c g (Forced zero s c g \ {p})) :
    p ∉ Forced zero s c g := fun hp => (forced_least.2 h hp).2 rfl

/-- set.numbers.recursion.proof, step 3. -/
theorem forced_unique (h : Postulates zero s) (n : N) :
    ∀ y y', (n, y) ∈ Forced zero s c g → (n, y') ∈ Forced zero s c g → y = y' := by
  have key : ∃ y, ∀ y', (n, y') ∈ Forced zero s c g → y' = y := by
    refine h.subset_induction.prop
      (P := fun n => ∃ y, ∀ y', (n, y') ∈ Forced zero s c g → y' = y) ⟨c, fun y hy => ?_⟩ ?_ n
    · -- a pair `(0, y)` with `y ≠ c` can be removed
      by_contra hne
      refine not_forced ⟨⟨forced_least.1.1, fun e => hne (Prod.ext_iff.1 e).2.symm⟩, ?_⟩ hy
      rintro m x ⟨hm, -⟩
      exact ⟨forced_least.1.2 m x hm, fun e => h.succ_ne_zero m (Prod.ext_iff.1 e).1⟩
    · rintro n ⟨y, hy⟩
      refine ⟨g (n, y), fun w hw => ?_⟩
      -- a pair `(s n, w)` with `w ≠ g (n, y)` can be removed
      by_contra hne
      refine not_forced ⟨⟨forced_least.1.1, fun e => h.succ_ne_zero n (Prod.ext_iff.1 e).1.symm⟩, ?_⟩ hw
      rintro m x ⟨hm, -⟩
      refine ⟨forced_least.1.2 m x hm, fun e => hne ?_⟩
      have e1 : s m = s n := (Prod.ext_iff.1 e).1
      have e2 : g (m, x) = w := (Prod.ext_iff.1 e).2
      obtain rfl := h.succ_cancel m n e1
      rw [← e2, hy x hm]
  obtain ⟨y₀, h₀⟩ := key
  exact fun y y' hy hy' => (h₀ y hy).trans (h₀ y' hy').symm

/-- set.numbers.recursion.proof, step 4. -/
theorem recursion_exists (h : Postulates zero s) (c : Y) (g : N × Y → Y) :
    ∃ r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (n, r n) := by
  choose r hr using forced_exists (c := c) (g := g) h.subset_induction
  exact ⟨r, forced_unique h zero _ _ (hr zero) forced_least.1.1,
    fun n => forced_unique h (s n) _ _ (hr (s n)) (forced_least.1.2 n _ (hr n))⟩

/-- set.numbers.recursion.proof, step 5. Only induction is used. -/
theorem recursion_unique (ind : SubsetInduction zero s) {r r' : N → Y}
    (hr : r zero = c ∧ ∀ n, r (s n) = g (n, r n))
    (hr' : r' zero = c ∧ ∀ n, r' (s n) = g (n, r' n)) : r' = r := by
  funext n
  refine ind.prop (P := fun n => r' n = r n) (hr'.1.trans hr.1.symm) (fun n ih => ?_) n
  rw [hr'.2, ih, hr.2]

/-- **set.numbers.recursion.proof.** Definition by recursion. -/
theorem recursion {N : Type u} {zero : N} {s : N → N} (h : Postulates zero s) {Y : Type v} (c : Y)
    (g : N × Y → Y) : ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (n, r n) := by
  obtain ⟨r, hr⟩ := recursion_exists h c g
  exact ⟨r, hr, fun _ hr' => recursion_unique h.subset_induction hr hr'⟩

end Recursion

/-- Lean's natural numbers satisfy the postulates. -/
theorem nat_postulates : Postulates 0 Nat.succ where
  succ_ne_zero := Nat.succ_ne_zero
  succ_cancel _ _ := Nat.succ.inj
  subset_induction _ h0 hs := Set.eq_univ_of_forall fun n => Nat.rec h0 hs n

/-- The example in `set.numbers.recursion`: the map given by `c = 1` and `g (n, y) = (n + 1) y` sends
`n` to the product of the numbers from `1` to `n`. -/
theorem product_example (r : ℕ → ℕ) (h0 : r 0 = 1) (hs : ∀ n, r (Nat.succ n) = (n + 1) * r n) :
    ∀ n, r n = ∏ i ∈ Finset.range n, (i + 1) :=
  nat_postulates.subset_induction.prop (by simp [h0]) fun n ih => by
    rw [hs, ih, Nat.succ_eq_add_one, Finset.prod_range_succ, mul_comm]

/-! ### Any two systems are matched by one map -/

/-- The case of the recursion theorem in which the rule does not use the number. -/
theorem iteration {N : Type u} {zero : N} {s : N → N} (h : Postulates zero s) {Y : Type v} (c : Y)
    (g : Y → Y) : ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (r n) :=
  recursion h c fun p => g p.2

/-- set.numbers.unique.proof, step 2. Going there and back is the identity. -/
theorem there_and_back {N : Type u} {M : Type v} {zero : N} {s : N → N} {e : M} {t : M → M}
    (h : Postulates zero s) {φ : N → M} {ψ : M → N} (hφ : φ zero = e ∧ ∀ n, φ (s n) = t (φ n))
    (hψ : ψ e = zero ∧ ∀ m, ψ (t m) = s (ψ m)) : ψ ∘ φ = id := by
  refine (iteration h zero s).unique ⟨?_, fun n => ?_⟩ ⟨rfl, fun _ => rfl⟩
  · rw [comp_apply, hφ.1, hψ.1]
  · rw [comp_apply, hφ.2, hψ.2, comp_apply]

/-- **set.numbers.unique.proof.** Between two systems with the postulates there is exactly one map
that respects zero and the successor, and it is bijective. -/
theorem unique_system {N : Type u} {M : Type v} {zero : N} {s : N → N} {e : M} {t : M → M}
    (hN : Postulates zero s) (hM : Postulates e t) :
    ∃ φ : N → M, (φ zero = e ∧ ∀ n, φ (s n) = t (φ n)) ∧ Bijective φ ∧
      ∀ φ' : N → M, (φ' zero = e ∧ ∀ n, φ' (s n) = t (φ' n)) → φ' = φ := by
  -- Step 1. The two maps.
  obtain ⟨φ, hφ, uφ⟩ := iteration hN e t
  obtain ⟨ψ, hψ, -⟩ := iteration hM zero s
  -- Step 2. There and back.
  have h1 : ψ ∘ φ = id := there_and_back hN hφ hψ
  have h2 : φ ∘ ψ = id := there_and_back hM hψ hφ
  exact ⟨φ, hφ, bijective_iff_has_inverse.2 ⟨ψ, congrFun h1, congrFun h2⟩, uφ⟩

/-! ### Numbers inside a set that matches a part of itself -/

section Exists
variable {X : Type u}

/-- The intersection of all subsets that contain `e` and with each `x` also `t x`. -/
def Smallest (t : X → X) (e : X) : Set X := ⋂₀ {A | e ∈ A ∧ ∀ x ∈ A, t x ∈ A}

/-- set.numbers.exists.proof, step 1. -/
theorem smallest_closed (t : X → X) (e : X) :
    e ∈ Smallest t e ∧ ∀ x ∈ Smallest t e, t x ∈ Smallest t e :=
  ⟨fun _ hA => hA.1, fun x hx A hA => hA.2 x (hx A hA)⟩

/-- **set.numbers.exists.proof.** The intersection contains `e`, is mapped to itself by `t`, and with
`e` and the restriction of `t` it satisfies the postulates. -/
theorem exists_numbers (t : X → X) (ht : Injective t) (e : X) (he : ∀ x, t x ≠ e) :
    ∃ (h0 : e ∈ Smallest t e) (hs : Set.MapsTo t (Smallest t e) (Smallest t e)),
      Postulates (⟨e, h0⟩ : Smallest t e) (hs.restrict t (Smallest t e) (Smallest t e)) := by
  refine ⟨(smallest_closed t e).1, (smallest_closed t e).2, ?_, ?_, ?_⟩
  -- Step 2. Postulates 3 and 4.
  · exact fun n h => he n (congrArg Subtype.val h)
  · exact fun m n h => Subtype.ext (ht (congrArg Subtype.val h))
  -- Step 3. Induction: `A` is a closed subset of `X`.
  · intro A h0 hs
    have h1 : Smallest t e ⊆ Subtype.val '' A := by
      refine Set.sInter_subset_of_mem ⟨⟨_, h0, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hs x hx, rfl⟩
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, e⟩ := h1 x.2
    exact Subtype.ext e ▸ hy

/-- The consequence drawn in `set.numbers.exists`: a set that can be mapped injectively to a proper
part of itself gives natural numbers. -/
theorem numbers_of_infinite (h : ∃ t : X → X, Injective t ∧ ¬ Surjective t) :
    ∃ (N : Set X) (zero : N) (s : N → N), Postulates zero s := by
  obtain ⟨t, ht, h1⟩ := h
  obtain ⟨e, he⟩ := not_forall.1 h1
  obtain ⟨_, _, h2⟩ := exists_numbers t ht e fun x hx => he ⟨x, hx⟩
  exact ⟨_, _, _, h2⟩

end Exists

/-! ### Induction alone does not allow recursion -/

/-- The refuted claim `set.numbers.false-induction-suffices`. -/
def InductionSuffices : Prop :=
  ∀ (N : Type) (zero : N) (s : N → N), SubsetInduction zero s →
    ∀ (Y : Type) (c : Y) (g : Y → Y), ∃ r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (r n)

/-- The circle `0 → 1 → 2 → 0`. -/
def circle : Fin 3 → Fin 3 := ![1, 2, 0]

theorem circle_induction : SubsetInduction 0 circle := by
  intro A h0 hs
  have h1 : (1 : Fin 3) ∈ A := hs 0 h0
  have h2 : (2 : Fin 3) ∈ A := hs 1 h1
  refine Set.eq_univ_of_forall fun n => ?_
  fin_cases n
  exacts [h0, h1, h2]

/-- The two equations force `r 1 = 1`, `r 2 = 2` and `r 0 = 3`, and `r 0 = 0`. -/
theorem circle_values (r : Fin 3 → ℕ) (h0 : r 0 = 0) (hs : ∀ n, r (circle n) = r n + 1) :
    r 1 = 1 ∧ r 2 = 2 ∧ r 0 = 3 := by
  have h1 : r 1 = r 0 + 1 := hs 0
  have h2 : r 2 = r 1 + 1 := hs 1
  have h3 : r 0 = r 2 + 1 := hs 2
  omega

/-- **set.numbers.false-induction-suffices.witness.** The claim is false. On the circle induction
holds, and no map has `r 0 = 0` and `r (s n) = r n + 1`. Where the argument breaks: by induction alone
every element gets a value, that is, a pair in the smallest closed set of pairs, but on the circle `0`
gets the values `0` and `3`. If `0` is not a successor and `s` is injective, there is only one value. -/
theorem induction_not_sufficient :
    ¬ InductionSuffices ∧
    (circle 0 = 1 ∧ circle 1 = 2 ∧ circle 2 = 0 ∧ SubsetInduction 0 circle ∧
      ∀ r : Fin 3 → ℕ, ¬ (r 0 = 0 ∧ ∀ n, r (circle n) = r n + 1)) ∧
    (∀ (N Y : Type) (zero : N) (s : N → N) (c : Y) (g : Y → Y), SubsetInduction zero s →
      ∀ n, ∃ y, (n, y) ∈ Forced zero s c fun p => g p.2) ∧
    ((0, 0) ∈ Forced 0 circle 0 (fun p => p.2 + 1 : Fin 3 × ℕ → ℕ) ∧
      (0, 3) ∈ Forced 0 circle 0 (fun p => p.2 + 1 : Fin 3 × ℕ → ℕ)) ∧
    (∀ (N Y : Type) (zero : N) (s : N → N) (c : Y) (g : Y → Y), SubsetInduction zero s →
      (∀ n, s n ≠ zero) → (∀ m n, s m = s n → m = n) →
      ∀ n, ∃! y, (n, y) ∈ Forced zero s c fun p => g p.2) := by
  have no : ∀ r : Fin 3 → ℕ, ¬ (r 0 = 0 ∧ ∀ n, r (circle n) = r n + 1) := by
    rintro r ⟨h0, hs⟩
    have h3 : r 0 = 3 := (circle_values r h0 hs).2.2
    omega
  refine ⟨fun h => ?_, ⟨rfl, rfl, rfl, circle_induction, no⟩,
    fun _ _ _ _ _ _ ind => forced_exists ind, ?_, fun _ _ _ _ _ _ ind h3 h4 n => ?_⟩
  · obtain ⟨r, hr⟩ := h (Fin 3) 0 circle circle_induction ℕ 0 (· + 1)
    exact no r hr
  · have f := (forced_least (zero := 0) (s := circle) (c := 0)
      (g := (fun p => p.2 + 1 : Fin 3 × ℕ → ℕ))).1
    exact ⟨f.1, f.2 2 2 (f.2 1 1 (f.2 0 0 f.1))⟩
  · obtain ⟨y, hy⟩ := forced_exists ind n
    exact ⟨y, hy, fun y' hy' => forced_unique ⟨h3, h4, ind⟩ n _ _ hy' hy⟩

end Arche.Lessons.First.W1Numbers.Recursion
