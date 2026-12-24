import Mathlib.Topology.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Neighbourhoods as the first notion: four rules for families of sets give exactly one topology, and
three of the rules do not suffice. The topology is built from the rules as a structure. Mathlib's
filters and its `TopologicalSpace.mkOfNhds` are not used.
-/

namespace Arche.Lessons.First.W4Topology.Neighbourhoods

open Topology

variable {X : Type*}

/-- `N` is a neighbourhood of `x` for the topology `t`: an open set lies between them. -/
def IsNbhd (t : TopologicalSpace X) (x : X) (N : Set X) : Prop :=
  ∃ U : Set X, IsOpen[t] U ∧ x ∈ U ∧ U ⊆ N

/-- A set is open if and only if it is a neighbourhood of each of its points. -/
theorem isOpen_iff_isNbhd (t : TopologicalSpace X) (N : Set X) :
    IsOpen[t] N ↔ ∀ x ∈ N, IsNbhd t x N := by
  constructor
  · exact fun h x hx => ⟨N, h, hx, subset_rfl⟩
  · intro h
    have hN : N = ⋃₀ {U | IsOpen[t] U ∧ U ⊆ N} := by
      ext x
      constructor
      · intro hx
        obtain ⟨U, hU, hxU, hUN⟩ := h x hx
        exact ⟨U, ⟨hU, hUN⟩, hxU⟩
      · rintro ⟨U, ⟨_, hUN⟩, hxU⟩
        exact hUN hxU
    rw [hN]
    exact t.isOpen_sUnion _ fun U hU => hU.1

/-- The rules (N1), (N2) and (N3). -/
structure ThreeRules (𝒩 : X → Set (Set X)) : Prop where
  nonempty : ∀ x, (𝒩 x).Nonempty
  mem : ∀ x, ∀ N ∈ 𝒩 x, x ∈ N
  larger : ∀ x, ∀ N ∈ 𝒩 x, ∀ N', N ⊆ N' → N' ∈ 𝒩 x
  inter : ∀ x, ∀ N ∈ 𝒩 x, ∀ N' ∈ 𝒩 x, N ∩ N' ∈ 𝒩 x

/-- The rule (N4). -/
def FourthRule (𝒩 : X → Set (Set X)) : Prop :=
  ∀ x, ∀ N ∈ 𝒩 x, ∃ M ∈ 𝒩 x, ∀ y ∈ M, N ∈ 𝒩 y

/-- `𝒩 x` is the family of all neighbourhoods of `x` for `t`, for every `x`. -/
def Describes (t : TopologicalSpace X) (𝒩 : X → Set (Set X)) : Prop :=
  ∀ x N, IsNbhd t x N ↔ N ∈ 𝒩 x

/-- Step 1: the neighbourhoods in a space satisfy the first three rules. -/
theorem threeRules_nbhd (t : TopologicalSpace X) : ThreeRules fun x => {N | IsNbhd t x N} where
  nonempty x := ⟨Set.univ, Set.univ, t.isOpen_univ, trivial, subset_rfl⟩
  mem := by
    rintro x N ⟨U, _, hx, hUN⟩
    exact hUN hx
  larger := by
    rintro x N ⟨U, hU, hx, hUN⟩ N' hN
    exact ⟨U, hU, hx, hUN.trans hN⟩
  inter := by
    rintro x N ⟨U, hU, hx, hUN⟩ N' ⟨U', hU', hx', hUN'⟩
    exact ⟨U ∩ U', t.isOpen_inter U U' hU hU', ⟨hx, hx'⟩, Set.inter_subset_inter hUN hUN'⟩

/-- Step 1: they satisfy the fourth rule, with `M = U`. -/
theorem fourthRule_nbhd (t : TopologicalSpace X) : FourthRule fun x => {N | IsNbhd t x N} := by
  rintro x N ⟨U, hU, hx, hUN⟩
  exact ⟨U, ⟨U, hU, hx, subset_rfl⟩, fun y hy => ⟨U, hU, hy, hUN⟩⟩

/-- Step 2: the sets `U` with `U ∈ 𝒩 x` for all `x ∈ U` form a topology. -/
@[instance_reducible]
def ofRules (𝒩 : X → Set (Set X)) (h : ThreeRules 𝒩) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, U ∈ 𝒩 x
  isOpen_univ x _ := by
    obtain ⟨N, hN⟩ := h.nonempty x
    exact h.larger x N hN _ (Set.subset_univ N)
  isOpen_inter U V hU hV x hx := h.inter x U (hU x hx.1) V (hV x hx.2)
  isOpen_sUnion S hS := by
    rintro x ⟨U, hUS, hxU⟩
    exact h.larger x U (hS U hUS x hxU) _ (Set.subset_sUnion_of_mem hUS)

/-- Step 3: the neighbourhoods for this topology are the given sets. -/
theorem describes_ofRules (𝒩 : X → Set (Set X)) (h : ThreeRules 𝒩) (h4 : FourthRule 𝒩) :
    Describes (ofRules 𝒩 h) 𝒩 := by
  intro x N
  constructor
  · rintro ⟨U, hU, hx, hUN⟩
    exact h.larger x U (hU x hx) N hUN
  · intro hN
    refine ⟨{y | N ∈ 𝒩 y}, ?_, hN, fun y hy => h.mem y N hy⟩
    intro y hy
    obtain ⟨M, hM, hMN⟩ := h4 y N hy
    exact h.larger y M hM _ hMN

/-- Step 4: the open sets of a topology with the neighbourhoods `𝒩 x`. -/
theorem isOpen_iff_of_describes {t : TopologicalSpace X} {𝒩 : X → Set (Set X)}
    (h : Describes t 𝒩) (U : Set X) : IsOpen[t] U ↔ ∀ x ∈ U, U ∈ 𝒩 x := by
  rw [isOpen_iff_isNbhd]
  exact forall₂_congr fun x _ => h x U

/-- Certifies `top.nearness.axioms.proof`. (a) The neighbourhoods in a space satisfy the four rules.
(b) Families with the four rules are the neighbourhoods for exactly one topology, and its open sets
are the sets `U` with `U ∈ 𝒩 x` for all `x ∈ U`. -/
theorem axioms (X : Type*) :
    (∀ t : TopologicalSpace X,
      ThreeRules (fun x => {N | IsNbhd t x N}) ∧ FourthRule (fun x => {N | IsNbhd t x N})) ∧
    ∀ 𝒩 : X → Set (Set X), ThreeRules 𝒩 → FourthRule 𝒩 →
      (∃! t : TopologicalSpace X, Describes t 𝒩) ∧
      ∀ t : TopologicalSpace X, Describes t 𝒩 → ∀ U, IsOpen[t] U ↔ ∀ x ∈ U, U ∈ 𝒩 x := by
  refine ⟨fun t => ⟨threeRules_nbhd t, fourthRule_nbhd t⟩, fun 𝒩 h h4 => ⟨?_, ?_⟩⟩
  · refine ⟨ofRules 𝒩 h, describes_ofRules 𝒩 h h4, fun t ht => ?_⟩
    apply TopologicalSpace.ext
    funext U
    exact propext (isOpen_iff_of_describes ht U)
  · exact fun t ht => isOpen_iff_of_describes ht

/-- The sets of integers that contain `n - 1`, `n` and `n + 1`. -/
def steps (n : ℤ) : Set (Set ℤ) := {N | n - 1 ∈ N ∧ n ∈ N ∧ n + 1 ∈ N}

theorem threeRules_steps : ThreeRules steps where
  nonempty _ := ⟨Set.univ, trivial, trivial, trivial⟩
  mem _ _ hN := hN.2.1
  larger _ _ hN _ h := ⟨h hN.1, h hN.2.1, h hN.2.2⟩
  inter _ _ hN _ hN' := ⟨⟨hN.1, hN'.1⟩, ⟨hN.2.1, hN'.2.1⟩, ⟨hN.2.2, hN'.2.2⟩⟩

/-- A nonempty open set would be all of `ℤ`, by induction in both directions. -/
theorem open_eq_univ {t : TopologicalSpace ℤ} (ht : Describes t steps) {U : Set ℤ}
    (hU : IsOpen[t] U) {n : ℤ} (hn : n ∈ U) : U = Set.univ := by
  have key : ∀ m ∈ U, m - 1 ∈ U ∧ m ∈ U ∧ m + 1 ∈ U := fun m hm =>
    (ht m U).1 ⟨U, hU, hm, subset_rfl⟩
  refine Set.eq_univ_of_forall fun m => ?_
  have up : ∀ k : ℕ, n + k ∈ U := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ k hk => simpa [add_assoc] using (key _ hk).2.2
  have down : ∀ k : ℕ, n - k ∈ U := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ k hk => simpa [sub_sub] using (key _ hk).1
  rcases le_total n m with h | h
  · simpa [Int.toNat_of_nonneg (sub_nonneg.2 h)] using up (m - n).toNat
  · simpa [Int.toNat_of_nonneg (sub_nonneg.2 h)] using down (n - m).toNat

theorem small_mem : ({-1, 0, 1} : Set ℤ) ∈ steps 0 := by simp [steps]

theorem no_topology : ¬ ∃ t : TopologicalSpace ℤ, Describes t steps := by
  rintro ⟨t, ht⟩
  obtain ⟨U, hU, h0, hUN⟩ := (ht 0 _).2 small_mem
  rw [open_eq_univ ht hU h0] at hUN
  have : (2 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := hUN trivial
  simp at this

/-- Certifies `top.nearness.false-three-axioms.witness`. The families `steps n` satisfy the first
three rules, they are not the neighbourhoods for any topology, and the fourth rule fails at `0` for
`{-1, 0, 1}`: each `M ∈ steps 0` contains `1`, and `{-1, 0, 1} ∉ steps 1`. So the claim is false. -/
theorem false_three_axioms :
    ThreeRules steps ∧ (¬ ∃ t : TopologicalSpace ℤ, Describes t steps) ∧
    (({-1, 0, 1} : Set ℤ) ∈ steps 0 ∧ (∀ M ∈ steps 0, (1 : ℤ) ∈ M) ∧
      ({-1, 0, 1} : Set ℤ) ∉ steps 1 ∧ ¬ FourthRule steps) ∧
    ¬ ∀ (X : Type) (𝒩 : X → Set (Set X)), ThreeRules 𝒩 →
      ∃ t : TopologicalSpace X, Describes t 𝒩 := by
  have h1 : ∀ M ∈ steps 0, (1 : ℤ) ∈ M := fun M hM => by simpa using hM.2.2
  have h2 : ({-1, 0, 1} : Set ℤ) ∉ steps 1 := fun h => by simpa using h.2.2
  refine ⟨threeRules_steps, no_topology, ⟨small_mem, h1, h2, fun h4 => ?_⟩,
    fun h => no_topology (h ℤ steps threeRules_steps)⟩
  obtain ⟨M, hM, hMN⟩ := h4 0 _ small_mem
  exact h2 (hMN 1 (h1 M hM))

end Arche.Lessons.First.W4Topology.Neighbourhoods
