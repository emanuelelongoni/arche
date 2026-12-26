import Arche.Lessons.Matchings.Hall
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic

/-! Hall's condition for the neighbours in one graph: permutations, edges and odd cycles. -/

namespace Arche.Lessons.Next.N7Pairs.Permutation
open Finset Arche.Lessons.Matchings

variable {V : Type*} {G : SimpleGraph V} {K : Set V}

/-- `K` consists of the two ends of an edge. -/
def IsEdge (G : SimpleGraph V) (K : Set V) : Prop := ∃ x y, G.Adj x y ∧ K = {x, y}

/-- `K` is the set of the vertices of a cycle `c 0, c 1, …, c (n - 1)` of odd length `n ≥ 3`. -/
def IsOddCycle (G : SimpleGraph V) (K : Set V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ ∃ c : ZMod n → V, Function.Injective c ∧
    (∀ i, G.Adj (c i) (c (i + 1))) ∧ K = Set.range c

/-! ### Step 1 -/

/-- Hall's theorem with `N(x)` the set of the neighbours of `x`. -/
lemma step1 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (∀ S : Finset V, #S ≤ #{y | ∃ x ∈ S, G.Adj y x}) ↔
      ∃ σ : Equiv.Perm V, ∀ x, G.Adj x (σ x) := by
  have h := Hall.critical fun x => ({y | G.Adj x y} : Finset V)
  -- The vertices with a neighbour in `S` are those in `N(S)`.
  have e : ∀ S : Finset V, S.biUnion (fun x => ({y | G.Adj x y} : Finset V)) =
      ({y | ∃ x ∈ S, G.Adj y x} : Finset V) := by
    intro S; ext y; simp [G.adj_comm]
  unfold Hall.Enough at h
  simp only [e] at h
  rw [← h]
  constructor
  · rintro ⟨f, hf, ha⟩
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun x => by simpa using ha x⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, σ.injective, fun x => by simpa using hσ x⟩

/-! ### Step 2 -/

section Cycles
variable (σ : Equiv.Perm V)

/-- The length of the cycle of `σ` that contains `x`. -/
noncomputable def len (x : V) : ℕ := Function.minimalPeriod σ x

lemma zpow_eq_iff (x : V) (a b : ℤ) : (σ ^ a) x = (σ ^ b) x ↔ (len σ x : ℤ) ∣ a - b := by
  have h := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := x) (n := a - b)
  have e : Function.minimalPeriod (fun y => σ • y) x = len σ x := rfl
  rw [e, Equiv.Perm.smul_def] at h
  rw [← h, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]

lemma len_pos [Finite V] (x : V) : 0 < len σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts σ.injective x)

lemma dvd_iff (x : V) (a : ℤ) : (len σ x : ℤ) ∣ a ↔ (σ ^ a) x = x := by
  simpa using (zpow_eq_iff σ x a 0).symm

lemma len_eq {x y : V} (h : σ.SameCycle x y) : len σ x = len σ y := by
  obtain ⟨i, rfl⟩ := h
  have key : ∀ a : ℤ, (len σ x : ℤ) ∣ a ↔ (len σ ((σ ^ i) x) : ℤ) ∣ a := by
    intro a
    rw [dvd_iff, dvd_iff, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, (σ ^ i).injective.eq_iff]
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ((key _).2 dvd_rfl))
    (Int.natCast_dvd_natCast.1 ((key _).1 dvd_rfl))

/-- In each cycle a first element is chosen. -/
noncomputable def first (x : V) : V :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out

lemma first_same (x : V) : σ.SameCycle (first σ x) x :=
  Quotient.exact (s := Equiv.Perm.SameCycle.setoid σ) (Quotient.out_eq _)

lemma first_eq {x y : V} (h : σ.SameCycle x y) : first σ x = first σ y := by
  unfold first; congr 1; exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) h

/-- The place of `x` in its cycle, counted from the first element. -/
noncomputable def place (x : V) : ℤ := (first_same σ x).choose

lemma place_spec (x : V) : (σ ^ place σ x) (first σ x) = x := (first_same σ x).choose_spec

/-- In a cycle of even length the places of `x` and `σ x` are not both even or both odd. -/
lemma place_next {x : V} (h : Even (len σ x)) : Even (place σ (σ x)) ↔ ¬ Even (place σ x) := by
  have e1 := place_spec σ (σ x)
  have hs : σ.SameCycle (σ x) x := (Equiv.Perm.SameCycle.refl σ x).apply_left
  rw [first_eq σ hs] at e1
  have e2 : (σ ^ (1 + place σ x)) (first σ x) = σ x := by
    rw [zpow_add, Equiv.Perm.mul_apply, place_spec, zpow_one]
  have h1 := (zpow_eq_iff σ _ _ _).1 (e1.trans e2.symm)
  rw [len_eq σ (first_same σ x)] at h1
  have h2 : Even (place σ (σ x) - (1 + place σ x)) :=
    even_iff_two_dvd.2 ((even_iff_two_dvd.1 ((Int.even_natCast _).2 h)).trans h1)
  rw [Int.even_iff] at h2 ⊢
  rw [Int.even_iff]; omega

open Classical in
/-- The other end of the edge chosen in a cycle of even length. -/
noncomputable def partner (x : V) : V := if Even (place σ x) then σ x else σ.symm x

lemma same_symm (x : V) : σ.SameCycle x (σ.symm x) := by
  have := (Equiv.Perm.SameCycle.refl σ (σ.symm x)).apply_left
  rwa [Equiv.apply_symm_apply] at this

lemma partner_same (x : V) : σ.SameCycle x (partner σ x) := by
  unfold partner; split_ifs
  · exact (Equiv.Perm.SameCycle.refl σ x).apply_right
  · exact same_symm σ x

lemma partner_partner {x : V} (h : Even (len σ x)) : partner σ (partner σ x) = x := by
  by_cases hx : Even (place σ x)
  · have h1 : partner σ x = σ x := ite_eq_left hx
    have h2 : ¬ Even (place σ (σ x)) := fun e => (place_next σ h).1 e hx
    rw [h1, partner, ite_eq_right h2, Equiv.symm_apply_apply]
  · have h1 : partner σ x = σ.symm x := ite_eq_right hx
    have hs : σ.SameCycle x (σ.symm x) := same_symm σ x
    have h2 := place_next σ (x := σ.symm x) (len_eq σ hs ▸ h)
    rw [Equiv.apply_symm_apply] at h2
    rw [h1, partner, ite_eq_left (by tauto), Equiv.apply_symm_apply]

open Classical in
/-- The piece that contains `x`: an edge from a cycle of even length, or a whole cycle. -/
noncomputable def piece (x : V) : Set V :=
  if Even (len σ x) then {x, partner σ x} else {y | σ.SameCycle x y}

lemma mem_piece (x : V) : x ∈ piece σ x := by
  unfold piece; split_ifs
  · exact Set.mem_insert _ _
  · exact Equiv.Perm.SameCycle.refl σ x

lemma piece_eq {x y : V} (h : y ∈ piece σ x) : piece σ y = piece σ x := by
  by_cases he : Even (len σ x)
  · rw [piece, ite_eq_left he] at h
    rcases h with rfl | h
    · rfl
    obtain rfl := Set.mem_singleton_iff.1 h
    rw [piece, piece, ite_eq_left he, ite_eq_left (len_eq σ (partner_same σ x) ▸ he), partner_partner σ he,
      Set.pair_comm]
  · rw [piece, ite_eq_right he] at h
    have h : σ.SameCycle x y := h
    rw [piece, piece, ite_eq_right he, ite_eq_right (len_eq σ h ▸ he)]
    ext z
    exact ⟨h.trans, h.symm.trans⟩

/-- A cycle of odd length of `σ` is a cycle of the graph. -/
lemma oddCycle [Finite V] (hσ : ∀ x, G.Adj x (σ x)) {x : V} (h : ¬ Even (len σ x)) :
    IsOddCycle G {y | σ.SameCycle x y} := by
  have hp := len_pos σ x
  -- There is no fixed point, since no vertex is its own neighbour.
  have h1 : len σ x ≠ 1 := fun e => by
    have := (zpow_eq_iff σ x 1 0).2 (by simp [e])
    exact (hσ x).ne (by simpa using this.symm)
  rw [Nat.not_even_iff_odd] at h
  have ho := Nat.odd_iff.1 h
  have : NeZero (len σ x) := ⟨hp.ne'⟩
  refine ⟨len σ x, by omega, h, fun i => (σ ^ (i.val : ℤ)) x, fun i j e => ?_, fun i => ?_, ?_⟩
  · have := (zpow_eq_iff σ x _ _).1 e
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    simpa using this.symm
  · have e : (σ ^ ((i + 1).val : ℤ)) x = σ ((σ ^ (i.val : ℤ)) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, zpow_eq_iff,
        ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [add_comm]
    change G.Adj _ ((σ ^ ((i + 1).val : ℤ)) x)
    rw [e]; exact hσ _
  · ext y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨((i : ℤ) : ZMod (len σ x)), ?_⟩
      rw [zpow_eq_iff, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩

lemma step2 [Finite V] (hσ : ∀ x, G.Adj x (σ x)) :
    ∃ P : Set (Set V), Setoid.IsPartition P ∧ ∀ K ∈ P, IsEdge G K ∨ IsOddCycle G K := by
  refine ⟨Set.range (piece σ), ⟨?_, fun x => ⟨piece σ x, ⟨⟨x, rfl⟩, mem_piece σ x⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨x, hx⟩
    exact (hx ▸ mem_piece σ x : x ∈ (∅ : Set V))
  · rintro _ ⟨⟨y, rfl⟩, h⟩
    exact (piece_eq σ h).symm
  · rintro _ ⟨x, rfl⟩
    unfold piece
    split_ifs with h
    · refine .inl ⟨x, _, ?_, rfl⟩
      unfold partner; split_ifs
      · exact hσ x
      · have := hσ (σ.symm x)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
    · exact .inr (oddCycle σ hσ h)

end Cycles

/-! ### Step 3 -/

/-- Exchange the two ends of an edge, and move each vertex of an odd cycle to the next one. -/
lemma move (h : IsEdge G K ∨ IsOddCycle G K) :
    ∃ g : V → V, (∀ x ∈ K, g x ∈ K) ∧ Set.InjOn g K ∧ ∀ x ∈ K, G.Adj x (g x) := by
  classical
  rcases h with ⟨x, y, h, rfl⟩ | ⟨n, -, -, c, hc, ha, rfl⟩
  · refine ⟨Equiv.swap x y, ?_, (Equiv.injective _).injOn, ?_⟩ <;>
    · rintro z (rfl | rfl) <;> simp [h, h.symm]
  · have e : ∀ i, Function.extend c (fun i => c (i + 1)) id (c i) = c (i + 1) := fun i =>
      hc.extend_apply _ _ i
    refine ⟨Function.extend c (fun i => c (i + 1)) id, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; rw [e]; exact ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [e, e] at h
      rw [add_right_cancel (hc h)]
    · rintro _ ⟨i, rfl⟩; rw [e]; exact ha i

lemma step3 [Finite V] {P : Set (Set V)} (hP : Setoid.IsPartition P)
    (h : ∀ K ∈ P, IsEdge G K ∨ IsOddCycle G K) : ∃ σ : Equiv.Perm V, ∀ x, G.Adj x (σ x) := by
  choose K hK hu using hP.2
  have hKg : ∀ x y, y ∈ K x → K y = K x := fun x y hy => (hu y (K x) ⟨(hK x).1, hy⟩).symm
  -- One map for each piece.
  have hm : ∀ L : Set V, ∃ g : V → V, L ∈ P →
      (∀ x ∈ L, g x ∈ L) ∧ Set.InjOn g L ∧ ∀ x ∈ L, G.Adj x (g x) := by
    intro L
    by_cases hL : L ∈ P
    · obtain ⟨g, hg⟩ := move (h L hL)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun h => (hL h).elim⟩
  choose m hm using hm
  have hf : Function.Injective fun x => m (K x) x := by
    intro x y (e : m (K x) x = m (K y) y)
    have a := hKg x _ ((hm _ (hK x).1).1 x (hK x).2)
    have b := hKg y _ ((hm _ (hK y).1).1 y (hK y).2)
    have c : K x = K y := by rw [← a, ← b, e]
    exact (hm _ (hK x).1).2.1 (hK x).2 (c ▸ (hK y).2) (e.trans (by rw [c]))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf), fun x =>
    (hm _ (hK x).1).2.2 x (hK x).2⟩

/-- **`comb.pairs.permutation.proof`**. (a) For every set `S` of vertices at least `|S|` vertices
have a neighbour in `S`. (b) A permutation moves every vertex to a neighbour. (c) The vertices can
be divided into the pairs of ends of some edges and the sets of vertices of some odd cycles. -/
theorem permutation [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    [∀ S : Finset V, #S ≤ #{y | ∃ x ∈ S, G.Adj y x},
     ∃ σ : Equiv.Perm V, ∀ x, G.Adj x (σ x),
     ∃ P : Set (Set V), Setoid.IsPartition P ∧ ∀ K ∈ P, IsEdge G K ∨ IsOddCycle G K].TFAE := by
  tfae_have 1 ↔ 2 := step1
  tfae_have 2 → 3 := fun ⟨σ, hσ⟩ => step2 σ hσ
  tfae_have 3 → 2 := fun ⟨_, hP, h⟩ => step3 hP h
  tfae_finish

end Arche.Lessons.Next.N7Pairs.Permutation
