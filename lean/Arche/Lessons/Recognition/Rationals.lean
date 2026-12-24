import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.DenselyOrdered
import Arche.Lessons.Recognition.Cantor

/-!
# How to recognise the rational numbers

The four steps of `top.characterisations.rationals.proof`: a tree of clopen sets with chosen
points, and addresses that end in zeros.
-/

open Set Filter Topology TopologicalSpace PiNat

namespace Arche.Lessons.Recognition.Rationals

open Partition Scheme

universe u

/-- The sequences of natural numbers that end in zeros. -/
def E : Set (ℕ → ℕ) := {a | ∃ N, ∀ n, N ≤ n → a n = 0}

/-- Cantor's diagonal sequence. -/
theorem not_countable_sequences : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun k => !(g k k)
  have := congrFun hn n
  simp at this

section Proof

variable {X : Type*} [MetricSpace X] [Countable X]

/-! ### Step 1 -/

theorem not_compact (hi : ∀ x : X, ¬ IsOpen {x}) {C : Set X} (hC : IsClopen C)
    (hne : C.Nonempty) : ¬ IsCompact C := by
  intro hc
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have : Nonempty C := hne.to_subtype
  have : TotallyDisconnectedSpace C := by
    refine ⟨fun S _ hS x hx y hy => ?_⟩
    by_contra hxy
    -- a clopen set that contains `x` and not `y` splits the connected set
    obtain ⟨V, hV, hxV, hVy⟩ := zeroDim_iff.mp (countable_zeroDim C).1 {y}ᶜ
      isOpen_compl_singleton x hxy
    exact hVy (hS.subset_isClopen hV ⟨x, hx, hxV⟩ hy) rfl
  have hiC : ∀ x : C, ¬ IsOpen {x} := by
    intro x hx
    have := hC.isOpen.isOpenMap_subtypeVal _ hx
    rw [image_singleton] at this
    exact hi _ this
  obtain ⟨e⟩ := Cantor.cantor.1 C hiC
  exact not_countable_sequences e.symm.injective.countable

theorem infinite_pieces (hi : ∀ x : X, ¬ IsOpen {x}) {C : Set X} (hC : IsClopen C)
    (hne : C.Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ W : ℕ → Set X, Pieces C ε W := by
  obtain ⟨h0, _⟩ := countable_zeroDim X
  exact exists_infinite h0 hC hne hε (not_compact hi hC hne)

/-! ### Step 2 -/

/-- A nonempty clopen set `C_s` with its point `p_s`. -/
structure Node (X : Type*) [MetricSpace X] where
  C : Set X
  p : X
  clopen : IsClopen C
  mem : p ∈ C

/-- The conditions on the parts of a set of length `k`. -/
structure Children (num : X → ℕ) (N : Node X) (k : ℕ) (M : ℕ → Node X) : Prop where
  union : ⋃ n, (M n).C = N.C
  disjoint : Pairwise fun m n => Disjoint (M m).C (M n).C
  small : ∀ n, Small (1 / ((k : ℝ) + 1)) (M n).C
  zero : (M 0).p = N.p
  least : ∀ n, n ≠ 0 → ∀ y ∈ (M n).C, num (M n).p ≤ num y

theorem exists_children (hi : ∀ x : X, ¬ IsOpen {x}) (num : X → ℕ) (N : Node X) (k : ℕ) :
    ∃ M : ℕ → Node X, Children num N k M := by
  obtain ⟨W, hW⟩ := infinite_pieces hi N.clopen ⟨_, N.mem⟩ (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  -- the piece that contains the chosen point gets the number `0`
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hW.union.ge N.mem)
  have hV := hW.reindex (Equiv.swap 0 m)
  have h0 : N.p ∈ W (Equiv.swap 0 m 0) := by rwa [Equiv.swap_apply_left]
  have hp : ∀ n, ∃ p ∈ W (Equiv.swap 0 m n), (n = 0 → p = N.p) ∧
      (n ≠ 0 → ∀ y ∈ W (Equiv.swap 0 m n), num p ≤ num y) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact ⟨N.p, h0, fun _ => rfl, fun h => (h rfl).elim⟩
    · obtain ⟨p, hp, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ W (Equiv.swap 0 m n)) num
        (hV.nonempty n)
      exact ⟨p, hp, fun h => absurd h hn, fun _ y hy => (le_total _ _).elim id (hmin hy)⟩
  choose p hpW hp0 hpn using hp
  exact ⟨fun n => ⟨_, p n, hV.clopen n, hpW n⟩, hV.union, hV.disjoint, hV.small, hp0 0 rfl, hpn⟩

/-- The tree of the second step: `node (n :: s)` belongs to the sequence `s` followed by `n`. -/
theorem exists_nodes [Nonempty X] (hi : ∀ x : X, ¬ IsOpen {x}) (num : X → ℕ) :
    ∃ node : List ℕ → Node X, (node []).C = univ ∧
      ∀ s, Children num (node s) s.length fun n => node (n :: s) := by
  choose M hM using fun (N : Node X) k => exists_children hi num N k
  exact ⟨fun s => s.rec ⟨univ, Classical.arbitrary X, isClopen_univ, mem_univ _⟩
    fun n s N => M N s.length n, rfl, fun s => hM _ _⟩

end Proof

section Addresses

variable {X : Type*} [MetricSpace X] {num : X → ℕ} {node : List ℕ → Node X}

theorem isTree (h0 : (node []).C = univ)
    (h : ∀ s, Children num (node s) s.length fun n => node (n :: s)) :
    Tree fun s => (node s).C where
  root := h0
  clopen s := (node s).clopen
  nonempty s := ⟨_, (node s).mem⟩
  union s := (h s).union
  disjoint s := (h s).disjoint
  small a ε hε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k + 1, fun x hx y hy => ((h (res a k)).small (a k) x hx y hy).trans ?_⟩
    rw [res_length]
    exact hk.le

/-! ### Step 3 -/

/-- As long as only zeros follow, the chosen point stays the same. -/
theorem point_constant (h : ∀ s, Children num (node s) s.length fun n => node (n :: s))
    {a : ℕ → ℕ} {k l : ℕ} (hkl : k ≤ l) (hz : ∀ i, k ≤ i → i < l → a i = 0) :
    (node (res a l)).p = (node (res a k)).p := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [res_succ, hz l hl l.lt_succ_self, (h (res a l)).zero]
    exact ih fun i h1 h2 => hz i h1 (h2.trans l.lt_succ_self)

/-- If `a_k` and `a_m` are not zero, the points chosen there are different. -/
theorem points_ne (h0 : (node []).C = univ)
    (h : ∀ s, Children num (node s) s.length fun n => node (n :: s)) {a : ℕ → ℕ} {k m : ℕ}
    (hkm : k < m) (hm : a m ≠ 0) :
    (node (res a (k + 1))).p ≠ (node (res a (m + 1))).p := by
  classical
  -- the next place after `k` with a number other than zero
  have hex : ∃ l, k < l ∧ a l ≠ 0 := ⟨m, hkm, hm⟩
  obtain ⟨hl, hal⟩ := Nat.find_spec hex
  have hlm : Nat.find hex ≤ m := Nat.find_min' hex ⟨hkm, hm⟩
  have hmin : ∀ i, i < Nat.find hex → ¬ (k < i ∧ a i ≠ 0) := fun i => Nat.find_min hex
  generalize Nat.find hex = l at *
  have hp : (node (res a l)).p = (node (res a (k + 1))).p :=
    point_constant h hl fun i h1 h2 => not_not.mp fun h3 => hmin i h2 ⟨h1, h3⟩
  -- it lies in the piece with the number `0`
  have hin : (node (res a (k + 1))).p ∈ (node (0 :: res a l)).C := by
    rw [← hp, ← (h (res a l)).zero]
    exact (node _).mem
  have hout : (node (res a (k + 1))).p ∉ (node (res a (l + 1))).C := fun hc =>
    disjoint_left.mp ((h (res a l)).disjoint hal.symm) hin hc
  intro heq
  exact hout (heq ▸ (isTree h0 h).antitone a (Nat.succ_le_succ hlm) (node (res a (m + 1))).mem)

theorem address_mem (hnum : Function.Injective num) (h0 : (node []).C = univ)
    (h : ∀ s, Children num (node s) s.length fun n => node (n :: s)) (x : X) :
    (isTree h0 h).address x ∈ E := by
  have hx := (isTree h0 h).mem_address x
  generalize (isTree h0 h).address x = a at *
  -- the points chosen at the places of `K` have numbers up to the number of `x`
  let K := {k | a k ≠ 0}
  have hmaps : MapsTo (fun k => num (node (res a (k + 1))).p) K (Iic (num x)) := fun k hk =>
    (h (res a k)).least (a k) hk x (hx (k + 1))
  have hinj : InjOn (fun k => num (node (res a (k + 1))).p) K := by
    intro k hk m hm hkm
    rcases lt_trichotomy k m with hlt | heq | hlt
    · exact (points_ne h0 h hlt hm (hnum hkm)).elim
    · exact heq
    · exact (points_ne h0 h hlt hk (hnum hkm).symm).elim
  have hK : K.Finite := Finite.of_injOn hmaps hinj (finite_Iic _)
  obtain ⟨N, hN⟩ := hK.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hne
  exact absurd (hN hne) (by omega)

theorem range_address (hnum : Function.Injective num) (h0 : (node []).C = univ)
    (h : ∀ s, Children num (node s) s.length fun n => node (n :: s)) :
    range (isTree h0 h).address = E := by
  refine Subset.antisymm (range_subset_iff.mpr (address_mem hnum h0 h)) ?_
  rintro a ⟨N, hN⟩
  refine ⟨(node (res a N)).p, (isTree h0 h).eq_address fun k => ?_⟩
  rcases le_total k N with hk | hk
  · exact (isTree h0 h).antitone a hk (node (res a N)).mem
  · rw [← point_constant h hk fun i h1 _ => hN i h1]
    exact (node (res a k)).mem

end Addresses

/-! ### Step 4 -/

theorem homeomorph_E (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [Countable X] [Nonempty X]
    (hi : ∀ x : X, ¬ IsOpen {x}) : Nonempty (X ≃ₜ E) := by
  classical
  let := metrizableSpaceMetric X
  -- the number of a point is its first place in a list of all points
  obtain ⟨L, hL⟩ := exists_surjective_nat X
  let num : X → ℕ := fun x => Nat.find (hL x)
  have hnum : Function.Injective num := fun x y hxy =>
    (Nat.find_spec (hL x)).symm.trans ((congrArg L hxy).trans (Nat.find_spec (hL y)))
  obtain ⟨node, h0, h⟩ := exists_nodes hi num
  exact range_address hnum h0 h ▸ ⟨(isTree h0 h).isEmbedding_address.toHomeomorph⟩

theorem rat_not_isolated (x : ℚ) : ¬ IsOpen {x} := not_isOpen_singleton x

theorem sierpinski (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [Countable X] [Nonempty X]
    (hi : ∀ x : X, ¬ IsOpen {x}) : Nonempty (X ≃ₜ ℚ) :=
  let ⟨e⟩ := homeomorph_E X hi
  let ⟨f⟩ := homeomorph_E ℚ rat_not_isolated
  ⟨e.trans f.symm⟩

/-! ### The two examples -/

theorem interval_not_isolated (x : Icc (0 : ℚ) 1) : ¬ IsOpen {x} := by
  intro h
  obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.mp h
  have hxU : x.1 ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := hUx ▸ mem_singleton x
    exact this
  have hx : x.1 ∈ closure (Ioo (0 : ℚ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact x.2
  have hsub : U ∩ Ioo 0 1 ⊆ {x.1} := by
    intro y hy
    have : (⟨y, Ioo_subset_Icc_self hy.2⟩ : Icc (0 : ℚ) 1) ∈ Subtype.val ⁻¹' U := hy.1
    rw [hUx] at this
    exact congrArg Subtype.val this
  have heq : U ∩ Ioo 0 1 = {x.1} :=
    (mem_closure_iff.mp hx U hU hxU).subset_singleton_iff.mp hsub
  exact rat_not_isolated x.1 (heq ▸ hU.inter isOpen_Ioo)

theorem product_not_isolated (x : ℚ × ℚ) : ¬ IsOpen {x} := by
  intro h
  have := h.preimage (continuous_id.prodMk (continuous_const (y := x.2)))
  refine rat_not_isolated x.1 ?_
  convert this using 1
  ext y
  simp [Prod.ext_iff]

/-- top.characterisations.rationals.proof -/
theorem rationals :
    (∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [Countable X] [Nonempty X],
      (∀ x : X, ¬ IsOpen {x}) → Nonempty (X ≃ₜ ℚ)) ∧
    (Nonempty (Icc (0 : ℚ) 1 ≃ₜ ℚ) ∧ (∃ a b : Icc (0 : ℚ) 1, ∀ x, a ≤ x ∧ x ≤ b) ∧
      (¬ ∃ a : ℚ, ∀ x, a ≤ x) ∧ ¬ ∃ b : ℚ, ∀ x, x ≤ b) ∧
    Nonempty (ℚ × ℚ ≃ₜ ℚ) := by
  have : Nonempty (Icc (0 : ℚ) 1) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun X => sierpinski X, ⟨sierpinski _ interval_not_isolated,
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun x => ⟨x.2.1, x.2.2⟩⟩, ?_, ?_⟩,
    sierpinski _ product_not_isolated⟩
  · rintro ⟨a, ha⟩
    linarith [ha (a - 1)]
  · rintro ⟨b, hb⟩
    linarith [hb (b + 1)]

end Arche.Lessons.Recognition.Rationals
