import Arche.Lessons.First.W2Closure.Subalgebras
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Which families are closed under intersection

Atom: `x.alg.closure.which.solution`. A family of subsets of `X` belongs to a closure operator if it
is the family of its closed sets. -/

namespace Arche.Lessons.First.W2Closure.Families
open Subalgebras Filter Topology
universe u

variable {X : Type u}

/-- `𝓕` is the family of closed sets of a closure operator. -/
def Belongs (𝓕 : Set (Set X)) : Prop := ∃ c : ClosureOperator (Set X), closedSets c = 𝓕

/-- `𝓕` belongs to a closure operator, and this operator is algebraic. -/
def BelongsAlgebraic (𝓕 : Set (Set X)) : Prop :=
  Belongs 𝓕 ∧ ∀ c : ClosureOperator (Set X), closedSets c = 𝓕 → Algebraic c

/-- `𝓕` belongs to a closure operator, and this operator is not algebraic. -/
def BelongsNotAlgebraic (𝓕 : Set (Set X)) : Prop :=
  Belongs 𝓕 ∧ ∀ c : ClosureOperator (Set X), closedSets c = 𝓕 → ¬ Algebraic c

lemma belongs_iff {𝓕 : Set (Set X)} : Belongs 𝓕 ↔ InterClosed 𝓕 :=
  ⟨fun ⟨c, h⟩ => h ▸ interClosed c, fun h => ⟨ofFamily 𝓕 h, closedSets_ofFamily h⟩⟩

/-! ## Rules with finitely many premises -/

/-- A rule `(P, z)` says: if all elements of `P` are present, so is `z`. -/
def ruleClosed (rules : Set (Set X × X)) : Set (Set X) := {C | ∀ r ∈ rules, r.1 ⊆ C → r.2 ∈ C}

/-- `grp.order.algebraic-closure-operator`, from (c) to (a). Rules with finite sets of premises give
an algebraic closure operator. -/
lemma algebraic_of_rules (rules : Set (Set X × X)) (fin : ∀ r ∈ rules, r.1.Finite) :
    BelongsAlgebraic (ruleClosed rules) := by
  refine ⟨belongs_iff.mpr fun 𝓖 h𝓖 r hr hP C hC =>
    h𝓖 hC r hr (hP.trans (Set.sInter_subset_of_mem hC)), fun c hc => algebraic_iff.mpr fun S => ?_⟩
  have closed (T : Set X) : c T ∈ ruleClosed rules := hc ▸ c.idempotent T
  -- the union `U` of the closures of the finite subsets of `S` is closed under the rules
  let U : Set X := {b | ∃ F : Set X, F.Finite ∧ F ⊆ S ∧ b ∈ c F}
  have hU : c U = U := by
    have : U ∈ ruleClosed rules := by
      intro r hr hP
      have hP' : ∀ p ∈ r.1, ∃ F : Set X, F.Finite ∧ F ⊆ S ∧ p ∈ c F := fun p hp => hP hp
      choose! F hF hFS hbF using hP'
      refine ⟨⋃ p ∈ r.1, F p, (fin r hr).biUnion fun p hp => hF p hp,
        Set.iUnion₂_subset fun p hp => hFS p hp, closed _ r hr fun p hp => ?_⟩
      exact c.monotone (Set.subset_biUnion_of_mem (u := F) hp) (hbF p hp)
    rw [← hc] at this
    exact this
  have hSU : S ⊆ U := fun a ha =>
    ⟨{a}, Set.finite_singleton a, Set.singleton_subset_iff.mpr ha, c.le_closure _ rfl⟩
  exact fun b hb => (c.monotone hSU).trans_eq hU hb

/-! ## The six families -/

/-- (a) The convex subsets of the plane. -/
def convexSets : Set (Set (ℝ × ℝ)) := {C | ∀ p ∈ C, ∀ q ∈ C, segment ℝ p q ⊆ C}

/-- (b) The subsets of `ℝ` that contain the limit of each convergent sequence of their elements. -/
def closedFamily : Set (Set ℝ) :=
  {C | ∀ (a : ℕ → ℝ) (l : ℝ), (∀ n, a n ∈ C) → Tendsto a atTop (𝓝 l) → l ∈ C}

/-- (c) The subsets of `ℝ` that contain an open interval around each of their points. -/
def openFamily : Set (Set ℝ) := {U | ∀ x ∈ U, ∃ a b, x ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ U}

/-- (d) The subsets of `ℕ` that are finite or equal to `ℕ`. -/
def finiteOrAll : Set (Set ℕ) := {C | C.Finite ∨ C = Set.univ}

/-- (e) The partial orders on `S`. -/
def partialOrders (S : Type u) : Set (Set (S × S)) :=
  {R | (∀ x, (x, x) ∈ R) ∧ (∀ x y, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧
    ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R}

/-- (f) The transitive relations on `S`. -/
def transitives (S : Type u) : Set (Set (S × S)) :=
  {R | ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R}

/-- The families (a), (b), (c) are those of Mathlib's convex, closed and open sets. -/
lemma families_eq : convexSets = {C | Convex ℝ C} ∧ closedFamily = {C | IsClosed C} ∧
    openFamily = {U | IsOpen U} := by
  refine ⟨Set.ext fun C => ?_, Set.ext fun C => ?_, Set.ext fun U => ?_⟩
  · exact ⟨fun h => convex_iff_segment_subset.mpr fun _ hp _ hq => h _ hp _ hq,
      fun h p hp q hq => convex_iff_segment_subset.mp h hp hq⟩
  · exact ⟨fun h => IsSeqClosed.isClosed fun a l => h a l,
      fun h a l ha hl => h.isSeqClosed ha hl⟩
  · exact (forall₂_congr fun x _ => mem_nhds_iff_exists_Ioo_subset.symm).trans
      isOpen_iff_mem_nhds.symm

/-! ## Step 1: (a) and (f) -/

/-- Step 1. (a) is given by rules with the premises `p` and `q`. -/
lemma convex_algebraic : BelongsAlgebraic convexSets := by
  have e : convexSets = ruleClosed {r | ∃ p q, r.1 = {p, q} ∧ r.2 ∈ segment ℝ p q} := by
    ext C
    constructor
    · rintro h ⟨P, z⟩ ⟨p, q, rfl, hz⟩ hP
      exact h p (hP (by simp)) q (hP (by simp)) hz
    · intro h p hp q hq z hz
      exact h ({p, q}, z) ⟨p, q, rfl, hz⟩ (Set.pair_subset hp hq)
  rw [e]
  refine algebraic_of_rules _ ?_
  rintro ⟨P, z⟩ ⟨p, q, rfl, -⟩
  exact Set.toFinite _

/-- Step 1. (f) is given by rules with the premises `(x, y)` and `(y, z)`. -/
lemma transitive_algebraic (S : Type u) : BelongsAlgebraic (transitives S) := by
  have e : transitives S = ruleClosed {r | ∃ x y z, r = ({(x, y), (y, z)}, (x, z))} := by
    ext R
    constructor
    · rintro h _ ⟨x, y, z, rfl⟩ hP
      exact h x y z (hP (by simp)) (hP (by simp))
    · intro h x y z hxy hyz
      exact h _ ⟨x, y, z, rfl⟩ (Set.pair_subset hxy hyz)
  rw [e]
  refine algebraic_of_rules _ ?_
  rintro _ ⟨x, y, z, rfl⟩
  exact Set.toFinite _

/-! ## Step 2: (b) and (d) -/

/-- If finite sets are closed, an algebraic closure adds nothing. -/
lemma eq_of_algebraic {c : ClosureOperator (Set X)} (hc : Algebraic c)
    (fin : ∀ F : Set X, F.Finite → F ∈ closedSets c) {S : Set X} {b : X} (hb : b ∈ c S) : b ∈ S := by
  obtain ⟨F, hF, hFS, hbF⟩ := algebraic_iff.mp hc S b hb
  exact hFS ((fin F hF).subset hbF)

/-- Step 2. (b): the closure of `{1, 1/2, 1/3, …}` contains `0`. -/
lemma closed_not_algebraic : BelongsNotAlgebraic closedFamily := by
  constructor
  · -- the limit lies in each member
    exact belongs_iff.mpr fun 𝓖 h𝓖 a l ha hl C hC => h𝓖 hC a l (fun n => ha n C hC) hl
  · intro c hc halg
    let D : Set ℝ := Set.range fun n : ℕ => 1 / ((n : ℝ) + 1)
    have h0 : (0 : ℝ) ∈ c D := by
      have h : c D ∈ closedFamily := hc ▸ c.idempotent D
      exact h _ 0 (fun n => c.le_closure D ⟨n, rfl⟩) tendsto_one_div_add_atTop_nhds_zero_nat
    have fin (F : Set ℝ) (hF : F.Finite) : F ∈ closedSets c := by
      rw [hc, families_eq.2.1]
      exact hF.isClosed
    obtain ⟨n, hn⟩ := eq_of_algebraic halg fin h0
    exact (Nat.one_div_pos_of_nat (α := ℝ) (n := n)).ne' hn

/-- Step 2. (d): the closure of the set of even numbers is `ℕ`. -/
lemma finite_not_algebraic : BelongsNotAlgebraic finiteOrAll := by
  constructor
  · refine belongs_iff.mpr fun 𝓖 h𝓖 => ?_
    by_cases h : ∀ C ∈ 𝓖, C = Set.univ
    · exact .inr (Set.sInter_eq_univ.mpr h)
    · push Not at h
      obtain ⟨C, hC, hne⟩ := h
      exact .inl (((h𝓖 hC).resolve_right hne).subset (Set.sInter_subset_of_mem hC))
  · intro c hc halg
    let E : Set ℕ := {n | Even n}
    have hE : E.Infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
      (fun a b h => by simpa using h) fun n => even_two_mul n
    have h1 : 1 ∈ c E := by
      have h : c E ∈ finiteOrAll := hc ▸ c.idempotent E
      rw [h.resolve_left fun hf => hE (hf.subset (c.le_closure E))]
      trivial
    have : Even 1 := eq_of_algebraic halg (fun F hF => hc ▸ Or.inl hF) h1
    exact absurd this (by decide)

/-! ## Step 3: (c) and (e) -/

/-- Step 3. The intersection of the intervals `(-1/n, 1/n)` for `n ≥ 1` is `{0}`. -/
lemma inter_intervals :
    ⋂₀ (Set.range fun n : ℕ => Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} := by
  ext x
  simp only [Set.sInter_range, Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact lt_asymm hn (abs_lt.mpr (h n))
  · rintro rfl n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact ⟨neg_lt_zero.mpr this, this⟩

/-- Step 3. (c) is not intersection-closed. -/
lemma open_not : ¬ Belongs openFamily := by
  intro h
  have := belongs_iff.mp h
    (Set.range fun n : ℕ => Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))
    (by rintro _ ⟨n, rfl⟩ x hx; exact ⟨_, _, hx, Set.Subset.rfl⟩)
  rw [inter_intervals] at this
  -- `{0}` contains no open interval around `0`
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := this 0 rfl
  have : b / 2 = 0 := hab ⟨by linarith, by linarith⟩
  linarith

/-- Step 3. (e): the intersection of the empty family is `S × S`, which is not a partial order. -/
lemma partialOrders_not (S : Type u) [Nontrivial S] : ¬ Belongs (partialOrders S) := by
  intro h
  have := belongs_iff.mp h ∅ (Set.empty_subset _)
  rw [Set.sInter_empty] at this
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  exact hxy (this.2.1 x y trivial trivial)

/-- `x.alg.closure.which.solution`. The families (a) and (f) belong to closure operators, and these
are algebraic; (b) and (d) belong to closure operators, and these are not algebraic; (c) and (e) do
not belong to closure operators. -/
theorem which :
    BelongsAlgebraic convexSets ∧ BelongsNotAlgebraic closedFamily ∧ ¬ Belongs openFamily ∧
    BelongsNotAlgebraic finiteOrAll ∧
    (∀ (S : Type u) [Nontrivial S], ¬ Belongs (partialOrders S)) ∧
    ∀ S : Type u, BelongsAlgebraic (transitives S) :=
  ⟨convex_algebraic, closed_not_algebraic, open_not, finite_not_algebraic,
    fun S _ => partialOrders_not S, transitive_algebraic⟩

/-- The remarks of `x.alg.closure.which.solution`. The intersection of a nonempty family of partial
orders is a partial order; adding the whole set `S × S` gives an intersection-closed family; and for
`x ≠ y` no partial order, and so no least one, contains both `(x, y)` and `(y, x)`. -/
theorem remarks (S : Type u) :
    (∀ 𝓖 ⊆ partialOrders S, 𝓖.Nonempty → ⋂₀ 𝓖 ∈ partialOrders S) ∧
    Belongs (insert Set.univ (partialOrders S)) ∧
    ∀ x y : S, x ≠ y → ¬ ∃ R ∈ partialOrders S, (x, y) ∈ R ∧ (y, x) ∈ R := by
  have ne (𝓖) (h : 𝓖 ⊆ partialOrders S) (hne : 𝓖.Nonempty) : ⋂₀ 𝓖 ∈ partialOrders S := by
    obtain ⟨R₀, h₀⟩ := hne
    exact ⟨fun x R hR => (h hR).1 x, fun x y hxy hyx => (h h₀).2.1 x y (hxy _ h₀) (hyx _ h₀),
      fun x y z hxy hyz R hR => (h hR).2.2 x y z (hxy R hR) (hyz R hR)⟩
  refine ⟨ne, belongs_iff.mpr fun 𝓖 h𝓖 => ?_, fun x y hxy ⟨R, hR, h1, h2⟩ => hxy (hR.2.1 x y h1 h2)⟩
  -- members equal to `S × S` do not change the intersection
  have e : ⋂₀ 𝓖 = ⋂₀ (𝓖 ∩ partialOrders S) := by
    refine Set.Subset.antisymm (Set.sInter_subset_sInter Set.inter_subset_left) ?_
    intro p hp R hR
    rcases h𝓖 hR with rfl | h
    · trivial
    · exact hp R ⟨hR, h⟩
  rw [e]
  rcases (𝓖 ∩ partialOrders S).eq_empty_or_nonempty with h | h
  · rw [h, Set.sInter_empty]
    exact .inl rfl
  · exact .inr (ne _ Set.inter_subset_right h)

end Arche.Lessons.First.W2Closure.Families
