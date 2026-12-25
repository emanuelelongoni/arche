import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! # The congruences of a finite chain and of the lattice `M₃`

Atom: `x.alg.structures.diamond.solution`. -/

namespace Arche.Lessons.First.W2Structures.Diamond
open Arche.Lessons.UniversalAlgebra.Free Signatures
universe u v

/-! ## Congruences of a lattice -/

lemma cong_ext {σ : Signature.{u}} {A : Alg.{u, v} σ} {α β : Cong A}
    (h : ∀ x y, α.rel x y ↔ β.rel x y) : α = β := by
  obtain ⟨r, _, _⟩ := α
  obtain ⟨s, _, _⟩ := β
  obtain rfl : r = s := funext fun x => funext fun y => propext (h x y)
  rfl

section
variable {L : Type u} [Lattice L] (α : Cong (latticeAlg L)) {x y x' y' : L}

lemma refl (x : L) : α.rel x x := α.equiv.refl x

lemma symm (h : α.rel x y) : α.rel y x := α.equiv.symm h

lemma trans {z : L} (h : α.rel x y) (k : α.rel y z) : α.rel x z := α.equiv.trans h k

lemma meet (h : α.rel x y) (k : α.rel x' y') : α.rel (x ⊓ x' : L) (y ⊓ y' : L) :=
  α.respects .meet ![x, x'] ![y, y'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

lemma join (h : α.rel x y) (k : α.rel x' y') : α.rel (x ⊔ x' : L) (y ⊔ y' : L) :=
  α.respects .join ![x, x'] ![y, y'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

/-- The test in one place: an equivalence relation is a congruence if one entry of a meet or a
join may be changed. -/
def ofTest (r : L → L → Prop) (e : Equivalence r) (hm : ∀ x y k, r x y → r (x ⊓ k) (y ⊓ k))
    (hj : ∀ x y k, r x y → r (x ⊔ k) (y ⊔ k)) : Cong (latticeAlg L) where
  rel := r
  equiv := e
  respects := by
    have two_meet (x y x' y' : L) (h : r x y) (k : r x' y') : r (x ⊓ x') (y ⊓ y') := by
      have := hm x' y' y k
      rw [inf_comm x', inf_comm y'] at this
      exact e.trans (hm x y x' h) this
    have two_join (x y x' y' : L) (h : r x y) (k : r x' y') : r (x ⊔ x') (y ⊔ y') := by
      have := hj x' y' y k
      rw [sup_comm x', sup_comm y'] at this
      exact e.trans (hj x y x' h) this
    rintro (_ | _) a b h
    · exact two_meet _ _ _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact two_join _ _ _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
end

/-! ## The chain -/

/-- All classes of `r` are intervals `{i, …, j}`. -/
def IntervalClasses {n : ℕ} (r : Fin n → Fin n → Prop) : Prop :=
  ∀ x, ∃ i j : Fin n, i ≤ j ∧ {y | r x y} = Set.Icc i j

variable {n : ℕ}

/-- Step 1. If `i α j` and `i < k < j`, then `k = i ∨ k α j ∨ k = j`. -/
lemma between (α : Cong (latticeAlg (Fin n))) {i k j : Fin n} (h : α.rel i j) (hi : i < k)
    (hj : k < j) : α.rel k j := by
  have := join α h (refl α k)
  rwa [sup_eq_right.mpr hi.le, sup_eq_left.mpr hj.le] at this

/-- Step 1. The classes of a congruence on the chain are intervals. -/
lemma classes_intervals (α : Cong (latticeAlg (Fin n))) :
    IntervalClasses (n := n) α.rel := by
  classical
  intro x
  let s : Finset (Fin n) := Finset.univ.filter fun y => α.rel x y
  have mem (y : Fin n) : y ∈ s ↔ α.rel x y := by simp [s]
  have ne : s.Nonempty := ⟨x, (mem x).mpr (refl α x)⟩
  have lo := (mem _).mp (s.min'_mem ne)
  have hi := (mem _).mp (s.max'_mem ne)
  refine ⟨s.min' ne, s.max' ne, s.min'_le_max' ne, Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨s.min'_le y ((mem y).mpr h), s.le_max' y ((mem y).mpr h)⟩
  · change α.rel x y
    rcases h.1.eq_or_lt with e | hl
    · rwa [← e]
    rcases h.2.eq_or_lt with e | hr
    · rwa [e]
    exact trans α hi (symm α (between α (trans α (symm α lo) hi) hl hr))

/-- An element between two elements of an interval class lies in that class. -/
lemma same_class {r : Fin n → Fin n → Prop} (e : Equivalence r) (h : IntervalClasses r)
    {i k j : Fin n} (hij : r i j) (hi : i ≤ k) (hj : k ≤ j) : r k j := by
  obtain ⟨a, b, _, hab⟩ := h i
  have h1 : i ∈ Set.Icc a b := hab ▸ e.refl i
  have h2 : j ∈ Set.Icc a b := hab ▸ hij
  have h3 : k ∈ {y | r i y} := hab ▸ ⟨h1.1.trans hi, hj.trans h2.2⟩
  exact e.trans (e.symm h3) hij

/-- Step 2 for the join, with `i ≤ j`. -/
lemma join_le {r : Fin n → Fin n → Prop} (e : Equivalence r) (h : IntervalClasses r)
    {i j : Fin n} (hij : r i j) (l : i ≤ j) (k : Fin n) : r (i ⊔ k) (j ⊔ k) := by
  rcases le_or_gt k i with hk | hk
  · rwa [sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans l)]
  rcases le_or_gt j k with hk' | hk'
  · rw [sup_eq_right.mpr hk.le, sup_eq_right.mpr hk']
    exact e.refl k
  · rw [sup_eq_right.mpr hk.le, sup_eq_left.mpr hk'.le]
    exact same_class e h hij hk.le hk'.le

/-- Step 2 for the meet, with `i ≤ j`. -/
lemma meet_le {r : Fin n → Fin n → Prop} (e : Equivalence r) (h : IntervalClasses r)
    {i j : Fin n} (hij : r i j) (l : i ≤ j) (k : Fin n) : r (i ⊓ k) (j ⊓ k) := by
  rcases le_or_gt k i with hk | hk
  · rw [inf_eq_right.mpr hk, inf_eq_right.mpr (hk.trans l)]
    exact e.refl k
  rcases le_or_gt j k with hk' | hk'
  · rwa [inf_eq_left.mpr hk.le, inf_eq_left.mpr hk']
  · rw [inf_eq_left.mpr hk.le, inf_eq_right.mpr hk'.le]
    exact e.trans hij (e.symm (same_class e h hij hk.le hk'.le))

/-- Step 2. An equivalence relation whose classes are intervals is a congruence. -/
def ofIntervals (r : Fin n → Fin n → Prop) (e : Equivalence r) (h : IntervalClasses r) :
    Cong (latticeAlg (Fin n)) :=
  ofTest r e
    (fun i j k hij => (le_total i j).elim (fun l => meet_le e h hij l k)
      fun l => e.symm (meet_le e h (e.symm hij) l k))
    (fun i j k hij => (le_total i j).elim (fun l => join_le e h hij l k)
      fun l => e.symm (join_le e h (e.symm hij) l k))

/-- Part (a), first statement. -/
theorem chain_congruences (r : Fin n → Fin n → Prop) :
    (∃ α : Cong (latticeAlg (Fin n)), α.rel = r) ↔ Equivalence r ∧ IntervalClasses r :=
  ⟨by rintro ⟨α, rfl⟩; exact ⟨α.equiv, classes_intervals α⟩,
    fun ⟨e, h⟩ => ⟨ofIntervals r e h, rfl⟩⟩

/-! ## Step 3: the number of congruences -/
section
variable {m : ℕ}

/-- The places `i` for which `i` and `i + 1` are in different classes. -/
def cuts (α : Cong (latticeAlg (Fin (m + 1)))) : Set (Fin m) :=
  {i | ¬ α.rel (i.castSucc : Fin (m + 1)) (i.succ : Fin (m + 1))}

/-- Two elements `i ≤ j` are related exactly if there is no cut between them. -/
lemma rel_iff_cuts (α : Cong (latticeAlg (Fin (m + 1)))) {i j : Fin (m + 1)} (l : i ≤ j) :
    α.rel i j ↔ ∀ k ∈ cuts α, ¬ (i ≤ k.castSucc ∧ k.castSucc < j) := by
  constructor
  · rintro h k hk ⟨h1, h2⟩
    have e := α.equiv
    have c := classes_intervals α
    have h3 : k.succ ≤ j := Fin.castSucc_lt_iff_succ_le.mp h2
    have a1 := same_class e c h h1 h2.le
    have a2 := same_class e c h (h1.trans k.castSucc_lt_succ.le) h3
    exact hk (trans α a1 (symm α a2))
  · induction j using Fin.induction with
    | zero => intro _; rw [le_antisymm l (Fin.zero_le i)]; exact refl α _
    | succ j ih =>
      intro h
      rcases l.eq_or_lt with e | lt
      · rw [e]; exact refl α _
      have le : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr lt
      refine trans α (ih le fun k hk hk' => h k hk ⟨hk'.1, hk'.2.trans j.castSucc_lt_succ⟩) ?_
      by_contra hj
      exact h j hj ⟨le, j.castSucc_lt_succ⟩

/-- The partition with the given cuts: `i` and `j` are related if no cut separates them. -/
def fromCuts (S : Set (Fin m)) (i j : Fin (m + 1)) : Prop :=
  ∀ k ∈ S, (i ≤ k.castSucc ↔ j ≤ k.castSucc)

lemma fromCuts_equiv (S : Set (Fin m)) : Equivalence (fromCuts S) :=
  ⟨fun _ _ _ => Iff.rfl, fun h k hk => (h k hk).symm, fun h h' k hk => (h k hk).trans (h' k hk)⟩

lemma fromCuts_intervals (S : Set (Fin m)) : IntervalClasses (fromCuts S) := by
  classical
  intro x
  let s : Finset (Fin (m + 1)) := Finset.univ.filter fun y => fromCuts S x y
  have mem (y : Fin (m + 1)) : y ∈ s ↔ fromCuts S x y := by simp [s]
  have ne : s.Nonempty := ⟨x, (mem x).mpr ((fromCuts_equiv S).refl x)⟩
  have lo := (mem _).mp (s.min'_mem ne)
  have hi := (mem _).mp (s.max'_mem ne)
  refine ⟨s.min' ne, s.max' ne, s.min'_le_max' ne, Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨s.min'_le y ((mem y).mpr h), s.le_max' y ((mem y).mpr h)⟩
  · exact fun k hk => ⟨fun hx => h.2.trans ((hi k hk).mp hx),
      fun hy => (lo k hk).mpr (h.1.trans hy)⟩

/-- Each subset of the places is the set of cuts of exactly one congruence. -/
lemma cuts_bijective : Function.Bijective (cuts (m := m)) := by
  constructor
  · intro α β h
    have key {i j : Fin (m + 1)} (l : i ≤ j) : α.rel i j ↔ β.rel i j := by
      rw [rel_iff_cuts α l, rel_iff_cuts β l, h]
    refine cong_ext fun (i j : Fin (m + 1)) => ?_
    rcases le_total i j with l | l
    · exact key l
    · exact ⟨fun r => symm β ((key l).mp (symm α r)), fun r => symm α ((key l).mpr (symm β r))⟩
  · intro S
    refine ⟨ofIntervals _ (fromCuts_equiv S) (fromCuts_intervals S), Set.ext fun i => ?_⟩
    change ¬ fromCuts S i.castSucc i.succ ↔ i ∈ S
    constructor
    · intro h
      by_contra hi
      refine h fun k hk => ⟨fun l => ?_, fun l => i.castSucc_lt_succ.le.trans l⟩
      have l' : i ≤ k := Fin.castSucc_le_castSucc_iff.mp l
      exact Fin.succ_le_castSucc_iff.mpr (l'.lt_of_ne fun e => hi (e ▸ hk))
    · exact fun hi h => absurd ((h i hi).mp le_rfl) (not_le.mpr i.castSucc_lt_succ)
end

/-- Step 3. The chain with `n ≥ 1` elements has `2^(n-1)` congruences. -/
theorem chain_count (hn : 1 ≤ n) : Nat.card (Cong (latticeAlg (Fin n))) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.card_eq_of_bijective _ cuts_bijective, Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_fin, Nat.add_sub_cancel]

/-! ## The diamond -/

/-- The set `{0, a, b, c, 1}`. -/
inductive M₃ | bot | a | b | c | top
  deriving DecidableEq, Fintype

namespace M₃
/-- `x ≤ y` if `x = 0` or `y = 1` or `x = y`. -/
instance : LE M₃ := ⟨fun x y => x = bot ∨ y = top ∨ x = y⟩
instance : DecidableLE M₃ := fun x y => inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y))

instance : Lattice M₃ where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf x y := if x ≤ y then x else if y ≤ x then y else bot
  sup x y := if x ≤ y then y else if y ≤ x then x else top
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide

/-- `x` is one of `a, b, c`. -/
def Middle (x : M₃) : Prop := x = a ∨ x = b ∨ x = c
instance : DecidablePred Middle := fun x => inferInstanceAs (Decidable (x = a ∨ x = b ∨ x = c))

lemma bot_le' (x : M₃) : bot ≤ x := Or.inl rfl
lemma le_top' (x : M₃) : x ≤ top := Or.inr (Or.inl rfl)

/-- Any two of `a, b, c` have the meet `0` and the join `1`. -/
lemma middle_ops : ∀ x y : M₃, Middle x → Middle y → x ≠ y → x ⊓ y = bot ∧ x ⊔ y = top := by
  decide

lemma cases (x : M₃) : x = bot ∨ x = top ∨ Middle x := by
  cases x <;> simp [Middle]

/-- Below one of `a, b, c` there is only `0` beside the element itself. -/
lemma below {x y : M₃} (hx : Middle x) (h : y ≤ x) (ne : y ≠ x) : y = bot := by
  rcases h with h | h | h
  · exact h
  · subst h; rcases hx with h | h | h <;> cases h
  · exact absurd h ne

/-- For each `y` among `a, b, c` there are two others. -/
lemma others : ∀ x : M₃, Middle x → ∃ y z, Middle y ∧ Middle z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z ∧
    ∀ u, u = bot ∨ u = top ∨ u = x ∨ u = y ∨ u = z := by
  rintro _ (rfl | rfl | rfl)
  · exact ⟨b, c, by decide⟩
  · exact ⟨a, c, by decide⟩
  · exact ⟨a, b, by decide⟩
end M₃
open M₃

variable (α : Cong (latticeAlg M₃))

/-- Step 4, after the exchange of names. -/
lemma first_reduction' {x y : M₃} (h : α.rel x y) (nle : ¬ x ≤ y) :
    ∃ z : M₃, Middle z ∧ α.rel M₃.bot z := by
  have hx : α.rel x (y ⊓ x : M₃) := by
    have := meet α h (refl α x)
    rwa [inf_idem] at this
  have ne : y ⊓ x ≠ x := fun e => nle (e ▸ inf_le_left)
  rcases M₃.cases x with rfl | rfl | mx
  · exact absurd (bot_le' y) nle
  · -- `x = 1`: choose `z` with `z ∧ y = 0`.
    have hz : ∃ z : M₃, Middle z ∧ z ⊓ y = M₃.bot := by
      rcases M₃.cases y with rfl | rfl | my
      · exact ⟨.a, Or.inl rfl, inf_eq_right.mpr (bot_le' _)⟩
      · exact absurd le_rfl nle
      · obtain ⟨z, _, mz, _, hz, _⟩ := others y my
        exact ⟨z, mz, (middle_ops z y mz my hz).1⟩
    obtain ⟨z, mz, hz⟩ := hz
    refine ⟨z, mz, symm α ?_⟩
    have := meet α (refl α z) h
    rwa [inf_eq_left.mpr (le_top' z), hz] at this
  · rw [below mx inf_le_right ne] at hx
    exact ⟨x, mx, symm α hx⟩

/-- Step 4. A congruence that relates two different elements relates `0` to one of `a, b, c`. -/
lemma first_reduction {x y : M₃} (h : α.rel x y) (ne : x ≠ y) :
    ∃ z : M₃, Middle z ∧ α.rel M₃.bot z := by
  by_cases l : x ≤ y
  · exact first_reduction' α (symm α h) fun l' => ne (le_antisymm l l')
  · exact first_reduction' α h l

/-- Step 5, one of the two others: `y = 0 ∨ y α x ∨ y = 1`. -/
lemma to_top {x y : M₃} (h : α.rel M₃.bot x) (mx : Middle x) (my : Middle y) (ne : y ≠ x) :
    α.rel y M₃.top := by
  have := join α h (refl α y)
  rwa [sup_eq_right.mpr (bot_le' y), (middle_ops x y mx my ne.symm).2] at this

/-- Step 5. A congruence that relates two different elements relates all. -/
lemma spreading {x y : M₃} (h : α.rel x y) (ne : x ≠ y) (u v : M₃) : α.rel u v := by
  obtain ⟨x, mx, h0x⟩ := first_reduction α h ne
  obtain ⟨y, z, my, mz, hy, hz, hyz, -⟩ := others x mx
  have y1 := to_top α h0x mx my hy
  have z1 := to_top α h0x mx mz hz
  have h0y : α.rel M₃.bot y := by
    have := meet α z1 (refl α y)
    rwa [(middle_ops z y mz my hyz.symm).1, inf_eq_right.mpr (le_top' y)] at this
  have h01 : α.rel M₃.bot M₃.top := trans α h0y y1
  have all (u : M₃) : α.rel M₃.bot u := by
    have := meet α (refl α u) h01
    rwa [inf_eq_right.mpr (bot_le' u), inf_eq_left.mpr (le_top' u)] at this
  exact trans α (symm α (all u)) (all v)

/-- Equality, as a congruence. -/
def equality {σ : Signature.{u}} (A : Alg.{u, v} σ) : Cong A :=
  ⟨Eq, eq_equivalence, fun _ _ _ h => congrArg _ (funext h)⟩

/-- The relation with a single class. -/
def single {σ : Signature.{u}} (A : Alg.{u, v} σ) : Cong A :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩

/-- Part (b): equality and the relation with a single class are different congruences, and there
is no other. -/
theorem diamond_congruences :
    equality (latticeAlg M₃) ≠ single (latticeAlg M₃) ∧
      ∀ α : Cong (latticeAlg M₃), α = equality _ ∨ α = single _ := by
  constructor
  · intro h
    have e : M₃.bot = M₃.top := (congrArg (fun β => β.rel M₃.bot M₃.top) h).mpr trivial
    cases e
  · intro α
    by_cases h : ∃ x y : M₃, α.rel x y ∧ x ≠ y
    · obtain ⟨x, y, h, ne⟩ := h
      exact Or.inr (cong_ext fun u v => iff_true_intro (spreading α h ne u v))
    · refine Or.inl (cong_ext fun (u v : M₃) => ⟨fun r => ?_, fun (e : u = v) => e ▸ refl α u⟩)
      by_contra ne
      exact h ⟨u, v, r, ne⟩

/-- `x.alg.structures.diamond.solution`. (a) On the chain with `n ≥ 1` elements the congruences are
the equivalence relations whose classes are intervals, and there are `2^(n-1)`. (b) On `M₃`, where
any two of `a, b, c` have the meet `0` and the join `1`, there are exactly two congruences,
equality and the relation with a single class. -/
theorem diamond :
    (∀ n : ℕ, 1 ≤ n →
      (∀ r : Fin n → Fin n → Prop, (∃ α : Cong (latticeAlg (Fin n)), α.rel = r) ↔
        Equivalence r ∧ ∀ x, ∃ i j : Fin n, i ≤ j ∧ {y | r x y} = Set.Icc i j) ∧
      Nat.card (Cong (latticeAlg (Fin n))) = 2 ^ (n - 1)) ∧
    (∀ x y : M₃, Middle x → Middle y → x ≠ y → x ⊓ y = M₃.bot ∧ x ⊔ y = M₃.top) ∧
    equality (latticeAlg M₃) ≠ single (latticeAlg M₃) ∧
      ∀ α : Cong (latticeAlg M₃), α = equality _ ∨ α = single _ :=
  ⟨fun _ hn => ⟨chain_congruences, chain_count hn⟩, middle_ops, diamond_congruences⟩

end Arche.Lessons.First.W2Structures.Diamond
