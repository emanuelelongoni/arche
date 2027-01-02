import Arche.Lessons.Next.N8Order.Rankings
import Mathlib.Basic.Real.Basic

/-! `set.order.scales.proof`: break ties with one ranking. The file also holds the definitions of
`set.order.dimension`. -/

namespace Arche.Lessons.Next.N8Order.Scales

open Rankings

universe u v w

variable {X : Type u} {ι : Type v}

/-- The rankings `R i` determine the order `le`: `x ≤ y` holds exactly when `x` is equal to `y` or comes
before `y` in each of them. -/
structure Determine (le : X → X → Prop) (R : ι → X → X → Prop) : Prop where
  ranking : ∀ i, IsRanking le (R i)
  iff : ∀ x y, le x y ↔ ∀ i, R i x y

/-- The dimension of the order `le` is `n`: the least number `k ≥ 1` of rankings that determine it. -/
def HasDimension (le : X → X → Prop) (n : ℕ) : Prop :=
  IsLeast {k | 1 ≤ k ∧ ∃ R : Fin k → X → X → Prop, Determine le R} n

/-- The maps `f i` into the totally ordered sets `C i` are scales for the order `le`. -/
def AreScales (le : X → X → Prop) {C : ι → Type w} [∀ i, LinearOrder (C i)] (f : ∀ i, X → C i) : Prop :=
  ∀ x y, le x y ↔ ∀ i, f i x ≤ f i y

/-- The same rankings, some perhaps listed twice, still determine the order. -/
lemma Determine.comp {le : X → X → Prop} {R : ι → X → X → Prop} (h : Determine le R) {κ : Type w}
    {g : κ → ι} (hg : Function.Surjective g) : Determine le (fun j => R (g j)) :=
  ⟨fun j => h.ranking (g j), fun x y => (h.iff x y).trans hg.forall⟩

/-- The dimension is at most `m` if and only if there are `m` rankings that determine the order. -/
lemma dimension_le_iff {le : X → X → Prop} {m : ℕ} (hm : 1 ≤ m) :
    (∃ k ≤ m, HasDimension le k) ↔ ∃ R : Fin m → X → X → Prop, Determine le R := by
  classical
  constructor
  · rintro ⟨k, hk, ⟨h1, R, hR⟩, -⟩
    refine ⟨_, hR.comp (g := fun j : Fin m => ⟨min j (k - 1), by omega⟩) fun i => ?_⟩
    exact ⟨⟨i, by omega⟩, Fin.ext (by simp; omega)⟩
  · intro h
    have ex : ∃ k, 1 ≤ k ∧ ∃ R : Fin k → X → X → Prop, Determine le R := ⟨m, hm, h⟩
    exact ⟨Nat.find ex, Nat.find_min' ex ⟨hm, h⟩, Nat.find_spec ex, fun k hk => Nat.find_min' ex hk⟩

/-! ### Step 1: from rankings to scales -/

/-- Step 1. The set `C i` is `X` with the ranking `R i`, and `f i` is the identity. -/
theorem scales_of_rankings {le : X → X → Prop} {R : ι → X → X → Prop} (h : Determine le R) :
    ∃ (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)) (f : ∀ i, X → C i), AreScales le f := by
  classical
  refine ⟨fun _ => X, fun i =>
    { le := R i
      le_refl := (h.ranking i).total.refl
      le_trans := (h.ranking i).total.trans
      le_antisymm := (h.ranking i).total.antisymm
      le_total := (h.ranking i).total.total
      toDecidableLE := Classical.decRel _ }, fun _ x => x, h.iff⟩

/-! ### Step 2: from scales to rankings -/

/-- `x` is equal to `y` or before `y` in the ranking `R i`: the scale `f` decides, and `r` breaks ties. -/
def BreakTies {C : Type w} [LinearOrder C] (f : X → C) (r : X → X → Prop) (x y : X) : Prop :=
  f x < f y ∨ (f x = f y ∧ r x y)

/-- This is a total order. -/
lemma breakTies_total {C : Type w} [LinearOrder C] (f : X → C) {r : X → X → Prop}
    (h : IsLinearOrder X r) : IsLinearOrder X (BreakTies f r) where
  refl x := .inr ⟨rfl, refl_of r x⟩
  trans x y z := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact .inl (h1.trans h3)
    · exact .inl (h3 ▸ h1)
    · exact .inl (h1 ▸ h3)
    · exact .inr ⟨h1.trans h3, trans_of r h2 h4⟩
  antisymm x y := by
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact absurd h3 h1.asymm
    · exact absurd h3 h1.ne'
    · exact absurd h1 h3.ne'
    · exact antisymm_of r h2 h4
  total x y := by
    rcases lt_trichotomy (f x) (f y) with l | e | l
    · exact .inl (.inl l)
    · exact (total_of r x y).imp (fun h => .inr ⟨e, h⟩) (fun h => .inr ⟨e.symm, h⟩)
    · exact .inr (.inl l)

/-- Step 2. If there are scales, the rankings `R i` determine the order. -/
theorem rankings_of_scales {le : X → X → Prop} (h : IsPartialOrder X le) {C : ι → Type w}
    [∀ i, LinearOrder (C i)] {f : ∀ i, X → C i} (hf : AreScales le f) :
    ∃ R : ι → X → X → Prop, Determine le R := by
  obtain ⟨r, hr⟩ := exists_ranking h
  have rank : ∀ i, IsRanking le (BreakTies (f i) r) := fun i =>
    ⟨breakTies_total (f i) hr.total, fun x y hxy =>
      ((hf x y).mp hxy i).lt_or_eq.imp id fun e => ⟨e, hr.contains x y hxy⟩⟩
  refine ⟨fun i => BreakTies (f i) r, rank, fun x y => ⟨fun hxy i => (rank i).contains x y hxy, ?_⟩⟩
  intro all
  exact (hf x y).mpr fun i => (all i).elim le_of_lt fun e => e.1.le

/-! ### Step 3: the plane -/

/-- A finite total order can be put on the line of numbers: each element goes to the number of
elements that are equal to it or before it. -/
lemma on_the_line [Finite X] {r : X → X → Prop} (h : IsLinearOrder X r) :
    ∃ p : X → ℝ, ∀ x y, r x y ↔ p x ≤ p y := by
  have mono : ∀ {x y}, r x y → {z | r z x} ⊆ {z | r z y} := fun hxy z hz => trans_of r hz hxy
  refine ⟨fun x => ({z | r z x}.ncard : ℝ), fun x y => ⟨fun hxy => ?_, fun hle => ?_⟩⟩
  · exact Nat.cast_le.mpr (Set.ncard_le_ncard (mono hxy) (Set.toFinite _))
  · by_contra hxy
    have hyx := (total_of r x y).resolve_left hxy
    have lt : {z | r z y}.ncard < {z | r z x}.ncard :=
      Set.ncard_lt_ncard ⟨mono hyx, fun hs => hxy (hs (refl_of r x))⟩ (Set.toFinite _)
    have : {z | r z x}.ncard ≤ {z | r z y}.ncard := Nat.cast_le.mp hle
    omega

/-- The elements can be drawn as points of the plane such that `x ≤ y` holds exactly when `y` is at
least as far right and at least as high as `x`. -/
def InPlane (le : X → X → Prop) : Prop :=
  ∃ p : X → ℝ × ℝ, ∀ x y, le x y ↔ (p x).1 ≤ (p y).1 ∧ (p x).2 ≤ (p y).2

/-- A drawing in the plane gives two rankings. The set need not be finite. -/
lemma two_rankings_of_plane {le : X → X → Prop} (h : IsPartialOrder X le) (hp : InPlane le) :
    ∃ R : Fin 2 → X → X → Prop, Determine le R := by
  obtain ⟨p, hp⟩ := hp
  exact rankings_of_scales h (C := fun _ => ℝ) (f := ![fun x => (p x).1, fun x => (p x).2])
    fun x y => by simp [hp, Fin.forall_fin_two]

/-- Step 3. The statement about the plane. -/
theorem plane [Finite X] {le : X → X → Prop} (h : IsPartialOrder X le) :
    (∃ k ≤ 2, HasDimension le k) ↔ InPlane le := by
  rw [dimension_le_iff one_le_two]
  refine ⟨?_, two_rankings_of_plane h⟩
  rintro ⟨R, hR⟩
  obtain ⟨p, hp⟩ := on_the_line (hR.ranking 0).total
  obtain ⟨q, hq⟩ := on_the_line (hR.ranking 1).total
  exact ⟨fun x => (p x, q x), fun x y => by rw [hR.iff, Fin.forall_fin_two, hp, hq]⟩

/-- `set.order.scales.proof`. Let `(X, ≤)` be a nonempty partially ordered set and `k ≥ 1`. From `k`
rankings that determine the order one gets `k` scales, on sets of the size of `X`; from `k` scales on
any totally ordered sets one gets `k` rankings that determine the order. A finite order has dimension at
most `2` if and only if it can be drawn in the plane. -/
theorem scales {X : Type u} [Nonempty X] {le : X → X → Prop} (h : IsPartialOrder X le) (k : ℕ)
    (_ : 1 ≤ k) :
    ((∃ R : Fin k → X → X → Prop, Determine le R) →
      ∃ (C : Fin k → Type u) (_ : ∀ i, LinearOrder (C i)) (f : ∀ i, X → C i), AreScales le f) ∧
    ((∃ (C : Fin k → Type w) (_ : ∀ i, LinearOrder (C i)) (f : ∀ i, X → C i), AreScales le f) →
      ∃ R : Fin k → X → X → Prop, Determine le R) ∧
    (Finite X → ((∃ k ≤ 2, HasDimension le k) ↔ InPlane le)) :=
  ⟨fun ⟨_, hR⟩ => scales_of_rankings hR, fun ⟨_, _, _, hf⟩ => rankings_of_scales h hf,
    fun _ => plane h⟩

end Arche.Lessons.Next.N8Order.Scales
