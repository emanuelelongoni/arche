import Mathlib
import Arche.Lessons.FiniteChance.Space

/-!
Invariant probabilities on a finite set with a group action, orbit by orbit.
A finite probability space is `Law Ω` from `FiniteChance.Space`: weights `w ≥ 0` with the sum one.
-/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Symmetry
open Finset Arche.Lessons.FiniteChance.Space MulAction
open scoped Pointwise Classical

variable {Ω : Type} [Fintype Ω]

lemma law_ext {p q : Law Ω} (h : ∀ i, p.w i = q.w i) : p = q := by
  cases p; cases q
  simp only [Law.mk.injEq]
  exact funext h

/-- The probability of an event is the sum of the weights of its outcomes. -/
lemma prob (p : Law Ω) (A : Ω → Prop) : P p A = ∑ i with A i, p.w i := by
  simp [P, E, sum_filter]

lemma prob_single (p : Law Ω) (a : Ω) : P p (fun i => i = a) = p.w a := by
  simp [P, E]

variable (G : Type) [Group G] [MulAction G Ω]

/-- `P(gA) = P(A)` for all `g` and all events `A`. -/
def Invariant (p : Law Ω) : Prop :=
  ∀ (g : G) (A : Set Ω), P p (fun i => i ∈ g • A) = P p (fun i => i ∈ A)

/-- Step 1. A probability is invariant if and only if its weights are constant on orbits. -/
theorem constant_on_orbits (p : Law Ω) :
    Invariant G p ↔ ∀ a b : Ω, b ∈ orbit G a → p.w a = p.w b := by
  constructor
  · rintro h a _ ⟨g, rfl⟩
    have k := h g {a}
    simp only [Set.smul_set_singleton, Set.mem_singleton_iff, prob_single] at k
    exact k.symm
  · intro h g A
    rw [prob, prob]
    symm
    apply sum_bij (fun a _ => g • a)
    · intro a ha
      simpa using ha
    · intro a _ b _ e
      exact smul_left_cancel g e
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact ⟨a, by simpa using ha, rfl⟩
    · intro a _
      exact h a _ ⟨g, rfl⟩

/-- The set of the orbits. -/
abbrev Orbits (G Ω : Type) [Group G] [MulAction G Ω] := orbitRel.Quotient G Ω

instance : Fintype (Orbits G Ω) := Fintype.ofFinite _

variable {G}

/-- The number of elements of an orbit. -/
def size (o : Orbits G Ω) : ℕ := #{a : Ω | a ∈ o.orbit}

/-- The orbit of an outcome. -/
def cls (a : Ω) : Orbits G Ω := Quotient.mk _ a

omit [Fintype Ω] in
lemma mem_cls (a : Ω) (o : Orbits G Ω) : a ∈ o.orbit ↔ cls a = o :=
  orbitRel.Quotient.mem_orbit

omit [Fintype Ω] in
lemma cls_eq (a b : Ω) : (cls a : Orbits G Ω) = cls b ↔ a ∈ orbit G b := by
  unfold cls
  rw [Quotient.eq]
  exact orbitRel_apply

omit [Fintype Ω] in
lemma nonempty (o : Orbits G Ω) : ∃ a, a ∈ o.orbit := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep o
  exact ⟨a, (mem_cls a _).mpr rfl⟩

lemma size_pos (o : Orbits G Ω) : 0 < size o := by
  obtain ⟨a, ha⟩ := nonempty o
  exact card_pos.mpr ⟨a, by simpa using ha⟩

/-- The orbits are disjoint and their union is the whole set. -/
lemma sum_orbits (f : Ω → ℝ) :
    ∑ o : Orbits G Ω, ∑ a with a ∈ o.orbit, f a = ∑ a, f a := by
  simp only [mem_cls]
  exact sum_fiberwise _ _ _

/-- The weights of an invariant probability: the orbit shares its chance equally. -/
lemma share {p : Law Ω} (h : Invariant G p) (a : Ω) :
    p.w a = P p (fun i => i ∈ (cls a : Orbits G Ω).orbit) / size (cls a : Orbits G Ω) := by
  have k : ∀ b ∈ ({b | b ∈ (cls a : Orbits G Ω).orbit} : Finset Ω), p.w b = p.w a := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and, mem_cls, cls_eq] at hb
    exact ((constant_on_orbits G p).mp h a b hb).symm
  have nz : (size (cls a : Orbits G Ω) : ℝ) ≠ 0 := by exact_mod_cast (size_pos _).ne'
  rw [prob, sum_congr rfl k, sum_const, nsmul_eq_mul, eq_div_iff nz, mul_comm]
  rfl

/-- The weights `w_i / n_i`. -/
def spread (c : Orbits G Ω → ℝ) (pos : ∀ o, 0 ≤ c o) (total : ∑ o, c o = 1) : Law Ω where
  w a := c (cls a) / size (cls a : Orbits G Ω)
  pos a := div_nonneg (pos _) (Nat.cast_nonneg _)
  total := by
    rw [← sum_orbits (G := G), ← total]
    refine sum_congr rfl fun o _ => ?_
    have k : ∀ a ∈ ({a | a ∈ o.orbit} : Finset Ω),
        c (cls a) / size (cls a : Orbits G Ω) = c o / size o := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and, mem_cls] at ha
      rw [ha]
    have nz : (size o : ℝ) ≠ 0 := by exact_mod_cast (size_pos _).ne'
    rw [sum_congr rfl k, sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ nz

lemma spread_invariant (c : Orbits G Ω → ℝ) (pos : ∀ o, 0 ≤ c o) (total : ∑ o, c o = 1) :
    Invariant G (spread c pos total) := by
  rw [constant_on_orbits]
  intro a b h
  have e : (cls b : Orbits G Ω) = cls a := (cls_eq b a).mpr h
  simp only [spread, e]

lemma spread_orbit (c : Orbits G Ω → ℝ) (pos : ∀ o, 0 ≤ c o) (total : ∑ o, c o = 1)
    (o : Orbits G Ω) : P (spread c pos total) (fun i => i ∈ o.orbit) = c o := by
  obtain ⟨a, ha⟩ := nonempty o
  have e := (mem_cls a o).mp ha
  have k := share (spread_invariant c pos total) a
  have nz : (size o : ℝ) ≠ 0 := by exact_mod_cast (size_pos _).ne'
  simp only [spread, e] at k
  exact ((div_left_inj₀ nz).mp k).symm

/-- Step 2, part (a). -/
theorem part_a :
    (∀ c : Orbits G Ω → ℝ, (∀ o, 0 ≤ c o) → ∑ o, c o = 1 →
      ∃ p : Law Ω, (Invariant G p ∧ ∀ o : Orbits G Ω, P p (fun i => i ∈ o.orbit) = c o) ∧
        (∀ q : Law Ω, Invariant G q → (∀ o : Orbits G Ω, P q (fun i => i ∈ o.orbit) = c o) →
          q = p) ∧
        ∀ (o : Orbits G Ω) (a : Ω), a ∈ o.orbit → p.w a = c o / size o) ∧
    (∀ p : Law Ω, Invariant G p →
      (∀ o : Orbits G Ω, 0 ≤ P p (fun i => i ∈ o.orbit)) ∧
      ∑ o : Orbits G Ω, P p (fun i => i ∈ o.orbit) = 1) := by
  constructor
  · intro c pos total
    refine ⟨spread c pos total, ⟨spread_invariant c pos total, spread_orbit c pos total⟩, ?_, ?_⟩
    · intro q hq h
      apply law_ext
      intro a
      rw [share hq a, h]
      rfl
    · intro o a ha
      simp only [spread, (mem_cls a o).mp ha]
  · intro p _
    constructor
    · intro o
      rw [prob]
      exact sum_nonneg fun i _ => p.pos i
    · simp only [prob]
      rw [sum_orbits, p.total]

/-- Part (b) for one orbit: each weight is `1/|Ω|`. -/
theorem equal_weights [IsPretransitive G Ω] {p : Law Ω} (h : Invariant G p) (a : Ω) :
    p.w a = 1 / Fintype.card Ω := by
  have u : ∀ i, i ∈ (cls a : Orbits G Ω).orbit := fun i => by
    rw [mem_cls, cls_eq]
    exact exists_smul_eq G a i
  have one : P p (fun i => i ∈ (cls a : Orbits G Ω).orbit) = 1 := by
    simp [prob, u, p.total]
  rw [share h a, one, size]
  simp [u]

lemma uniform_invariant [Nonempty Ω] : Invariant G (uniform Ω) :=
  (constant_on_orbits G _).mpr fun _ _ _ => rfl

/-- The numbers `t, 1 - t, 0, …` for two different orbits. -/
def two (o o' : Orbits G Ω) (t : ℝ) (i : Orbits G Ω) : ℝ :=
  (if i = o then t else 0) + if i = o' then 1 - t else 0

/-- Part (b) for at least two orbits: there are infinitely many invariant probabilities. -/
theorem many (h : ¬ IsPretransitive G Ω) : {p : Law Ω | Invariant G p}.Infinite := by
  have : ∃ a b : Ω, b ∉ orbit G a := by
    by_contra k
    push Not at k
    exact h ⟨fun a b => k a b⟩
  obtain ⟨a, b, hab⟩ := this
  have ne : (cls b : Orbits G Ω) ≠ cls a := fun e => hab ((cls_eq b a).mp e)
  have pos (t : Set.Icc (0:ℝ) 1) (i) : 0 ≤ two (cls a : Orbits G Ω) (cls b) t i := by
    have := t.2.1
    have := sub_nonneg.mpr t.2.2
    unfold two
    split <;> split <;> simp_all
  have total (t : Set.Icc (0:ℝ) 1) : ∑ i, two (cls a : Orbits G Ω) (cls b) t i = 1 := by
    simp [two, sum_add_distrib]
  let f (t : Set.Icc (0:ℝ) 1) : Law Ω := spread _ (pos t) (total t)
  have inj : Function.Injective f := by
    intro s t e
    have k := congrArg (fun p => P p (fun i => i ∈ (cls a : Orbits G Ω).orbit)) e
    simp only [f, spread_orbit] at k
    apply Subtype.ext
    simpa [two, ne.symm] using k
  have : Infinite (Set.Icc (0:ℝ) 1) := (Set.Icc_infinite one_pos).to_subtype
  exact (Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨t, rfl⟩
    exact spread_invariant _ _ _)

/-- Step 3, part (b). -/
theorem part_b [Nonempty Ω] :
    ((∃! p : Law Ω, Invariant G p) ↔ IsPretransitive G Ω) ∧
    (IsPretransitive G Ω → ∀ p : Law Ω, Invariant G p → ∀ a, p.w a = 1 / Fintype.card Ω) ∧
    (¬ IsPretransitive G Ω → {p : Law Ω | Invariant G p}.Infinite) := by
  refine ⟨⟨?_, ?_⟩, fun _ p hp a => equal_weights hp a, many⟩
  · rintro ⟨p, _, h⟩
    by_contra k
    exact many k ((Set.finite_singleton p).subset fun q hq => h q hq)
  · intro _
    refine ⟨uniform Ω, uniform_invariant, fun q hq => law_ext fun a => ?_⟩
    rw [equal_weights hq a, equal_weights (G := G) uniform_invariant a]

/-- prob.chance.symmetry.proof. Part (a), then part (b), for a group acting on a finite
nonempty set. -/
theorem symmetry (G Ω : Type) [Group G] [Fintype Ω] [Nonempty Ω] [MulAction G Ω] :
    ((∀ c : Orbits G Ω → ℝ, (∀ o, 0 ≤ c o) → ∑ o, c o = 1 →
      ∃ p : Law Ω, (Invariant G p ∧ ∀ o : Orbits G Ω, P p (fun i => i ∈ o.orbit) = c o) ∧
        (∀ q : Law Ω, Invariant G q → (∀ o : Orbits G Ω, P q (fun i => i ∈ o.orbit) = c o) →
          q = p) ∧
        ∀ (o : Orbits G Ω) (a : Ω), a ∈ o.orbit → p.w a = c o / size o) ∧
    (∀ p : Law Ω, Invariant G p →
      (∀ o : Orbits G Ω, 0 ≤ P p (fun i => i ∈ o.orbit)) ∧
      ∑ o : Orbits G Ω, P p (fun i => i ∈ o.orbit) = 1)) ∧
    ((∃! p : Law Ω, Invariant G p) ↔ IsPretransitive G Ω) ∧
    (IsPretransitive G Ω → ∀ p : Law Ω, Invariant G p → ∀ a, p.w a = 1 / Fintype.card Ω) ∧
    (¬ IsPretransitive G Ω → {p : Law Ω | Invariant G p}.Infinite) :=
  ⟨part_a, part_b⟩

end Arche.Lessons.Next.N12Chance.Symmetry
