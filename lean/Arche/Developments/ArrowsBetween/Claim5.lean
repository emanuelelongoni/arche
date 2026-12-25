import Arche.Developments.ArrowsBetween.Claim4
import Arche.Lessons.First.W4Topology.ThreePoints
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Ring.GeomSum

set_option autoImplicit false

namespace Arche.Developments.ArrowsBetween.Claim5

/-!
Certificate for the claim `m5` of `dev.top.nearness.preorders.arrows-between-points`, stated in the
three problems. `Spec t x y` says that every open set that contains `x` contains `y` (in the text
`x ≤ y`), and `multiples` is the topology of multiples on `1, 2, 3, …`.
-/

open Set Topology Arche.Lessons.First.W4Topology Preorders ThreePoints Claim1 Claim2 Claim4

/-- The four points of `C`. -/
inductive C | a | b | c | d
  deriving DecidableEq

/-- `a ≤ c`, `a ≤ d`, `b ≤ c`, `b ≤ d`, `x ≤ x`, and no other relations. -/
def le (x y : C) : Prop :=
  (x = .a ∧ y = .c) ∨ (x = .a ∧ y = .d) ∨ (x = .b ∧ y = .c) ∨ (x = .b ∧ y = .d) ∨ x = y

theorem le_isPre : IsPre le := by
  refine ⟨fun x => by simp [le], fun x y z => ?_⟩
  cases x <;> cases y <;> cases z <;> simp [le]

/-- The topology of `C`: the open sets are the sets that go up. -/
@[instance_reducible]
def topC : TopologicalSpace C := upTop le

theorem spec_topC (x y : C) : Spec topC x y ↔ le x y :=
  iff_of_eq (congrFun (congrFun (spec_upTop le_isPre) x) y)

theorem smallest_topC (x : C) : IsSmallestOpen topC x {y | le x y} := by
  have h : smallest topC x = {y | le x y} := by
    ext y
    exact (mem_smallest _ _ _).trans (spec_topC x y)
  exact h ▸ smallest_isLeast (upTop_interClosed le) x

/-- The unit circle in the plane, with the topology of the plane. -/
abbrev Circ := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The map of the problem: `(-1, 0)` goes to `a`, `(1, 0)` to `b`, the open upper half to `c` and
the open lower half to `d`. -/
structure IsTheMap (f : Circ → C) : Prop where
  left : ∀ p, p.1 = (-1, 0) → f p = .a
  right : ∀ p, p.1 = (1, 0) → f p = .b
  upper : ∀ p, 0 < p.1.2 → f p = .c
  lower : ∀ p, p.1.2 < 0 → f p = .d

/-- Each point of the circle is one of the four kinds. -/
theorem kinds (p : Circ) : p.1 = (-1, 0) ∨ p.1 = (1, 0) ∨ 0 < p.1.2 ∨ p.1.2 < 0 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  simp only [Prod.mk.injEq] at h ⊢
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · tauto
  · have : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inl ⟨by linarith, rfl⟩
  · tauto

theorem exists_theMap : ∃ f, IsTheMap f := by
  classical
  refine ⟨fun p => if 0 < p.1.2 then .c else if p.1.2 < 0 then .d else
    if p.1 = (-1, 0) then .a else .b, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p hp; simp [hp]
  · intro p hp; norm_num [hp]
  · intro p hp; simp [hp]
  · intro p hp; simp [hp, hp.le]

/-- What is sent into the four smallest open sets. -/
theorem preimages {f : Circ → C} (hf : IsTheMap f) :
    f ⁻¹' {y | le .a y} = {p | p.1 ≠ (1, 0)} ∧ f ⁻¹' {y | le .b y} = {p | p.1 ≠ (-1, 0)} ∧
    f ⁻¹' {y | le .c y} = {p | 0 < p.1.2} ∧ f ⁻¹' {y | le .d y} = {p | p.1.2 < 0} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> simp only [mem_preimage, mem_ofPred_eq] <;>
    rcases kinds p with h | h | h | h
  all_goals first
    | rw [hf.left p h] | rw [hf.right p h] | rw [hf.upper p h] | rw [hf.lower p h]
  all_goals first
    | (norm_num [le, h]; done)
    | (have h1 : p.1 ≠ (1, 0) := fun e => by simp [e] at h
       have h2 : p.1 ≠ (-1, 0) := fun e => by simp [e] at h
       simp [le, h1, h2, h.le])

theorem theMap_continuous {f : Circ → C} (hf : IsTheMap f) :
    Continuous[inferInstance, topC] f := by
  obtain ⟨ha, hb, hc, hd⟩ := preimages hf
  have hsm : ∀ x, IsOpen (f ⁻¹' {y | le x y}) := by
    intro x
    cases x
    · rw [ha]; exact isOpen_ne.preimage continuous_subtypeVal
    · rw [hb]; exact isOpen_ne.preimage continuous_subtypeVal
    · rw [hc]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
    · rw [hd]; exact isOpen_lt (continuous_snd.comp continuous_subtypeVal) continuous_const
  refine @Continuous.mk _ _ _ topC f fun V hV => isOpen_iff_forall_mem_open.2 fun p hp => ?_
  exact ⟨_, fun q hq => hV _ _ hp hq, hsm (f p), le_isPre.1 (f p)⟩

theorem constant_on_C {g : C → ℝ} (hg : Continuous[topC, usual] g) (x y : C) : g x = g y := by
  have h : ∀ x y, le x y → g x = g y := fun x y hxy =>
    (usual_spec _ _).1 (monotone_of_continuous topC usual hg x y ((spec_topC x y).2 hxy))
  have h1 := h .a .c (by simp [le])
  have h2 := h .a .d (by simp [le])
  have h3 := h .b .c (by simp [le])
  cases x <;> cases y <;> linarith

theorem pow_sub_one_dvd {m n : ℕ} (h : m ∣ n) : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2 ^ m) 1 k

/-- The map `n ↦ 2 ^ n - 1` on `1, 2, 3, …`. -/
def mersenne (n : ℕ+) : ℕ+ :=
  ⟨2 ^ (n : ℕ) - 1, Nat.sub_pos_of_lt (Nat.one_lt_two_pow n.ne_zero)⟩

/-- The sequence `1!, 2!, 3!, …`; its term with index `n` is `(n + 1)!`. -/
def factorials (n : ℕ) : ℕ+ := ⟨(n + 1).factorial, Nat.factorial_pos _⟩

/-- The distance that is 1 between any two different points. -/
@[instance_reducible]
noncomputable def unitMetric (X : Type*) [DecidableEq X] : MetricSpace X :=
  { dist := fun x y => if x = y then 0 else 1
    dist_self := fun x => by simp
    dist_comm := fun x y => by simp only [eq_comm]
    dist_triangle := fun x y z => by
      by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;> simp_all
    eq_of_dist_eq_zero := fun {x y} h => by
      by_contra hne
      simp [hne] at h }

/-- The claim `m5`. -/
theorem certificate :
    -- (1) the relation of `C`, and its smallest open sets
    ((∀ x y, Spec topC x y ↔ le x y) ∧
      IsSmallestOpen topC .a {.a, .c, .d} ∧ IsSmallestOpen topC .b {.b, .c, .d} ∧
      IsSmallestOpen topC .c {.c} ∧ IsSmallestOpen topC .d {.d}) ∧
    -- there is exactly one map as described, and it is continuous
    (∃! f, IsTheMap f) ∧ (∀ f, IsTheMap f → Continuous[inferInstance, topC] f) ∧
    -- every continuous real function on `C` is constant
    (∀ g : C → ℝ, Continuous[topC, usual] g → ∀ x y, g x = g y) ∧
    -- (2) the three maps on `1, 2, 3, …`, and the factorials
    Continuous[multiples, multiples] (fun n => n ^ 2) ∧
    ¬ Continuous[multiples, multiples] (fun n => n + 1) ∧
    ((∀ n, (mersenne n : ℕ) = 2 ^ (n : ℕ) - 1) ∧ Continuous[multiples, multiples] mersenne) ∧
    ((∀ n, (factorials n : ℕ) = (n + 1).factorial) ∧
      ∀ m, ConvergesTo multiples factorials m) ∧
    -- (3) in a finite space with a distance the relation is equality, and every set is open
    (∀ (X : Type*) [Finite X] (m : MetricSpace X),
      (∀ x y, Spec m.toUniformSpace.toTopologicalSpace x y ↔ x = y) ∧
      ∀ U, IsOpen[m.toUniformSpace.toTopologicalSpace] U) ∧
    -- exactly one of the 29 topologies comes from a distance, for example from the distance that is
    -- 1 between any two different points
    Nat.card (TopologicalSpace (Fin 3)) = 29 ∧
    (∃! t : TopologicalSpace (Fin 3),
      ∃ m : MetricSpace (Fin 3), m.toUniformSpace.toTopologicalSpace = t) ∧
    (∃ m : MetricSpace (Fin 3), (∀ x y, x ≠ y → m.dist x y = 1) ∧
      m.toUniformSpace.toTopologicalSpace = ⊥) := by
  refine ⟨⟨spec_topC, ?_, ?_, ?_, ?_⟩, ?_, fun _ => theMap_continuous, fun _ => constant_on_C,
    (continuous_multiples_iff _).2 fun m n h => pow_dvd_pow_of_dvd h 2, ?_,
    ⟨fun _ => rfl, (continuous_multiples_iff _).2 fun m n h =>
      PNat.dvd_iff.2 (pow_sub_one_dvd (PNat.dvd_iff.1 h))⟩, ⟨fun _ => rfl, ?_⟩, ?_,
    three_points.2.2.2.2.2.1, ?_, unitMetric (Fin 3), ?_, metric_discrete _⟩
  · convert smallest_topC .a using 1
    ext y; cases y <;> simp [le]
  · convert smallest_topC .b using 1
    ext y; cases y <;> simp [le]
  · convert smallest_topC .c using 1
    ext y; cases y <;> simp [le]
  · convert smallest_topC .d using 1
    ext y; cases y <;> simp [le]
  · obtain ⟨f, hf⟩ := exists_theMap
    refine ⟨f, hf, fun g hg => funext fun p => ?_⟩
    rcases kinds p with h | h | h | h
    · rw [hf.left p h, hg.left p h]
    · rw [hf.right p h, hg.right p h]
    · rw [hf.upper p h, hg.upper p h]
    · rw [hf.lower p h, hg.lower p h]
  · intro h
    have := PNat.dvd_iff.1 ((continuous_multiples_iff _).1 h 1 2 (one_dvd 2))
    revert this
    decide
  · intro m U hU hm
    refine ⟨m, fun n hn => hU m _ hm (PNat.dvd_iff.2 ?_)⟩
    exact Nat.dvd_factorial m.pos (by omega)
  · intro X _ m
    rw [metric_discrete m]
    exact ⟨spec_iff_eq_of_separated ⊥
      (fun x _ hne => ⟨{x}, trivial, rfl, fun h => hne h.symm⟩), fun _ => trivial⟩
  · simp only [from_metric_iff]
    exact ⟨⊥, rfl, fun _ h => h⟩
  · intro x y hne
    change (if x = y then (0 : ℝ) else 1) = 1
    simp [hne]

end Arche.Developments.ArrowsBetween.Claim5
