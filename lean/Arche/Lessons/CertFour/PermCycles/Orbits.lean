import Mathlib
import Arche.Lessons.Permutations.Cycles
import Arche.Lessons.CertFour.PermCycles.Shared

namespace Arche.Lessons.CertFour.PermCycles.Orbits

open Equiv Equiv.Perm Shared
open Arche.Lessons.Permutations.Cycles

variable {X : Type*}

/-- The orbit `{σ^k(x) : k ∈ ℤ}`. -/
def orbit (σ : Perm X) (x : X) : Set X := {y | ∃ k : ℤ, y = (σ ^ k) x}

theorem mem_orbit {σ : Perm X} {x y : X} : y ∈ orbit σ x ↔ σ.SameCycle x y :=
  ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩

theorem self_mem (σ : Perm X) (x : X) : x ∈ orbit σ x := ⟨0, rfl⟩

/-- Part 2, first half, in terms of the least return time. -/
private theorem first_return (σ : Perm X) (x : X) (m : ℕ) (pos : 0 < m) (ret : (σ ^ m) x = x)
    (least : ∀ j, 0 < j → (σ ^ j) x = x → m ≤ j) :
    Set.InjOn (fun i : ℕ => (σ ^ i) x) (Set.Iio m) ∧
    orbit σ x = (fun i : ℕ => (σ ^ i) x) '' Set.Iio m ∧
    (orbit σ x).ncard = m ∧
    ∀ k : ℤ, (σ ^ k) x = x ↔ (m : ℤ) ∣ k := by
  classical
  have returns : ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x := ⟨m, pos, ret⟩
  have spec := cyclesLeastReturnSpec σ x returns
  obtain rfl : m = cyclesLeastReturn σ x returns :=
    le_antisymm (least _ spec.1 spec.2) (Nat.find_min' returns ⟨pos, ret⟩)
  have inj : Set.InjOn (fun i : ℕ => (σ ^ i) x) (Set.Iio (cyclesLeastReturn σ x returns)) := by
    intro i hi j hj e
    have := cyclesFirstPeriodDistinct σ x returns (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e
    exact congrArg Fin.val this
  have eq : orbit σ x = (fun i : ℕ => (σ ^ i) x) '' Set.Iio (cyclesLeastReturn σ x returns) := by
    ext y
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (cyclesOrbitPeriodCoordinates σ x returns).surjective ⟨y, mem_orbit.mp h⟩
      exact ⟨i, i.2, congrArg Subtype.val hi⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by simp⟩
  refine ⟨inj, eq, ?_, cyclesReturnExponentsExactlyMultiples σ x returns⟩
  rw [eq, inj.ncard_image, Set.ncard_eq_toFinset_card']
  simp

private theorem no_return (σ : Perm X) (x : X) (h : ¬ ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x) :
    Function.Injective (fun k : ℤ => (σ ^ k) x) ∧ (orbit σ x).Infinite := by
  have inj := cyclesIteratesNoReturnAreDistinct σ x h
  refine ⟨inj, ?_⟩
  have e : orbit σ x = Set.range fun k : ℤ => (σ ^ k) x := by
    ext y
    exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  rw [e]
  exact Set.infinite_range_of_injective inj

/-- Source: grp.permutations.orbits-of-a-permutation.proof-least-return-time. -/
theorem orbitsOfAPermutation (σ : Perm X) :
    -- 1. the relation is an equivalence, its classes are the orbits, and they partition `X`
    (Equivalence (fun x y => ∃ k : ℤ, y = (σ ^ k) x) ∧
      Setoid.IsPartition {O | ∃ x, O = orbit σ x}) ∧
    -- 2. the least return time
    (∀ x, (∀ m : ℕ, 0 < m → (σ ^ m) x = x → (∀ j, 0 < j → (σ ^ j) x = x → m ≤ j) →
        Set.InjOn (fun i : ℕ => (σ ^ i) x) (Set.Iio m) ∧
        orbit σ x = (fun i : ℕ => (σ ^ i) x) '' Set.Iio m ∧ (orbit σ x).ncard = m ∧
        ∀ k : ℤ, (σ ^ k) x = x ↔ (m : ℤ) ∣ k) ∧
      ((¬ ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x) →
        Function.Injective (fun k : ℤ => (σ ^ k) x) ∧ (orbit σ x).Infinite)) ∧
    -- 3. `σ` on its orbits
    ((∀ x, σ '' orbit σ x = orbit σ x) ∧
      (∀ x₀, (orbit σ x₀).Finite → 2 ≤ (orbit σ x₀).ncard →
        ∃ c : Perm X, (∀ y ∈ orbit σ x₀, c y = σ y) ∧ (∀ y ∉ orbit σ x₀, c y = y) ∧
          ∀ x ∈ orbit σ x₀,
            Set.InjOn (fun i : ℕ => (σ ^ i) x) (Set.Iio (orbit σ x₀).ncard) ∧
            Spells (orbit σ x₀).ncard (fun i => (σ ^ i) x) c) ∧
      ∀ x, σ x = x ↔ (orbit σ x).ncard = 1) ∧
    -- 4. finite sets
    (Finite X → (∀ x, (orbit σ x).Finite) ∧ ∀ x, ∃! O, (∃ y, O = orbit σ y) ∧ x ∈ O) := by
  have equiv : Equivalence (fun x y => ∃ k : ℤ, y = (σ ^ k) x) := by
    have e := cyclesOrbitRelationIsEquivalence σ
    exact ⟨fun x => mem_orbit.mpr (e.refl x), fun h => mem_orbit.mpr (e.symm (mem_orbit.mp h)),
      fun h h' => mem_orbit.mpr (e.trans (mem_orbit.mp h) (mem_orbit.mp h'))⟩
  have same {x y : X} (h : y ∈ orbit σ x) : orbit σ y = orbit σ x := by
    ext z
    exact ⟨fun hz => equiv.trans h hz, fun hz => equiv.trans (equiv.symm h) hz⟩
  have uniq (x : X) : ∃! O, (∃ y, O = orbit σ y) ∧ x ∈ O := by
    refine ⟨orbit σ x, ⟨⟨x, rfl⟩, self_mem σ x⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, h⟩
    exact (same h).symm
  have onto (x : X) : σ '' orbit σ x = orbit σ x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_orbit.mpr ((cyclesMapsOrbitOntoItself σ x z).mpr (mem_orbit.mp hz))
    · intro hy
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      apply mem_orbit.mpr
      apply (cyclesMapsOrbitOntoItself σ x _).mp
      simpa using mem_orbit.mp hy
  -- a finite orbit has a least return time
  have least (x : X) (fin : (orbit σ x).Finite) : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x ∧
      ∀ j, 0 < j → (σ ^ j) x = x → m ≤ j := by
    classical
    have ex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
      by_contra h
      exact (no_return σ x h).2 fin
    exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2,
      fun j hj e => Nat.find_min' ex ⟨hj, e⟩⟩
  refine ⟨⟨equiv, ?_, ?_⟩, fun x => ⟨first_return σ x, no_return σ x⟩, ⟨onto, ?_, ?_⟩, fun _ => ⟨?_, uniq⟩⟩
  · rintro ⟨x, h⟩
    exact (h ▸ self_mem σ x : x ∈ (∅ : Set X))
  · intro x
    simpa using uniq x
  · intro x₀ fin two
    classical
    have stable (y : X) : y ∈ orbit σ x₀ ↔ σ y ∈ orbit σ x₀ :=
      mem_orbit.trans ((cyclesMapsOrbitOntoItself σ x₀ y).symm.trans mem_orbit.symm)
    let c : Perm X := Perm.ofSubtype (σ.subtypePerm (p := (· ∈ orbit σ x₀)) fun y => (stable y).symm)
    have on (y : X) (hy : y ∈ orbit σ x₀) : c y = σ y := by
      simp only [c]
      rw [Perm.ofSubtype_apply_of_mem _ hy]
      rfl
    have off (y : X) (hy : y ∉ orbit σ x₀) : c y = y := Perm.ofSubtype_apply_of_not_mem _ hy
    refine ⟨c, on, off, fun x hx => ?_⟩
    have e := same hx
    rw [← e]
    obtain ⟨m, pos, ret, lst⟩ := least x (e ▸ fin)
    obtain ⟨inj, eq, card, _⟩ := first_return σ x m pos ret lst
    rw [card]
    refine ⟨inj, fun i hi => ?_, fun y hy => off y ?_⟩
    · have mem : (σ ^ i) x ∈ orbit σ x₀ := by
        rw [← e, eq]; exact ⟨i, hi, rfl⟩
      change c ((σ ^ i) x) = (σ ^ ((i + 1) % m)) x
      rw [on _ mem, ← Perm.mul_apply, ← pow_succ']
      rcases Nat.lt_or_ge (i + 1) m with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain rfl : m = i + 1 := by omega
        rw [ret, Nat.mod_self]
        rfl
    · rw [← e, eq]
      rintro ⟨i, hi, h⟩
      exact hy i hi h
  · intro x
    constructor
    · intro h
      have := (first_return σ x 1 one_pos (by simpa using h) fun j hj _ => hj).2.2.1
      exact this
    · intro h
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h
      have a : x = y := by simpa [hy] using self_mem σ x
      have b : σ x = y := by
        have : σ x ∈ orbit σ x := ⟨1, by simp⟩
        simpa [hy] using this
      exact b.trans a.symm
  · intro x
    exact Set.toFinite _

end Arche.Lessons.CertFour.PermCycles.Orbits
