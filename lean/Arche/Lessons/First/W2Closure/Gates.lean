import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Abel
import Arche.Lessons.First.W2Laws.Boolean
import Arche.Lessons.First.W2Closure.PolInv

/-! # Gates on zero and one

The set `{0,1}` is `Fin 2`, whose addition is the sum modulo `2` and in which `1 - x` is the
negation of `x`. "Can be built from" is membership in `composed`, the least clone. -/

namespace Arche.Lessons.First.W2Closure.Gates
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean
open Arche.Lessons.First.W2Closure.PolInv

/-- A set of operations with various numbers of places, sorted by the number of places. -/
def sorted (S : Set (Σ n, Op (Fin 2) n)) (n : ℕ) : Set (Op (Fin 2) n) := {f | ⟨n, f⟩ ∈ S}

def meet : Op (Fin 2) 2 := fun a => min (a 0) (a 1)
def join : Op (Fin 2) 2 := fun a => max (a 0) (a 1)
def neg : Op (Fin 2) 1 := fun a => 1 - a 0
/-- `x → y` is `0` only for `x = 1`, `y = 0`. -/
def imp : Op (Fin 2) 2 := fun a => if a 0 = 1 ∧ a 1 = 0 then 0 else 1
/-- The sum modulo `2`. -/
def sum : Op (Fin 2) 2 := fun a => a 0 + a 1
/-- The constant `c`, as an operation with `n` places. -/
def const (n : ℕ) (c : Fin 2) : Op (Fin 2) n := fun _ => c
/-- The majority. -/
def maj : Op (Fin 2) 3 := fun a => if a 0 = a 1 then a 0 else a 2

/-- `maj` is the value that occurs at least twice. -/
lemma maj_eq_iff : ∀ (a : Fin 3 → Fin 2) (v : Fin 2),
    maj a = v ↔ 2 ≤ (Finset.univ.filter fun i => a i = v).card := by decide

/-- The order `≤` as a set of rows. -/
def le : Set (Fin 2 → Fin 2) := {r | r 0 ≤ r 1}
/-- The relation `{c}` with one place. -/
def single (c : Fin 2) : Set (Fin 1 → Fin 2) := {r | r 0 = c}

/-- The order is `{(0,0), (0,1), (1,1)}`. -/
lemma le_eq : le = {![0, 0], ![0, 1], ![1, 1]} := by
  ext r
  change r 0 ≤ r 1 ↔ r = _ ∨ r = _ ∨ r = _
  revert r
  decide

/-- The set `{≤, {0}, {1}}` of relations, sorted by the number of places. -/
def three (k : ℕ) : Set (Set (Fin k → Fin 2)) :=
  {ρ | (⟨k, ρ⟩ : Σ k, Set (Fin k → Fin 2)) ∈
    ({⟨2, le⟩, ⟨1, single 0⟩, ⟨1, single 1⟩} : Set (Σ k, Set (Fin k → Fin 2)))}

lemma mem_pol_three {n : ℕ} (hn : 1 ≤ n) (f : Op (Fin 2) n) :
    f ∈ Pol three n ↔ Preserves f le ∧ Preserves f (single 0) ∧ Preserves f (single 1) := by
  constructor
  · exact fun h => ⟨h.2 2 _ (.inl rfl), h.2 1 _ (.inr (.inl rfl)), h.2 1 _ (.inr (.inr rfl))⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hn, ?_⟩
    rintro k ρ (h | h | h) <;> cases h <;> assumption

/-- Preserving the order. -/
lemma preserves_le {n : ℕ} {f : Op (Fin 2) n} :
    Preserves f le ↔ ∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v :=
  ⟨fun h u v huv => h (fun i => ![u i, v i]) huv, fun h _ hr => h _ _ hr⟩

/-- Preserving `{c}`. -/
lemma preserves_single {n : ℕ} {f : Op (Fin 2) n} {c : Fin 2} :
    Preserves f (single c) ↔ f (fun _ => c) = c := by
  refine ⟨fun h => h (fun _ _ => c) fun _ => rfl, fun h r hr => ?_⟩
  have e : (fun i => r i 0) = fun _ => c := funext hr
  change f (fun i => r i 0) = c
  rw [e, h]

/-- Three relations: minimum and maximum preserve all of them. -/
lemma meet_mem : meet ∈ Pol three 2 :=
  (mem_pol_three (by decide) _).mpr ⟨preserves_le.mpr fun _ _ h => min_le_min (h 0) (h 1),
    preserves_single.mpr (by decide), preserves_single.mpr (by decide)⟩

lemma join_mem : join ∈ Pol three 2 :=
  (mem_pol_three (by decide) _).mpr ⟨preserves_le.mpr fun _ _ h => max_le_max (h 0) (h 1),
    preserves_single.mpr (by decide), preserves_single.mpr (by decide)⟩

/-- The clone `C` of all operations composed from minimum and maximum. -/
def C : ∀ n, Set (Op (Fin 2) n) := composed (sorted {⟨2, meet⟩, ⟨2, join⟩})

/-- The term operations of the lattice belong to `C`. -/
lemma termOps_subset_C (n : ℕ) : termOps lat n ⊆ C n := by
  intro f hf D hD h
  refine termOps_subset (A := lat) hD ⟨?_, ?_⟩ n hf
  · rintro (_ | _) -
    · exact h 2 (.inl rfl)
    · exact h 2 (.inr rfl)
  · exact fun c hc => absurd hc (by cases c <;> decide)

/-- They suffice: an operation that preserves the three relations is not constant and respects the
order, so it is a term operation. -/
lemma pol_subset {n : ℕ} : Pol three n ⊆ C n := by
  intro f hf
  obtain ⟨h₁, h₂, h₃⟩ := (mem_pol_three hf.1 f).mp hf
  refine termOps_subset_C n (((boolean_operations.1 n hf.1).2 f).mpr ⟨?_, preserves_le.mp h₁⟩)
  rintro ⟨c, hc⟩
  have h0 := preserves_single.mp h₂
  have h1 := preserves_single.mp h₃
  rw [hc] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

lemma C_eq (n : ℕ) : C n = Pol three n := by
  refine Set.Subset.antisymm (fun f hf => hf _ (isClone_pol three) ?_) pol_subset
  rintro m g (h | h) <;> cases h
  exacts [meet_mem, join_mem]

lemma neg_not_le : ¬ Preserves neg le := fun h =>
  absurd (h (fun _ => ![0, 1]) fun _ => (by decide : (0 : Fin 2) ≤ 1)) (by
    change ¬ ((1 : Fin 2) - 0 ≤ 1 - 1)
    decide)

lemma maj_mem : maj ∈ Pol three 3 :=
  (mem_pol_three (by decide) _).mpr ⟨preserves_le.mpr (by decide),
    preserves_single.mpr (by decide), preserves_single.mpr (by decide)⟩

/-- `alg.closure.eg-gates`. Minimum and maximum preserve `≤`, `{0}` and `{1}`; the clone `C` that
they generate is `Pol({≤, {0}, {1}})`; negation violates `≤`, the constants `0` respect `≤` but not
`{1}`, so they are not in `C`; the majority is in `C`, with its formula. -/
theorem eg_gates :
    (IsClone C ∧ le = {![0, 0], ![0, 1], ![1, 1]} ∧
      (Preserves meet le ∧ Preserves meet (single 0) ∧ Preserves meet (single 1)) ∧
      Preserves join le ∧ Preserves join (single 0) ∧ Preserves join (single 1)) ∧
    (∀ n, C n = Pol three n) ∧
    (¬ Preserves neg le ∧ neg ∉ C 1 ∧
      ∀ n, 1 ≤ n → Preserves (const n 0) le ∧ ¬ Preserves (const n 0) (single 1) ∧
        const n 0 ∉ C n) ∧
    (Preserves maj le ∧ Preserves maj (single 0) ∧ Preserves maj (single 1)) ∧ maj ∈ C 3 ∧
      ∀ x y z, maj ![x, y, z] = max (max (min x y) (min x z)) (min y z) := by
  have hc (n : ℕ) : ¬ Preserves (const n 0) (single 1) := fun h =>
    absurd (preserves_single.mp h) (by change ¬ (0 : Fin 2) = 1; decide)
  refine ⟨⟨?_, le_eq, (mem_pol_three (by decide) _).mp meet_mem,
    (mem_pol_three (by decide) _).mp join_mem⟩, C_eq, ⟨neg_not_le, fun h => ?_, fun n hn =>
    ⟨preserves_le.mpr fun _ _ _ => le_rfl, hc n, fun h => ?_⟩⟩,
    (mem_pol_three (by decide) _).mp maj_mem, pol_subset maj_mem, by decide⟩
  · rw [show C = Pol three from funext C_eq]
    exact isClone_pol three
  · rw [C_eq] at h
    exact neg_not_le ((mem_pol_three le_rfl _).mp h).1
  · rw [C_eq] at h
    exact hc n ((mem_pol_three hn _).mp h).2.2

/-! ## The exercise -/

/-- A relation that the given operations preserve and `f` does not forbids `f`. -/
lemma forbidden {S : Set (Σ n, Op (Fin 2) n)} {k n : ℕ} (ρ : Set (Fin k → Fin 2))
    (h : ∀ p ∈ S, 1 ≤ p.1 ∧ Preserves p.2 ρ) {f : Op (Fin 2) n} (hf : ¬ Preserves f ρ) :
    f ∉ composed (sorted S) n := by
  intro hc
  -- the operations that preserve `ρ` form a clone
  have := hc _ (isClone_pol fun l => {τ | (⟨l, τ⟩ : Σ l, Set (Fin l → Fin 2)) = ⟨k, ρ⟩})
    fun m g hg => ⟨(h _ hg).1, by rintro l τ h'; cases h'; exact (h _ hg).2⟩
  exact hf (this.2 k ρ rfl)

/-- Step 1. `x ∨ y = (x → y) → y`. -/
lemma step_one : ∀ x y : Fin 2, max x y = imp ![imp ![x, y], y] := by decide

/-- Step 1. So the disjunction is a composite. -/
lemma join_built : join ∈ composed (sorted {⟨2, imp⟩}) 2 := by
  intro D hD h
  have hi : imp ∈ D 2 := h 2 rfl
  have e : join = fun a => imp ![imp ![proj (Fin 2) 0 a, proj (Fin 2) 1 a], proj (Fin 2) 1 a] :=
    funext fun a => step_one (a 0) (a 1)
  rw [e]
  exact binary_mem hD hi (binary_mem hD hi (hD.proj_mem 2 0) (hD.proj_mem 2 1)) (hD.proj_mem 2 1)

/-- Step 3. The relation `{(0,1), (1,0)}`. -/
def opposite : Set (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}

/-- Step 3. The second entry is the negation of the first. -/
lemma mem_opposite (r : Fin 2 → Fin 2) : r ∈ opposite ↔ r 1 = 1 - r 0 := by
  change r = _ ∨ r = _ ↔ _
  revert r
  decide

lemma maj_neg : ∀ x : Fin 3 → Fin 2, maj (fun i => 1 - x i) = 1 - maj x := by decide

lemma neg_opposite : Preserves neg opposite := fun r hr => by
  rw [mem_opposite]
  exact congrArg (1 - ·) ((mem_opposite _).mp (hr 0))

lemma maj_opposite : Preserves maj opposite := fun r hr => by
  rw [mem_opposite]
  rw [← maj_neg]
  exact congrArg maj (funext fun i => (mem_opposite _).mp (hr i))

lemma meet_opposite : ¬ Preserves meet opposite := fun h =>
  absurd ((mem_opposite _).mp (h ![![0, 1], ![1, 0]] (Fin.forall_fin_two.mpr ⟨.inl rfl, .inr rfl⟩)))
    (by decide)

/-- Step 4. The rows `(a,b,c,d)` with `a + b + c + d` even. -/
def even : Set (Fin 4 → Fin 2) := {r | Even ((r 0 : ℕ) + r 1 + r 2 + r 3)}

lemma mem_even (r : Fin 4 → Fin 2) : r ∈ even ↔ r 0 + r 1 + r 2 + r 3 = 0 :=
  (by decide : ∀ a b c d : Fin 2, Even ((a : ℕ) + b + c + d) ↔ a + b + c + d = 0) _ _ _ _

lemma sum_even : Preserves sum even := fun r hr => by
  have h0 := (mem_even _).mp (hr 0)
  have h1 := (mem_even _).mp (hr 1)
  rw [mem_even]
  -- the sum of the entries is the sum of the two sums
  calc r 0 0 + r 1 0 + (r 0 1 + r 1 1) + (r 0 2 + r 1 2) + (r 0 3 + r 1 3)
      = r 0 0 + r 0 1 + r 0 2 + r 0 3 + (r 1 0 + r 1 1 + r 1 2 + r 1 3) := by abel
    _ = 0 := by rw [h0, h1, add_zero]

lemma one_even : Preserves (const 1 1) even := fun _ _ =>
  (mem_even _).mpr (by decide : (1 : Fin 2) + 1 + 1 + 1 = 0)

lemma meet_even : ¬ Preserves meet even := fun h =>
  absurd ((mem_even _).mp (h ![![0, 0, 1, 1], ![0, 1, 0, 1]] (Fin.forall_fin_two.mpr
    ⟨(mem_even _).mpr (by decide), (mem_even _).mpr (by decide)⟩))) (by decide)

/-- `x.alg.closure.gates.solution`. (a) `∨` is composed from `→`, by the formula of Step 1; (b) `→`
preserves `{1}` and negation does not; (c) negation and majority preserve `{(0,1), (1,0)}` and `∧`
does not; (d) the sum and the constant `1` preserve the relation of the rows with even sum and `∧`
does not; so in (b), (c), (d) the wanted operation cannot be composed. -/
theorem gates :
    ((∀ x y : Fin 2, max x y = imp ![imp ![x, y], y]) ∧
      join ∈ composed (sorted {⟨2, imp⟩}) 2) ∧
    (Preserves imp (single 1) ∧ ¬ Preserves neg (single 1) ∧
      neg ∉ composed (sorted {⟨2, imp⟩}) 1) ∧
    (Preserves neg opposite ∧ Preserves maj opposite ∧ ¬ Preserves meet opposite ∧
      meet ∉ composed (sorted {⟨1, neg⟩, ⟨3, maj⟩}) 2) ∧
    (Preserves sum even ∧ Preserves (const 1 1) even ∧ ¬ Preserves meet even ∧
      meet ∉ composed (sorted {⟨2, sum⟩, ⟨1, const 1 1⟩}) 2) := by
  have hi : Preserves imp (single 1) := preserves_single.mpr (by decide)
  have hn : ¬ Preserves neg (single 1) := fun h => absurd (preserves_single.mp h) (by decide)
  refine ⟨⟨step_one, join_built⟩, ⟨hi, hn, forbidden _ ?_ hn⟩,
    ⟨neg_opposite, maj_opposite, meet_opposite, forbidden _ ?_ meet_opposite⟩,
    ⟨sum_even, one_even, meet_even, forbidden _ ?_ meet_even⟩⟩
  · rintro _ rfl; exact ⟨by decide, hi⟩
  · rintro _ (rfl | rfl)
    exacts [⟨by decide, neg_opposite⟩, ⟨by decide, maj_opposite⟩]
  · rintro _ (rfl | rfl)
    exacts [⟨by decide, sum_even⟩, ⟨by decide, one_even⟩]

end Arche.Lessons.First.W2Closure.Gates
