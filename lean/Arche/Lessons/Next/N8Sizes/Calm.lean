import Arche.Lessons.InfiniteSets.KonigSum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Sets with no more sequences than elements

`x.set.match.calm.solution`: sequences of sequences, towers over any set, and partners.
-/

namespace Arche.Lessons.Next.N8Sizes.Calm

open Cardinal

universe u

/-- A set is calm if it has as many sequences as elements. -/
def IsCalm (X : Type u) : Prop := #(ℕ → X) = #X

/-! ### Step 1: sequences of sequences -/

/-- A sequence of sequences is a table, and a bijection `ℕ → ℕ × ℕ` turns the table into one
sequence. -/
def tables (X : Type u) : (ℕ → ℕ → X) ≃ (ℕ → X) where
  toFun s k := s (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  invFun t m n := t (Nat.pairEquiv (m, n))
  left_inv s := by
    funext m n
    simp only [Equiv.symm_apply_apply]
  right_inv t := by
    funext k
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem sequences_calm (X : Type u) : IsCalm (ℕ → X) := Cardinal.mk_congr (tables X)

/-- The constant sequences are a copy of `X`. -/
theorem constant_injective (X : Type u) : Function.Injective fun (x : X) (_ : ℕ) => x :=
  fun _ _ h => congrFun h 0

/-! ### Step 2: the tower over a set -/

/-- The floors: the set `X`, then always the set of all subsets of the floor below. -/
def Floor (X : Type u) : ℕ → Type u
  | 0 => X
  | n + 1 => Set (Floor X n)

/-- The tower is the disjoint union of its floors. -/
abbrev Whole (X : Type u) : Type u := Σ n, Floor X n

/-- No floor is as large as the next one. -/
theorem floor_lt (X : Type u) (n : ℕ) : #(Floor X n) < #(Floor X (n + 1)) := by
  change #(Floor X n) < #(Set (Floor X n))
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

theorem floor_le (X : Type u) (n : ℕ) : #(Floor X n) ≤ #(Whole X) :=
  Cardinal.mk_le_of_injective (f := fun x : Floor X n => (⟨n, x⟩ : Whole X)) sigma_mk_injective

/-- The tower is larger than `X`, because it contains the first floor. -/
theorem lt_whole (X : Type u) : #X < #(Whole X) := (floor_lt X 0).trans_le (floor_le X 1)

/-- König's inequality for countably many parts, with the index set `ℕ` in every universe. -/
theorem konig_nat {A B : ℕ → Type u} (h : ∀ n, #(A n) < #(B n)) :
    #(Σ n, A n) < #(∀ n, B n) :=
  calc #(Σ n, A n) = #(Σ i : ULift.{u} ℕ, A i.down) :=
        Cardinal.mk_congr (Equiv.sigmaCongrLeft' Equiv.ulift.symm)
    _ < #(∀ i : ULift.{u} ℕ, B i.down) :=
        InfiniteSets.KonigSum.konig (Y := fun i : ULift.{u} ℕ => B i.down) fun i => h i.down
    _ = #(∀ n, B n) := Cardinal.mk_congr
        ⟨fun f n => f ⟨n⟩, fun f i => f i.down, fun _ => rfl, fun _ => rfl⟩

/-- An element of the product `X₁ × X₂ × ⋯` is a sequence in the tower. -/
theorem product_le (X : Type u) : #(∀ n, Floor X (n + 1)) ≤ #(ℕ → Whole X) := by
  refine Cardinal.mk_le_of_injective (f := fun y n => (⟨n + 1, y n⟩ : Whole X)) ?_
  intro y z h
  funext n
  exact sigma_mk_injective (congrFun h n)

/-- The parts `X_n` with the partners `X_{n+1}`. -/
theorem whole_lt (X : Type u) : #(Whole X) < #(ℕ → Whole X) :=
  (konig_nat (floor_lt X)).trans_le (product_le X)

theorem whole_not_calm (X : Type u) : ¬ IsCalm (Whole X) := (whole_lt X).ne'

/-! ### Step 3: unions of countably many smaller sets -/

/-- Every part has the partner `X`, and the disjoint union of the parts is mapped onto `X`. -/
theorem union_not_calm {X : Type u} (P : ℕ → Set X) (small : ∀ n, #(P n) < #X)
    (cover : ⋃ n, P n = Set.univ) : ¬ IsCalm X := by
  have onto : Function.Surjective fun p : Σ n, P n => (p.2 : X) := by
    intro x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (cover ▸ Set.mem_univ x)
    exact ⟨⟨n, x, hn⟩, rfl⟩
  have more : #X < #(ℕ → X) :=
    (Cardinal.mk_le_of_surjective onto).trans_lt (konig_nat (B := fun _ => X) small)
  exact more.ne'

/-! ### The examples of the problem, the answer and the remark -/

theorem real_calm : IsCalm ℝ := by
  simp [IsCalm, Cardinal.mk_real, Cardinal.continuum_power_aleph0]

theorem nat_not_calm : ¬ IsCalm ℕ := by
  have h : #ℕ < #(ℕ → ℕ) := by simp [Cardinal.aleph0_lt_continuum]
  exact h.ne'

/-- Above every set there are a calm set and a set that is not calm. -/
theorem both_above (Y : Type u) :
    (∃ Z : Type u, #Y < #Z ∧ IsCalm Z) ∧ ∃ Z : Type u, #Y < #Z ∧ ¬ IsCalm Z :=
  ⟨⟨ℕ → Set Y, (floor_lt Y 0).trans_le (Cardinal.mk_le_of_injective (constant_injective (Set Y))),
    sequences_calm _⟩, Whole Y, lt_whole Y, whole_not_calm Y⟩

/-- The remark: if there is a size between `ℕ` and `ℝ`, a set of the smallest uncountable size is
not calm, and it is not a union of countably many smaller sets. -/
theorem converse_open (between : ∃ c : Cardinal.{0}, ℵ₀ < c ∧ c < #ℝ) {X : Type}
    (hX : #X = ℵ₁) :
    ¬ IsCalm X ∧ ¬ ∃ P : ℕ → Set X, (∀ n, #(P n) < #X) ∧ ⋃ n, P n = Set.univ := by
  constructor
  · intro calm
    obtain ⟨c, h0, h1⟩ := between
    have low : #X < #ℝ := by
      rw [hX, ← Cardinal.succ_aleph0]
      exact (Order.succ_le_of_lt h0).trans_lt h1
    have two : (2 : Cardinal) ≤ #X := by
      rw [hX]
      exact Cardinal.ofNat_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1)
    have high : #ℝ ≤ #(ℕ → X) := by
      rw [Cardinal.mk_real, ← Cardinal.two_power_aleph0, ← Cardinal.mk_nat, ← Cardinal.power_def]
      exact Cardinal.power_le_power_right two
    exact (low.trans_le high).ne' calm
  · rintro ⟨P, small, cover⟩
    have count : ∀ n, (P n).Countable := fun n => by
      have h := small n
      rw [hX, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at h
      exact Cardinal.le_aleph0_iff_set_countable.mp h
    have all : (Set.univ : Set X).Countable := cover ▸ Set.countable_iUnion count
    have le : #X ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr all
    rw [hX, ← Cardinal.succ_aleph0] at le
    exact (Order.lt_succ ℵ₀).not_ge le

/-- `x.set.match.calm.solution`. The line is calm and `ℕ` is not.
(a) The set of sequences in any set `X` is calm, and `X` has a copy in it.
(b) For every infinite set there is a larger set that is not calm.
(c) An infinite calm set is not a union of countably many sets that are all smaller than it.
The answer: above every set there are a calm set and a set that is not calm. -/
theorem calm :
    (IsCalm ℝ ∧ ¬ IsCalm ℕ) ∧
    (∀ X : Type u, IsCalm (ℕ → X) ∧ ∃ f : X → ℕ → X, Function.Injective f) ∧
    (∀ X : Type u, Infinite X → ∃ T : Type u, #X < #T ∧ ¬ IsCalm T) ∧
    (∀ X : Type u, Infinite X → IsCalm X →
      ¬ ∃ P : ℕ → Set X, (∀ n, #(P n) < #X) ∧ ⋃ n, P n = Set.univ) ∧
    (∀ Y : Type u, (∃ Z : Type u, #Y < #Z ∧ IsCalm Z) ∧ ∃ Z : Type u, #Y < #Z ∧ ¬ IsCalm Z) := by
  refine ⟨⟨real_calm, nat_not_calm⟩, fun X => ⟨sequences_calm X, _, constant_injective X⟩,
    fun X _ => ⟨Whole X, lt_whole X, whole_not_calm X⟩, ?_, both_above⟩
  rintro X _ hc ⟨P, small, cover⟩
  exact union_not_calm P small cover hc

end Arche.Lessons.Next.N8Sizes.Calm
