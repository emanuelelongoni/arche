import Arche.Lessons.Category.Recursion
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.CategoryTheory.Limits.Types.Products

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open Arche.Recursion (Iterates iterator)

namespace Arche.Lessons.Category.NaturalNumbersObject

universe u v

noncomputable section

/-- x.cat.recursion.set-coding, problem. The list ν. -/
def code : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => code n ∪ {code n}

/-- x.cat.recursion.set-coding, problem. The list exhausts exactly the set ω. -/
theorem listed (x : ZFSet.{u}) : x ∈ ZFSet.omega ↔ ∃ n, code n = x := by
  have rep (n : ℕ) : code.{u} n = ZFSet.mk (PSet.ofNat n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change code n ∪ {code n} = insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n))
      rw [ih]
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff, or_comm]
  constructor
  · refine Quotient.inductionOn x ?_
    rintro a ⟨⟨n⟩, h⟩
    exact ⟨n, (rep n).trans (ZFSet.sound h).symm⟩
  · rintro ⟨n, rfl⟩
    rw [rep]
    exact ⟨⟨n⟩, PSet.Equiv.rfl⟩

/-- x.cat.recursion.set-coding, problem. The elements of N. -/
abbrev Coded : Type (u+1) := {x : ZFSet.{u} // x ∈ ZFSet.omega}

/-- x.cat.recursion.set-coding, problem. The start arrow. -/
def zero : ⊤_ (Type (u+1)) ⟶ Coded.{u} :=
  TypeCat.ofHom fun _ => ⟨∅, (listed _).mpr ⟨0, rfl⟩⟩

/-- x.cat.recursion.set-coding, problem. Closure under successor follows from the list. -/
def succ : Coded.{u} ⟶ Coded.{u} :=
  TypeCat.ofHom fun x => ⟨x.1 ∪ {x.1}, by
    obtain ⟨n, hn⟩ := (listed _).mp x.2
    rw [← hn]
    exact (listed _).mpr ⟨n+1, rfl⟩⟩

/-- x.cat.recursion.set-coding, problem. Value of the start. -/
theorem zero_val (t : ⊤_ (Type (u+1))) : (zero t).1 = ∅ := rfl

/-- x.cat.recursion.set-coding, problem. Value of the step. -/
theorem succ_val (x : Coded.{u}) : (succ x).1 = x.1 ∪ {x.1} := rfl

/-- x.cat.recursion.set-coding.solution, step 1. Read the triangle and square on inputs. -/
theorem read {X Y : Type u} (a : ⊤_ (Type u) ⟶ X) (f : X ⟶ X)
    (j : ⊤_ (Type u) ⟶ Y) (k : Y ⟶ Y) (w : X ⟶ Y) :
    (a ≫ w = j ↔ w (a default) = j default) ∧
    (f ≫ w = w ≫ k ↔ ∀ x, w (f x) = k (w x)) := by
  refine ⟨⟨fun h => types_congr_hom h default, ?_⟩,
    ⟨fun h x => types_congr_hom h x, fun h => TypeCat.homEquiv.injective (funext h)⟩⟩
  intro h
  apply TypeCat.homEquiv.injective
  funext t
  rw [Subsingleton.elim t default]
  exact h

/-- x.cat.recursion.set-coding.solution, step 2. Ordinary zero. -/
def ordinaryZero : ⊤_ (Type u) ⟶ ULift.{u} ℕ := TypeCat.ofHom fun _ => ⟨0⟩

/-- x.cat.recursion.set-coding.solution, step 2. Ordinary successor. -/
def ordinarySucc : ULift.{u} ℕ ⟶ ULift.{u} ℕ := TypeCat.ofHom fun n => ⟨n.down + 1⟩

/-- x.cat.recursion.set-coding.solution, step 2. The ordinary iterator as an arrow. -/
theorem ordinary : Iterates (D := Type u) (N := ULift.{u} ℕ) ordinaryZero ordinarySucc := by
  intro Y j k
  obtain ⟨r, hr, only⟩ := iterator (j default) (fun y => k y)
  let w : ULift.{u} ℕ ⟶ Y := TypeCat.ofHom fun n => r n.down
  obtain ⟨a, b⟩ := read ordinaryZero ordinarySucc j k w
  refine ⟨w, ⟨a.mpr hr.1, b.mpr (fun n => hr.2 n.down)⟩, ?_⟩
  rintro g ⟨hg, hs⟩
  obtain ⟨c, d⟩ := read ordinaryZero ordinarySucc j k g
  have eq := only (fun n => g ⟨n⟩) ⟨c.mp hg, fun n => d.mp hs ⟨n⟩⟩
  exact TypeCat.homEquiv.injective (funext fun n => congrFun eq n.down)

/-- x.cat.recursion.set-coding.solution, step 3. Regard ν as a map into N. -/
def number (n : ℕ) : Coded.{u} := ⟨code n, (listed _).mpr ⟨n, rfl⟩⟩

/-- x.cat.recursion.set-coding.solution, step 3. The first entry is the start. -/
theorem number_zero : zero.{u} default = number 0 := rfl

/-- x.cat.recursion.set-coding.solution, step 3. The step gives the next entry. -/
theorem number_succ (n : ℕ) : succ.{u} (number n) = number (n+1) := rfl

/-- x.cat.recursion.set-coding.solution, step 3. Earlier entries belong to later ones. -/
theorem earlier_mem {m n : ℕ} (h : m < n) : code.{u} m ∈ code n := by
  induction n with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
    rw [code, ZFSet.mem_union]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e | lt
    · exact Or.inr (ZFSet.mem_singleton.mpr (congrArg code e))
    · exact Or.inl (ih lt)

/-- x.cat.recursion.set-coding.solution, step 3. A repetition would give self-membership. -/
theorem code_injective : Function.Injective code.{u} := by
  intro m n e
  have different {i j : ℕ} (lt : i < j) : code.{u} i ≠ code j := by
    intro he
    have mem := earlier_mem.{u} lt
    rw [he] at mem
    exact ZFSet.mem_irrefl _ mem
  rcases lt_trichotomy m n with lt | eq | gt
  · exact (different lt e).elim
  · exact eq
  · exact (different gt e.symm).elim

/-- x.cat.recursion.set-coding.solution, step 3. Choose the position supplied by the list. -/
noncomputable def index (x : Coded.{u}) : ℕ := Classical.choose ((listed _).mp x.2)

/-- x.cat.recursion.set-coding.solution, step 3. Injectivity recovers the original position. -/
theorem index_number (n : ℕ) : index.{u} (number n) = n :=
  code_injective.{u} (Classical.choose_spec ((listed _).mp (number.{u} n).2))

/-- x.cat.recursion.set-coding.solution, step 3. The chosen position recovers every element. -/
theorem number_index (x : Coded.{u}) : number (index x) = x :=
  Subtype.ext (Classical.choose_spec ((listed _).mp x.2))

/-- x.cat.recursion.set-coding.solution, step 3. The start has position zero. -/
theorem index_zero : index.{u} (zero default) = 0 := by
  rw [number_zero, index_number]

/-- x.cat.recursion.set-coding.solution, step 3. Successor advances the position by one. -/
theorem index_succ (x : Coded.{u}) : index (succ x) = index x + 1 := by
  calc
    index (succ x) = index (succ (number (index x))) :=
      congrArg (fun y => index (succ y)) (number_index x).symm
    _ = index x + 1 := by rw [number_succ, index_number]

/-- x.cat.recursion.set-coding.solution, steps 4 and 5. Compose with the inverse for
existence, then compare any rival on the entire list by iterator uniqueness. -/
theorem recursion {Y : Type v} (j : Y) (k : Y → Y) :
    ∃ r : ℕ → Y, (r 0 = j ∧ ∀ n, r (n+1) = k (r n)) ∧
      ((r ∘ index.{u}) (zero default) = j ∧
        ∀ x, (r ∘ index.{u}) (succ x) = k ((r ∘ index.{u}) x)) ∧
      ∀ w : Coded.{u} → Y, w (zero default) = j →
        (∀ x, w (succ x) = k (w x)) → w ∘ number = r ∧ w = r ∘ index := by
  obtain ⟨r, hr, only⟩ := iterator j k
  refine ⟨r, hr, ⟨?_, ?_⟩, ?_⟩
  · rw [Function.comp_apply, index_zero, hr.1]
  · intro x
    rw [Function.comp_apply, index_succ]
    exact hr.2 (index x)
  · intro w hw hs
    have eq : w ∘ number = r := by
      apply only
      constructor
      · rw [Function.comp_apply, ← number_zero, hw]
      · intro n
        rw [Function.comp_apply, ← number_succ]
        exact hs (number n)
    refine ⟨eq, ?_⟩
    funext x
    calc
      w x = w (number (index x)) := congrArg w (number_index x).symm
      _ = r (index x) := congrFun eq (index x)

/-- x.cat.recursion.set-coding.solution, steps 1, 4 and 5. Initiality in Set. -/
theorem coded_naturals : Iterates (D := Type (u+1)) zero.{u} succ.{u} := by
  intro Y j k
  obtain ⟨r, _, hu, only⟩ := recursion.{u} (j default) (fun y => k y)
  let w : Coded.{u} ⟶ Y := TypeCat.ofHom (r ∘ index)
  obtain ⟨a, b⟩ := read zero succ j k w
  refine ⟨w, ⟨a.mpr hu.1, b.mpr hu.2⟩, ?_⟩
  rintro g ⟨hg, hs⟩
  obtain ⟨c, d⟩ := read zero succ j k g
  exact TypeCat.homEquiv.injective (only (fun x => g x) (c.mp hg) (d.mp hs)).2

/-- x.cat.recursion.set-coding.solution, small targets. An empty set admits no start. -/
theorem empty_target {Y : Type u} [IsEmpty Y] : IsEmpty (⊤_ (Type u) ⟶ Y) :=
  ⟨fun j => isEmptyElim (j default)⟩

/-- x.cat.recursion.set-coding.solution, small targets. Every arrow to a singleton is constant. -/
theorem one_point_target {X Y : Type u} [Subsingleton Y] (w : X ⟶ Y) (y : Y) :
    ∀ x, w x = y := fun _ => Subsingleton.elim _ _

end

end Arche.Lessons.Category.NaturalNumbersObject
