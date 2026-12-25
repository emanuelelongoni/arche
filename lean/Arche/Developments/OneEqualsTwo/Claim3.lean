import Arche.Lessons.First.W2Laws.JonssonTarski
import Arche.Lessons.First.W2Laws.Rank

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim3

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws
open Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.First.W2Laws.FreeAlgebra
open Arche.Lessons.First.W2Laws.JonssonTarski

/-!
Certificate for the claim `m3` of `dev.alg.laws.rank.one-equals-two`, "And one can go on".

`JT` is the class of all algebras with the operations `m`, `l`, `r` and the three laws
`l(m(x, y)) ≈ x`, `r(m(x, y)) ≈ y`, `m(l(x), r(x)) ≈ x`. `IsFree JT F i` says that `F` belongs to the
class and is free on the elements `i x`: for each choice of values for them in an algebra of the class
there is exactly one homomorphism.
-/

universe x y

/-- Suppose that `F` is free on the elements `i`, and that prescribing values for the elements `i'`
is the same as prescribing certain values for the elements `i`. Then `F` is free on `i'`. -/
theorem transfer {X : Type x} {Y : Type y} {F : Alg.{0,0} sig} {i : X → F} (hF : IsFree JT F i)
    (i' : Y → F) (h : ∀ A : Alg.{0,0} sig, JT A → ∀ a' : Y → A, ∃ a : X → A, ∀ f : Hom F A,
      (∀ y, f (i' y) = a' y) ↔ ∀ x, f (i x) = a x) : IsFree JT F i' := by
  refine ⟨hF.1, fun A hA a' => ?_⟩
  obtain ⟨a, ha⟩ := h A hA a'
  obtain ⟨f, hf, uniq⟩ := hF.2 A hA a
  exact ⟨f, (ha f).2 hf, fun g hg => uniq g ((ha g).1 hg)⟩

/-- The names of the generators do not matter. -/
theorem rename {X : Type x} {Y : Type y} {F : Alg.{0,0} sig} {i : X → F} (hF : IsFree JT F i)
    (e : Y ≃ X) : IsFree JT F fun y => i (e y) :=
  transfer hF _ fun _ _ a' => ⟨fun x => a' (e.symm x), fun f =>
    ⟨fun h x => by simpa using h (e.symm x), fun h y => by simpa using h (e y)⟩⟩

/-- To send an element to `m(a, b)`, send its two halves to `a` and `b`. -/
theorem halves {F A : Alg.{0,0} sig} (hF : JT F) (hA : JT A) (f : Hom F A) (z : F) (a b : A) :
    f z = m a b ↔ f (l z) = a ∧ f (r z) = b := by
  obtain ⟨h1, h2, -⟩ := jt_iff.1 hA
  obtain ⟨-, -, h3⟩ := jt_iff.1 hF
  constructor
  · intro h
    rw [map_l, map_r, h, h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [← map_m, h3]

/-- If `F` is free on `z` and some further elements, it is free on `l(z)`, `r(z)` and these. -/
theorem unpack {n : ℕ} {F : Alg.{0,0} sig} {z : F} {t : Fin n → F}
    (hF : IsFree JT F (Fin.cons z t : Fin (n + 1) → F)) :
    IsFree JT F (Fin.cons (l z) (Fin.cons (r z) t : Fin (n + 1) → F) : Fin (n + 2) → F) := by
  refine transfer hF _ fun A hA a' => ⟨Fin.cons (m (a' 0) (a' 1)) fun j => a' j.succ.succ,
    fun f => ?_⟩
  simp only [Fin.forall_fin_succ (n := n + 1), Fin.forall_fin_succ (n := n), Fin.cons_zero,
    Fin.cons_succ, halves hF.1 hA, ← and_assoc]
  rfl

/-- The class has a member with two different elements. -/
theorem nontrivial : ∃ A, JT A ∧ ∃ c d : A, c ≠ d :=
  ⟨naturals, naturals_mem, (0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩

/-- The elements on which an algebra is free are different from each other. -/
theorem different {X : Type x} {F : Alg.{0,0} sig} {i : X → F} (hF : IsFree JT F i) :
    Function.Injective i := by
  obtain ⟨A, hA, c, d, hcd⟩ := nontrivial
  exact injective hF hA hcd

/-- For every `n ≥ 1` there are `n` elements on which `F` is free. -/
theorem on_many {F : Alg.{0,0} sig} {i : Fin 1 → F} (hF : IsFree JT F i) (n : ℕ) :
    ∃ i' : Fin (n + 1) → F, IsFree JT F i' := by
  induction n with
  | zero => exact ⟨i, hF⟩
  | succ n ih =>
    obtain ⟨i', h⟩ := ih
    rw [← Fin.cons_self_tail i'] at h
    exact ⟨_, unpack h⟩

theorem isomorphic_trans {F G H : Alg.{0,0} sig} (h : Isomorphic F G) (h' : Isomorphic G H) :
    Isomorphic F H := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g.comp f, hg.comp hf⟩

/-- An algebra that is free on a finite non-empty set is isomorphic to every algebra that is free on
one element. -/
theorem one_isomorphic {X : Type x} [Finite X] [Nonempty X] {F G : Alg.{0,0} sig} {i : Fin 1 → F}
    {j : X → G} (hF : IsFree JT F i) (hG : IsFree JT G j) : Isomorphic F G := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := X)).ne'
  obtain ⟨i', hi'⟩ := on_many hF n
  have e : Fin (n + 1) ≃ X := (finCongr hn.symm).trans (Finite.equivFin X).symm
  obtain ⟨h, -, -, bij⟩ := unique_iso hi' (rename hG e)
  exact ⟨h, bij⟩

/-- Two algebras that are free on finite non-empty sets are isomorphic. -/
theorem all_isomorphic {X : Type x} {Y : Type y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {F G : Alg.{0,0} sig} {i : X → F} {j : Y → G} (hF : IsFree JT F i) (hG : IsFree JT G j) :
    Isomorphic F G :=
  isomorphic_trans (Rank.isomorphic_symm (one_isomorphic (has_free (Fin 1)) hF))
    (one_isomorphic (has_free (Fin 1)) hG)

/-- An algebra that is free on one element is not free on an infinite set. By `alg.laws.rank` the
two sets would have the same number of elements. -/
theorem not_infinite {X : Type x} [Infinite X] {F : Alg.{0,0} sig} {i : Fin 1 → F}
    (hF : IsFree JT F i) (j : X → F) : ¬ IsFree JT F j := by
  intro hj
  let e := Equiv.ofInjective j (different hj)
  have : Infinite (Set.range j) := Infinite.of_injective e e.injective
  obtain ⟨h, -, -, bij⟩ := unique_iso (has_free (Set.range j)) (rename hj e.symm)
  obtain ⟨h', -, -, bij'⟩ := unique_iso hF (has_free (Fin 1))
  obtain ⟨A, hA, c, d, hcd⟩ := nontrivial
  have := Rank.infinite hA hcd (isomorphic_trans ⟨h, bij⟩ ⟨h', bij'⟩)
  rw [Cardinal.mk_fin] at this
  exact absurd (this ▸ Cardinal.aleph0_le_mk (Set.range j)) (by simp)

/-- The claim `m3`. -/
theorem certificate :
    -- there is an algebra that is free on one element, and one on every other set
    (∀ X : Type, ∃ (F : Alg.{0,0} sig) (i : X → F), IsFree JT F i) ∧
    -- let `F` be free on `z`
    (∀ (F : Alg.{0,0} sig) (z : F), IsFree JT F ![z] →
      -- then it is free on two and on three elements, and these are different from each other
      IsFree JT F ![l z, r z] ∧ Function.Injective ![l z, r z] ∧
      IsFree JT F ![l z, l (r z), r (r z)] ∧ Function.Injective ![l z, l (r z), r (r z)] ∧
      -- for every `n ≥ 1` there are `n` different elements on which it is free
      (∀ n : ℕ, 1 ≤ n → ∃ i : Fin n → F, Function.Injective i ∧ IsFree JT F i) ∧
      -- it is not free on any infinite set
      ∀ (X : Type x) [Infinite X] (j : X → F), ¬ IsFree JT F j) ∧
    -- all algebras that are free on finite non-empty sets are isomorphic
    ∀ (X : Type x) (Y : Type y) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (F G : Alg.{0,0} sig) (i : X → F) (j : Y → G),
      IsFree JT F i → IsFree JT G j → Isomorphic F G := by
  refine ⟨fun X => ⟨_, _, has_free X⟩, fun F z hF => ?_, fun X Y _ _ _ _ F G i j => all_isomorphic⟩
  have two : IsFree JT F ![l z, r z] := unpack hF
  have three : IsFree JT F ![l z, l (r z), r (r z)] := by
    -- write `r(z)` first, unpack it, and put the three elements in the order of the claim
    have swapped : IsFree JT F ![r z, l z] := by
      convert rename two (Equiv.swap 0 1) using 1
      funext j
      fin_cases j <;> rfl
    have h : IsFree JT F ![l (r z), r (r z), l z] := unpack swapped
    convert rename h (finRotate 3).symm using 1
    funext j
    fin_cases j <;> rfl
  refine ⟨two, different two, three, different three, fun n hn => ?_, fun X _ => not_infinite hF⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, hi⟩ := on_many hF n
  exact ⟨i, different hi, hi⟩

end Arche.Developments.OneEqualsTwo.Claim3
