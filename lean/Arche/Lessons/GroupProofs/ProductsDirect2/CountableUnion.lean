import Arche.Lessons.GroupProofs.ProductsDirect2.Shared
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CountableUnion

open Shared

/-- The listings `β n` of `ℕ ^ n`, built by recursion from the listing `Nat.unpair` of `ℕ × ℕ`. -/
def beta : (n : ℕ) → ℕ → (Fin n → ℕ)
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.snoc (α := fun _ => ℕ) (beta n k.unpair.1) k.unpair.2

theorem beta_surjective (n : ℕ) : Function.Surjective (beta n) := by
  induction n with
  | zero => exact fun c => ⟨0, funext fun i => i.elim0⟩
  | succ n ih =>
    intro c
    obtain ⟨a, ha⟩ := ih (Fin.init c)
    refine ⟨Nat.pair a (c (Fin.last n)), ?_⟩
    simp only [beta, Nat.unpair_pair, ha]
    exact Fin.snoc_init_self c

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

/-- The families supported on the first `n` places of the enumeration `e`. -/
def initial (e : ℕ ≃ I) (n : ℕ) : Set (∀ i, G i) := {f | ∀ m, n ≤ m → f (e m) = 1}

/-- The direct sum is the union of the sets `initial G e n`. -/
theorem directSum_eq_iUnion (e : ℕ ≃ I) :
    (directSum G : Set (∀ i, G i)) = ⋃ n, initial G e n := by
  ext f
  simp only [SetLike.mem_coe, mem_directSum, Set.mem_iUnion, initial, Set.mem_ofPred_eq]
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := (hf.preimage e.injective.injOn).bddAbove
    refine ⟨b + 1, fun m hm => ?_⟩
    by_contra h
    exact absurd (hb (show m ∈ e ⁻¹' {i | f i ≠ 1} from h)) (by omega)
  · rintro ⟨n, hn⟩
    refine ((Set.finite_lt_nat n).image e).subset fun i hi => ?_
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    by_contra h
    have zero := hn (e.symm i) (not_lt.mp h)
    rw [e.apply_symm_apply] at zero
    exact hi zero

/-- Reading off the first `n` coordinates is a bijection from `initial G e n` onto the finite
product of the first `n` groups. -/
def initialEquiv (e : ℕ ≃ I) (n : ℕ) : initial G e n ≃ (∀ k : Fin n, G (e k)) where
  toFun f k := f.1 (e k)
  invFun c := ⟨Equiv.piCongrLeft G e fun m => if h : m < n then c ⟨m, h⟩ else 1, by
    intro m hm
    rw [Equiv.piCongrLeft_apply_apply, dite_eq_right (not_lt.mpr hm)]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    obtain ⟨m, rfl⟩ := e.surjective i
    change Equiv.piCongrLeft G e _ (e m) = f.1 (e m)
    rw [Equiv.piCongrLeft_apply_apply]
    split_ifs with h
    · rfl
    · exact (f.2 m (not_lt.mp h)).symm
  right_inv c := by
    funext k
    change Equiv.piCongrLeft G e _ (e k) = c k
    rw [Equiv.piCongrLeft_apply_apply, dite_eq_left k.2]

/-- With listings `l m` of the groups `G (e m)`, the direct sum is listed by the natural numbers. -/
theorem listing (e : ℕ ≃ I) (l : ∀ m, ℕ → G (e m)) (hl : ∀ m, Function.Surjective (l m)) :
    ∃ s : ℕ → directSum G, Function.Surjective s := by
  let tuple (n k : ℕ) : ∀ j : Fin n, G (e j) := fun j => l j (beta n k j)
  have tuple_onto (n : ℕ) : Function.Surjective (tuple n) := by
    intro c
    choose a ha using fun j : Fin n => hl j (c j)
    obtain ⟨k, hk⟩ := beta_surjective n a
    exact ⟨k, funext fun j => by simp only [tuple, hk, ha]⟩
  let sigma (n k : ℕ) : initial G e n := (initialEquiv G e n).symm (tuple n k)
  have sigma_onto (n : ℕ) : Function.Surjective (sigma n) :=
    (initialEquiv G e n).symm.surjective.comp (tuple_onto n)
  have inside (n k : ℕ) : (sigma n k).1 ∈ directSum G := by
    rw [← SetLike.mem_coe, directSum_eq_iUnion G e]
    exact Set.mem_iUnion.mpr ⟨n, (sigma n k).2⟩
  let all (p : ℕ × ℕ) : directSum G := ⟨(sigma p.1 p.2).1, inside p.1 p.2⟩
  have all_onto : Function.Surjective all := by
    intro f
    have hf : f.1 ∈ ⋃ n, initial G e n := by
      rw [← directSum_eq_iUnion G e]
      exact f.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hf
    obtain ⟨k, hk⟩ := sigma_onto n ⟨f.1, hn⟩
    have same : (sigma n k).1 = f.1 := congrArg Subtype.val hk
    exact ⟨(n, k), Subtype.ext same⟩
  exact ⟨fun k => all k.unpair, all_onto.comp Nat.surjective_unpair⟩

/-- `grp.products.cardinality-of-products.proof-countable-union`: the direct sum of a countably
infinite family of countable groups is countable. -/
theorem directSum_countable [Countable I] [Infinite I] [∀ i, Countable (G i)] :
    Countable (directSum G) := by
  obtain ⟨d⟩ := nonempty_denumerable I
  let e : ℕ ≃ I := (Denumerable.eqv I).symm
  choose l hl using fun m => exists_surjective_nat (G (e m))
  obtain ⟨s, hs⟩ := listing G e l hl
  exact hs.countable

end Arche.Lessons.GroupProofs.ProductsDirect2.CountableUnion
