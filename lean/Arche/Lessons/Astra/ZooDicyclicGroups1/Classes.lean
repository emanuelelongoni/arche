import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms
import Mathlib

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Classes

open QuaternionGroup

section
variable {n : ℕ}

private lemma rot (i j : ℕ) :
    IsConj (a i : QuaternionGroup n) (a j) ↔ ((i : ZMod (2*n)) = j ∨ (i : ZMod (2*n)) + j = 0) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_inv_eq_iff_eq_mul] at hk
    cases k with
    | a k =>
      rw [a_mul_a, a_mul_a, a.injEq, add_comm k] at hk
      exact Or.inl (add_right_cancel hk)
    | xa k =>
      rw [xa_mul_a, a_mul_xa, xa.injEq, sub_eq_add_neg] at hk
      exact Or.inr (eq_neg_iff_add_eq_zero.mp (add_left_cancel hk))
  · rintro (eq | eq)
    · exact ⟨1, by simp [eq]⟩
    · refine ⟨xa 0, ?_⟩
      rw [mul_inv_eq_iff_eq_mul, xa_mul_a, a_mul_xa, zero_add, zero_sub,
        eq_neg_iff_add_eq_zero.mpr eq]

private lemma cross (i j : ℕ) :
    ¬ IsConj (a i : QuaternionGroup n) (xa (-(j : ZMod (2*n)))) := by
  rw [isConj_iff]
  rintro ⟨k, hk⟩
  rw [mul_inv_eq_iff_eq_mul] at hk
  cases k <;> simp only [a_mul_a, xa_mul_a, xa_mul_xa, reduceCtorEq] at hk

private lemma outer (i j : ℕ) :
    IsConj (xa (-(i : ZMod (2*n))) : QuaternionGroup n) (xa (-(j : ZMod (2*n)))) ↔
      i % 2 = j % 2 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_inv_eq_iff_eq_mul] at hk
    let r : ZMod (2*n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) _
    have two (x : ZMod 2) : -x = x := by revert x; decide
    apply (ZMod.natCast_eq_natCast_iff i j 2).mp
    cases k with
    | a k =>
      rw [a_mul_xa, xa_mul_a, xa.injEq] at hk
      have hh := congrArg r hk
      simp only [map_neg, map_natCast, map_add, sub_eq_add_neg, two] at hh
      exact add_right_cancel hh
    | xa k =>
      rw [xa_mul_xa, xa_mul_xa, a.injEq] at hk
      have hh := congrArg r hk
      simp only [map_neg, map_natCast, map_add, sub_eq_add_neg, two] at hh
      rw [add_assoc, add_assoc, add_comm (r k)] at hh
      exact add_right_cancel (add_left_cancel hh)
  · intro eq
    refine ⟨a (((j/2 : ℕ) : ZMod (2*n)) - ↑(i/2)), ?_⟩
    rw [mul_inv_eq_iff_eq_mul, a_mul_xa, xa_mul_a, xa.injEq]
    have h : (i : ZMod (2*n)) + 2 * ↑(j/2) = ↑j + 2 * (↑(i/2) : ZMod (2*n)) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod (2*n))
        (show i + 2 * (j/2) = j + 2 * (i/2) by omega)
    linear_combination -h

open Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices (IsDicyclic)
variable {G : Type*} [Group G] {x y : G}

private lemma transport (e : G ≃* QuaternionGroup n) (u v : G) :
    IsConj u v ↔ IsConj (e u) (e v) := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨e.symm k, e.injective (by simpa using hk)⟩

def rep (n : ℕ) (x y : G) : Fin (n+1) ⊕ Fin 2 → ConjClasses G
  | .inl i => ConjClasses.mk (x ^ i.val)
  | .inr i => ConjClasses.mk (x ^ i.val * y)

def cl (g : G) : Set G := {z | IsConj g z}

set_option maxHeartbeats 800000 in
theorem certificate (hn : 2 ≤ n) (h : IsDicyclic n x y) :
    cl (1 : G) = {1} ∧ cl (x ^ n) = {x ^ n} ∧
    (∀ i : ℕ, 1 ≤ i → i < n →
      cl (x ^ i) = {x ^ i, (x ^ i)⁻¹} ∧ (cl (x ^ i)).ncard = 2) ∧
    (∀ i : ℕ, cl (x ^ i * y) =
      {g | ∃ j : ℕ, j < 2*n ∧ j % 2 = i % 2 ∧ g = x ^ j * y} ∧
      (cl (x ^ i * y)).ncard = n) ∧
    Function.Bijective (rep n x y) ∧ Nat.card (ConjClasses G) = n+3 ∧
    Nat.card G = 1+1+2*(n-1)+n+n := by
  obtain ⟨e, ex, ey⟩ := Forms.model (by omega) h
  have ep (i : ℕ) : e (x ^ i) = a i := by rw [map_pow, ex, a_one_pow]
  have eo (i : ℕ) : e (x ^ i * y) = xa (-(i : ZMod (2*n))) := by
    rw [map_mul, ep, ey, a_mul_xa, zero_sub]
  have dec (g : G) : ∃ i : ℕ, i < 2*n ∧ (g = x ^ i ∨ g = x ^ i * y) := by
    obtain ⟨⟨i,j⟩, rfl⟩ := (Forms.forms (by omega) h).2 g
    refine ⟨i.val, i.isLt, ?_⟩
    fin_cases j <;> simp [Forms.words]
  have dis (i j : ℕ) : ¬ IsConj (x ^ i) (x ^ j * y) := by
    rw [transport e, ep, eo]
    exact cross i j
  have par (i j : ℕ) : IsConj (x ^ i * y) (x ^ j * y) ↔ i % 2 = j % 2 := by
    rw [transport e, eo, eo, outer]
  have powers (i : ℕ) : cl (x ^ i) = {x ^ i, (x ^ i)⁻¹} := by
    ext g
    change IsConj (x ^ i) g ↔ g = x ^ i ∨ g = (x ^ i)⁻¹
    constructor
    · intro hg
      obtain ⟨j, hj, rfl | rfl⟩ := dec g
      · rw [transport e, ep, ep, rot] at hg
        rcases hg with he | he
        · exact Or.inl (e.injective (by rw [ep, ep, he]))
        · right
          apply e.injective
          rw [ep, map_inv, ep, eq_inv_iff_mul_eq_one, a_mul_a, add_comm, he, a_zero]
      · exact absurd hg (dis i j)
    · rintro (rfl | rfl)
      · exact IsConj.refl _
      · rw [isConj_iff]
        refine ⟨y, ?_⟩
        rw [← conj_pow, h.invert, inv_pow]
  have small (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hc : IsConj (x ^ i) (x ^ j)) : i = j := by
    rw [transport e, ep, ep, rot] at hc
    rcases hc with he | he
    · have eq := (ZMod.natCast_eq_natCast_iff i j (2*n)).mp he
      unfold Nat.ModEq at eq
      rw [Nat.mod_eq_of_lt (by omega : i < 2*n), Nat.mod_eq_of_lt (by omega : j < 2*n)] at eq
      exact eq
    · rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at he
      by_cases hz : i + j = 0
      · omega
      have := Nat.le_of_dvd (by omega : 0 < i+j) he
      omega
  have bij : Function.Bijective (rep n x y) := by
    constructor
    · rintro (i | i) (j | j) eq <;> simp only [rep, ConjClasses.mk_eq_mk_iff_isConj] at eq
      · exact congrArg Sum.inl (Fin.ext (small _ _ (by omega) (by omega) eq))
      · exact absurd eq (dis _ _)
      · exact absurd eq.symm (dis _ _)
      · rw [par, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at eq
        exact congrArg Sum.inr (Fin.ext eq)
    · intro c
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      obtain ⟨i, hi, rfl | rfl⟩ := dec g
      · by_cases lo : i ≤ n
        · exact ⟨.inl ⟨i, by omega⟩, rfl⟩
        refine ⟨.inl ⟨2*n-i, by omega⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
        change IsConj (x ^ (2*n-i)) (x ^ i)
        rw [transport e, ep, ep, rot]
        right
        rw [← Nat.cast_add, Nat.sub_add_cancel hi.le, ZMod.natCast_self]
      · refine ⟨.inr ⟨i%2, by omega⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
        exact (par (i%2) i).mpr (Nat.mod_mod _ _)
  refine ⟨?_, ?_, ?_, ?_, bij, ?_, by rw [h.card]; omega⟩
  · simpa using powers 0
  · have eq : (x ^ n)⁻¹ = x ^ n := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp h.order_a.dvd
    rw [powers, eq, Set.pair_eq_singleton]
  · intro i hi hin
    refine ⟨powers i, ?_⟩
    rw [powers]
    apply Set.ncard_pair
    intro eq
    rw [eq_inv_iff_mul_eq_one, ← pow_add] at eq
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [h.order_a] at d
    have := Nat.le_of_dvd (by omega : 0 < i+i) d
    omega
  · intro i
    have descr : cl (x ^ i * y) = {g | ∃ j : ℕ, j < 2*n ∧ j % 2 = i % 2 ∧ g = x ^ j * y} := by
      ext g
      constructor
      · intro hg
        obtain ⟨j, hj, rfl | rfl⟩ := dec g
        · exact absurd (IsConj.symm hg) (dis j i)
        exact ⟨j, hj, ((par i j).mp hg).symm, rfl⟩
      · rintro ⟨j, _, eq, rfl⟩
        exact (par i j).mpr eq.symm
    refine ⟨descr, ?_⟩
    let f (k : Fin n) := x ^ (2*k.val + i%2) * y
    have rng : cl (x ^ i * y) = Set.range f := by
      rw [descr]
      ext g
      constructor
      · rintro ⟨j, hj, eq, rfl⟩
        exact ⟨⟨j/2, by omega⟩, by simp only [f, show 2*(j/2)+i%2=j by omega]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨2*k.val+i%2, by omega, by omega, rfl⟩
    have inj : Function.Injective f := by
      intro k l he
      simp only [f, mul_left_inj] at he
      have hh := congrArg e he
      rw [ep, ep, a.injEq, ZMod.natCast_eq_natCast_iff] at hh
      unfold Nat.ModEq at hh
      rw [Nat.mod_eq_of_lt (by omega : 2*k.val+i%2 < 2*n),
        Nat.mod_eq_of_lt (by omega : 2*l.val+i%2 < 2*n)] at hh
      exact Fin.ext (by omega)
    rw [rng, Set.ncard_range_of_injective inj, Nat.card_fin]
  · rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_sum, Nat.card_fin, Nat.card_fin]


end
end Arche.Lessons.Astra.ZooDicyclicGroups1.Classes
