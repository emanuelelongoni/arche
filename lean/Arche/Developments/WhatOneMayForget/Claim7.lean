import Arche.Lessons.First.W2Structures.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim7

/-!
Certificate for the claim `m7` of `dev.alg.structures.quotient.what-one-may-forget`, the problem
"Corner, edge, inside".

The points are given by their triples of numbers; the places `0`, `1`, `2` stand for the corners
`A`, `B`, `C`. A congruence `Cong` is an equivalence relation that respects every key.
-/

open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic

/-- The triples of real numbers `≥ 0` with the sum 1. -/
def T : Type := {x : Fin 3 → ℝ // (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1}

/-- One key with two places for each number `t` with `0 < t < 1`. -/
def keys : Signature := ⟨{t : ℝ // 0 < t ∧ t < 1}, fun _ => 2⟩

/-- `m_t(P, Q) = (1 - t) P + t Q`. -/
def m (t : {t : ℝ // 0 < t ∧ t < 1}) (P Q : T) : T :=
  ⟨fun i => (1 - t.1) * P.1 i + t.1 * Q.1 i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2.le) (P.2.1 i))
      (mul_nonneg t.2.1.le (Q.2.1 i)),
    by linear_combination (1 - t.1) * P.2.2 + t.1 * Q.2.2⟩

/-- The triangle with all keys `m_t`. -/
def triangle : Alg keys := ⟨T, fun t a => m t (a (0 : Fin 2)) (a (1 : Fin 2))⟩

/-- The places with a positive entry. -/
noncomputable def S (P : T) : Finset (Fin 3) := Finset.univ.filter fun i => 0 < P.1 i

/-- The non-empty sets of places, where every key takes the union. -/
def faces : Alg keys :=
  ⟨{s : Finset (Fin 3) // s.Nonempty}, fun _ a =>
    ⟨(a (0 : Fin 2)).1 ∪ (a (1 : Fin 2)).1, (a (0 : Fin 2)).2.mono Finset.subset_union_left⟩⟩

/-- The corner with the entry 1 in the place `i`. -/
def corner (i : Fin 3) : T :=
  ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num,
    by fin_cases i <;> norm_num [Fin.ext_iff]⟩

theorem mem_S (P : T) (i : Fin 3) : i ∈ S P ↔ 0 < P.1 i := by simp [S]

/-- Three numbers `≥ 0` with the sum 1 are not all 0. -/
theorem S_nonempty (P : T) : (S P).Nonempty := by
  by_contra h
  have z (i : Fin 3) : P.1 i ≤ 0 := not_lt.mp fun hi => h ⟨i, (mem_S P i).mpr hi⟩
  linarith [P.2.2, z 0, z 1, z 2]

/-- `(1 - t) a + t a'` is positive exactly when `a` or `a'` is. -/
theorem S_m (t : {t : ℝ // 0 < t ∧ t < 1}) (P Q : T) : S (m t P Q) = S P ∪ S Q := by
  ext i
  rw [Finset.mem_union, mem_S, mem_S, mem_S]
  change 0 < (1 - t.1) * P.1 i + t.1 * Q.1 i ↔ _
  have ht0 := t.2.1
  have ht1 : 0 < 1 - t.1 := sub_pos.mpr t.2.2
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have hP : P.1 i = 0 := le_antisymm hn.1 (P.2.1 i)
    have hQ : Q.1 i = 0 := le_antisymm hn.2 (Q.2.1 i)
    rw [hP, hQ] at h
    simp at h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg (mul_pos ht1 h) (mul_nonneg ht0.le (Q.2.1 i))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (P.2.1 i)) (mul_pos ht0 h)

theorem S_corner (i : Fin 3) : S (corner i) = {i} := by
  ext j
  rw [mem_S, Finset.mem_singleton]
  change 0 < (if j = i then (1 : ℝ) else 0) ↔ _
  split_ifs with h <;> simp [h]

/-- The number one half, as an example of a `t`. -/
noncomputable def half : {t : ℝ // 0 < t ∧ t < 1} := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Every non-empty set of places occurs: mix the corners one after the other. -/
theorem S_onto (s : Finset (Fin 3)) (hs : s.Nonempty) : ∃ P, S P = s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨corner i, S_corner i⟩
  | cons i s hi hs ih =>
    obtain ⟨P, rfl⟩ := ih
    exact ⟨m half (corner i) P, by rw [S_m, S_corner, Finset.cons_eq_insert, Finset.insert_eq]⟩

/-- The homomorphism of the page. -/
noncomputable def toFaces : Hom triangle faces :=
  ⟨fun P => ⟨S P, S_nonempty P⟩, fun t a => Subtype.ext (S_m t (a (0 : Fin 2)) (a (1 : Fin 2)))⟩

theorem toFaces_eq (P Q : T) : (ker toFaces).rel P Q ↔ S P = S Q := Subtype.ext_iff

/-- A point with only the place `i` positive is the corner. -/
theorem eq_corner {P : T} {i : Fin 3} (h : S P = {i}) : P = corner i := by
  have z (j : Fin 3) (hj : j ≠ i) : P.1 j = 0 := by
    refine le_antisymm (not_lt.mp fun hp => hj ?_) (P.2.1 j)
    rw [← mem_S, h] at hp
    exact Finset.mem_singleton.mp hp
  apply Subtype.ext
  funext j
  change P.1 j = if j = i then 1 else 0
  split_ifs with hj
  · subst hj
    have := P.2.2
    fin_cases j
    · rw [z 1 (by decide), z 2 (by decide)] at this
      simpa using this
    · rw [z 0 (by decide), z 2 (by decide)] at this
      simpa using this
    · rw [z 0 (by decide), z 1 (by decide)] at this
      simpa using this
  · exact z j hj

/-- If two places are positive, the class is infinite: it contains all `m_t(P, corner i)`. -/
theorem infinite_class {P : T} {i j : Fin 3} (hi : i ∈ S P) (hj : j ∈ S P) (hij : j ≠ i) :
    {Q | S P = S Q}.Infinite := by
  have : Infinite {t : ℝ // 0 < t ∧ t < 1} := (Set.Ioo_infinite (zero_lt_one' ℝ)).to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun t => m t P (corner i)) ?_ fun t => ?_
  · intro t t' h
    have h1 := congrFun (congrArg Subtype.val h) j
    change (1 - t.1) * P.1 j + t.1 * (if j = i then (1 : ℝ) else 0) =
      (1 - t'.1) * P.1 j + t'.1 * (if j = i then (1 : ℝ) else 0) at h1
    rw [ite_eq_right hij, mul_zero, mul_zero, add_zero, add_zero] at h1
    have := mul_right_cancel₀ ((mem_S P j).mp hj).ne' h1
    exact Subtype.ext (by linarith)
  · change S P = S (m t P (corner i))
    rw [S_m, S_corner]
    exact (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)).symm

/-- The claim `m7`. -/
theorem certificate :
    -- `S(P)` is not empty, `S(m_t(P, Q))` is the union, and every non-empty set of places occurs
    (∀ P, (S P).Nonempty) ∧ (∀ t P Q, S (m t P Q) = S P ∪ S Q) ∧
    (∀ s : Finset (Fin 3), s.Nonempty → ∃ P, S P = s) ∧
    -- so `S` is a homomorphism onto the non-empty sets of places with the union for every key
    (∃ f : Hom triangle faces, (∀ P, (f P).1 = S P) ∧ Function.Surjective f) ∧
    -- and `S(P) = S(Q)` is a congruence
    ∃ α : Cong triangle, (∀ P Q : T, α.rel P Q ↔ S P = S Q) ∧
      -- with seven classes
      Nat.card α.quotient = 7 ∧
      -- the class of each corner has one element
      (∀ i, {Q : T | α.rel (corner i) Q} = {corner i}) ∧
      -- the other classes are the four with `S = {A, B}`, `{A, C}`, `{B, C}`, `{A, B, C}`, and they
      -- are infinite
      (∀ P : T, (∃ i, P = corner i) ∨ S P = {0, 1} ∨ S P = {0, 2} ∨ S P = {1, 2} ∨
        S P = {0, 1, 2}) ∧
      (∀ P : T, S P = {0, 1} ∨ S P = {0, 2} ∨ S P = {1, 2} ∨ S P = {0, 1, 2} →
        {Q : T | α.rel P Q}.Infinite) ∧
      -- for the corners `A` and `B` the class of `m_t(A, B)` is the one with `S = {A, B}`, for
      -- every `t`; so this class is `m_t` of the classes of `A` and `B` in the quotient
      (∀ t, {Q : T | α.rel (m t (corner 0) (corner 1)) Q} = {Q | S Q = {0, 1}}) ∧
      ∀ (t : {t : ℝ // 0 < t ∧ t < 1}) (P : T), S P = {0, 1} →
        α.quotient.op t (![α.proj (corner 0), α.proj (corner 1)] : Fin 2 → α.quotient) =
          α.proj P := by
  have onto : Function.Surjective toFaces := fun ⟨s, hs⟩ =>
    (S_onto s hs).imp fun _ h => Subtype.ext h
  have mix (t) : S (m t (corner 0) (corner 1)) = {0, 1} := by
    rw [S_m, S_corner, S_corner]; rfl
  refine ⟨S_nonempty, S_m, S_onto, ⟨toFaces, fun _ => rfl, onto⟩, ker toFaces, toFaces_eq,
    ?_, fun i => ?_, fun P => ?_, fun P hP => ?_, fun t => ?_, fun t P hP => ?_⟩
  · obtain ⟨F, hF⟩ := (exists_factor_iff (ker toFaces) toFaces).mpr fun _ _ h => h
    have bij : Function.Bijective F :=
      ⟨(factor_injective_iff hF).mpr rfl, fun s => (onto s).imp' _ fun P h => (hF P).trans h⟩
    rw [Nat.card_congr (Equiv.ofBijective F bij)]
    change Nat.card {s : Finset (Fin 3) // s.Nonempty} = 7
    rw [Nat.card_eq_fintype_card]
    decide
  · ext Q
    refine (toFaces_eq _ Q).trans ?_
    rw [S_corner, Set.mem_singleton_iff]
    exact ⟨fun h => eq_corner h.symm, fun h => by rw [h, S_corner]⟩
  · have := (by decide : ∀ s : Finset (Fin 3), s.Nonempty → (∃ i, s = {i}) ∨ s = {0, 1} ∨
      s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2}) _ (S_nonempty P)
    exact this.imp_left fun ⟨i, h⟩ => ⟨i, eq_corner h⟩
  · obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S P, ∃ j ∈ S P, j ≠ i := by
      rcases hP with h | h | h | h <;> rw [h] <;> decide
    rw [show {Q : T | (ker toFaces).rel P Q} = {Q | S P = S Q} from Set.ext (toFaces_eq P)]
    exact infinite_class hi hj hij
  · ext Q
    refine (toFaces_eq _ Q).trans ?_
    rw [mix]
    exact eq_comm
  · have h := (ker toFaces).proj.map_op t (![corner 0, corner 1] : Fin 2 → T)
    have e : (fun i : Fin 2 => (ker toFaces).proj ((![corner 0, corner 1] : Fin 2 → T) i)) =
        ![(ker toFaces).proj (corner 0), (ker toFaces).proj (corner 1)] :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [← e]
    refine h.symm.trans (((ker toFaces).proj_eq _ _).mpr ((toFaces_eq _ _).mpr ?_))
    rw [hP]
    exact mix t

end Arche.Developments.WhatOneMayForget.Claim7
