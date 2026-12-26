import Arche.Lessons.PGroups.ExtraspecialModels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Exponent

/-!
# The two extraspecial groups of each order are told apart by the solutions of `x^p = 1`
-/

namespace Arche.Lessons.PGroups.ExtraspecialModelsDistinct

open Subgroup CentralProducts ExtraspecialTools SymplecticFamilies ExtraspecialStandardPairs
open ExtraspecialDecomposition ExtraspecialModels
open scoped commutatorElement

universe u

section

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] (h : IsExtraspecial p G) {z : G}
  (hz : zpowers z = center G)
include h hz

/-- The number of solutions of `x^p = 1` is `p` times the number of zeros of `q`. -/
theorem card_solutions {q : V h → ZMod p} (hq : ∀ x, x ^ p = z ^ (q (bar h x)).val) :
    Nat.card {g : G // g ^ p = 1} = p * Nat.card {v : V h // q v = 0} := by
  have e : {g : G | g ^ p = 1} =
      QuotientGroup.mk ⁻¹' {a : G ⧸ center G | q (Additive.ofMul a : V h) = 0} := by
    ext g
    change g ^ p = 1 ↔ q (bar h g) = 0
    rw [hq]
    refine ⟨fun e => pw_inj (orderOf_z h hz) ?_, fun e => by rw [e, ZMod.val_zero, pow_zero]⟩
    rw [e, ZMod.val_zero, pow_zero]
  have c := QuotientGroup.card_preimage_mk (center G)
    {a : G ⧸ center G | q (Additive.ofMul a : V h) = 0}
  rw [← e, h.card] at c
  exact c

end

/-! ### `p = 2` -/

section Two

/-- The sign `(-1)^a`. -/
def χ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem χ_add : ∀ a b, χ (a + b) = χ a * χ b := by decide

variable {G : Type u} [Group G] (h : IsExtraspecial 2 G) {z : G} (hz : zpowers z = center G)
include h hz

/-- For `p = 2`: `q(u + v) = q(u) + q(v) + f(u, v)`. -/
theorem q_add {q : V h → ZMod 2} (hq : ∀ x, x ^ 2 = z ^ (q (bar h x)).val)
    {f : LinearMap.BilinForm (ZMod 2) (V h)} (hf : ∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val)
    (u v : V h) : q (u + v) = q u + q v + f u v := by
  have zp := z_pow h hz
  obtain ⟨x, rfl⟩ := bar_surj h u
  obtain ⟨y, rfl⟩ := bar_surj h v
  refine pw_inj (orderOf_z h hz) ?_
  rw [← bar_mul, ← hq, ClassTwoCommutators.product_pow (le h), pw_add zp, pw_add zp, ← hq, ← hq,
    ← hf, ← commutatorElement_inv x y]
  have : ⁅x, y⁆⁻¹ = ⁅x, y⁆ := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← sq, hf, ← pow_mul, mul_comm, pow_mul, zp, one_pow]
  rw [this]; simp

/-- An extraspecial 2-group with a standard family of `n` pairs, `s` of them special, has
`4^n + (-1)^s 2^n` elements with `x² = 1`. -/
theorem count_two {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → G} {k : ι → Bool}
    (S : IsStd 2 z x y k) (hG : Nat.card G = 2 ^ (1 + 2 * Fintype.card ι)) :
    (Nat.card {g : G // g ^ 2 = 1} : ℤ) = 4 ^ Fintype.card ι +
      (-1) ^ (Finset.univ.filter fun i => k i = true).card * 2 ^ Fintype.card ι := by
  classical
  have := Fintype.ofFinite (V h)
  obtain ⟨f, hf⟩ := exists_form h hz
  obtain ⟨q, hq⟩ := exists_power h hz
  have add := q_add h hz hq hf
  have val := values h hz S.fam hf
  have q0 : q 0 = 0 := by
    have := add 0 0
    rw [map_zero, add_zero, add_zero] at this
    exact left_eq_add.1 this
  have qs (a : ZMod 2) (v : V h) : q (a • v) = a * q v := by
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl
    · rw [zero_smul, q0, zero_mul]
    · rw [one_smul, one_mul]
  have qx (i : ι) : q (bar h (x i)) = 1 := by
    refine pw_inj (orderOf_z h hz) ?_
    rw [← hq, (S.std i).fst]; rfl
  have qy (i : ι) : q (bar h (y i)) = if k i = true then 1 else 0 := by
    refine pw_inj (orderOf_z h hz) ?_
    rw [← hq, (S.std i).snd]
    cases k i <;> rfl
  -- the vector with the coordinates `c`
  let w (i : ι) (t : ZMod 2 × ZMod 2) : V h := t.1 • bar h (x i) + t.2 • bar h (y i)
  have qw (i : ι) (t : ZMod 2 × ZMod 2) :
      q (w i t) = t.1 + t.2 * (if k i = true then 1 else 0) + t.1 * t.2 := by
    have fv : f (t.1 • bar h (x i)) (t.2 • bar h (y i)) = t.1 * t.2 := by
      rw [map_smul, map_smul, LinearMap.smul_apply, (val i i).1]; simp [mul_comm]
    rw [add, qs, qs, qx, qy, fv, mul_one]
  have orth {i j : ι} (ne : i ≠ j) (s t : ZMod 2 × ZMod 2) : f (w i s) (w j t) = 0 := by
    simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, (val i j).1,
      (val i j).2.1, (val i j).2.2.1, (val i j).2.2.2, ite_eq_right ne]
    simp
  have sum (c : ι → ZMod 2 × ZMod 2) (s : Finset ι) :
      χ (q (∑ i ∈ s, w i (c i))) = ∏ i ∈ s, χ (q (w i (c i))) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, q0]; rfl
    | insert i s hi ih =>
      have : f (w i (c i)) (∑ j ∈ s, w j (c j)) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j hj => orth (by rintro rfl; exact hi hj) _ _
      rw [Finset.sum_insert hi, Finset.prod_insert hi, add, this, add_zero, χ_add, ih]
  -- every vector has unique coordinates
  have cV : Fintype.card (V h) = 4 ^ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      finrank_V h hG, pow_mul]
    rfl
  have onto : Function.Surjective fun c : ι → ZMod 2 × ZMod 2 => ∑ i, w i (c i) := by
    intro v
    have span : Submodule.span (ZMod 2) (Set.range (Sum.elim (fun i => bar h (x i))
        fun i => bar h (y i))) = ⊤ := by
      refine (independent h hz S.fam).span_eq_top_of_card_eq_finrank' ?_
      rw [finrank_V h hG, Fintype.card_sum, two_mul]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (span ▸ Submodule.mem_top (x := v))
    refine ⟨fun i => (c (.inl i), c (.inr i)), ?_⟩
    rw [← hc, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  have bij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨onto, by
    rw [cV, Fintype.card_fun]; rfl⟩
  -- the sum of the signs is a product
  have T : ∑ v : V h, χ (q v) =
      (-1) ^ (Finset.univ.filter fun i => k i = true).card * 2 ^ Fintype.card ι := by
    rw [← bij.sum_comp]
    simp only [sum]
    have e := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (ZMod 2 × ZMod 2)))
      fun i t => χ (q (w i t))
    rw [Fintype.piFinset_univ] at e
    rw [← e]
    have each (i : ι) : ∑ t : ZMod 2 × ZMod 2, χ (q (w i t)) = (if k i = true then -1 else 1) * 2 := by
      simp only [qw]
      cases k i <;> decide
    simp only [each]
    rw [Finset.prod_mul_distrib, Finset.prod_ite]
    simp
  have N : ∑ v : V h, χ (q v) = 2 * (Nat.card {v : V h // q v = 0} : ℤ) - 4 ^ Fintype.card ι := by
    have e (v : V h) : χ (q v) = 2 * (if q v = 0 then 1 else 0) - 1 := by
      unfold χ; split <;> norm_num
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      cV, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  rw [card_solutions h hz hq]
  push_cast
  linarith

omit h hz in
theorem card_involutions [Finite G] :
    Nat.card {g : G // orderOf g = 2} + 1 = Nat.card {g : G // g ^ 2 = 1} := by
  have e : {g : G | g ^ 2 = 1} = insert 1 {g : G | orderOf g = 2} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, orderOf_eq_prime_iff]
    constructor
    · exact fun H => (eq_or_ne g 1).imp id fun ne => ⟨H, ne⟩
    · rintro (rfl | H)
      exacts [one_pow 2, H.1]
  have := Set.ncard_insert_of_notMem (s := {g : G | orderOf g = 2}) (a := 1) (by simp)
  rw [← e] at this
  exact this.symm

end Two

/-! ### Odd `p` -/

section Odd

variable {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) {G : Type u} [Group G] (h : IsExtraspecial p G)
  {z : G} (hz : zpowers z = center G) {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → G}
  {k : ι → Bool} (S : IsStd p z x y k) (hG : Nat.card G = p ^ (1 + 2 * Fintype.card ι))
include odd h hz S

include hG in
/-- If all data are zero, the group has exponent `p`. -/
theorem exponent_plain (hk : ∀ i, k i = false) : Monoid.exponent G = p := by
  let π : G →* G := MonoidHom.mk' (· ^ p) (mul_pow_odd h odd)
  have d : datum p false = (0, 0) := by simp [datum, odd]
  have le : closure (Set.range x ∪ Set.range y) ≤ π.ker := by
    rw [closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := (S.std i).fst
      rw [hk, d, pow_zero] at this; exact this
    · have := (S.std i).snd
      rw [hk, d, pow_zero] at this; exact this
  rw [closure_eq_top h hz S.fam hG] at le
  rcases (Nat.dvd_prime hp.out).1
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => le (mem_top g)) with e | e
  · refine absurd ?_ (z_ne h hz)
    have := Monoid.pow_exponent_eq_one z
    rwa [e, pow_one] at this
  · exact e

omit [Nonempty ι] in
include hG in
/-- If a pair is special, the group has exponent `p²` and `p^(2n)` elements with `x^p = 1`. -/
theorem exponent_special {i : ι} (hk : k i = true) :
    Monoid.exponent G = p ^ 2 ∧ Nat.card {g : G // g ^ p = 1} = p ^ (2 * Fintype.card ι) := by
  have := h.finite
  let π : G →* G := MonoidHom.mk' (· ^ p) (mul_pow_odd h odd)
  have d : datum p true = (1, 0) := by simp [datum, odd]
  have xi : x i ^ p = z := by
    have := (S.std i).fst
    rwa [hk, d, pow_one] at this
  have ran : π.range = center G := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g, rfl⟩; exact ExtraspecialTools.pow_mem h g
    · rw [← hz, zpowers_le]; exact ⟨x i, xi⟩
  constructor
  · have dv : Monoid.exponent G ∣ p ^ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by
      obtain ⟨c, hc⟩ := mem_zpowers_iff.1 (hz ▸ ExtraspecialTools.pow_mem h g)
      rw [sq, pow_mul, ← hc, ← zpow_natCast, zpow_comm, zpow_natCast, z_pow h hz, one_zpow]
    obtain ⟨m, hm, e⟩ := (Nat.dvd_prime_pow hp.out).1 dv
    have m2 : m = 2 := by
      by_contra ne
      have : Monoid.exponent G ∣ p := by
        rw [e]; exact (pow_dvd_pow p (by omega : m ≤ 1)).trans (pow_one p).dvd
      exact z_ne h hz (xi.symm.trans (Monoid.exponent_dvd_iff_forall_pow_eq_one.1 this (x i)))
    rw [e, m2]
  · have c := card_mul_index π.ker
    rw [index_ker, ran, h.card, hG, pow_add, pow_one, mul_comm] at c
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos c

end Odd

/-- `grp.pgroups.extraspecial-classification.proof-distinct-by-counting-solutions-of-x-to-the-p`, which
proves `grp.pgroups.extraspecial-models-distinct`. As in `ExtraspecialModels`, `false` stands for `D₄`
or `H_p` and `true` for `Q₈` or the modular group of order `p³`. -/
theorem distinct_by_counting {n : ℕ} (hn : 1 ≤ n) :
    (∀ (P P' : Type) [Group P] [Group P'], IsIterated Two (List.replicate n false) P →
      IsIterated Two (List.replicate (n - 1) false ++ [true]) P' →
        Nat.card {g : P // orderOf g = 2} = 2 ^ (2 * n) + 2 ^ n - 1 ∧
        Nat.card {g : P' // orderOf g = 2} = 2 ^ (2 * n) - 2 ^ n - 1 ∧ ¬ Nonempty (P ≃* P')) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (P P' : Type) [Group P] [Group P'],
      IsIterated (Odds p) (List.replicate n false) P →
      IsIterated (Odds p) (List.replicate (n - 1) false ++ [true]) P' →
        Monoid.exponent P = p ∧ Monoid.exponent P' = p ^ 2 ∧
        Nat.card {g : P' // g ^ p = 1} = p ^ (2 * n) ∧ ¬ Nonempty (P ≃* P') := by
  have len : (List.replicate n false).reverse.length = n := by simp
  have len' : (List.replicate (n - 1) false ++ [true]).reverse.length = n := by simp; omega
  have ne : Nonempty (Fin (List.replicate n false).reverse.length) := ⟨⟨0, by omega⟩⟩
  have ne' : Nonempty (Fin (List.replicate (n - 1) false ++ [true]).reverse.length) :=
    ⟨⟨0, by omega⟩⟩
  constructor
  · intro P P' _ _ g g'
    obtain ⟨e, c, s⟩ := exists_glued model_two g
    obtain ⟨e', c', s'⟩ := exists_glued model_two g'
    obtain ⟨z, hz⟩ := exists_z e
    obtain ⟨z', hz'⟩ := exists_z e'
    obtain ⟨x, y, S⟩ := s z hz
    obtain ⟨x', y', S'⟩ := s' z' hz'
    have N := count_two e hz S (by rw [c, Fintype.card_fin])
    have N' := count_two e' hz' S' (by rw [c', Fintype.card_fin])
    rw [card_special, Fintype.card_fin, len, List.count_reverse] at N
    rw [card_special, Fintype.card_fin, len', List.count_reverse] at N'
    have := e.finite
    have := e'.finite
    rw [← card_involutions] at N N'
    have four : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    simp only [List.count_replicate, List.count_append, four] at N N'
    norm_num at N N'
    have two : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    have big : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have a : Nat.card {g : P // orderOf g = 2} = 2 ^ (2 * n) + 2 ^ n - 1 := by
      have : Nat.card {g : P // orderOf g = 2} + 1 = 2 ^ n * 2 ^ n + 2 ^ n := by exact_mod_cast N
      rw [two]; omega
    have b : Nat.card {g : P' // orderOf g = 2} = 2 ^ (2 * n) - 2 ^ n - 1 := by
      have : Nat.card {g : P' // orderOf g = 2} + 1 + 2 ^ n = 2 ^ n * 2 ^ n := by
        have : (Nat.card {g : P' // orderOf g = 2} : ℤ) + 1 + 2 ^ n = 2 ^ n * 2 ^ n := by linarith
        exact_mod_cast this
      rw [two]; omega
    refine ⟨a, b, fun ⟨φ⟩ => ?_⟩
    have : Nat.card {g : P // orderOf g = 2} = Nat.card {g : P' // orderOf g = 2} :=
      Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => by simp)
    rw [a, b] at this
    omega
  · intro p _ odd P P' _ _ g g'
    obtain ⟨e, c, s⟩ := exists_glued (model_odd p odd) g
    obtain ⟨e', c', s'⟩ := exists_glued (model_odd p odd) g'
    obtain ⟨z, hz⟩ := exists_z e
    obtain ⟨z', hz'⟩ := exists_z e'
    obtain ⟨x, y, S⟩ := s z hz
    obtain ⟨x', y', S'⟩ := s' z' hz'
    have a := exponent_plain odd e hz S (by rw [c, Fintype.card_fin]) fun i => by
      have := List.get_mem (List.replicate n false).reverse i
      rw [List.mem_reverse] at this
      exact List.eq_of_mem_replicate this
    obtain ⟨i, hi⟩ := List.mem_iff_get.1
      (show true ∈ (List.replicate (n - 1) false ++ [true]).reverse by simp)
    obtain ⟨b1, b2⟩ := exponent_special odd e' hz' S' (by rw [c', Fintype.card_fin]) hi
    rw [Fintype.card_fin, len'] at b2
    refine ⟨a, b1, b2, fun ⟨φ⟩ => ?_⟩
    have := Monoid.exponent_eq_of_mulEquiv φ
    rw [a, b1] at this
    have := (Fact.out : p.Prime).two_le
    nlinarith

end Arche.Lessons.PGroups.ExtraspecialModelsDistinct
