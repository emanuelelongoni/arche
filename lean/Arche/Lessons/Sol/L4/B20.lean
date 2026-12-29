import Mathlib
import Arche.Lessons.SmallSimple.OneSixtyEight
import Arche.Lessons.Zoo.CubeRotations
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines

/-! Solutions of the exercises on exceptional isomorphisms. -/

set_option linter.all false

namespace Arche.Lessons.Sol.L4.B20

open Matrix Matrix.SpecialLinearGroup OnePoint Subgroup
open scoped MatrixGroups LinearAlgebra.Projectivization
open Arche.Lessons.CertFour.LinIwasawa.Line
open Arche.Lessons.CertFour.LinIwasawa.SmallFields
open Arche.Lessons.Astra.LinearPslSimple1
open Matrix.ProjGenLinGroup (mk)

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### Two by two matrices of determinant one -/

section Two
variable {F : Type*} [Field F]

theorem center_iff (g : SL(2, F)) : g ∈ center SL(2, F) ↔ g.1 = 1 ∨ g.1 = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [Fintype.card_fin] at hr
    rcases sq_eq_one_iff.1 hr with rfl | rfl
    · left; rw [← h, map_one]
    · right; rw [← h, map_neg, map_one]
  · rintro (h | h)
    · exact ⟨1, by simp, by rw [h, map_one]⟩
    · exact ⟨-1, by simp, by rw [h, map_neg, map_one]⟩

theorem mk_one_iff (g : SL(2, F)) :
    (QuotientGroup.mk g : PSL(2, F)) = 1 ↔ g.1 = 1 ∨ g.1 = -1 := by
  rw [QuotientGroup.eq_one_iff, center_iff]

theorem cayley (g : SL(2, F)) : g.1 * g.1 = (g.1 0 0 + g.1 1 1) • g.1 - 1 := by
  have h : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination (-1 : F) * h
      | ring

theorem det_sub (g : SL(2, F)) (l : F) :
    (g.1 - l • 1).det = l ^ 2 - (g.1 0 0 + g.1 1 1) * l + 1 := by
  have h : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  simp [det_fin_two]
  linear_combination h

/-- The points of the projective line fixed by `g`. -/
def Fix (g : SL(2, F)) := {p : ℙ F (Fin 2 → F) // ∃ l : F, g.1 *ᵥ p.rep = l • p.rep}

theorem eigen_mk (g : SL(2, F)) (l : F) (v : Fin 2 → F) (hv : v ≠ 0) (h : g.1 *ᵥ v = l • v) :
    g.1 *ᵥ (Projectivization.mk F v hv).rep = l • (Projectivization.mk F v hv).rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← ha, Units.smul_def, mulVec_smul, h, smul_comm]

theorem root_of_eigen (g : SL(2, F)) (l : F) (v : Fin 2 → F) (hv : v ≠ 0)
    (h : g.1 *ᵥ v = l • v) : l ^ 2 - (g.1 0 0 + g.1 1 1) * l + 1 = 0 := by
  rw [← det_sub, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]⟩

/-- A matrix that is not scalar fixes as many points as its characteristic polynomial has roots. -/
theorem card_fix (g : SL(2, F)) (hg : ∀ r : F, g.1 ≠ r • 1) :
    Nat.card (Fix g) =
      Nat.card {l : F // l ^ 2 - (g.1 0 0 + g.1 1 1) * l + 1 = 0} := by
  classical
  let f : Fix g → {l : F // l ^ 2 - (g.1 0 0 + g.1 1 1) * l + 1 = 0} := fun p =>
    ⟨p.2.choose, root_of_eigen g _ p.1.rep p.1.rep_nonzero p.2.choose_spec⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro p q hpq
    have hl : p.2.choose = q.2.choose := congrArg Subtype.val hpq
    have hv := p.2.choose_spec
    have hw := q.2.choose_spec
    rw [← hl] at hw
    set l := p.2.choose
    set v := p.1.rep with hvdef
    set w := q.1.rep with hwdef
    have hv0 : v ≠ 0 := p.1.rep_nonzero
    have hw0 : w ≠ 0 := q.1.rep_nonzero
    let M : Matrix (Fin 2) (Fin 2) F := !![v 0, w 0; v 1, w 1]
    have hM : (g.1 - l • 1) * M = 0 := by
      have key : ∀ u : Fin 2 → F, g.1 *ᵥ u = l • u → (g.1 - l • 1) *ᵥ u = 0 := by
        intro u hu; rw [sub_mulVec, smul_mulVec, one_mulVec, hu, sub_self]
      ext i j
      fin_cases j
      · have := congrFun (key v hv) i
        simpa [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, M] using this
      · have := congrFun (key w hw) i
        simpa [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, M] using this
    have hdet : M.det = 0 := by
      by_contra h
      have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)
      have h0 : g.1 - l • 1 = 0 := hu.mul_left_eq_zero.1 hM
      exact hg l (sub_eq_zero.1 h0)
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have e0 : v 0 * c 0 + w 0 * c 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, M] using congrFun hc 0
    have e1 : v 1 * c 0 + w 1 * c 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, M] using congrFun hc 1
    have c1 : c 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero, add_zero] at e0 e1
      have c0 : c 0 ≠ 0 := by
        intro h0
        apply hc0; ext i; fin_cases i <;> assumption
      apply hv0; ext i; fin_cases i
      · exact (mul_eq_zero.1 e0).resolve_right c0
      · exact (mul_eq_zero.1 e1).resolve_right c0
    have hwv : (-(c 0) / c 1) • v = w := by
      ext i; fin_cases i
      · simp; field_simp; linear_combination -e0
      · simp; field_simp; linear_combination -e1
    apply Subtype.ext
    rw [← p.1.mk_rep, ← q.1.mk_rep, Projectivization.mk_eq_mk_iff']
    have c00 : -(c 0) / c 1 ≠ 0 := by
      intro h
      rw [h, zero_smul] at hwv
      exact hw0 hwv.symm
    refine ⟨(-(c 0) / c 1)⁻¹, ?_⟩
    change (-(c 0) / c 1)⁻¹ • w = v
    rw [← hwv, inv_smul_smul₀ c00]
  · rintro ⟨l, hl⟩
    rw [← det_sub, ← Matrix.exists_mulVec_eq_zero_iff] at hl
    obtain ⟨v, hv, h⟩ := hl
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    have he := eigen_mk g l v hv h
    refine ⟨⟨Projectivization.mk F v hv, l, he⟩, Subtype.ext ?_⟩
    have := (⟨Projectivization.mk F v hv, l, he⟩ : Fix g).2.choose_spec
    refine smul_left_injective F (Projectivization.mk F v hv).rep_nonzero ?_
    exact this.symm.trans he

theorem pow3 (g : SL(2, F)) :
    (g ^ 3).1 = ((g.1 0 0 + g.1 1 1) ^ 2 - 1) • g.1 - (g.1 0 0 + g.1 1 1) • 1 := by
  have h := cayley g
  set t := g.1 0 0 + g.1 1 1
  rw [Matrix.SpecialLinearGroup.coe_pow, pow_succ, pow_two, h, sub_mul, smul_mul_assoc, h,
    one_mul]
  module

theorem order_five (g : SL(2, F)) (ht : (g.1 0 0 + g.1 1 1) ^ 2 + (g.1 0 0 + g.1 1 1) - 1 = 0) :
    g.1 ^ 5 = 1 := by
  have h := cayley g
  obtain ⟨t, htd⟩ : ∃ t, t = g.1 0 0 + g.1 1 1 := ⟨_, rfl⟩
  rw [← htd] at ht h
  have h2 : g.1 ^ 2 = t • g.1 - 1 := by rw [pow_two, h]
  have h3 : g.1 ^ 3 = (t ^ 2 - 1) • g.1 - t • 1 := by
    rw [pow_succ, h2, sub_mul, smul_mul_assoc, h, one_mul]; module
  have h5 : g.1 ^ 5 = g.1 ^ 3 * g.1 ^ 2 := by rw [← pow_add]
  have a : t ^ 2 - 1 = -t := by linear_combination ht
  rw [h5, h3, h2, a]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  match_scalars
  all_goals first
    | linear_combination ht
    | linear_combination (-t) * ht
    | linear_combination t * ht
    | linear_combination (-1 : F) * ht

theorem not_scalar (g : SL(2, F)) (h : g ∉ center SL(2, F)) : ∀ r : F, g.1 ≠ r • 1 := by
  intro r hr
  apply h
  rw [center_iff]
  have hd := g.2
  rw [hr, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at hd
  rcases hd with rfl | rfl
  · left; rw [hr, one_smul]
  · right; rw [hr, neg_one_smul]

/-- A matrix that is not central and has `g ^ 3 = ±1` has trace `∓1`. -/
theorem trace_three (g : SL(2, F)) (hg : g ∉ center SL(2, F)) (e : F) (he : e ^ 2 = 1)
    (h3 : (g ^ 3).1 = e • 1) : g.1 0 0 + g.1 1 1 = -e := by
  have h := pow3 g
  rw [h3] at h
  set t := g.1 0 0 + g.1 1 1
  have h' : (t ^ 2 - 1) • g.1 = (t + e) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [add_smul, h]; module
  by_cases ht : t ^ 2 - 1 = 0
  · rw [ht, zero_smul] at h'
    have := congrFun (congrFun h'.symm 0) 0
    simp at this
    linear_combination this
  · refine absurd ?_ (not_scalar g hg ((t ^ 2 - 1)⁻¹ * (t + e)))
    rw [mul_smul, ← h', inv_smul_smul₀ ht]

theorem pow_of_order (g : SL(2, F)) (k : ℕ) (h : orderOf (QuotientGroup.mk g : PSL(2, F)) = k) :
    (g ^ k).1 = 1 ∨ (g ^ k).1 = -1 := by
  rw [← mk_one_iff, QuotientGroup.mk_pow, ← h, pow_orderOf_eq_one]

theorem not_central_of_order (g : SL(2, F)) (k : ℕ)
    (h : orderOf (QuotientGroup.mk g : PSL(2, F)) = k) (j : ℕ) (j0 : j ≠ 0) (jk : j < k) :
    g ^ j ∉ center SL(2, F) := by
  intro hc
  have : (QuotientGroup.mk g : PSL(2, F)) ^ j = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hc
  have := orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero j0) this
  omega

end Two

/-! ### Exercise 8 -/

section Four
variable {F : Type*} [Field F] [Fintype F]

theorem four_facts (hF : Fintype.card F = 4) :
    (2 : F) = 0 ∧ ∀ x : F, x ≠ 0 → x ^ 3 = 1 := by
  refine ⟨?_, fun x hx => ?_⟩
  · have h := FiniteField.cast_card_eq_zero F
    rw [hF] at h
    have : (2 : F) * 2 = 0 := by push_cast at h; linear_combination h
    exact mul_self_eq_zero.1 this
  · have := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [hF] at this

theorem four_two (hF : Fintype.card F = 4) (g : SL(2, F))
    (h : orderOf (QuotientGroup.mk g : PSL(2, F)) = 2) : Nat.card (Fix g) = 1 := by
  obtain ⟨c2, -⟩ := four_facts hF
  have neg : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
    have : (-1 : F) = 1 := by linear_combination -c2
    rw [show (-1 : Matrix (Fin 2) (Fin 2) F) = (-1 : F) • 1 by simp, this, one_smul]
  have nc : g ∉ center SL(2, F) := by
    simpa using not_central_of_order g 2 h 1 one_ne_zero (by norm_num)
  have hg2 : g.1 * g.1 = 1 := by
    have := pow_of_order g 2 h
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_two, neg, or_self] at this
    exact this
  have t0 : g.1 0 0 + g.1 1 1 = 0 := by
    have c := cayley g
    rw [hg2, eq_sub_iff_add_eq] at c
    have z : (1 : Matrix (Fin 2) (Fin 2) F) + 1 = 0 := by
      rw [one_add_one_eq_two, show (2 : Matrix (Fin 2) (Fin 2) F) = (2 : F) • 1 by
        rw [two_smul, one_add_one_eq_two], c2, zero_smul]
    rw [z] at c
    refine (smul_eq_zero.1 c.symm).resolve_right fun h0 => ?_
    have := g.2
    rw [h0, det_zero] at this
    exact zero_ne_one this
  rw [card_fix g (not_scalar g nc), t0]
  have : {l : F | l ^ 2 - 0 * l + 1 = 0} = {1} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, zero_mul, sub_zero]
    constructor
    · intro hl
      have : (l - 1) ^ 2 = 0 := by linear_combination hl - l * c2
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    · rintro rfl; linear_combination c2
  change Nat.card ({l : F | l ^ 2 - 0 * l + 1 = 0}) = 1
  rw [this]; simp

theorem four_three (hF : Fintype.card F = 4) (g : SL(2, F))
    (h : orderOf (QuotientGroup.mk g : PSL(2, F)) = 3) : Nat.card (Fix g) = 2 := by
  classical
  obtain ⟨c2, c3⟩ := four_facts hF
  have neg1 : (-1 : F) = 1 := by linear_combination -c2
  have nc : g ∉ center SL(2, F) := by
    simpa using not_central_of_order g 3 h 1 one_ne_zero (by norm_num)
  have h3 : (g ^ 3).1 = (1 : F) • 1 := by
    rcases pow_of_order g 3 h with e | e
    · rw [e, one_smul]
    · rw [e, one_smul, show (-1 : Matrix (Fin 2) (Fin 2) F) = (-1 : F) • 1 by simp, neg1,
        one_smul]
  have t1 := trace_three g nc 1 (one_pow 2) h3
  rw [neg1] at t1
  rw [card_fix g (not_scalar g nc), t1]
  have : {l : F | l ^ 2 - 1 * l + 1 = 0} = ({0, 1} : Set F)ᶜ := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, one_mul]
    constructor
    · intro hl
      constructor
      · rintro rfl; apply one_ne_zero (α := F); linear_combination hl
      · rintro rfl; apply one_ne_zero (α := F); linear_combination hl
    · rintro ⟨l0, l1⟩
      have : (l - 1) * (l ^ 2 + l + 1) = 0 := by linear_combination c3 l l0
      have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 l1)
      linear_combination this - l * c2
  change Nat.card ({l : F | l ^ 2 - 1 * l + 1 = 0}) = 2
  rw [this, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair zero_ne_one,
    Nat.card_eq_fintype_card, hF]

theorem four_five (hF : Fintype.card F = 4) (g : SL(2, F))
    (h : orderOf (QuotientGroup.mk g : PSL(2, F)) = 5) : Nat.card (Fix g) = 0 := by
  obtain ⟨c2, c3⟩ := four_facts hF
  have neg1 : (-1 : F) = 1 := by linear_combination -c2
  have neg : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [show (-1 : Matrix (Fin 2) (Fin 2) F) = (-1 : F) • 1 by simp, neg1, one_smul]
  have nc : g ∉ center SL(2, F) := by
    simpa using not_central_of_order g 5 h 1 one_ne_zero (by norm_num)
  have h5 : g.1 ^ 5 = 1 := by
    have := pow_of_order g 5 h
    rwa [Matrix.SpecialLinearGroup.coe_pow, neg, or_self] at this
  rw [card_fix g (not_scalar g nc)]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨l, hl⟩ => ?_⟩
  have l0 : l ≠ 0 := by
    rintro rfl; apply one_ne_zero (α := F); linear_combination hl
  have hl' := hl
  rw [← det_sub, ← Matrix.exists_mulVec_eq_zero_iff] at hl'
  obtain ⟨v, hv, hgv⟩ := hl'
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hgv
  have pw : ∀ n, (g.1 ^ n) *ᵥ v = l ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hgv, mulVec_smul, ih, smul_smul, pow_succ']
  have l5 : l ^ 5 = 1 := by
    apply smul_left_injective F hv
    change l ^ 5 • v = (1 : F) • v
    rw [← pw, h5, one_mulVec, one_smul]
  have l3 := c3 l l0
  have l2 : l ^ 2 = 1 := by linear_combination l5 - l ^ 2 * l3
  have l1 : l = 1 := by linear_combination l3 - l * l2
  have t0 : g.1 0 0 + g.1 1 1 = 0 := by
    rw [l1] at hl
    linear_combination -hl + c2
  have gg : g.1 * g.1 = 1 := by
    rw [cayley g, t0, zero_smul, zero_sub, neg]
  refine not_central_of_order g 5 h 2 two_ne_zero (by norm_num) ?_
  rw [center_iff, Matrix.SpecialLinearGroup.coe_pow, pow_two]
  exact Or.inl gg

end Four

theorem five_table (g : SL(2, ZMod 5)) :
    (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 2 → Nat.card (Fix g) = 2) ∧
    (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 3 → Nat.card (Fix g) = 0) ∧
    (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 5 → Nat.card (Fix g) = 1) ∧
    (g ∉ center SL(2, ZMod 5) → Nat.card (Fix g) ≤ 2) := by
  have count : ∀ g : SL(2, ZMod 5), g ∉ center SL(2, ZMod 5) →
      ∀ t, g.1 0 0 + g.1 1 1 = t →
      Nat.card (Fix g) = Fintype.card {l : ZMod 5 // l ^ 2 - t * l + 1 = 0} := by
    intro g nc t ht
    rw [card_fix g (not_scalar g nc), ht, Nat.card_eq_fintype_card]
  have neg : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = (-1 : ZMod 5) • 1 := by simp
  have two : ∀ g : SL(2, ZMod 5), g ∉ center SL(2, ZMod 5) → (g ^ 2) ∈ center SL(2, ZMod 5) →
      g.1 0 0 + g.1 1 1 = 0 := by
    intro g nc h2
    rw [center_iff, Matrix.SpecialLinearGroup.coe_pow, pow_two, cayley g] at h2
    set t := g.1 0 0 + g.1 1 1
    rcases h2 with h2 | h2
    · rw [sub_eq_iff_eq_add] at h2
      by_cases t0 : t = 0
      · exact t0
      · refine absurd ?_ (not_scalar g nc (t⁻¹ * 2))
        rw [mul_smul, two_smul, ← h2, inv_smul_smul₀ t0]
    · rw [sub_eq_iff_eq_add, neg_add_cancel] at h2
      refine (smul_eq_zero.1 h2).resolve_right fun h0 => ?_
      have := g.2
      rw [h0, det_zero] at this
      exact zero_ne_one this
  have three : ∀ g : SL(2, ZMod 5), g ∉ center SL(2, ZMod 5) → (g ^ 3) ∈ center SL(2, ZMod 5) →
      g.1 0 0 + g.1 1 1 = 1 ∨ g.1 0 0 + g.1 1 1 = -1 := by
    intro g nc h3
    rw [center_iff] at h3
    rcases h3 with h3 | h3
    · exact Or.inr (trace_three g nc 1 (one_pow 2) (by rw [h3, one_smul]))
    · left
      have := trace_three g nc (-1) (by ring) (by rw [h3, neg])
      rwa [neg_neg] at this
  have nc_of : ∀ k, 1 < k → orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = k →
      g ∉ center SL(2, ZMod 5) := fun k hk h => by
    simpa using not_central_of_order g k h 1 one_ne_zero hk
  have cen_of : ∀ k, orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = k →
      g ^ k ∈ center SL(2, ZMod 5) := fun k h => by
    rw [center_iff]; exact pow_of_order g k h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun nc => ?_⟩
  · have nc := nc_of 2 (by norm_num) h
    rw [count g nc 0 (two g nc (cen_of 2 h))]; decide
  · have nc := nc_of 3 (by norm_num) h
    rcases three g nc (cen_of 3 h) with t | t <;> rw [count g nc _ t] <;> decide
  · have nc := nc_of 5 (by norm_num) h
    have cases : ∀ t : ZMod 5, t = 0 ∨ (t = 1 ∨ t = -1) ∨ (t = 2 ∨ t = -2) := by decide
    rcases cases (g.1 0 0 + g.1 1 1) with t0 | t1 | t2
    · refine absurd ?_ (not_central_of_order g 5 h 2 two_ne_zero (by norm_num))
      rw [center_iff, Matrix.SpecialLinearGroup.coe_pow, pow_two, cayley g, t0, zero_smul,
        zero_sub]
      exact Or.inr rfl
    · refine absurd ?_ (not_central_of_order g 5 h 3 three_ne_zero (by norm_num))
      rw [center_iff, pow3]
      have t2 : (g.1 0 0 + g.1 1 1) ^ 2 - 1 = 0 := by rcases t1 with t | t <;> rw [t] <;> ring
      rw [t2, zero_smul, zero_sub]
      rcases t1 with t | t <;> rw [t]
      · right; rw [one_smul]
      · left; rw [neg_one_smul, neg_neg]
    · rcases t2 with t | t <;> rw [count g nc _ t] <;> decide
  · rw [count g nc _ rfl]
    have : ∀ t : ZMod 5, Fintype.card {l : ZMod 5 // l ^ 2 - t * l + 1 = 0} ≤ 2 := by decide
    exact this _

/-- `x.grp.linear.exceptional-isomorphisms.08.solution`: how many points of the projective line an
element of order `2`, `3`, `5` of `PSL₂` fixes, over the fields with four and with five elements.
`Fix g` consists of the points of the line fixed by a matrix `g` representing the element. -/
theorem ex08 :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 4 →
      Nat.card (ℙ F (Fin 2 → F)) = 5 ∧
      (moeb F).range = alternatingGroup (OnePoint F) ∧ Function.Injective (moeb F) ∧
      Function.Bijective (π F) ∧
      ∀ g : SL(2, F),
        (orderOf (QuotientGroup.mk g : PSL(2, F)) = 2 → Nat.card (Fix g) = 1) ∧
        (orderOf (QuotientGroup.mk g : PSL(2, F)) = 3 → Nat.card (Fix g) = 2) ∧
        (orderOf (QuotientGroup.mk g : PSL(2, F)) = 5 → Nat.card (Fix g) = 0)) ∧
    Nat.card (ℙ (ZMod 5) (Fin 2 → ZMod 5)) = 6 ∧
    (∀ g : SL(2, ZMod 5),
      (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 2 → Nat.card (Fix g) = 2) ∧
      (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 3 → Nat.card (Fix g) = 0) ∧
      (orderOf (QuotientGroup.mk g : PSL(2, ZMod 5)) = 5 → Nat.card (Fix g) = 1) ∧
      (g ∉ center SL(2, ZMod 5) → Nat.card (Fix g) ≤ 2)) := by
  have line : ∀ (F : Type) [Field F] [Fintype F], Nat.card (ℙ F (Fin 2 → F)) = Fintype.card F + 1 := by
    intro F _ _
    rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (by simp), Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, five_table⟩
  · intro F _ _ _ hF
    have h4 := (faithfulActionAndOrder F).2.2.1 (by rw [Nat.card_eq_fintype_card, hF])
    refine ⟨by rw [line, hF], h4.2.1, h4.1, h4.2.2.2.2, fun g => ⟨?_, ?_, ?_⟩⟩
    · exact four_two hF g
    · exact four_three hF g
    · exact four_five hF g
  · rw [line, ZMod.card]

/-! ### Exercise 9 -/

theorem sl_inv : Nat.card {g : SL(2, ZMod 5) // orderOf g = 2} = 1 := by
  have neg : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ≠ 1 := by decide
  have key : ∀ g : SL(2, ZMod 5), orderOf g = 2 ↔ g = -1 := by
    intro g
    rw [orderOf_eq_prime_iff]
    constructor
    · rintro ⟨h2, h1⟩
      have gg : g.1 * g.1 = 1 := by
        have := congrArg Subtype.val h2
        rwa [Matrix.SpecialLinearGroup.coe_pow, pow_two] at this
      have c := cayley g
      rw [gg, eq_sub_iff_add_eq] at c
      set t := g.1 0 0 + g.1 1 1 with ht
      have t0 : t ≠ 0 := by
        intro t0
        rw [t0, zero_smul] at c
        have h := congrFun (congrFun c 0) 0
        revert h; simp; decide
      have sc : g.1 = (t⁻¹ * 2) • 1 := by
        rw [mul_smul, two_smul, c, inv_smul_smul₀ t0]
      have : g ∈ center SL(2, ZMod 5) := by
        by_contra nc
        exact not_scalar g nc _ sc
      rcases (center_iff g).1 this with e | e
      · exact absurd (Subtype.ext e) h1
      · exact Subtype.ext e
    · rintro rfl
      refine ⟨by rw [neg_one_sq], fun h => neg ?_⟩
      exact congrArg Subtype.val h
  rw [Nat.card_congr (Equiv.subtypeEquivRight key)]
  simp

theorem perm_inv (n : ℕ) (g : Equiv.Perm (Fin n)) : orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 :=
  orderOf_eq_prime_iff

theorem s5_inv : Nat.card {g : Equiv.Perm (Fin 5) // orderOf g = 2} = 25 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (perm_inv 5)), Nat.card_eq_fintype_card]
  decide +kernel

theorem a5_inv :
    Nat.card {g : alternatingGroup (Fin 5) × Multiplicative (ZMod 2) // orderOf g = 2} = 31 := by
  have key : ∀ g : alternatingGroup (Fin 5) × Multiplicative (ZMod 2),
      orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g => orderOf_eq_prime_iff
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
  decide +kernel

theorem card_inv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {g : G // orderOf g = 2} = Nat.card {g : H // orderOf g = 2} :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g => by
    change orderOf g = 2 ↔ orderOf (e g) = 2
    rw [MulEquiv.orderOf_eq])

theorem s5_center : center (Equiv.Perm (Fin 5)) = ⊥ := by
  have : ∀ g : Equiv.Perm (Fin 5), (∀ h : Equiv.Perm (Fin 5), h * g = g * h) → g = 1 := by
    decide +kernel
  rw [eq_bot_iff]
  intro g hg
  exact this g (Subgroup.mem_center_iff.1 hg)

/-- `x.grp.linear.exceptional-isomorphisms.09.solution`: no two of `SL₂(F₅)`, `S₅`, `A₅ × C₂`,
each of order `120`, are isomorphic; with the centres and the numbers of elements of order two. -/
theorem ex09 :
    (Nat.card SL(2, ZMod 5) = 120 ∧ Nat.card (Equiv.Perm (Fin 5)) = 120 ∧
      Nat.card (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) = 120) ∧
    center (Equiv.Perm (Fin 5)) = ⊥ ∧
    (∀ g : SL(2, ZMod 5), g ∈ center SL(2, ZMod 5) ↔ g = 1 ∨ g = -1) ∧
    ((1, Multiplicative.ofAdd 1) : alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ∈
      center (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ∧
    ((1, Multiplicative.ofAdd 1) : alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ≠ 1 ∧
    Nat.card {g : SL(2, ZMod 5) // orderOf g = 2} = 1 ∧
    Nat.card {g : alternatingGroup (Fin 5) × Multiplicative (ZMod 2) // orderOf g = 2} = 31 ∧
    Nat.card {g : Equiv.Perm (Fin 5) // orderOf g = 2} = 25 ∧
    IsEmpty (SL(2, ZMod 5) ≃* Equiv.Perm (Fin 5)) ∧
    IsEmpty (SL(2, ZMod 5) ≃* alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ∧
    IsEmpty (Equiv.Perm (Fin 5) ≃* alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, s5_center, ?_, ?_, ?_,
    sl_inv, a5_inv, s5_inv, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_perm, Nat.card_fin]; rfl
  · rw [Nat.card_prod, nat_card_alternatingGroup, Nat.card_fin]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  · intro g
    rw [center_iff]
    refine or_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
      ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  · rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (by simp) (mul_comm _ _)
  · intro h
    have := congrArg Prod.snd h
    revert this; decide
  · have := card_inv e
    rw [sl_inv, s5_inv] at this; omega
  · have := card_inv e
    rw [sl_inv, a5_inv] at this; omega
  · have := card_inv e
    rw [s5_inv, a5_inv] at this; omega

/-! ### Exercise 5 -/

def c8 : Equiv.Perm (Fin 8) := finRotate 8

def tr (k : Fin 8) : Equiv.Perm (Fin 8) :=
  Function.Involutive.toPerm (fun x => Fin.ofNat 8 (Nat.xor x.val k.val))
    (by revert k; unfold Function.Involutive; decide)

def E8 : Subgroup (Equiv.Perm (Fin 8)) := closure {tr 1, tr 2, tr 4}

theorem tr_mem (k : Fin 8) : tr k ∈ E8 := by
  have a : tr 1 ∈ E8 := subset_closure (Or.inl rfl)
  have b : tr 2 ∈ E8 := subset_closure (Or.inr (Or.inl rfl))
  have c : tr 4 ∈ E8 := subset_closure (Or.inr (Or.inr rfl))
  have h : tr 0 = 1 ∧ tr 3 = tr 1 * tr 2 ∧ tr 5 = tr 1 * tr 4 ∧ tr 6 = tr 2 * tr 4 ∧
      tr 7 = tr 1 * tr 2 * tr 4 := by decide
  fin_cases k
  · change tr 0 ∈ E8; rw [h.1]; exact one_mem _
  · exact a
  · exact b
  · change tr 3 ∈ E8; rw [h.2.1]; exact mul_mem a b
  · exact c
  · change tr 5 ∈ E8; rw [h.2.2.1]; exact mul_mem a c
  · change tr 6 ∈ E8; rw [h.2.2.2.1]; exact mul_mem b c
  · change tr 7 ∈ E8; rw [h.2.2.2.2]; exact mul_mem (mul_mem a b) c

theorem E8_eq : (E8 : Set (Equiv.Perm (Fin 8))) = Set.range tr := by
  have mul : ∀ a b : Fin 8, ∃ c, tr c = tr a * tr b := by decide
  have inv : ∀ a : Fin 8, ∃ c, tr c = (tr a)⁻¹ := by decide
  apply Set.Subset.antisymm
  · intro g hg
    refine closure_induction (p := fun g _ => g ∈ Set.range tr) ?_ ?_ ?_ ?_ hg
    · rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · exact ⟨0, by decide⟩
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact mul a b
    · rintro _ _ ⟨a, rfl⟩
      exact inv a
  · rintro _ ⟨k, rfl⟩
    exact tr_mem k

/-- A simple group of order `168` acts faithfully and transitively on its eight Sylow
`7`-subgroups. -/
theorem steps_two_three (G : Type) [Group G] [IsSimpleGroup G] (h : Nat.card G = 168) :
    Nat.card (Sylow 7 G) = 8 ∧ MulAction.IsPretransitive G (Sylow 7 G) ∧
      Function.Injective (MulAction.toPermHom G (Sylow 7 G)) := by
  have : Finite G := (Nat.card_pos_iff.1 (by omega)).2
  have eight : Nat.card (Sylow 7 G) = 8 := by
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    have mod : Nat.card (Sylow 7 G) % 7 = 1 := by
      have := card_sylow_modEq_one 7 G
      simpa [Nat.ModEq] using this
    have hP : Nat.card P = 7 := by
      rw [P.card_eq_multiplicity, h]
      have : (168 : ℕ).factorization 7 = 1 := by
        rw [show (168 : ℕ) = 7 ^ 1 * 24 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by norm_num : Nat.Prime 7),
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 24)]
        rfl
      rw [this, pow_one]
    have idx : (P : Subgroup G).index = 24 := by
      have := (P : Subgroup G).card_mul_index
      rw [show Nat.card (P : Subgroup G) = 7 from hP, h] at this
      omega
    have dv : Nat.card (Sylow 7 G) ∣ 24 := idx ▸ P.card_dvd_index
    have ne1 : Nat.card (Sylow 7 G) ≠ 1 := by
      intro h1
      have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.1 h1).1
      have nP : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
      rcases nP.eq_bot_or_eq_top with e | e
      · have : Nat.card (P : Subgroup G) = 1 := by rw [e]; simp
        rw [show Nat.card (P : Subgroup G) = 7 from hP] at this; omega
      · have : Nat.card (P : Subgroup G) = 168 := by rw [e, card_top, h]
        rw [show Nat.card (P : Subgroup G) = 7 from hP] at this; omega
    have le : Nat.card (Sylow 7 G) ≤ 24 := Nat.le_of_dvd (by norm_num) dv
    have d : ∀ n ≤ 24, n ∣ 24 → n % 7 = 1 → n ≠ 1 → n = 8 := by decide
    exact d _ le dv mod ne1
  refine ⟨eight, inferInstance, ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (MonoidHom.normal_ker (MulAction.toPermHom G (Sylow 7 G))).eq_bot_or_eq_top.resolve_right
    fun e => ?_
  have triv : ∀ (g : G) (P : Sylow 7 G), g • P = P := by
    intro g P
    have : g ∈ (MulAction.toPermHom G (Sylow 7 G)).ker := by rw [e]; exact mem_top _
    rw [MonoidHom.mem_ker] at this
    exact congrFun (congrArg DFunLike.coe this) P
  have : Subsingleton (Sylow 7 G) := ⟨fun P Q => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    rw [← hg, triv]⟩
  have : Nat.card (Sylow 7 G) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
  omega

/-- `x.grp.linear.exceptional-isomorphisms.05.solution`: the fourth step is the false one. Two
transitive subgroups of `S₈` of order `8` that are neither isomorphic nor conjugate; steps two,
three and five hold, and so does the claim itself. -/
theorem ex05 :
    (∃ C E : Subgroup (Equiv.Perm (Fin 8)),
      C = zpowers c8 ∧ E = closure {tr 1, tr 2, tr 4} ∧
      MulAction.IsPretransitive C (Fin 8) ∧ MulAction.IsPretransitive E (Fin 8) ∧
      Nat.card C = 8 ∧ Nat.card E = 8 ∧ (∃ g : C, orderOf g = 8) ∧ (∀ g : E, g ^ 2 = 1) ∧
      IsEmpty (C ≃* E) ∧ ¬ ∃ s : Equiv.Perm (Fin 8), C.map (MulAut.conj s).toMonoidHom = E) ∧
    (∀ (G : Type) [Group G] [IsSimpleGroup G], Nat.card G = 168 →
      Nat.card (Sylow 7 G) = 8 ∧ MulAction.IsPretransitive G (Sylow 7 G) ∧
      Function.Injective (MulAction.toPermHom G (Sylow 7 G))) ∧
    (∀ (H K : Subgroup (Equiv.Perm (Fin 8))) (s : Equiv.Perm (Fin 8)),
      H.map (MulAut.conj s).toMonoidHom = K → Nonempty (H ≃* K)) ∧
    (∀ (G G' : Type) [Group G] [IsSimpleGroup G] [Group G'] [IsSimpleGroup G'],
      Nat.card G = 168 → Nat.card G' = 168 → Nonempty (G ≃* G')) := by
  have iso : ∀ (H K : Subgroup (Equiv.Perm (Fin 8))) (s : Equiv.Perm (Fin 8)),
      H.map (MulAut.conj s).toMonoidHom = K → Nonempty (H ≃* K) := by
    intro H K s h
    exact ⟨((MulAut.conj s).subgroupMap H).trans (MulEquiv.subgroupCongr h)⟩
  refine ⟨?_, steps_two_three, iso, ?_⟩
  swap
  · intro G G' _ _ _ _ h h'
    obtain ⟨e⟩ := (Arche.Lessons.SmallSimple.OneSixtyEight.one_sixty_eight G h).1
    obtain ⟨e'⟩ := (Arche.Lessons.SmallSimple.OneSixtyEight.one_sixty_eight G' h').1
    exact ⟨e.trans e'.symm⟩
  have o8 : orderOf c8 = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  have ocard : Nat.card (zpowers c8) = 8 := by rw [Nat.card_zpowers, o8]
  have inj : Function.Injective tr := by
    intro a b h
    have key : ∀ a b : Fin 8, tr a 0 = tr b 0 → a = b := by decide
    exact key a b (by rw [h])
  have ecard : Nat.card E8 = 8 := by
    change Nat.card (E8 : Set (Equiv.Perm (Fin 8))) = 8
    rw [E8_eq, Nat.card_range_of_injective inj, Nat.card_fin]
  have sq : ∀ g : E8, g ^ 2 = 1 := by
    rintro ⟨g, hg⟩
    have : g ∈ Set.range tr := E8_eq ▸ hg
    obtain ⟨k, rfl⟩ := this
    have : ∀ k : Fin 8, tr k ^ 2 = 1 := by decide
    exact Subtype.ext (this k)
  have gen : ∃ g : zpowers c8, orderOf g = 8 :=
    ⟨⟨c8, mem_zpowers _⟩, by rw [Subgroup.orderOf_mk, o8]⟩
  have noiso : IsEmpty (zpowers c8 ≃* E8) := by
    refine ⟨fun e => ?_⟩
    obtain ⟨g, hg⟩ := gen
    have h2 := orderOf_dvd_of_pow_eq_one (sq (e g))
    rw [MulEquiv.orderOf_eq, hg] at h2
    omega
  refine ⟨zpowers c8, E8, rfl, rfl, ⟨fun x y => ?_⟩, ⟨fun x y => ?_⟩, ocard, ecard, gen, sq, noiso,
    ?_⟩
  · have key : ∀ x y : Fin 8, ∃ n : Fin 8, (c8 ^ n.val) x = y := by decide +kernel
    obtain ⟨n, hn⟩ := key x y
    exact ⟨⟨c8 ^ n.val, pow_mem (mem_zpowers _) _⟩, hn⟩
  · have key : ∀ x y : Fin 8, ∃ k : Fin 8, tr k x = y := by decide
    obtain ⟨k, hk⟩ := key x y
    exact ⟨⟨tr k, tr_mem k⟩, hk⟩
  · rintro ⟨s, hs⟩
    obtain ⟨e⟩ := iso _ _ s hs
    exact noiso.false e

/-! ### Exercise 7 -/

abbrev V2 := Fin 2 → ZMod 2

/-- The maps `v ↦ A v + b` with `A` invertible. -/
def Aff : Subgroup (Equiv.Perm V2) where
  carrier := {s | ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b : V2),
    A.det ≠ 0 ∧ ∀ v, s v = A *ᵥ v + b}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro s t ⟨A, b, hA, h⟩ ⟨A', b', hA', h'⟩
    refine ⟨A * A', A *ᵥ b' + b, by rw [det_mul]; exact mul_ne_zero hA hA', fun v => ?_⟩
    rw [Equiv.Perm.mul_apply, h', h, mulVec_add, mulVec_mulVec, add_assoc]
  inv_mem' := by
    rintro s ⟨A, b, hA, h⟩
    have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
    refine ⟨A⁻¹, -(A⁻¹ *ᵥ b), (isUnit_nonsing_inv_det A hu).ne_zero, fun v => ?_⟩
    apply s.injective
    rw [show s (s⁻¹ v) = v from s.apply_symm_apply v, h, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv A hu, one_mulVec, one_mulVec, neg_add_cancel_right]

theorem aff_top : Aff = ⊤ := by
  have : ∀ s : Equiv.Perm V2, ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b : V2),
      A.det ≠ 0 ∧ ∀ v, s v = A *ᵥ v + b := by decide +kernel
  rw [eq_top_iff]
  intro s _
  exact this s

/-- The linear part of a permutation of the plane over the field with two elements. -/
def linM (s : Equiv.Perm V2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => s (Pi.single j 1) i - s 0 i

def lin : Equiv.Perm V2 →* GL (Fin 2) (ZMod 2) :=
  MonoidHom.toHomUnits
    { toFun := linM
      map_one' := by decide +kernel
      map_mul' := by
        have : ∀ s t : Equiv.Perm V2, linM (s * t) = linM s * linM t := by decide +kernel
        exact this }

theorem lin_val (s : Equiv.Perm V2) : (lin s).val = linM s := rfl

def trans (b : V2) : Equiv.Perm V2 := Equiv.addRight b

def lab : V2 ≃ Fin 4 := finFunctionFinEquiv

/-- `x.grp.linear.exceptional-isomorphisms.07.solution`: the affine group of the plane over `F₂`
has order `24` and is `S₄`; the translations form the normal subgroup that is the Klein group, with
quotient `GL₂(F₂) ≅ S₃`; and `PGL₂(F₃)`, the affine group and the rotation group of the cube are
all isomorphic to `S₄`. -/
theorem ex07 :
    (∀ (A A' : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b b' v : V2),
      A *ᵥ (A' *ᵥ v + b') + b = (A * A') *ᵥ v + (A *ᵥ b' + b)) ∧
    (∀ (A A' : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b b' : V2),
      (∀ v, A *ᵥ v + b = A' *ᵥ v + b') → A = A' ∧ b = b') ∧
    Aff = ⊤ ∧ Nat.card Aff = 24 ∧ Nonempty (Aff ≃* Equiv.Perm (Fin 4)) ∧
    Function.Surjective (lin.comp Aff.subtype) ∧
    (∀ s : Aff, s ∈ (lin.comp Aff.subtype).ker ↔ ∃ b, s.val = trans b) ∧
    Nat.card (lin.comp Aff.subtype).ker = 4 ∧
    (∀ b : V2, b ≠ 0 → (∀ v, trans b v ≠ v) ∧ orderOf (trans b) = 2) ∧
    (∀ s : Equiv.Perm (Fin 4), (∃ b, lab.permCongr (trans b) = s) ↔
      s = 1 ∨ s = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ s = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      s = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    Nonempty (Aff ⧸ (lin.comp Aff.subtype).ker ≃* GL (Fin 2) (ZMod 2)) ∧
    Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) ∧
    (Function.Bijective (moeb (ZMod 3)) ∧ Nonempty (PGL(2, ZMod 3) ≃* Equiv.Perm (Fin 4))) ∧
    Arche.Lessons.Linear.RotationGroupsOfSolids.cubeAction := by
  have card : Nat.card Aff = 24 := by
    rw [aff_top, card_top, Nat.card_eq_fintype_card]; decide +kernel
  have iso : Nonempty (Aff ≃* Equiv.Perm (Fin 4)) :=
    ⟨((MulEquiv.subgroupCongr aff_top).trans topEquiv).trans lab.permCongrHom⟩
  have surj : Function.Surjective (lin.comp Aff.subtype) := by
    intro g
    have : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det ≠ 0 →
        ∃ s : Equiv.Perm V2, linM s = M := by decide +kernel
    obtain ⟨s, hs⟩ := this g.val ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    exact ⟨⟨s, aff_top ▸ mem_top s⟩, Units.ext hs⟩
  have ker : ∀ s : Aff, s ∈ (lin.comp Aff.subtype).ker ↔ ∃ b, s.val = trans b := by
    intro s
    have : ∀ s : Equiv.Perm V2, linM s = 1 ↔ ∃ b, s = trans b := by decide +kernel
    rw [MonoidHom.mem_ker, ← this]
    exact Units.ext_iff
  have GLcard : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have kc : Nat.card (lin.comp Aff.subtype).ker = 4 := by
    have h := (lin.comp Aff.subtype).ker.card_mul_index
    rw [index_ker, MonoidHom.range_eq_top.2 surj, card_top, GLcard, card] at h
    omega
  refine ⟨?_, ?_, aff_top, card, iso, surj, ker, kc, ?_, ?_,
    ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩, ?_, ?_,
    Arche.Lessons.Zoo.CubeRotations.actOnTheFourDiagonals.1⟩
  · intro A A' b b' v
    rw [mulVec_add, mulVec_mulVec, add_assoc]
  · intro A A' b b' h
    have hb : b = b' := by simpa using h 0
    refine ⟨?_, hb⟩
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have := h v
    rw [hb] at this
    exact add_right_cancel this
  · intro b hb
    have : ∀ b : V2, b ≠ 0 → (∀ v, trans b v ≠ v) ∧ (trans b) ^ 2 = 1 ∧ trans b ≠ 1 := by
      decide +kernel
    exact ⟨(this b hb).1, orderOf_eq_prime (this b hb).2.1 (this b hb).2.2⟩
  · decide +kernel
  · have h2 := (faithfulActionAndOrder (ZMod 2)).1 (Nat.card_zmod 2)
    obtain ⟨-, ⟨e⟩, hm, -⟩ := h2
    exact ⟨(MulEquiv.ofBijective _ hm).trans e⟩
  · have h3 := (faithfulActionAndOrder (ZMod 3)).2.1 (Nat.card_zmod 3)
    exact ⟨h3.1, h3.2.2.1⟩

/-! ### Exercise 10 -/

theorem into_alt {G : Type*} [Group G] [IsSimpleGroup G] (hG : 2 < Nat.card G)
    {α : Type*} [Fintype α] [DecidableEq α] (f : G →* Equiv.Perm α) (hf : Function.Injective f)
    (n : ℕ) (hn : Fintype.card α = n) :
    ∃ g : G →* alternatingGroup (Fin n), Function.Injective g := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let f' : G →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp f
  have hf' : Function.Injective f' := e.permCongrHom.injective.comp hf
  have even : ∀ g, f' g ∈ alternatingGroup (Fin n) := by
    let s : G →* ℤˣ := Equiv.Perm.sign.comp f'
    rcases (MonoidHom.normal_ker s).eq_bot_or_eq_top with h | h
    · have := Nat.card_le_card_of_injective s ((MonoidHom.ker_eq_bot_iff s).1 h)
      rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at this
      omega
    · intro g
      have : g ∈ s.ker := by rw [h]; exact mem_top _
      exact this
  exact ⟨f'.codRestrict _ even, fun a b h => hf' (congrArg Subtype.val h)⟩

theorem psl_simple (F : Type*) [Field F] (h2 : Nat.card F ≠ 2) (h3 : Nat.card F ≠ 3) :
    IsSimpleGroup PSL(2, F) :=
  Shared.simple le_rfl (fun _ => ⟨h2, h3⟩)

theorem psl7 : IsSimpleGroup PSL(2, ZMod 7) ∧ Nat.card PSL(2, ZMod 7) = 168 := by
  refine ⟨psl_simple _ (by rw [Nat.card_zmod]; decide) (by rw [Nat.card_zmod]; decide), ?_⟩
  rw [(Orders.formula (ZMod 7) (n := 2) le_rfl).2, Orders.two (by rw [Nat.card_zmod]; decide),
    Nat.card_zmod]
  decide

abbrev V3 := Fin 3 → ZMod 2
abbrev G3 := GL (Fin 3) (ZMod 2)

instance : MulAction G3 V3 where
  smul g v := g.val *ᵥ v
  one_smul v := one_mulVec v
  mul_smul g h v := (mulVec_mulVec v g.val h.val).symm

theorem smul_def3 (g : G3) (v : V3) : g • v = g.val *ᵥ v := rfl

/-- A plane of `F₂³` is moved by some element of the stabiliser of any non-zero vector. -/
theorem move_line (W : Submodule (ZMod 2) V3) (hW : Module.finrank (ZMod 2) W = 2)
    (p : V3) (hp : p ≠ 0) :
    ∃ g : G3, g • p = p ∧ W.map (Matrix.toLin' g.val) ≠ W := by
  have three : Module.finrank (ZMod 2) V3 = 3 := by simp
  obtain ⟨a, ha⟩ : ∃ a : V3, a ∉ W := by
    by_contra h
    push Not at h
    have : W = ⊤ := eq_top_iff.2 fun x _ => h x
    rw [this, finrank_top, three] at hW
    omega
  have lt : Submodule.span (ZMod 2) ({p, a} : Set V3) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 := finrank_span_le_card (R := ZMod 2) ({p, a} : Set V3)
    rw [h, finrank_top, three] at h1
    have h2 : ({p, a} : Set V3).toFinset.card ≤ 2 := by
      simp only [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    omega
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have fp : f p = 0 := hle (Submodule.subset_span (Or.inl rfl))
  have fa : f a = 0 := hle (Submodule.subset_span (Or.inr rfl))
  let t : V3 ≃ₗ[ZMod 2] V3 := LinearEquiv.transvection fa
  have tv : ∀ v, t v = v + f v • a := fun v => rfl
  let g : G3 := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv t)
  have gv : ∀ v, g.val *ᵥ v = t v := by
    intro v
    have : Matrix.GeneralLinearGroup.toLin g = LinearMap.GeneralLinearGroup.ofLinearEquiv t :=
      MulEquiv.apply_symm_apply _ _
    exact congrArg (fun u : LinearMap.GeneralLinearGroup (ZMod 2) V3 => u.val v) this
  refine ⟨g, ?_, fun h => ?_⟩
  · rw [smul_def3, gv, tv, fp, zero_smul, add_zero]
  · have le : W ≤ LinearMap.ker f := by
      intro v hv
      rw [LinearMap.mem_ker]
      by_contra hne
      have one : f v = 1 := by
        have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact this _ hne
      have : Matrix.toLin' g.val v ∈ W := h ▸ Submodule.mem_map_of_mem hv
      rw [Matrix.toLin'_apply, gv, tv, one, one_smul] at this
      exact ha ((Submodule.add_mem_iff_right W hv).1 this)
    have : W = LinearMap.ker f := by
      refine Submodule.eq_of_le_of_finrank_le le ?_
      have rn := f.finrank_range_add_finrank_ker
      have : Module.finrank (ZMod 2) (LinearMap.range f) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
        exact hf
      rw [three] at rn
      omega
    exact ha (this ▸ LinearMap.mem_ker.2 fa)

def e1 : V3 := Pi.single 0 1

def D3 : Subgroup G3 := MulAction.stabilizer G3 e1

/-- Transpose of the inverse. -/
def theta : G3 ≃* G3 where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  invFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  left_inv g := Units.ext (by simp)
  right_inv g := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change (((g * h)⁻¹).val)ᵀ = ((g⁻¹).val)ᵀ * ((h⁻¹).val)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

def E3 : Subgroup G3 := D3.comap theta.toMonoidHom

theorem mem_E3 (g : G3) : g ∈ E3 ↔ e1 ᵥ* g.val = e1 := by
  change ((g⁻¹).val)ᵀ *ᵥ e1 = e1 ↔ _
  rw [mulVec_transpose]
  constructor
  · intro h
    have := congrArg (fun w => w ᵥ* g.val) h
    simp only [vecMul_vecMul, Units.inv_mul, vecMul_one] at this
    exact this.symm
  · intro h
    have := congrArg (fun w => w ᵥ* (g⁻¹).val) h
    simp only [vecMul_vecMul, Units.mul_inv, vecMul_one] at this
    exact this.symm

theorem D3_index : D3.index = 7 := by
  have trans : ∀ v : V3, v ≠ 0 → ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
      M.det ≠ 0 ∧ M *ᵥ e1 = v := by decide +kernel
  have orb : MulAction.orbit G3 e1 = {0}ᶜ := by
    ext v
    constructor
    · rintro ⟨g, rfl⟩
      intro h
      have h0 : g • e1 = 0 := h
      have : e1 = 0 := by
        have := congrArg (fun w => g⁻¹ • w) h0
        simp only [inv_smul_smul] at this
        rw [this, smul_def3, mulVec_zero]
      exact absurd this (by decide)
    · intro hv
      obtain ⟨M, hM, h⟩ := trans v hv
      exact ⟨GeneralLinearGroup.mkOfDetNeZero M hM, h⟩
  unfold D3
  rw [MulAction.index_stabilizer, orb, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card]
  rfl

theorem D3_E3_not_conj (h : G3) : D3.map (MulAut.conj h).toMonoidHom ≠ E3 := by
  intro hc
  let f : V3 →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  have three : Module.finrank (ZMod 2) V3 = 3 := by simp
  have hW : Module.finrank (ZMod 2) (LinearMap.ker f) = 2 := by
    have rn := f.finrank_range_add_finrank_ker
    have : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.2 fun x => ⟨fun _ => x, rfl⟩
    rw [this, finrank_top, Module.finrank_self, three] at rn
    omega
  have p0 : h • e1 ≠ 0 := by
    intro h0
    have : e1 = 0 := by
      have := congrArg (fun w => h⁻¹ • w) h0
      simp only [inv_smul_smul] at this
      rw [this, smul_def3, mulVec_zero]
    exact absurd this (by decide)
  obtain ⟨g, gp, gW⟩ := move_line _ hW _ p0
  have gE : g ∈ E3 := by
    rw [← hc]
    refine ⟨h⁻¹ * g * h, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    change (h⁻¹ * g * h) • e1 = e1
    rw [mul_smul, mul_smul, gp, inv_smul_smul]
  rw [mem_E3] at gE
  apply gW
  have first : ∀ v : V3, (g.val *ᵥ v) 0 = v 0 := by
    intro v
    have key : ∀ w : V3, e1 ⬝ᵥ w = w 0 := fun w => by
      simp [e1, single_dotProduct]
    rw [← key (g.val *ᵥ v), dotProduct_mulVec, gE, key v]
  have le : (LinearMap.ker f).map (Matrix.toLin' g.val) ≤ LinearMap.ker f := by
    rintro _ ⟨v, hv, rfl⟩
    change (g.val *ᵥ v) 0 = 0
    rw [first]; exact hv
  refine Submodule.eq_of_le_of_finrank_le le (le_of_eq ?_)
  have inj : Function.Injective (Matrix.toLin' g.val) := by
    intro a b hab
    have := congrArg (fun w => (g⁻¹).val *ᵥ w) hab
    simpa [Matrix.toLin'_apply, mulVec_mulVec] using this
  exact ((LinearMap.ker f).equivMapOfInjective _ inj).finrank_eq

/-- `x.grp.linear.exceptional-isomorphisms.10.solution`: `PSL₂(F₇)` embeds in `A₈` and in `A₇`; no
line is mapped to itself by the whole stabiliser of a point of `F₂³`; and `PSL₂(F₇)` has two
subgroups of index `7` that are not conjugate. -/
theorem ex10 :
    (∃ f : PSL(2, ZMod 7) →* alternatingGroup (Fin 8), Function.Injective f) ∧
    (∃ f : PSL(2, ZMod 7) →* alternatingGroup (Fin 7), Function.Injective f) ∧
    (∀ W : Submodule (ZMod 2) (Fin 3 → ZMod 2), Module.finrank (ZMod 2) W = 2 →
      ∀ p : Fin 3 → ZMod 2, p ≠ 0 →
      ∃ g : GL (Fin 3) (ZMod 2), g.val *ᵥ p = p ∧ W.map (Matrix.toLin' g.val) ≠ W) ∧
    ∃ H K : Subgroup PSL(2, ZMod 7), H.index = 7 ∧ K.index = 7 ∧
      ∀ g : PSL(2, ZMod 7), H.map (MulAut.conj g).toMonoidHom ≠ K := by
  obtain ⟨simp7, card7⟩ := psl7
  have big : 2 < Nat.card PSL(2, ZMod 7) := by omega
  have : Finite PSL(2, ZMod 7) := (Nat.card_pos_iff.1 (by omega)).2
  obtain ⟨φ⟩ := (Arche.Lessons.SmallSimple.OneSixtyEight.one_sixty_eight PSL(2, ZMod 7) card7).2.1
  refine ⟨?_, ?_, move_line, ?_⟩
  · have le : center SL(2, ZMod 7) ≤ (π (ZMod 7)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      have triv : ∀ x : OnePoint (ZMod 7), π (ZMod 7) g • x = x := by
        intro x
        apply Classical.byContradiction
        intro hx
        have comm : toGL g ∈ center (GL (Fin 2) (ZMod 7)) := by
          rw [Subgroup.mem_center_iff]
          intro y
          apply Units.ext
          change y.val * g.1 = g.1 * y.val
          rcases (center_iff g).1 hg with e | e <;> rw [e] <;> simp
        have : π (ZMod 7) g = 1 := (QuotientGroup.eq_one_iff _).2 comm
        exact hx (by rw [this, one_smul])
      exact moeb_injective (by rw [map_one]; exact Equiv.ext triv)
    let f : PSL(2, ZMod 7) →* Equiv.Perm (OnePoint (ZMod 7)) :=
      (moeb (ZMod 7)).comp (QuotientGroup.lift _ (π (ZMod 7)) le)
    have finj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff]
      refine (MonoidHom.normal_ker f).eq_bot_or_eq_top.resolve_right fun h => ?_
      let t : SL(2, ZMod 7) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
      have : (QuotientGroup.mk t : PSL(2, ZMod 7)) ∈ f.ker := by rw [h]; exact mem_top _
      have := congrFun (congrArg DFunLike.coe this) ((0 : ZMod 7) : OnePoint (ZMod 7))
      change (toGL t : GL (Fin 2) (ZMod 7)) • ((0 : ZMod 7) : OnePoint (ZMod 7)) =
        ((0 : ZMod 7) : OnePoint (ZMod 7)) at this
      rw [smul_some_eq_ite] at this
      have te : (toGL t).val = !![1, 1; 0, 1] := rfl
      simp [te] at this

    have : Fintype (OnePoint (ZMod 7)) := inferInstanceAs (Fintype (Option (ZMod 7)))
    exact into_alt big f finj 8 (by
      rw [← Nat.card_eq_fintype_card, card_line, Nat.card_zmod])
  · let ρ : G3 →* Equiv.Perm {v : V3 // v ≠ 0} :=
      { toFun := fun g => (MulAction.toPerm g : Equiv.Perm V3).subtypeEquiv fun v => by
          rw [not_iff_not]
          constructor
          · rintro rfl; exact mulVec_zero g.val
          · intro h
            have := congrArg (fun w => g⁻¹ • w) h
            simp only [MulAction.toPerm_apply, inv_smul_smul] at this
            rw [this, smul_def3, mulVec_zero]
        map_one' := Equiv.ext fun v => Subtype.ext (one_smul G3 v.1)
        map_mul' := fun g h => Equiv.ext fun v => Subtype.ext (mul_smul g h v.1) }
    have ρinj : Function.Injective ρ := by
      intro g h e
      apply Units.ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · exact congrArg (fun σ : Equiv.Perm {v : V3 // v ≠ 0} => (σ ⟨v, hv⟩).1) e
    exact into_alt big (ρ.comp φ.toMonoidHom) (ρinj.comp φ.injective) 7 (by decide)
  · refine ⟨D3.map φ.symm.toMonoidHom, E3.map φ.symm.toMonoidHom, ?_, ?_, fun g hg => ?_⟩
    · exact (index_map_equiv D3 φ.symm).trans D3_index
    · refine (index_map_equiv E3 φ.symm).trans ?_
      exact (index_comap_of_surjective (f := theta.toMonoidHom) D3 theta.surjective).trans D3_index
    · apply D3_E3_not_conj (φ g)
      have := congrArg (fun S => S.map φ.toMonoidHom) hg
      simp only [Subgroup.map_map] at this
      have c1 : (φ.toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp φ.symm.toMonoidHom)) =
          (MulAut.conj (φ g)).toMonoidHom := by
        ext x; simp [MulAut.conj_apply]
      have c2 : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ := by
        ext x; simp
      rw [c1, c2, Subgroup.map_id] at this
      exact this

/-! ### Exercise 11 -/

theorem center_le_ker (F : Type*) [Field F] : center SL(2, F) ≤ (π F).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  have comm : toGL g ∈ center (GL (Fin 2) F) := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply Units.ext
    change y.val * g.1 = g.1 * y.val
    rcases (center_iff g).1 hg with e | e <;> rw [e] <;> simp
  exact (QuotientGroup.eq_one_iff _).2 comm

def toPGL (F : Type*) [Field F] : PSL(2, F) →* PGL(2, F) :=
  QuotientGroup.lift _ (π F) (center_le_ker F)

theorem toPGL_inj (F : Type*) [Field F] [DecidableEq F] (simp : IsSimpleGroup PSL(2, F)) :
    Function.Injective (toPGL F) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (MonoidHom.normal_ker (toPGL F)).eq_bot_or_eq_top.resolve_right fun h => ?_
  let t : SL(2, F) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
  have : (QuotientGroup.mk t : PSL(2, F)) ∈ (toPGL F).ker := by rw [h]; exact mem_top _
  have : π F t = 1 := this
  have := congrArg (fun g : PGL(2, F) => g • ((0 : F) : OnePoint F)) this
  change (toGL t : GL (Fin 2) F) • ((0 : F) : OnePoint F) =
    (1 : PGL(2, F)) • ((0 : F) : OnePoint F) at this
  rw [one_smul, smul_some_eq_ite] at this
  have te : (toGL t).val = !![1, 1; 0, 1] := rfl
  simp [te] at this

theorem card_psl (F : Type*) [Field F] [Finite F] :
    Nat.card PSL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) / Nat.gcd 2 (Nat.card F - 1) := by
  rw [(Orders.formula F (n := 2) le_rfl).2, Orders.two Finite.one_lt_card]

theorem s6_no_eight (g : Equiv.Perm (Fin 6)) (h : g ^ 8 = 1) : g ^ 4 = 1 := by
  have : ∀ g : Equiv.Perm (Fin 6), g ^ 8 = 1 → g ^ 4 = 1 := by decide +kernel
  exact this g h

theorem a6c2_no_eight (g : alternatingGroup (Fin 6) × Multiplicative (ZMod 2)) (h : g ^ 8 = 1) :
    g ^ 4 = 1 := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · have := congrArg (fun x : alternatingGroup (Fin 6) × Multiplicative (ZMod 2) => x.1.val) h
    exact s6_no_eight _ this
  · have : ∀ c : Multiplicative (ZMod 2), c ^ 4 = 1 := by decide
    exact this _

theorem center_a6c2 :
    Nat.card (center (alternatingGroup (Fin 6) × Multiplicative (ZMod 2))) = 2 := by
  have h6 : center (alternatingGroup (Fin 6)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have e : center (alternatingGroup (Fin 6) × Multiplicative (ZMod 2)) =
      (⊥ : Subgroup (alternatingGroup (Fin 6))).prod ⊤ := by
    ext g
    rw [Subgroup.mem_center_iff, Subgroup.mem_prod]
    simp only [mem_top, and_true]
    rw [← h6, Subgroup.mem_center_iff]
    constructor
    · intro h x
      exact congrArg Prod.fst (h (x, 1))
    · intro h x
      exact Prod.ext (h x.1) (mul_comm _ _)
  have c : ((⊥ : Subgroup (alternatingGroup (Fin 6))).prod
      (⊤ : Subgroup (Multiplicative (ZMod 2)))) ≃ Multiplicative (ZMod 2) :=
    { toFun := fun g => g.1.2
      invFun := fun c => ⟨(1, c), by simp [Subgroup.mem_prod]⟩
      left_inv := fun g => by
        have h1 : g.1.1 = 1 := by simpa using (Subgroup.mem_prod.1 g.2).1
        exact Subtype.ext (Prod.ext h1.symm rfl)
      right_inv := fun _ => rfl }
  rw [e, Nat.card_congr c, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `x.grp.linear.exceptional-isomorphisms.11.solution`: `PGL₂` over the field with nine elements
has order `720` and a subgroup of index `2` isomorphic to `A₆`, and is isomorphic neither to `S₆`
nor to `A₆ × C₂`. -/
theorem ex11 :
    (∃ (F : Type) (_ : Field F), Nat.card F = 9) ∧
    (∀ (F : Type) [Field F] [Finite F] [DecidableEq F], Nat.card F = 9 →
      Nat.card PGL(2, F) = 720 ∧
      (∃ H : Subgroup PGL(2, F), H.index = 2 ∧ Nonempty (H ≃* alternatingGroup (Fin 6)) ∧
        Nonempty (PSL(2, F) ≃* H)) ∧
      (∀ i : F, i ^ 2 = -1 → ∃ u : Fˣ, (u : F) = 1 + i ∧ orderOf (aff u 0) = 8 ∧
        ∀ z : F, aff u 0 • (z : OnePoint F) = (((1 + i) * z : F) : OnePoint F)) ∧
      (∃ i : F, i ^ 2 = -1) ∧
      center PGL(2, F) = ⊥ ∧
      IsEmpty (PGL(2, F) ≃* Equiv.Perm (Fin 6)) ∧
      IsEmpty (PGL(2, F) ≃* alternatingGroup (Fin 6) × Multiplicative (ZMod 2))) ∧
    (∀ g : Equiv.Perm (Fin 6), orderOf g ≠ 8) ∧
    (∀ g : alternatingGroup (Fin 6) × Multiplicative (ZMod 2), orderOf g ≠ 8) ∧
    Nat.card (center (alternatingGroup (Fin 6) × Multiplicative (ZMod 2))) = 2 := by
  have no8 : ∀ {G : Type} [Group G], (∀ g : G, g ^ 8 = 1 → g ^ 4 = 1) → ∀ g : G, orderOf g ≠ 8 := by
    intro G _ h g hg
    have h4 := h g (by rw [← hg, pow_orderOf_eq_one])
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hg] at this
    omega
  refine ⟨?_, ?_, no8 s6_no_eight, no8 a6c2_no_eight, center_a6c2⟩
  · refine ⟨GaloisField 3 2, inferInstance, ?_⟩
    rw [GaloisField.card 3 2 two_ne_zero]; norm_num
  intro F _ _ _ h9
  have card : Nat.card PGL(2, F) = 720 := by rw [card_pgl, h9]
  have simp9 := psl_simple F (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, ⟨i, hi⟩, iso⟩ :=
    Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine.certificate (F := F) h9
  obtain ⟨-, φ, -⟩ := iso i hi
  let j : PSL(2, F) ≃* (toPGL F).range := MonoidHom.ofInjective (toPGL_inj F simp9)
  have order8 : ∀ i : F, i ^ 2 = -1 → ∃ u : Fˣ, (u : F) = 1 + i ∧ orderOf (aff u 0) = 8 ∧
      ∀ z : F, aff u 0 • (z : OnePoint F) = (((1 + i) * z : F) : OnePoint F) := by
    intro i hi
    have three : (3 : F) = 0 := by
      have : (9 : F) = 0 := by
        have := Fintype.ofFinite F
        have h := FiniteField.cast_card_eq_zero F
        rw [← Nat.card_eq_fintype_card, h9] at h
        exact_mod_cast h
      exact mul_self_eq_zero.1 (by linear_combination this)
    have two : (-1 : F) ≠ 1 := fun h => one_ne_zero (α := F) (by linear_combination three + h)
    have h4 : (1 + i) ^ 4 = -1 := by
      linear_combination (i ^ 2 + 4 * i + 5) * hi - three
    have u0 : (1 + i) ≠ 0 := by
      intro h
      rw [h, zero_pow four_ne_zero] at h4
      exact one_ne_zero (α := F) (by linear_combination h4)
    refine ⟨Units.mk0 _ u0, rfl, ?_, ?_⟩
    · have ou : orderOf (Units.mk0 _ u0) = 8 := by
        refine orderOf_eq_prime_pow (p := 2) (n := 2) (fun h => two ?_) (Units.ext ?_)
        · have := congrArg Units.val h
          simpa [h4] using this
        · have : (1 + i) ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, h4, neg_one_sq]
          simpa using this
      have inj : Function.Injective (dil F) := by
        intro a b h
        have := congrArg (fun g : PGL(2, F) => g • ((1 : F) : OnePoint F)) h
        change aff a 0 • ((1 : F) : OnePoint F) = aff b 0 • ((1 : F) : OnePoint F) at this
        rw [aff_coe, aff_coe] at this
        have := OnePoint.coe_injective this
        exact Units.ext (by simpa using this)
      change orderOf (dil F (Units.mk0 _ u0)) = 8
      rw [orderOf_injective _ inj, ou]
    · intro z
      rw [aff_coe, add_zero, Units.val_mk0]
  have e8 : ∃ g : PGL(2, F), orderOf g = 8 := by
    obtain ⟨u, -, h, -⟩ := order8 i hi
    exact ⟨_, h⟩
  have noiso : ∀ (G : Type) [Group G], (∀ g : G, orderOf g ≠ 8) → IsEmpty (PGL(2, F) ≃* G) := by
    intro G _ h
    refine ⟨fun e => ?_⟩
    obtain ⟨g, hg⟩ := e8
    exact h (e g) (by rw [MulEquiv.orderOf_eq, hg])
  refine ⟨card, ⟨(toPGL F).range, ?_, ⟨j.symm.trans φ.symm⟩, ⟨j⟩⟩, order8, ⟨i, hi⟩,
    (Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines.certificate F 2 (by norm_num)).2.1,
    noiso _ (no8 s6_no_eight), noiso _ (no8 a6c2_no_eight)⟩
  have h := (toPGL F).range.card_mul_index
  have c : Nat.card (toPGL F).range = 360 := by
    rw [← Nat.card_congr j.toEquiv, card_psl, h9]
    decide
  rw [c, card] at h
  omega

/-! ### Exercise 12 -/

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral

/-- `G` has a subgroup isomorphic to `H`. -/
def Has (H G : Type*) [Group H] [Group G] : Prop := ∃ f : H →* G, Function.Injective f

/-- `G` has elements of orders `2` and `3` whose product has order `n`. -/
def Pair (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ a b : G, orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf (a * b) = n

theorem crit {H : Type*} [Group H] (n : ℕ) (x y : H) (model : ∃ k, Model n k x y)
    (hx : orderOf x = 2) (hy : orderOf y = 3) (hxy : orderOf (x * y) = n) (hn : 3 ≤ n)
    (sep : ∀ k : H, k ≠ 1 → ∃ g : H,
      g * k * g⁻¹ = x ∨ g * k * g⁻¹ = y ∨ g * k * g⁻¹ = x * y ∨ g * k * g⁻¹ = (x * y) ^ 2 ∨
      g * k ^ 2 * g⁻¹ = x * y ∨ g * k ^ 2 * g⁻¹ = (x * y) ^ 2 ∨ g * k⁻¹ * g⁻¹ = y)
    (G : Type*) [Group G] : Has H G ↔ Pair G n := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f x, f y, ?_, ?_, ?_⟩
    · rw [orderOf_injective f hf, hx]
    · rw [orderOf_injective f hf, hy]
    · rw [← map_mul, orderOf_injective f hf, hxy]
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨k, -, e, ea, eb⟩ := model
    have a2 : a ^ 2 = 1 := by rw [← ha, pow_orderOf_eq_one]
    have b3 : b ^ 3 = 1 := by rw [← hb, pow_orderOf_eq_one]
    have abn : (a * b) ^ n = 1 := by rw [← hab, pow_orderOf_eq_one]
    let f : H →* G := (Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn).comp e.symm.toMonoidHom
    have fx : f x = a := by
      change Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn (e.symm x) = a
      rw [← ea, e.symm_apply_apply]; exact Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup_a _ _ _ _ _
    have fy : f y = b := by
      change Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn (e.symm y) = b
      rw [← eb, e.symm_apply_apply]; exact Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup_b _ _ _ _ _
    refine ⟨f, (injective_iff_map_eq_one f).2 fun z hz => ?_⟩
    by_contra h
    have na : a ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, ha]; omega
    have nb : b ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, hb]; omega
    have nab : a * b ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, hab]; omega
    have nab2 : (a * b) ^ 2 ≠ 1 := by
      intro h2
      have := orderOf_le_of_pow_eq_one two_pos h2
      omega
    have conj : ∀ g t : H, f t = 1 → f (g * t * g⁻¹) = 1 := fun g t ht => by
      rw [map_mul, map_mul, ht, mul_one, ← map_mul, mul_inv_cancel, map_one]
    have z2 : f (z ^ 2) = 1 := by rw [map_pow, hz, one_pow]
    have zi : f z⁻¹ = 1 := by rw [map_inv, hz, inv_one]
    have fxy : f (x * y) = a * b := by rw [map_mul, fx, fy]
    have fxy2 : f ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, fxy]
    obtain ⟨g, c | c | c | c | c | c | c⟩ := sep z h
    · have := conj g z hz; rw [c, fx] at this; exact na this
    · have := conj g z hz; rw [c, fy] at this; exact nb this
    · have := conj g z hz; rw [c, fxy] at this; exact nab this
    · have := conj g z hz; rw [c, fxy2] at this; exact nab2 this
    · have := conj g _ z2; rw [c, fxy] at this; exact nab this
    · have := conj g _ z2; rw [c, fxy2] at this; exact nab2 this
    · have := conj g _ zi; rw [c, fy] at this; exact nb this

abbrev A4 := alternatingGroup (Fin 4)
abbrev S4 := Equiv.Perm (Fin 4)
abbrev A5 := alternatingGroup (Fin 5)

theorem x3_facts : orderOf x3 = 2 ∧ orderOf y3 = 3 ∧ orderOf (x3 * y3) = 3 := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime (by decide) (by decide)⟩

theorem x4_facts : orderOf x4 = 2 ∧ orderOf y4 = 3 ∧ orderOf (x4 * y4) = 4 := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩

theorem x5_facts : orderOf x5 = 2 ∧ orderOf y5 = 3 ∧ orderOf (x5 * y5) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩

theorem critA4 (G : Type*) [Group G] : Has A4 G ↔ Pair G 3 :=
  crit 3 x3 y3 ⟨_, Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral.certificate.2.1⟩
    x3_facts.1 x3_facts.2.1 x3_facts.2.2 le_rfl (by decide +kernel) G

theorem critS4 (G : Type*) [Group G] : Has S4 G ↔ Pair G 4 :=
  crit 4 x4 y4
    ⟨_, Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral.certificate.2.2.1⟩
    x4_facts.1 x4_facts.2.1 x4_facts.2.2 (by norm_num) (by decide +kernel) G

theorem critA5 (G : Type*) [Group G] : Has A5 G ↔ Pair G 5 :=
  crit 5 x5 y5
    ⟨_, Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral.certificate.2.2.2.1⟩
    x5_facts.1 x5_facts.2.1 x5_facts.2.2 (by norm_num) (by decide +kernel) G

theorem no_lagrange {H G : Type*} [Group H] [Group G] (m n : ℕ) (hm : Nat.card H = m)
    (hn : Nat.card G = n) (h : ¬ m ∣ n) : ¬ Has H G := by
  rintro ⟨f, hf⟩
  exact h (hm ▸ hn ▸ Subgroup.card_dvd_of_injective f hf)

theorem cardA4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide
theorem cardS4 : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
theorem cardA5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

theorem psl_order {F : Type*} [Field F] [Finite F] (q N : ℕ) (hq : Nat.card F = q)
    (h : q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1) = N) : Nat.card PSL(2, F) = N := by
  rw [card_psl, hq, h]

section Matrices
variable {F : Type*} [Field F]

theorem ord_of (p : ℕ) [Fact p.Prime] (g : SL(2, F))
    (h : (g.1 ^ p = 1 ∨ g.1 ^ p = -1) ∧ ¬ (g.1 = 1 ∨ g.1 = -1)) :
    orderOf (QuotientGroup.mk g : PSL(2, F)) = p := by
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, mk_one_iff, Matrix.SpecialLinearGroup.coe_pow]; exact h.1
  · rw [Ne, mk_one_iff]; exact h.2

abbrev One (A : Matrix (Fin 2) (Fin 2) F) : Prop := A = 1 ∨ A = -1

theorem pair_mk (g h : SL(2, F)) (n : ℕ)
    (ha : orderOf (QuotientGroup.mk g : PSL(2, F)) = 2)
    (hb : orderOf (QuotientGroup.mk h : PSL(2, F)) = 3)
    (hab : orderOf (QuotientGroup.mk (g * h) : PSL(2, F)) = n) : Pair PSL(2, F) n :=
  ⟨QuotientGroup.mk g, QuotientGroup.mk h, ha, hb, hab⟩

/-- A pair of matrices with `a`, `b`, `ab` of orders `2`, `3`, `3` in `PSL₂`. -/
theorem pair3 (g h : SL(2, F))
    (k : One (g.1 ^ 2) ∧ ¬ One g.1 ∧ One (h.1 ^ 3) ∧ ¬ One h.1 ∧ One ((g.1 * h.1) ^ 3) ∧
      ¬ One (g.1 * h.1)) : Pair PSL(2, F) 3 := by
  have e : (g * h).1 = g.1 * h.1 := Matrix.SpecialLinearGroup.coe_mul g h
  refine pair_mk g h 3 (ord_of 2 g ⟨k.1, k.2.1⟩) (ord_of 3 h ⟨k.2.2.1, k.2.2.2.1⟩)
    (ord_of 3 (g * h) ?_)
  rw [e]; exact k.2.2.2.2

theorem pair4 (g h : SL(2, F))
    (k : One (g.1 ^ 2) ∧ ¬ One g.1 ∧ One (h.1 ^ 3) ∧ ¬ One h.1 ∧ One ((g.1 * h.1) ^ 4) ∧
      ¬ One ((g.1 * h.1) ^ 2)) : Pair PSL(2, F) 4 := by
  have e : (g * h).1 = g.1 * h.1 := Matrix.SpecialLinearGroup.coe_mul g h
  refine pair_mk g h 4 (ord_of 2 g ⟨k.1, k.2.1⟩) (ord_of 3 h ⟨k.2.2.1, k.2.2.2.1⟩) ?_
  change _ = 2 ^ (1 + 1)
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← QuotientGroup.mk_pow, mk_one_iff, Matrix.SpecialLinearGroup.coe_pow, e]
    exact k.2.2.2.2.2
  · rw [← QuotientGroup.mk_pow, mk_one_iff, Matrix.SpecialLinearGroup.coe_pow, e]
    exact k.2.2.2.2.1

theorem pair5 (g h : SL(2, F))
    (k : One (g.1 ^ 2) ∧ ¬ One g.1 ∧ One (h.1 ^ 3) ∧ ¬ One h.1 ∧ One ((g.1 * h.1) ^ 5) ∧
      ¬ One (g.1 * h.1)) : Pair PSL(2, F) 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have e : (g * h).1 = g.1 * h.1 := Matrix.SpecialLinearGroup.coe_mul g h
  refine pair_mk g h 5 (ord_of 2 g ⟨k.1, k.2.1⟩) (ord_of 3 h ⟨k.2.2.1, k.2.2.2.1⟩)
    (ord_of 5 (g * h) ?_)
  rw [e]; exact k.2.2.2.2

end Matrices

/-- The example of the lesson over the field with nine elements:
`z ↦ -1/z` and `z ↦ z + 1 + i`. -/
theorem nine_example (F : Type*) [Field F] [Finite F] (h9 : Nat.card F = 9) (i : F)
    (hi : i ^ 2 = -1) :
    ∃ a b : SL(2, F), a.1 = !![0, -1; 1, 0] ∧ b.1 = !![1, 1 + i; 0, 1] ∧
      orderOf (QuotientGroup.mk a : PSL(2, F)) = 2 ∧
      orderOf (QuotientGroup.mk b : PSL(2, F)) = 3 ∧
      orderOf (QuotientGroup.mk (a * b) : PSL(2, F)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have nine : (9 : F) = 0 := by
    have := Fintype.ofFinite F
    have h := FiniteField.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, h9] at h
    exact_mod_cast h
  have three : (3 : F) = 0 := mul_self_eq_zero.1 (by linear_combination nine)
  have two : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination three - h)
  have u0 : 1 + i ≠ 0 := by
    intro h
    apply two
    have : i = -1 := by linear_combination h
    rw [this] at hi
    linear_combination hi
  have no : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 1 ≠ 0 → ¬ One A := by
    rintro A h (e | e) <;> apply h <;> rw [e] <;> simp
  let a : SL(2, F) := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
  let b : SL(2, F) := ⟨!![1, 1 + i; 0, 1], by simp [det_fin_two_of]⟩
  refine ⟨a, b, rfl, rfl, ord_of 2 a ⟨Or.inr ?_, no _ ?_⟩, ord_of 3 b ⟨Or.inl ?_, no _ ?_⟩,
    ord_of 5 (a * b) ⟨Or.inl ?_, no _ ?_⟩⟩
  · change !![(0 : F), -1; 1, 0] ^ 2 = -1
    rw [pow_two]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  · simp [a]
  · change !![(1 : F), 1 + i; 0, 1] ^ 3 = 1
    rw [pow_succ, pow_two]
    ext r c; fin_cases r <;> fin_cases c <;> simp
    linear_combination (1 + i) * three
  · simpa [b] using u0
  · refine order_five (a * b) ?_
    have m : (a * b).1 = !![0, -1; 1, 1 + i] := by
      change !![(0 : F), -1; 1, 0] * !![1, 1 + i; 0, 1] = _
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [m]
    change ((0 : F) + (1 + i)) ^ 2 + (0 + (1 + i)) - 1 = 0
    linear_combination hi + i * three
  · have : (a * b).1 0 1 = -1 := by
      change (!![(0 : F), -1; 1, 0] * !![1, 1 + i; 0, 1]) 0 1 = -1
      simp
    rw [this]; exact neg_ne_zero.2 one_ne_zero

theorem a5_pairs : Pair A5 3 ∧ Pair A5 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : ∀ n, (n = 3 ∨ n = 5) → ∃ a b : A5, (a ^ 2 = 1 ∧ a ≠ 1) ∧ (b ^ 3 = 1 ∧ b ≠ 1) ∧
      ((a * b) ^ n = 1 ∧ a * b ≠ 1) := by
    rintro n (rfl | rfl) <;> decide +kernel
  constructor
  · obtain ⟨a, b, ha, hb, hab⟩ := this 3 (Or.inl rfl)
    exact ⟨a, b, orderOf_eq_prime ha.1 ha.2, orderOf_eq_prime hb.1 hb.2,
      orderOf_eq_prime hab.1 hab.2⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := this 5 (Or.inr rfl)
    exact ⟨a, b, orderOf_eq_prime ha.1 ha.2, orderOf_eq_prime hb.1 hb.2,
      orderOf_eq_prime hab.1 hab.2⟩

def a6 : alternatingGroup (Fin 6) := ⟨Equiv.swap 2 3 * Equiv.swap 4 5, by
  simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩
def b63 : alternatingGroup (Fin 6) := ⟨Equiv.swap 3 4 * Equiv.swap 4 5, by
  simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩
def b64 : alternatingGroup (Fin 6) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
  simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩
def b65 : alternatingGroup (Fin 6) := ⟨Equiv.swap 1 2 * Equiv.swap 1 4, by
  simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩

theorem a6_pairs : Pair (alternatingGroup (Fin 6)) 3 ∧ Pair (alternatingGroup (Fin 6)) 4 ∧
    Pair (alternatingGroup (Fin 6)) 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ha : orderOf a6 = 2 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨a6, b63, ha, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide)⟩,
    ⟨a6, b64, ha, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩,
    ⟨a6, b65, ha, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide)⟩⟩

theorem pr_3_3 : Pair PSL(2, ZMod 3) 3 :=
  pair3 ⟨!![0, 1; 2, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 1; 2, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_5_3 : Pair PSL(2, ZMod 5) 3 :=
  pair3 ⟨!![0, 1; 4, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![1, 1; 2, 3], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_5_5 : Pair PSL(2, ZMod 5) 5 :=
  pair5 ⟨!![0, 1; 4, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 1; 4, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_7_3 : Pair PSL(2, ZMod 7) 3 :=
  pair3 ⟨!![0, 1; 6, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 2; 3, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_7_4 : Pair PSL(2, ZMod 7) 4 :=
  pair4 ⟨!![0, 1; 6, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![1, 1; 4, 5], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_11_3 : Pair PSL(2, ZMod 11) 3 :=
  pair3 ⟨!![0, 1; 10, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![1, 5; 6, 9], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_11_5 : Pair PSL(2, ZMod 11) 5 :=
  pair5 ⟨!![0, 1; 10, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 2; 5, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_13_3 : Pair PSL(2, ZMod 13) 3 :=
  pair3 ⟨!![0, 1; 12, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 3; 4, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_17_3 : Pair PSL(2, ZMod 17) 3 :=
  pair3 ⟨!![0, 1; 16, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![3, 8; 9, 13], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem pr_17_4 : Pair PSL(2, ZMod 17) 4 :=
  pair4 ⟨!![0, 1; 16, 0], by rw [det_fin_two_of]; decide⟩ ⟨!![0, 2; 8, 1], by rw [det_fin_two_of]; decide⟩
    (by decide +kernel)

theorem has_of_equiv {H G G' : Type*} [Group H] [Group G] [Group G'] (e : G ≃* G')
    (h : Has H G) : Has H G' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩

/-! #### The field with eight elements -/

section Eight
variable {F : Type*} [Field F] [Finite F]

theorem eight_facts (h8 : Nat.card F = 8) :
    (2 : F) = 0 ∧ ∀ x : F, x ≠ 0 → x ^ 7 = 1 := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h8
  refine ⟨?_, fun x hx => ?_⟩
  · have h := FiniteField.cast_card_eq_zero F
    rw [h8] at h
    have : (2 : F) ^ 3 = 0 := by push_cast at h; linear_combination h
    exact pow_eq_zero_iff three_ne_zero |>.1 this
  · have := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [h8] at this

theorem eight_neg (h8 : Nat.card F = 8) : (-1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  have : (-1 : F) = 1 := by linear_combination -(eight_facts h8).1
  rw [show (-1 : Matrix (Fin 2) (Fin 2) F) = (-1 : F) • 1 by simp, this, one_smul]

theorem eight_center (h8 : Nat.card F = 8) : center SL(2, F) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases (center_iff g).1 hg with e | e
  · exact Subtype.ext e
  · exact Subtype.ext (e.trans (eight_neg h8))

def eight_equiv (h8 : Nat.card F = 8) : PSL(2, F) ≃* SL(2, F) :=
  (QuotientGroup.quotientMulEquivOfEq (eight_center h8)).trans QuotientGroup.quotientBot

/-- In characteristic `2` an involution has trace zero. -/
theorem eight_trace (h8 : Nat.card F = 8) (g : SL(2, F)) (g1 : g ≠ 1) (g2 : g ^ 2 = 1) :
    g.1 0 0 + g.1 1 1 = 0 := by
  have gg : g.1 * g.1 = 1 := by
    have := congrArg Subtype.val g2
    rwa [Matrix.SpecialLinearGroup.coe_pow, pow_two] at this
  have c := cayley g
  rw [gg, eq_sub_iff_add_eq] at c
  have z : (1 : Matrix (Fin 2) (Fin 2) F) + 1 = 0 := by
    nth_rewrite 2 [← eight_neg h8]
    exact add_neg_cancel 1
  rw [z] at c
  refine (smul_eq_zero.1 c.symm).resolve_right fun h0 => ?_
  have := g.2
  rw [h0, det_zero] at this
  exact zero_ne_one this

theorem eight_no_four (h8 : Nat.card F = 8) (g : SL(2, F)) (g4 : g ^ 4 = 1) : g ^ 2 = 1 := by
  have g22 : (g ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact g4
  by_contra h
  have t := eight_trace h8 (g ^ 2) h g22
  have c := cayley g
  set s := g.1 0 0 + g.1 1 1 with hs
  have e : (g ^ 2).1 = s • g.1 - 1 := by
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_two, c]
  have tr : (g ^ 2).1 0 0 + (g ^ 2).1 1 1 = s ^ 2 := by
    rw [e]
    simp [Matrix.sub_apply]
    linear_combination (-s) * hs - (eight_facts h8).1
  rw [tr] at t
  have s0 : s = 0 := pow_eq_zero_iff two_ne_zero |>.1 t
  rw [s0, zero_smul, zero_sub, eight_neg h8] at e
  exact h (Subtype.ext e)

theorem eight_no_a4 (h8 : Nat.card F = 8) : ¬ Has A4 PSL(2, F) := by
  intro hA
  obtain ⟨f, hf⟩ := has_of_equiv (eight_equiv h8) hA
  obtain ⟨c2, c7⟩ := eight_facts h8
  have rel : x3 ^ 2 = 1 ∧ y3 ^ 3 = 1 ∧ x3 ≠ 1 ∧ y3 ≠ 1 ∧
      x3 * (y3 * x3 * y3⁻¹) = (y3 * x3 * y3⁻¹) * x3 ∧
      y3⁻¹ * x3 * y3 = x3 * (y3 * x3 * y3⁻¹) := by decide
  obtain ⟨x2, y3', x1, y1, comm, conj⟩ := rel
  set u := f x3 with hu
  set c := f y3 with hc
  have u2 : u ^ 2 = 1 := by rw [hu, ← map_pow, x2, map_one]
  have c3 : c ^ 3 = 1 := by rw [hc, ← map_pow, y3', map_one]
  have u1 : u ≠ 1 := fun h => x1 (hf (by rw [map_one]; exact h))
  have c1 : c ≠ 1 := fun h => y1 (hf (by rw [map_one]; exact h))
  set v := c * u * c⁻¹ with hv
  have uv : u * v = v * u := by
    have := congrArg f comm
    simpa only [map_mul, map_inv, ← hu, ← hc, ← hv] using this
  have cuc : c⁻¹ * u * c = u * v := by
    have := congrArg f conj
    simpa only [map_mul, map_inv, ← hu, ← hc, ← hv] using this
  have v2 : v ^ 2 = 1 := by
    rw [hv, conj_pow, u2, mul_one, mul_inv_cancel]
  have t0 := eight_trace h8 u u1 u2
  have nc : u ∉ center SL(2, F) := by rw [eight_center h8, mem_bot]; exact u1
  have ns := not_scalar u nc
  have roots : {l : F | l ^ 2 - 0 * l + 1 = 0} = {1} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, zero_mul, sub_zero]
    constructor
    · intro hl
      have : (l - 1) ^ 2 = 0 := by linear_combination hl - l * c2
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    · rintro rfl; linear_combination c2
  have one : Nat.card (Fix u) = 1 := by
    rw [card_fix u ns, t0]
    change Nat.card ({l : F | l ^ 2 - 0 * l + 1 = 0}) = 1
    rw [roots]; simp
  have sub : Subsingleton (Fix u) := (Nat.card_eq_one_iff_unique.1 one).1
  have d : (u.1 - (1 : F) • 1).det = 0 := by
    rw [det_sub, t0]; linear_combination c2
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, one_smul] at hw
  have hw1 : u.1 *ᵥ w = (1 : F) • w := by rw [one_smul]; exact hw
  -- every non-zero vector fixed by `u` up to a factor lies on the line of `w`
  have line : ∀ (z : Fin 2 → F) (l : F), z ≠ 0 → u.1 *ᵥ z = l • z → ∃ a : F, a • w = z := by
    intro z l z0 hz
    have := Subsingleton.elim (α := Fix u)
      ⟨Projectivization.mk F z z0, l, eigen_mk u l z z0 hz⟩
      ⟨Projectivization.mk F w w0, 1, eigen_mk u 1 w w0 hw1⟩
    exact (Projectivization.mk_eq_mk_iff' F z w z0 w0).1 (congrArg Subtype.val this)
  have inj : ∀ g : SL(2, F), ∀ z : Fin 2 → F, z ≠ 0 → g.1 *ᵥ z ≠ 0 := by
    intro g z z0 h
    have := Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, z0, h⟩
    rw [g.2] at this
    exact one_ne_zero this
  have coe : ∀ g h : SL(2, F), ∀ z : Fin 2 → F, (g * h).1 *ᵥ z = g.1 *ᵥ (h.1 *ᵥ z) := by
    intro g h z
    rw [Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]
  have pw : ∀ (g : SL(2, F)) (l : F) (z : Fin 2 → F), g.1 *ᵥ z = l • z →
      ∀ n, (g ^ n).1 *ᵥ z = l ^ n • z := by
    intro g l z h n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, coe, h, mulVec_smul, ih, smul_smul, pow_succ']
  have root1 : ∀ (g : SL(2, F)) (l : F) (z : Fin 2 → F), z ≠ 0 → g.1 *ᵥ z = l • z →
      ∀ n, g ^ n = 1 → l ^ n = 1 := by
    intro g l z z0 h n gn
    apply smul_left_injective F z0
    change l ^ n • z = (1 : F) • z
    rw [← pw g l z h, gn, one_smul, Matrix.SpecialLinearGroup.coe_one, one_mulVec]
  obtain ⟨m, hm⟩ := line (v.1 *ᵥ w) 1 (inj v w w0) (by
    rw [← coe, uv, coe, hw, one_smul])
  have m2 : m ^ 2 = 1 := root1 v m w w0 hm.symm 2 v2
  have m1 : m = 1 := by
    have : (m - 1) ^ 2 = 0 := by linear_combination m2 - (m - 1) * c2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have vw : v.1 *ᵥ w = w := by rw [← hm, m1, one_smul]
  have ucw : u.1 *ᵥ (c.1 *ᵥ w) = (1 : F) • (c.1 *ᵥ w) := by
    have e : u * c = c * (u * v) := by rw [← cuc]; group
    rw [one_smul, ← coe, e, coe, coe, vw, hw]
  obtain ⟨k, hk⟩ := line (c.1 *ᵥ w) 1 (inj c w w0) ucw
  have k3 : k ^ 3 = 1 := root1 c k w w0 hk.symm 3 c3
  have k0 : k ≠ 0 := by
    intro h
    rw [h, zero_pow three_ne_zero] at k3
    exact zero_ne_one k3
  have k1 : k = 1 := by
    have h7 := c7 k k0
    have : k ^ 7 = k := by
      rw [show 7 = 3 * 2 + 1 by rfl, pow_add, pow_mul, k3, one_pow, one_mul, pow_one]
    rw [this] at h7; exact h7
  have r := root_of_eigen c 1 w w0 (by rw [← hk, k1])
  have tc : c.1 0 0 + c.1 1 1 = 0 := by linear_combination -r + c2
  have cc : c ^ 2 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_two, cayley c, tc, zero_smul, zero_sub,
      eight_neg h8, Matrix.SpecialLinearGroup.coe_one]
  apply c1
  rw [← c3, pow_succ, cc, one_mul]

end Eight

theorem has_A4_S4 : Has A4 S4 := ⟨(alternatingGroup (Fin 4)).subtype, Subtype.val_injective⟩

theorem has_comp {H K G : Type*} [Group H] [Group K] [Group G] (h : Has H K) (k : Has K G) :
    Has H G := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨g.comp f, hg.comp hf⟩

/-- `x.grp.linear.exceptional-isomorphisms.12.solution`: the orders of `PSL₂(F_q)`; the test for a
subgroup `A₄`, `S₄`, `A₅` by a pair of elements; the table of answers for `q` up to `13`, the case
`q = 17`, and the reason why `q = 8` has no `A₄` or `S₄`. -/
theorem ex12 :
    -- (a) the orders
    (∀ (F : Type) [Field F] [Finite F],
      (Nat.card F = 2 → Nat.card PSL(2, F) = 6) ∧ (Nat.card F = 3 → Nat.card PSL(2, F) = 12) ∧
      (Nat.card F = 4 → Nat.card PSL(2, F) = 60) ∧ (Nat.card F = 5 → Nat.card PSL(2, F) = 60) ∧
      (Nat.card F = 7 → Nat.card PSL(2, F) = 168) ∧ (Nat.card F = 8 → Nat.card PSL(2, F) = 504) ∧
      (Nat.card F = 9 → Nat.card PSL(2, F) = 360) ∧ (Nat.card F = 11 → Nat.card PSL(2, F) = 660) ∧
      (Nat.card F = 13 → Nat.card PSL(2, F) = 1092)) ∧
    ([6, 12, 60, 60, 168, 504, 360, 660, 1092].map (fun n => decide (12 ∣ n)) =
      [false, true, true, true, true, true, true, true, true]) ∧
    ([6, 12, 60, 60, 168, 504, 360, 660, 1092].map (fun n => decide (24 ∣ n)) =
      [false, false, false, false, true, true, true, false, false]) ∧
    ([6, 12, 60, 60, 168, 504, 360, 660, 1092].map (fun n => decide (60 ∣ n)) =
      [false, false, true, true, false, false, true, true, false]) ∧
    -- (b) the test, in any group
    (∀ (G : Type) [Group G],
      (Has A4 G ↔ Pair G 3) ∧ (Has S4 G ↔ Pair G 4) ∧ (Has A5 G ↔ Pair G 5)) ∧
    -- the example over the field with nine elements
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 → ∀ i : F, i ^ 2 = -1 →
      ∃ a b : SL(2, F), a.1 = !![0, -1; 1, 0] ∧ b.1 = !![1, 1 + i; 0, 1] ∧
        orderOf (QuotientGroup.mk a : PSL(2, F)) = 2 ∧
        orderOf (QuotientGroup.mk b : PSL(2, F)) = 3 ∧
        orderOf (QuotientGroup.mk (a * b) : PSL(2, F)) = 5) ∧
    -- the table
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 2 →
      ¬ Has A4 PSL(2, F) ∧ ¬ Has S4 PSL(2, F) ∧ ¬ Has A5 PSL(2, F)) ∧
    (Has A4 PSL(2, ZMod 3) ∧ ¬ Has S4 PSL(2, ZMod 3) ∧ ¬ Has A5 PSL(2, ZMod 3)) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 4 →
      Has A4 PSL(2, F) ∧ ¬ Has S4 PSL(2, F) ∧ Has A5 PSL(2, F)) ∧
    (Has A4 PSL(2, ZMod 5) ∧ ¬ Has S4 PSL(2, ZMod 5) ∧ Has A5 PSL(2, ZMod 5)) ∧
    (Has A4 PSL(2, ZMod 7) ∧ Has S4 PSL(2, ZMod 7) ∧ ¬ Has A5 PSL(2, ZMod 7)) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 8 →
      ¬ Has A4 PSL(2, F) ∧ ¬ Has S4 PSL(2, F) ∧ ¬ Has A5 PSL(2, F) ∧
      ∀ g : PSL(2, F), g ^ 4 = 1 → g ^ 2 = 1) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 →
      Has A4 PSL(2, F) ∧ Has S4 PSL(2, F) ∧ Has A5 PSL(2, F)) ∧
    (Has A4 PSL(2, ZMod 11) ∧ ¬ Has S4 PSL(2, ZMod 11) ∧ Has A5 PSL(2, ZMod 11)) ∧
    (Has A4 PSL(2, ZMod 13) ∧ ¬ Has S4 PSL(2, ZMod 13) ∧ ¬ Has A5 PSL(2, ZMod 13)) ∧
    -- (c) the field with seventeen elements
    (Nat.card PSL(2, ZMod 17) = 2448 ∧ 2448 = 24 * 102 ∧ ¬ 5 ∣ 2448 ∧
      Has A4 PSL(2, ZMod 17) ∧ Has S4 PSL(2, ZMod 17) ∧ ¬ Has A5 PSL(2, ZMod 17)) := by
  have zc : ∀ (p N : ℕ) [Fact p.Prime], p * (p ^ 2 - 1) / Nat.gcd 2 (p - 1) = N →
      Nat.card PSL(2, ZMod p) = N := fun p N _ h => psl_order p N (Nat.card_zmod p) h
  have n4 : ∀ (G : Type) [Group G] (n : ℕ), Nat.card G = n → ¬ 12 ∣ n → ¬ Has A4 G :=
    fun G _ n h d => no_lagrange 12 n cardA4 h d
  have n24 : ∀ (G : Type) [Group G] (n : ℕ), Nat.card G = n → ¬ 24 ∣ n → ¬ Has S4 G :=
    fun G _ n h d => no_lagrange 24 n cardS4 h d
  have n60 : ∀ (G : Type) [Group G] (n : ℕ), Nat.card G = n → ¬ 60 ∣ n → ¬ Has A5 G :=
    fun G _ n h d => no_lagrange 60 n cardA5 h d
  refine ⟨fun F _ _ => ⟨fun h => psl_order _ _ h (by decide), fun h => psl_order _ _ h (by decide),
      fun h => psl_order _ _ h (by decide), fun h => psl_order _ _ h (by decide),
      fun h => psl_order _ _ h (by decide), fun h => psl_order _ _ h (by decide),
      fun h => psl_order _ _ h (by decide), fun h => psl_order _ _ h (by decide),
      fun h => psl_order _ _ h (by decide)⟩,
    by decide, by decide, by decide,
    fun G _ => ⟨critA4 G, critS4 G, critA5 G⟩,
    fun F _ _ h i hi => nine_example F h i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ h
    have c : Nat.card PSL(2, F) = 6 := psl_order _ _ h (by decide)
    exact ⟨n4 _ _ c (by decide), n24 _ _ c (by decide), n60 _ _ c (by decide)⟩
  · have c := zc 3 12 (by decide)
    exact ⟨(critA4 _).2 pr_3_3, n24 _ _ c (by decide), n60 _ _ c (by decide)⟩
  · intro F _ _ h
    have c : Nat.card PSL(2, F) = 60 := psl_order _ _ h (by decide)
    obtain ⟨-, ⟨-, -, ⟨e⟩⟩, -⟩ :=
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect.orderFour F h
    exact ⟨has_of_equiv e.symm ((critA4 _).2 a5_pairs.1), n24 _ _ c (by decide),
      ⟨e.symm.toMonoidHom, e.symm.injective⟩⟩
  · have c := zc 5 60 (by decide)
    exact ⟨(critA4 _).2 pr_5_3, n24 _ _ c (by decide), (critA5 _).2 pr_5_5⟩
  · have c := zc 7 168 (by decide)
    exact ⟨(critA4 _).2 pr_7_3, (critS4 _).2 pr_7_4, n60 _ _ c (by decide)⟩
  · intro F _ _ h
    have c : Nat.card PSL(2, F) = 504 := psl_order _ _ h (by decide)
    refine ⟨eight_no_a4 h, fun hs => eight_no_a4 h (has_comp has_A4_S4 hs),
      n60 _ _ c (by decide), fun g g4 => ?_⟩
    apply (eight_equiv h).injective
    rw [map_pow, map_one]
    exact eight_no_four h _ (by rw [← map_pow, g4, map_one])
  · intro F _ _ h
    classical
    obtain ⟨-, -, -, -, -, -, ⟨i, hi⟩, iso⟩ :=
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine.certificate (F := F) h
    obtain ⟨-, φ, -⟩ := iso i hi
    exact ⟨has_of_equiv φ ((critA4 _).2 a6_pairs.1), has_of_equiv φ ((critS4 _).2 a6_pairs.2.1),
      has_of_equiv φ ((critA5 _).2 a6_pairs.2.2)⟩
  · have c := zc 11 660 (by decide)
    exact ⟨(critA4 _).2 pr_11_3, n24 _ _ c (by decide), (critA5 _).2 pr_11_5⟩
  · have c := zc 13 1092 (by decide)
    exact ⟨(critA4 _).2 pr_13_3, n24 _ _ c (by decide), n60 _ _ c (by decide)⟩
  · have c := zc 17 2448 (by decide)
    exact ⟨c, by norm_num, by norm_num, (critA4 _).2 pr_17_3, (critS4 _).2 pr_17_4,
      n60 _ _ c (by decide)⟩

end Arche.Lessons.Sol.L4.B20
