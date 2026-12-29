import Mathlib
import Arche.Lessons.Astra.LinearProjectiveLine1.Basis
import Arche.Lessons.Astra.LinearProjectiveLine1.Fixed
import Arche.Lessons.Astra.LinearProjectiveLine1.Ratio
import Arche.Lessons.CertFour.LinIwasawa.Stabilisers

/-! Worked solutions of the exercises 7 to 14 on the projective line.
The line is `OnePoint F` with the action of `PGL₂(F)`; `H F` is the image of `SL₂(F)`. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.Sol.L4.B32

open Matrix OnePoint MulAction
open Arche.Lessons.CertFour.LinIwasawa.Line
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups LinearAlgebra.Projectivization

section General
variable {F : Type*} [Field F] [DecidableEq F]

instance : DecidableEq (OnePoint F) := inferInstanceAs (DecidableEq (Option F))

lemma mk_eq_one (A : GL (Fin 2) F) :
    mk A = 1 ↔ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  rw [← map_one (mk : GL (Fin 2) F →* PGL(2, F)), eq_comm, mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    have h00 := hu 0 0
    have h01 := hu 0 1
    have h10 := hu 1 0
    have h11 := hu 1 1
    simp at h00 h01 h10 h11
    exact ⟨h01.symm, h10.symm, by rw [← h00, ← h11]⟩
  · rintro ⟨h1, h2, h3⟩
    have d := det_ne A
    rw [h1, zero_mul, sub_zero] at d
    have a0 : A 0 0 ≠ 0 := left_ne_zero_of_mul d
    refine ⟨Units.mk0 _ a0, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h1, h2, ← h3]

lemma mat_apply (a b c d : F) (h) (i j : Fin 2) :
    (mat a b c d h : GL (Fin 2) F) i j = !![a, b; c, d] i j := rfl

lemma fix_coe (a b c d : F) (h) (z : F) :
    mk (mat a b c d h) • (z : OnePoint F) = z ↔ c * z ^ 2 + (d - a) * z - b = 0 := by
  have := Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.coord (mat a b c d h) z
  simpa [Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.Fix, mat_apply] using this

lemma fix_inf (a b c d : F) (h) :
    mk (mat a b c d h) • (∞ : OnePoint F) = ∞ ↔ c = 0 := by
  rw [fix_infty]; rfl

/-- A matrix whose cube is `-1` and which is not scalar gives an element of order 3. -/
lemma order_three (a b c d : F) (h)
    (h3 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F) ^ 3 = !![-1, 0; 0, -1])
    (hc : c ≠ 0) : orderOf (mk (mat a b c d h)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · rw [← map_pow, mk_eq_one]
    have e : ∀ i j, (mat a b c d h ^ 3 : GL (Fin 2) F) i j = (!![-1, 0; 0, -1] : Matrix _ _ F) i j := by
      intro i j
      rw [← h3, Units.val_pow_eq_pow_val]; rfl
    simp [e]
  · rw [Ne, mk_eq_one]
    exact fun e => hc e.2.1

lemma card_stab_infty [Finite F] :
    Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) = Nat.card F * (Nat.card F - 1) := by
  rw [← Arche.Lessons.CertFour.LinIwasawa.Stabilisers.card_affine_pairs]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨aff p.1 p.2, aff_infty _ _⟩) ⟨?_, ?_⟩)
  · intro p r e
    obtain ⟨h1, h2⟩ := aff_injective (Subtype.ext_iff.mp e)
    exact Prod.ext h1 h2
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, rfl⟩ := (Set.ext_iff.1 Arche.Lessons.CertFour.LinIwasawa.Stabilisers.stab_infty g).1 hg
    exact ⟨(a, b), rfl⟩

lemma fixes_conj {G X : Type*} [Group G] [MulAction G X] (g h : G) (x : X) :
    (h⁻¹ * g * h) • x = x ↔ g • (h • x) = h • x := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

lemma orderOf_conj' {G : Type*} [Group G] (g h : G) : orderOf (h⁻¹ * g * h) = orderOf g := by
  have := MulEquiv.orderOf_eq (MulAut.conj h⁻¹) g
  simpa [MulAut.conj_apply] using this

end General

/-! ### Exercise 7 -/

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma noFix {F : Type*} [Field F] [DecidableEq F] (a b c d : F) (h) (hc : c ≠ 0)
    (hz : ∀ z : F, c * z ^ 2 + (d - a) * z - b ≠ 0) :
    ∀ x : OnePoint F, mk (mat a b c d h) • x ≠ x := by
  intro x
  induction x using OnePoint.rec with
  | infty => rw [Ne, fix_inf]; exact hc
  | coe z => rw [Ne, fix_coe]; exact hz z

lemma ex7a :
    (∀ x : OnePoint (ZMod 7), mk (mat (0 : ZMod 7) (-1) 1 0 (by decide)) • x ≠ x) ∧
    (∀ x : OnePoint (ZMod 7), mk (mat (0 : ZMod 7) 3 1 0 (by decide)) • x ≠ x) ∧
    (∀ z : ZMod 7, IsSquare z ↔ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) :=
  ⟨noFix _ _ _ _ _ (by decide) (by decide), noFix _ _ _ _ _ (by decide) (by decide), by decide⟩

lemma ex7b :
    (orderOf (mk (mat (0 : ℝ) 1 (-1) 1 (by norm_num))) = 3 ∧
      ∀ x : OnePoint ℝ, mk (mat (0 : ℝ) 1 (-1) 1 (by norm_num)) • x ≠ x) ∧
    (orderOf (mk (mat (0 : ℝ) (-1) 1 1 (by norm_num))) = 3 ∧
      ∀ x : OnePoint ℝ, mk (mat (0 : ℝ) (-1) 1 1 (by norm_num)) • x ≠ x) := by
  refine ⟨⟨order_three _ _ _ _ _ ?_ (by norm_num), noFix _ _ _ _ _ (by norm_num) ?_⟩,
    ⟨order_three _ _ _ _ _ ?_ (by norm_num), noFix _ _ _ _ _ (by norm_num) ?_⟩⟩
  · simp [pow_succ]
  · intro z h
    nlinarith [sq_nonneg (2 * z - 1)]
  · simp [pow_succ]
  · intro z h
    nlinarith [sq_nonneg (2 * z + 1)]

lemma ex7c :
    (orderOf (mk (mat (0 : ZMod 5) 1 (-1) 1 (by decide))) = 3 ∧
      ∀ x : OnePoint (ZMod 5), mk (mat (0 : ZMod 5) 1 (-1) 1 (by decide)) • x ≠ x) ∧
    (∀ g : PGL(2, ZMod 5), orderOf g = 3 → ∀ x : OnePoint (ZMod 5), g • x ≠ x) := by
  refine ⟨⟨order_three _ _ _ _ _ ?_ (by decide), noFix _ _ _ _ _ (by decide) (by decide)⟩, ?_⟩
  · decide
  · intro g hg x hx
    obtain ⟨h, -, rfl⟩ := from_infty x
    have hs : h⁻¹ * g * h ∈ stabilizer PGL(2, ZMod 5) (∞ : OnePoint (ZMod 5)) :=
      (fixes_conj g h _).2 hx
    have hd : orderOf (⟨_, hs⟩ : stabilizer PGL(2, ZMod 5) (∞ : OnePoint (ZMod 5))) = 3 := by
      rw [Subgroup.orderOf_mk, orderOf_conj', hg]
    have := hd ▸ orderOf_dvd_natCard (⟨_, hs⟩ : stabilizer PGL(2, ZMod 5) (∞ : OnePoint (ZMod 5)))
    rw [card_stab_infty, Nat.card_zmod] at this
    omega

lemma ex7cycles :
    let g := mk (mat (0 : ZMod 5) 1 (-1) 1 (by decide))
    g • (∞ : OnePoint (ZMod 5)) = ((0 : ZMod 5) : OnePoint (ZMod 5)) ∧
    g • ((0 : ZMod 5) : OnePoint (ZMod 5)) = ((1 : ZMod 5) : OnePoint (ZMod 5)) ∧
    g • ((1 : ZMod 5) : OnePoint (ZMod 5)) = ∞ ∧
    g • ((2 : ZMod 5) : OnePoint (ZMod 5)) = ((4 : ZMod 5) : OnePoint (ZMod 5)) ∧
    g • ((4 : ZMod 5) : OnePoint (ZMod 5)) = ((3 : ZMod 5) : OnePoint (ZMod 5)) ∧
    g • ((3 : ZMod 5) : OnePoint (ZMod 5)) = ((2 : ZMod 5) : OnePoint (ZMod 5)) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [g, mk_smul, smul_infty_eq_ite, smul_some_eq_ite, mat_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
  all_goals first
    | (rw [ite_eq_left (by decide)])
    | (rw [ite_eq_right (by decide)]; refine congrArg _ ?_; rw [div_eq_iff (by decide)]; decide)

/-- x.grp.linear.projective-line.07.solution -/
theorem ex7 : type_of% @ex7a ∧ type_of% @ex7b ∧ type_of% @ex7c ∧ type_of% @ex7cycles :=
  ⟨ex7a, ex7b, ex7c, ex7cycles⟩

/-! ### Exercise 8 -/

section Eight
variable {F : Type*} [Field F] [DecidableEq F]

lemma aff_one_pow (b : F) (n : ℕ) : (aff 1 b : PGL(2, F)) ^ n = aff 1 ((n : F) * b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, eq_comm, aff, mk_eq_one]
    simp [mat_apply]
  | succ n ih =>
    rw [pow_succ, ih, aff_mul, one_mul]
    congr 1
    push_cast
    simp
    ring

lemma one_fixed_order [Finite F] (g : PGL(2, F)) (hg : g ≠ 1)
    (h : ∃! x : OnePoint F, g • x = x) : orderOf g = ringChar F := by
  obtain ⟨x, hx, hu⟩ := h
  obtain ⟨k, -, rfl⟩ := from_infty x
  have hs : (k⁻¹ * g * k) • (∞ : OnePoint F) = ∞ := (fixes_conj g k _).2 hx
  obtain ⟨a, b, e⟩ := (Set.ext_iff.1 Arche.Lessons.CertFour.LinIwasawa.Stabilisers.stab_infty _).1 hs
  have ha : a = 1 := by
    by_contra ha
    have ha' : (1 : F) - a ≠ 0 := sub_ne_zero.2 fun h => ha (Units.ext h.symm)
    have : (k⁻¹ * g * k) • ((b / (1 - a) : F) : OnePoint F) = ((b / (1 - a) : F) : OnePoint F) := by
      rw [e, aff_coe, coe_eq_coe]
      field_simp
      ring
    have := hu _ ((fixes_conj g k _).1 this)
    exact infty_ne_coe _ (MulAction.injective k this).symm
  subst ha
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F _⟩
  rw [← orderOf_conj' g k]
  apply orderOf_eq_prime
  · rw [e, aff_one_pow, ringChar.Nat.cast_ringChar, zero_mul]
    simpa using (aff_one_pow (0 : F) 0).symm
  · intro h1
    apply hg
    have : k⁻¹ * g * k = k⁻¹ * 1 * k := by rw [h1]; group
    exact mul_left_cancel (mul_right_cancel this)

lemma two_fixed_order [Finite F] (g : PGL(2, F)) (x y : OnePoint F) (hxy : x ≠ y)
    (hx : g • x = x) (hy : g • y = y) : orderOf g ∣ Nat.card F - 1 := by
  obtain ⟨k, hk1, hk2⟩ := (Arche.Lessons.Astra.LinearProjectiveLine1.Ratio.triples F).2.2.1
    ∞ ((0 : F) : OnePoint F) x y (infty_ne_coe _) hxy
  have h1 : (k⁻¹ * g * k) • (∞ : OnePoint F) = ∞ := (fixes_conj g k _).2 (by rw [hk1, hx])
  have h2 : (k⁻¹ * g * k) • ((0 : F) : OnePoint F) = (0 : F) :=
    (fixes_conj g k _).2 (by rw [hk2, hy])
  have hm : k⁻¹ * g * k ∈ (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓
      stabilizer PGL(2, F) ((0 : F) : OnePoint F) : Subgroup PGL(2, F)) := ⟨h1, h2⟩
  have := orderOf_dvd_natCard (⟨_, hm⟩ : (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓
      stabilizer PGL(2, F) ((0 : F) : OnePoint F) : Subgroup PGL(2, F)))
  rwa [Subgroup.orderOf_mk, orderOf_conj', ← Nat.card_congr
    (Arche.Lessons.CertFour.LinIwasawa.Stabilisers.torus F).toEquiv, Nat.card_units] at this

lemma order_p_one_fixed [Finite F] (p k : ℕ) (hp : p.Prime) (hq : Nat.card F = p ^ k)
    (g : PGL(2, F)) (hg : orderOf g = p) : ∃! x : OnePoint F, g • x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hq
    omega
  have hpq : p ∣ Nat.card F := hq ▸ dvd_pow_self p hk
  have : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))
  have hP : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have hnd : ¬ p ∣ Nat.card (OnePoint F) := by
    rw [card_line]
    intro h
    have := (Nat.dvd_add_right hpq).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (OnePoint F) hnd
  have hx' : g • x = x := hx ⟨g, Subgroup.mem_zpowers g⟩
  refine ⟨x, hx', fun y hy => ?_⟩
  by_contra hne
  have := two_fixed_order g y x hne hy hx'
  rw [hg] at this
  have h2 := Nat.dvd_sub hpq this
  rw [Nat.sub_sub_self h1.le] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

lemma neg_witness [Finite F] (hodd : Odd (Nat.card F)) :
    orderOf (aff (-1) 0 : PGL(2, F)) = 2 ∧ 2 ∣ Nat.card F + 1 ∧
    (aff (-1) 0 : PGL(2, F)) • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ∧
    (aff (-1) 0 : PGL(2, F)) • (∞ : OnePoint F) = ∞ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨orderOf_eq_prime ?_ ?_, ?_, ?_, aff_infty _ _⟩
  · rw [pow_two, aff_mul]
    rw [aff, mk_eq_one]
    simp [mat_apply]
  · rw [Ne, aff, mk_eq_one]
    simp [mat_apply]
    exact fun h => one_ne_neg hodd h.symm
  · exact even_iff_two_dvd.1 hodd.add_one
  · rw [aff_coe, mul_zero, zero_add]

lemma true_form [Finite F] (g : PGL(2, F)) (h1 : 1 < orderOf g)
    (h2 : orderOf g ∣ Nat.card F + 1) (h3 : Even (Nat.card F) ∨ 2 < orderOf g) :
    ∀ x : OnePoint F, g • x ≠ x := by
  intro x hx
  have hg : g ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at h1
    omega
  have hq : 1 < Nat.card F := Finite.one_lt_card
  by_cases hu : ∃! y : OnePoint F, g • y = y
  · have ho := one_fixed_order g hg hu
    have : Fintype F := Fintype.ofFinite F
    obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
    have hpq : ringChar F ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card, hn]
      exact dvd_pow_self _ n.pos.ne'
    rw [ho] at h2
    have := (Nat.dvd_add_right hpq).1 h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · have : ∃ y, g • y = y ∧ y ≠ x := by
      by_contra h
      apply hu
      exact ⟨x, hx, fun y hy => by_contra fun hne => h ⟨y, hy, hne⟩⟩
    obtain ⟨y, hy, hne⟩ := this
    have hd := two_fixed_order g x y hne.symm hx hy
    have h4 := Nat.dvd_sub h2 hd
    rw [show Nat.card F + 1 - (Nat.card F - 1) = 2 by omega] at h4
    have h5 := Nat.le_of_dvd two_pos h4
    rcases h3 with he | h3
    · have : orderOf g = 2 := by omega
      rw [this] at hd
      have := even_iff_two_dvd.1 he
      omega
    · omega

end Eight

/-- x.grp.linear.projective-line.08.solution -/
theorem ex8 :
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F] (g : PGL(2, F)), g ≠ 1 →
      ((∃! x : OnePoint F, g • x = x) → orderOf g = ringChar F) ∧
      (∀ x y : OnePoint F, x ≠ y → g • x = x → g • y = y → orderOf g ∣ Nat.card F - 1)) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F] (p k : ℕ), p.Prime → Nat.card F = p ^ k →
      ∀ g : PGL(2, F), orderOf g = p → ∃! x : OnePoint F, g • x = x) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F], Odd (Nat.card F) →
      orderOf (aff (-1) 0 : PGL(2, F)) = 2 ∧ 2 ∣ Nat.card F + 1 ∧
      (aff (-1) 0 : PGL(2, F)) • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ∧
      (aff (-1) 0 : PGL(2, F)) • (∞ : OnePoint F) = ∞) ∧
    ¬ (∀ (F : Type) [Field F] [DecidableEq F] [Finite F] (g : PGL(2, F)), 1 < orderOf g →
      orderOf g ∣ Nat.card F + 1 → ∀ x : OnePoint F, g • x ≠ x) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F] (g : PGL(2, F)), 1 < orderOf g →
      orderOf g ∣ Nat.card F + 1 → Even (Nat.card F) ∨ 2 < orderOf g →
      ∀ x : OnePoint F, g • x ≠ x) := by
  refine ⟨fun F _ _ _ g hg => ⟨one_fixed_order g hg, two_fixed_order g⟩,
    fun F _ _ _ p k hp hq g hg => order_p_one_fixed p k hp hq g hg,
    fun F _ _ _ h => neg_witness h, ?_, fun F _ _ _ g h1 h2 h3 => true_form g h1 h2 h3⟩
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨o, d, f0, -⟩ := neg_witness (F := ZMod 3) (by rw [Nat.card_zmod]; decide)
  exact h (ZMod 3) (aff (-1) 0) (by omega) (by rw [o]; exact d) _ f0

/-! ### Exercise 9 -/

section Nine
variable (F : Type*) [Field F] [DecidableEq F] [Finite F]

/-- The number of fixed points. -/
noncomputable def nfix (g : PGL(2, F)) : ℕ := Nat.card (fixedBy (OnePoint F) g)

variable {F}

instance : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))

lemma nfix_one : nfix F 1 = Nat.card F + 1 := by
  rw [nfix, fixedBy_one_eq_univ, Nat.card_congr (Equiv.Set.univ _), card_line]

lemma nfix_le (g : PGL(2, F)) (hg : g ≠ 1) : nfix F g ≤ 2 := by
  by_contra h
  have : Fintype (fixedBy (OnePoint F) g) := Fintype.ofFinite _
  rw [nfix, Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, c, ab, ac, bc⟩ := (Fintype.two_lt_card_iff (α := fixedBy (OnePoint F) g)).1 (by omega)
  apply hg
  let T : Arche.Lessons.CertFour.LinIwasawa.Line.Triple F := ⟨![a.1, b.1, c.1], by
    have ab' := Subtype.coe_injective.ne ab
    have ac' := Subtype.coe_injective.ne ac
    have bc' := Subtype.coe_injective.ne bc
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  apply eq_one_of_smul (T := T)
  ext i : 1
  fin_cases i
  · exact a.2
  · exact b.2
  · exact c.2

lemma nfix_eq_one_iff (g : PGL(2, F)) : nfix F g = 1 ↔ ∃! x : OnePoint F, g • x = x := by
  rw [nfix, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, hx, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, fun y => Subtype.ext (h _ y.2)⟩

lemma nfix_conj (g k : PGL(2, F)) : nfix F (k * g * k⁻¹) = nfix F g := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm k⁻¹) fun x => ?_)
  change (k * g * k⁻¹) • x = x ↔ g • k⁻¹ • x = k⁻¹ • x
  rw [mul_smul, mul_smul, eq_inv_smul_iff]

/-- The elements other than 1 that fix only `∞` are the translations. -/
lemma only_infty :
    Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1 ∧ g • (∞ : OnePoint F) = ∞}
      = Nat.card F - 1 := by
  rw [← Nat.card_units]
  have ne1 : ∀ b : F, b ≠ 0 → (aff 1 b : PGL(2, F)) ≠ 1 := by
    intro b hb h
    rw [aff, mk_eq_one] at h
    exact hb h.1
  have only : ∀ b : F, b ≠ 0 → nfix F (aff 1 b) = 1 := by
    intro b hb
    rw [nfix_eq_one_iff]
    refine ⟨∞, aff_infty _ _, fun x hx => ?_⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      rw [aff_coe, coe_eq_coe] at hx
      simp at hx
      exact (hb hx).elim
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun u : Fˣ => ⟨aff 1 (u : F), ne1 _ u.ne_zero, only _ u.ne_zero, aff_infty _ _⟩) ⟨?_, ?_⟩)
  · intro u v e
    exact Units.ext (aff_injective (Subtype.ext_iff.mp e)).2
  · rintro ⟨g, hg, hn, hi⟩
    obtain ⟨a, b, rfl⟩ := (Set.ext_iff.1 Arche.Lessons.CertFour.LinIwasawa.Stabilisers.stab_infty g).1 hi
    have ha : a = 1 := by
      by_contra ha
      have ha' : (1 : F) - a ≠ 0 := sub_ne_zero.2 fun h => ha (Units.ext h.symm)
      have : (aff a b) • ((b / (1 - a) : F) : OnePoint F) = ((b / (1 - a) : F) : OnePoint F) := by
        rw [aff_coe, coe_eq_coe]
        field_simp
        ring
      have u := (nfix_eq_one_iff _).1 hn
      exact infty_ne_coe _ (u.unique hi this)
    subst ha
    have hb : b ≠ 0 := by
      rintro rfl
      apply hg
      rw [aff, mk_eq_one]
      simp [mat_apply]
    exact ⟨Units.mk0 b hb, rfl⟩

lemma count_one :
    Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1} = (Nat.card F + 1) * (Nat.card F - 1) := by
  have : Fintype (OnePoint F) := Fintype.ofFinite _
  have e : {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1} ≃
      Σ x : OnePoint F, {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1 ∧ g • x = x} :=
    Equiv.ofBijective (fun g => ⟨((nfix_eq_one_iff g.1).1 g.2.2).choose, g.1, g.2.1, g.2.2,
        ((nfix_eq_one_iff g.1).1 g.2.2).choose_spec.1⟩) (by
      constructor
      · intro a b h
        have := congrArg (fun s : Σ x : OnePoint F,
          {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1 ∧ g • x = x} => s.2.1) h
        exact Subtype.ext this
      · rintro ⟨x, g, hg, hn, hx⟩
        refine ⟨⟨g, hg, hn⟩, ?_⟩
        have hc : ((nfix_eq_one_iff g).1 hn).choose = x :=
          ((nfix_eq_one_iff g).1 hn).unique ((nfix_eq_one_iff g).1 hn).choose_spec.1 hx
        subst hc
        rfl)
  have each (x : OnePoint F) :
      Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1 ∧ g • x = x} = Nat.card F - 1 := by
    obtain ⟨k, -, rfl⟩ := from_infty x
    rw [← only_infty (F := F)]
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj k).toEquiv fun g => ?_)
    change _ ↔ k * g * k⁻¹ ≠ 1 ∧ nfix F (k * g * k⁻¹) = 1 ∧ (k * g * k⁻¹) • k • (∞ : OnePoint F) = k • ∞
    rw [nfix_conj, Ne, Ne, conj_eq_one_iff, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [each, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_line]

lemma orbits_line : Nat.card (Quotient (orbitRel PGL(2, F) (OnePoint F))) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quotient.mk _ ∞⟩⟩
  refine Quotient.ind₂ fun x y => Quotient.sound (orbitRel_apply.2 ?_)
  exact (Arche.Lessons.Astra.LinearProjectiveLine1.Ratio.triples F).2.2.2.1 y x

lemma orbits_pairs :
    Nat.card (Quotient (orbitRel PGL(2, F) (OnePoint F × OnePoint F))) = 2 := by
  let f : Quotient (orbitRel PGL(2, F) (OnePoint F × OnePoint F)) → Bool :=
    Quotient.lift (fun p => decide (p.1 = p.2)) (by
      intro a b h
      obtain ⟨g, rfl⟩ := orbitRel_apply.1 h
      change decide (g • b.1 = g • b.2) = decide (b.1 = b.2)
      simp only [smul_left_cancel_iff])
  have hf : Function.Bijective f := by
    constructor
    · refine Quotient.ind₂ fun a b h => Quotient.sound (orbitRel_apply.2 ?_)
      change decide (a.1 = a.2) = decide (b.1 = b.2) at h
      rw [decide_eq_decide] at h
      by_cases ha : a.1 = a.2
      · have hb := h.1 ha
        obtain ⟨g, hg⟩ := (Arche.Lessons.Astra.LinearProjectiveLine1.Ratio.triples F).2.2.2.1 b.1 a.1
        refine ⟨g, Prod.ext hg ?_⟩
        change g • b.2 = a.2
        rw [← hb, ← ha]; exact hg
      · have hb := mt h.2 ha
        obtain ⟨g, h1, h2⟩ := (Arche.Lessons.Astra.LinearProjectiveLine1.Ratio.triples F).2.2.1
          b.1 b.2 a.1 a.2 hb ha
        exact ⟨g, Prod.ext h1 h2⟩
    · intro b
      cases b
      · exact ⟨Quotient.mk _ (∞, ((0 : F) : OnePoint F)),
          decide_eq_false (infty_ne_coe (0 : F))⟩
      · exact ⟨Quotient.mk _ (∞, ∞), decide_eq_true rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_bool]

lemma burnside (X : Type*) [MulAction PGL(2, F) X] [Finite X] [Fintype PGL(2, F)] :
    ∑ g : PGL(2, F), Nat.card (fixedBy X g) =
      Nat.card (Quotient (orbitRel PGL(2, F) X)) * Nat.card PGL(2, F) := by
  classical
  have : Fintype X := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group PGL(2, F) X
  simp only [← Nat.card_eq_fintype_card] at h
  exact h

lemma nfix_pairs (g : PGL(2, F)) :
    Nat.card (fixedBy (OnePoint F × OnePoint F) g) = nfix F g ^ 2 := by
  rw [pow_two, nfix, ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun p => ?_).trans (Equiv.subtypeProdEquivProd))
  exact Prod.ext_iff

lemma ex9all :
    (∀ [Fintype PGL(2, F)], ∑ g : PGL(2, F), nfix F g = Nat.card PGL(2, F) ∧
      ∑ g : PGL(2, F), nfix F g ^ 2 = 2 * Nat.card PGL(2, F)) ∧
    Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 2}
      = (Nat.card F + 1) * Nat.card F * (Nat.card F - 2) / 2 ∧
    Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1} = Nat.card F ^ 2 - 1 ∧
    Nat.card {g : PGL(2, F) // nfix F g = 0} = Nat.card F ^ 2 * (Nat.card F - 1) / 2 := by
  have sums : ∀ [Fintype PGL(2, F)], ∑ g : PGL(2, F), nfix F g = Nat.card PGL(2, F) ∧
      ∑ g : PGL(2, F), nfix F g ^ 2 = 2 * Nat.card PGL(2, F) := by
    intro _
    constructor
    · have := burnside (F := F) (OnePoint F)
      rwa [orbits_line, one_mul] at this
    · have := burnside (F := F) (OnePoint F × OnePoint F)
      rw [orbits_pairs] at this
      simpa only [nfix_pairs] using this
  refine ⟨sums, ?_⟩
  classical
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  have card_sub (P : PGL(2, F) → Prop) [DecidablePred P] :
      Nat.card {g // P g} = ∑ g, if P g then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h1 := count_one (F := F)
  have hsum := (sums).1
  have point (g : PGL(2, F)) : nfix F g =
      (if g = 1 then Nat.card F + 1 else 0) + (if g ≠ 1 ∧ nfix F g = 1 then 1 else 0)
        + 2 * (if g ≠ 1 ∧ nfix F g = 2 then 1 else 0) := by
    by_cases hg : g = 1
    · subst hg; simp [nfix_one]
    · have := nfix_le g hg
      simp only [hg, ite_false, ne_eq, not_false_eq_true, true_and, zero_add]
      split_ifs <;> omega
  have total (g : PGL(2, F)) : (1 : ℕ) =
      (if g = 1 then 1 else 0) + (if g ≠ 1 ∧ nfix F g = 1 then 1 else 0)
        + (if g ≠ 1 ∧ nfix F g = 2 then 1 else 0) + (if nfix F g = 0 then 1 else 0) := by
    by_cases hg : g = 1
    · subst hg; simp [nfix_one]
    · have := nfix_le g hg
      simp only [hg, ite_false, ne_eq, not_false_eq_true, true_and, zero_add]
      split_ifs <;> omega
  have S := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => point g)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← card_sub,
    ← card_sub, Finset.sum_ite_eq' Finset.univ (1 : PGL(2, F))] at S
  simp only [Finset.mem_univ, ite_true] at S
  have T := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => total g)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← card_sub,
    ← card_sub, ← card_sub, ← card_sub, Nat.card_unique] at T
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at T
  have hG := card_pgl (F := F)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 2 := ⟨Nat.card F - 2, by omega⟩
  rw [h1] at S T ⊢
  rw [hG] at S T
  rw [hr] at S T ⊢
  simp only [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at S T ⊢
  have e1 : (r + 2) ^ 2 - 1 = (r + 2 + 1) * (r + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  have e2 : (r + 2 + 1) * (r + 2) * r =
      2 * Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 2} := by
    have : (r + 2 + 1) * (r + 2) * (r + 1) =
        (r + 2 + 1) + (r + 2 + 1) * (r + 1) + (r + 2 + 1) * (r + 2) * r := by ring
    omega
  refine ⟨by omega, e1.symm, ?_⟩
  have e3 : (r + 2) ^ 2 * (r + 1) = 2 * Nat.card {g : PGL(2, F) // nfix F g = 0} := by
    have a : 2 * ((r + 2 + 1) * (r + 2) * (r + 1)) =
        2 + 2 * ((r + 2 + 1) * (r + 1)) + (r + 2 + 1) * (r + 2) * r + (r + 2) ^ 2 * (r + 1) := by
      ring
    omega
  omega

end Nine

/-- x.grp.linear.projective-line.09.solution -/
theorem ex9 (F : Type*) [Field F] [DecidableEq F] [Finite F] [Fintype PGL(2, F)] :
    (Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 2}
      = (Nat.card F + 1) * Nat.card F * (Nat.card F - 2) / 2 ∧
    Nat.card {g : PGL(2, F) // g ≠ 1 ∧ nfix F g = 1} = Nat.card F ^ 2 - 1 ∧
    Nat.card {g : PGL(2, F) // nfix F g = 0} = Nat.card F ^ 2 * (Nat.card F - 1) / 2 ∧
    nfix F 1 = Nat.card F + 1) ∧
    ((∑ g : PGL(2, F), (nfix F g : ℚ)) / Nat.card PGL(2, F) = 1 ∧
      (∑ g : PGL(2, F), (nfix F g : ℚ) ^ 2) / Nat.card PGL(2, F) = 2) ∧
    (Nat.card (Quotient (orbitRel PGL(2, F) (OnePoint F))) = 1 ∧
      Nat.card (Quotient (orbitRel PGL(2, F) (OnePoint F × OnePoint F))) = 2 ∧
      (∀ g : PGL(2, F), Nat.card (fixedBy (OnePoint F × OnePoint F) g) = nfix F g ^ 2)) := by
  obtain ⟨s, a, b, c⟩ := ex9all (F := F)
  have h0 : (Nat.card PGL(2, F) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := PGL(2, F))).ne'
  refine ⟨⟨a, b, c, nfix_one⟩, ⟨?_, ?_⟩, orbits_line, orbits_pairs, nfix_pairs⟩
  · rw [div_eq_one_iff_eq h0]
    exact_mod_cast (s).1
  · rw [div_eq_iff h0]
    exact_mod_cast (s).2

/-! ### Exercise 10 -/

section Ten
variable {F : Type*} [Field F] [DecidableEq F]

lemma invol_iff (h2 : (2 : F) ≠ 0) (A : GL (Fin 2) F) :
    orderOf (mk A) = 2 ↔ A 0 0 + A 1 1 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sq : mk A ^ 2 = 1 ↔ A 0 0 * A 0 1 + A 0 1 * A 1 1 = 0 ∧ A 1 0 * A 0 0 + A 1 1 * A 1 0 = 0 ∧
      A 0 0 * A 0 0 + A 0 1 * A 1 0 = A 1 0 * A 0 1 + A 1 1 * A 1 1 := by
    have e : ∀ i j, (A ^ 2 : GL (Fin 2) F) i j = A i 0 * A 0 j + A i 1 * A 1 j := by
      intro i j
      rw [pow_two, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← map_pow, mk_eq_one, e, e, e, e]
  have d := det_ne A
  rw [orderOf_eq_prime_iff, sq, Ne, mk_eq_one]
  constructor
  · rintro ⟨⟨h1, h3, h4⟩, hn⟩
    by_contra ht
    have b0 : A 0 1 = 0 := by
      refine (mul_eq_zero.1 (show A 0 1 * (A 0 0 + A 1 1) = 0 by linear_combination h1)).resolve_right ht
    have c0 : A 1 0 = 0 := by
      refine (mul_eq_zero.1 (show A 1 0 * (A 0 0 + A 1 1) = 0 by linear_combination h3)).resolve_right ht
    have ad : A 0 0 = A 1 1 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1
        (show (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 by linear_combination h4)).resolve_right ht)
    exact hn ⟨b0, c0, ad⟩
  · intro ht
    have hd : A 1 1 = -A 0 0 := by linear_combination ht
    refine ⟨⟨by rw [hd]; ring, by rw [hd]; ring, by rw [hd]; ring⟩, ?_⟩
    rintro ⟨b0, c0, ad⟩
    have a0 : A 0 0 = 0 := by
      have : (2 : F) * A 0 0 = 0 := by linear_combination ht + ad
      exact (mul_eq_zero.1 this).resolve_left h2
    exact d (by rw [a0, b0]; ring)

lemma two_of_odd [Finite F] (h : Odd (Nat.card F)) : (2 : F) ≠ 0 := by
  intro h2
  exact one_ne_neg h (by linear_combination h2)

lemma no_one_fixed [Finite F] (hodd : Odd (Nat.card F)) (g : PGL(2, F)) (hg : orderOf g = 2) :
    nfix F g ≠ 1 := by
  intro h
  have g1 : g ≠ 1 := by
    rintro rfl
    simp at hg
  have := one_fixed_order g g1 ((nfix_eq_one_iff g).1 h)
  rw [hg] at this
  have : CharP F 2 := this ▸ ringChar.charP F
  exact two_of_odd hodd (by exact_mod_cast CharP.cast_eq_zero F 2)

/-- Exactly one involution fixes two given points. -/
lemma unique_invol [Finite F] (hodd : Odd (Nat.card F)) (x y : OnePoint F) (hxy : x ≠ y) :
    ∃! g : PGL(2, F), orderOf g = 2 ∧ g • x = x ∧ g • y = y := by
  obtain ⟨k, hk1, hk2⟩ := (Arche.Lessons.Astra.LinearProjectiveLine1.Ratio.triples F).2.2.1
    ∞ ((0 : F) : OnePoint F) x y (infty_ne_coe _) hxy
  obtain ⟨o, -, f0, fi⟩ := neg_witness (F := F) hodd
  have conj : ∀ g : PGL(2, F), k⁻¹ * (k * g * k⁻¹) * k = g := fun g => by group
  refine ⟨k * aff (-1) 0 * k⁻¹, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← orderOf_conj' _ k, conj, o]
  · rw [← hk1, mul_smul, inv_smul_smul, mul_smul, fi]
  · rw [← hk2, mul_smul, inv_smul_smul, mul_smul, f0]
  · rintro g ⟨hg, gx, gy⟩
    have h1 : (k⁻¹ * g * k) • (∞ : OnePoint F) = ∞ := (fixes_conj g k _).2 (by rw [hk1, gx])
    have h3 : (k⁻¹ * g * k) • ((0 : F) : OnePoint F) = (0 : F) :=
      (fixes_conj g k _).2 (by rw [hk2, gy])
    obtain ⟨a, b, e⟩ := (Set.ext_iff.1 Arche.Lessons.CertFour.LinIwasawa.Stabilisers.stab_infty _).1 h1
    rw [e] at h3
    have b0 := Arche.Lessons.CertFour.LinIwasawa.Stabilisers.aff_fix_zero.1 h3
    have ho : orderOf (aff a b : PGL(2, F)) = 2 := by rw [← e, orderOf_conj', hg]
    have := (invol_iff (two_of_odd hodd) (mat (a : F) b 0 1 (by simp))).1 ho
    have ha : a = -1 := by
      apply Units.ext
      simp [mat_apply] at this
      push_cast
      linear_combination this
    have : k⁻¹ * g * k = aff (-1) 0 := by rw [e, ha, b0]
    rw [← this]
    group

lemma count_two [Finite F] (hodd : Odd (Nat.card F)) :
    Nat.card {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 2}
      = Nat.card F * (Nat.card F + 1) / 2 := by
  classical
  have : Fintype (OnePoint F) := Fintype.ofFinite _
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  let I := {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 2}
  let P := {p : OnePoint F × OnePoint F // p.1 ≠ p.2}
  have hP : Nat.card P = (Nat.card F + 1) * Nat.card F := by
    have e : P ≃ (Fin 2 ↪ OnePoint F) :=
      { toFun := fun p => ⟨![p.1.1, p.1.2], by
          intro i j h
          have := p.2
          fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
        invFun := fun f => ⟨(f 0, f 1), f.injective.ne (by decide)⟩
        left_inv := fun p => rfl
        right_inv := fun f => by
          ext i : 1
          fin_cases i <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      ← Nat.card_eq_fintype_card, card_line, Fintype.card_fin]
    simp [Nat.descFactorial, mul_comm]
  have left : Nat.card (Σ g : I, {p : P // g.1 • p.1.1 = p.1.1 ∧ g.1 • p.1.2 = p.1.2})
      = Nat.card I * 2 := by
    have each (g : I) : Nat.card {p : P // g.1 • p.1.1 = p.1.1 ∧ g.1 • p.1.2 = p.1.2} = 2 := by
      have e : {p : P // g.1 • p.1.1 = p.1.1 ∧ g.1 • p.1.2 = p.1.2} ≃
          (Fin 2 ↪ fixedBy (OnePoint F) g.1) :=
        { toFun := fun p => ⟨![⟨p.1.1.1, p.2.1⟩, ⟨p.1.1.2, p.2.2⟩], by
            intro i j h
            have := p.1.2
            fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, Ne.symm]⟩
          invFun := fun f => ⟨⟨((f 0).1, (f 1).1),
            fun h => f.injective.ne (by decide : (0 : Fin 2) ≠ 1) (Subtype.ext h)⟩,
            (f 0).2, (f 1).2⟩
          left_inv := fun p => rfl
          right_inv := fun f => by
            ext i : 1
            fin_cases i <;> rfl }
      have : Fintype (fixedBy (OnePoint F) g.1) := Fintype.ofFinite _
      have h2 : Fintype.card (fixedBy (OnePoint F) g.1) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact g.2.2
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, h2,
        Fintype.card_fin]
      rfl
    have : Fintype I := Fintype.ofFinite _
    rw [Nat.card_sigma]
    simp only [each, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have right : Nat.card (Σ g : I, {p : P // g.1 • p.1.1 = p.1.1 ∧ g.1 • p.1.2 = p.1.2})
      = Nat.card P := by
    refine Nat.card_congr (Equiv.ofBijective (fun s => s.2.1) ⟨?_, ?_⟩)
    · rintro ⟨g, p, hp⟩ ⟨g', p', hp'⟩ h
      change p = p' at h
      subst h
      have : g = g' := Subtype.ext ((unique_invol hodd _ _ p.2).unique
        ⟨g.2.1, hp.1, hp.2⟩ ⟨g'.2.1, hp'.1, hp'.2⟩)
      subst this
      rfl
    · intro p
      obtain ⟨g, ⟨o, h1, h2⟩, -⟩ := unique_invol hodd _ _ p.2
      have g1 : g ≠ 1 := by
        rintro rfl
        simp at o
      have le := nfix_le g g1
      have ge : 1 < nfix F g := by
        have : Fintype (fixedBy (OnePoint F) g) := Fintype.ofFinite _
        rw [nfix, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
        exact ⟨⟨_, h1⟩, ⟨_, h2⟩, fun h => p.2 (Subtype.ext_iff.1 h)⟩
      exact ⟨⟨⟨g, o, by omega⟩, p, h1, h2⟩, rfl⟩
  have key : Nat.card I * 2 = Nat.card F * (Nat.card F + 1) := by
    rw [← left, right, hP, mul_comm]
  change Nat.card I = _
  omega

lemma count_all [Finite F] (hodd : Odd (Nat.card F)) :
    Nat.card {g : PGL(2, F) // orderOf g = 2} = Nat.card F ^ 2 := by
  classical
  have : Fintype F := Fintype.ofFinite _
  let T := {t : F × F × F // t.1 ^ 2 + t.2.1 * t.2.2 ≠ 0}
  have h2 := two_of_odd hodd
  have hZ : Nat.card {t : F × F × F // t.1 ^ 2 + t.2.1 * t.2.2 = 0} = Nat.card F ^ 2 := by
    have fib (a : F) : Nat.card {p : F × F // p.1 * p.2 = -a ^ 2}
        = if a = 0 then 2 * Nat.card F - 1 else Nat.card F - 1 := by
      split_ifs with ha
      · subst ha
        have e : {p : F × F // ¬ p.1 * p.2 = -(0 : F) ^ 2} ≃ Fˣ × Fˣ :=
          { toFun := fun p => by
              have h : p.1.1 * p.1.2 ≠ 0 := by simpa using p.2
              exact (Units.mk0 _ (left_ne_zero_of_mul h), Units.mk0 _ (right_ne_zero_of_mul h))
            invFun := fun u => ⟨(u.1, u.2), by
              simp⟩
            left_inv := fun p => rfl
            right_inv := fun u => Prod.ext (Units.ext rfl) (Units.ext rfl) }
        have c := Fintype.card_subtype_compl (fun p : F × F => p.1 * p.2 = -(0 : F) ^ 2)
        simp only [← Nat.card_eq_fintype_card] at c
        rw [Nat.card_congr e, Nat.card_prod, Nat.card_units, Nat.card_prod] at c
        have le : Nat.card {p : F × F // p.1 * p.2 = -(0 : F) ^ 2} ≤ Nat.card F * Nat.card F := by
          rw [← Nat.card_prod]
          exact Nat.card_le_card_of_injective _ Subtype.val_injective
        have hq : 1 < Nat.card F := Finite.one_lt_card
        obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 1 := ⟨Nat.card F - 1, by omega⟩
        rw [hr] at c le ⊢
        simp only [Nat.add_sub_cancel] at c
        have : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by ring
        omega
      · have hs : -a ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 ha)
        rw [← Nat.card_units]
        symm
        refine Nat.card_congr (Equiv.ofBijective
          (fun u : Fˣ => ⟨((u : F), -a ^ 2 / u), mul_div_cancel₀ _ u.ne_zero⟩) ⟨?_, ?_⟩)
        · intro u v h
          exact Units.ext (congrArg (fun p : {p : F × F // p.1 * p.2 = -a ^ 2} => p.1.1) h)
        · rintro ⟨⟨b, c⟩, h⟩
          have b0 : b ≠ 0 := left_ne_zero_of_mul (h.symm ▸ hs : b * c ≠ 0)
          refine ⟨Units.mk0 b b0, Subtype.ext (Prod.ext rfl ?_)⟩
          change -a ^ 2 / b = c
          rw [div_eq_iff b0, mul_comm c, h]
    have e : {t : F × F × F // t.1 ^ 2 + t.2.1 * t.2.2 = 0} ≃
        Σ a : F, {p : F × F // p.1 * p.2 = -a ^ 2} :=
      { toFun := fun t => ⟨t.1.1, t.1.2, by linear_combination t.2⟩
        invFun := fun s => ⟨(s.1, s.2.1), by
          change s.1 ^ 2 + s.2.1.1 * s.2.1.2 = 0
          linear_combination s.2.2⟩
        left_inv := fun t => rfl
        right_inv := fun s => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [fib]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), ite_eq_left rfl,
      Finset.sum_congr rfl (fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul]
    have hq : 1 < Nat.card F := Finite.one_lt_card
    obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 1 := ⟨Nat.card F - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    ring
  have hT : Nat.card T = Nat.card F ^ 2 * (Nat.card F - 1) := by
    have c := Fintype.card_subtype_compl (fun t : F × F × F => t.1 ^ 2 + t.2.1 * t.2.2 = 0)
    simp only [← Nat.card_eq_fintype_card] at c
    rw [hZ, Nat.card_prod, Nat.card_prod] at c
    change Nat.card T = _ at c
    rw [c, Nat.mul_sub_one]
    congr 1
    ring
  have det (t : T) : t.1.1 * (-t.1.1) - t.1.2.1 * t.1.2.2 ≠ 0 := by
    intro h
    exact t.2 (by linear_combination -h)
  let M (t : T) : GL (Fin 2) F := mat t.1.1 t.1.2.1 t.1.2.2 (-t.1.1) (det t)
  have invM (t : T) : orderOf (mk (M t)) = 2 := by
    rw [invol_iff h2]
    exact add_neg_cancel t.1.1
  let I := {g : PGL(2, F) // orderOf g = 2}
  let f : T → I := fun t => ⟨mk (M t), invM t⟩
  have fibre (g : I) : Nat.card {t : T // f t = g} = Nat.card F - 1 := by
    obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective g.1
    have tr : A 0 0 + A 1 1 = 0 := (invol_iff h2 A).1 (by rw [hA]; exact g.2)
    have d11 : A 1 1 = -A 0 0 := by linear_combination tr
    have d := det_ne A
    have mem (u : Fˣ) : (A 0 0 * u) ^ 2 + (A 0 1 * u) * (A 1 0 * u) ≠ 0 := by
      intro h
      have : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (u : F) ^ 2 = 0 := by
        rw [d11]; linear_combination -h
      exact (mul_ne_zero d (pow_ne_zero 2 u.ne_zero)) this
    let t (u : Fˣ) : T := ⟨(A 0 0 * u, A 0 1 * u, A 1 0 * u), mem u⟩
    have ft (u : Fˣ) : f (t u) = g := by
      apply Subtype.ext
      change mk (M (t u)) = g.1
      rw [← hA, eq_comm, mk_eq]
      refine ⟨u, fun i j => ?_⟩
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · change A 1 1 * u = -(A 0 0 * u)
        rw [d11]; ring
    rw [← Nat.card_units]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun u : Fˣ => ⟨t u, ft u⟩) ⟨?_, ?_⟩)
    · intro u v h
      have h' := congrArg (fun s : {t : T // f t = g} => s.1.1) h
      have h1 : A 0 0 * u = A 0 0 * v := congrArg Prod.fst h'
      have h3 : A 0 1 * u = A 0 1 * v := congrArg (fun p => p.2.1) h'
      have h4 : A 1 0 * u = A 1 0 * v := congrArg (fun p => p.2.2) h'
      apply Units.ext
      by_contra hne
      have z : ∀ x : F, x * u = x * v → x = 0 := fun x hx => by
        by_contra x0
        exact hne (mul_left_cancel₀ x0 hx)
      exact d (by rw [z _ h1, z _ h3]; ring)
    · rintro ⟨s, hs⟩
      have e : mk A = mk (M s) := by rw [hA]; exact (congrArg Subtype.val hs).symm
      obtain ⟨u, hu⟩ := mk_eq.1 e
      refine ⟨u, Subtype.ext (Subtype.ext ?_)⟩
      exact Prod.ext (hu 0 0) (Prod.ext (hu 0 1) (hu 1 0))
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  have : Fintype I := Fintype.ofFinite _
  have total : Nat.card T = Nat.card I * (Nat.card F - 1) := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
    simp only [fibre, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.eq_of_mul_eq_mul_right (by omega) (total.symm.trans hT)

lemma square_test [Finite F] (hodd : Odd (Nat.card F)) (A : GL (Fin 2) F) (tr : A 0 0 + A 1 1 = 0) :
    (nfix F (mk A) = 2 ↔ IsSquare (-(A 0 0 * A 1 1 - A 0 1 * A 1 0))) ∧
    (nfix F (mk A) = 0 ↔ ¬ IsSquare (-(A 0 0 * A 1 1 - A 0 1 * A 1 0))) := by
  have h2 := two_of_odd hodd
  have o : orderOf (mk A) = 2 := (invol_iff h2 A).2 tr
  have g1 : mk A ≠ 1 := by
    intro h
    rw [h] at o
    simp at o
  have le := nfix_le _ g1
  have n1 := no_one_fixed hodd _ o
  set s := -(A 0 0 * A 1 1 - A 0 1 * A 1 0) with hs
  have hD : Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.Delta A = 2 ^ 2 * s := by
    unfold Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.Delta
    rw [tr, hs]; ring
  have D0 : Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.Delta A ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (pow_ne_zero 2 h2) (neg_ne_zero.2 (det_ne A))
  have sq : IsSquare (Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.Delta A) ↔ IsSquare s := by
    rw [hD]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r / 2, ?_⟩
      field_simp
      linear_combination hr
    · rintro ⟨r, hr⟩
      exact ⟨2 * r, by rw [hr]; ring⟩
  have q := (((Arche.Lessons.Astra.LinearProjectiveLine1.Fixed.quadratic A).2.2.2 g1).2 h2)
  have pos : IsSquare s → nfix F (mk A) = 2 := by
    intro h
    obtain ⟨x, y, hxy, hf⟩ := q.1 (sq.2 h) D0
    have ge : 1 < nfix F (mk A) := by
      have : Fintype (fixedBy (OnePoint F) (mk A)) := Fintype.ofFinite _
      rw [nfix, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
      exact ⟨⟨x, (hf x).2 (Or.inl rfl)⟩, ⟨y, (hf y).2 (Or.inr rfl)⟩,
        fun h => hxy (Subtype.ext_iff.1 h)⟩
    omega
  have neg : ¬ IsSquare s → nfix F (mk A) = 0 := by
    intro h
    have none := q.2.2 (mt sq.1 h)
    have : IsEmpty (fixedBy (OnePoint F) (mk A)) := ⟨fun x => none x.1 x.2⟩
    exact Nat.card_of_isEmpty
  by_cases h : IsSquare s
  · have := pos h
    exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun e => by omega, fun e => (e h).elim⟩⟩
  · have := neg h
    exact ⟨⟨fun e => by omega, fun e => (h e).elim⟩, ⟨fun _ => h, fun _ => this⟩⟩

end Ten

/-- x.grp.linear.projective-line.10.solution -/
theorem ex10 (F : Type*) [Field F] [DecidableEq F] [Finite F] (hodd : Odd (Nat.card F)) :
    (∀ A : GL (Fin 2) F, orderOf (mk A) = 2 ↔ A 0 0 + A 1 1 = 0) ∧
    Nat.card {g : PGL(2, F) // orderOf g = 2} = Nat.card F ^ 2 ∧
    Nat.card {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 2}
      = Nat.card F * (Nat.card F + 1) / 2 ∧
    Nat.card {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 1} = 0 ∧
    Nat.card {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 0}
      = Nat.card F * (Nat.card F - 1) / 2 ∧
    (∀ A : GL (Fin 2) F, A 0 0 + A 1 1 = 0 →
      (nfix F (mk A) = 2 ↔ IsSquare (-(A 0 0 * A 1 1 - A 0 1 * A 1 0))) ∧
      (nfix F (mk A) = 0 ↔ ¬ IsSquare (-(A 0 0 * A 1 1 - A 0 1 * A 1 0)))) := by
  classical
  have one : Nat.card {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 1} = 0 := by
    have : IsEmpty {g : PGL(2, F) // orderOf g = 2 ∧ nfix F g = 1} :=
      ⟨fun g => no_one_fixed hodd _ g.2.1 g.2.2⟩
    exact Nat.card_of_isEmpty
  refine ⟨invol_iff (two_of_odd hodd), count_all hodd, count_two hodd, one, ?_, square_test hodd⟩
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  have card_sub (P : PGL(2, F) → Prop) [DecidablePred P] :
      Nat.card {g // P g} = ∑ g, if P g then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have split (g : PGL(2, F)) : (if orderOf g = 2 then 1 else 0 : ℕ) =
      (if orderOf g = 2 ∧ nfix F g = 2 then 1 else 0) +
      (if orderOf g = 2 ∧ nfix F g = 0 then 1 else 0) := by
    by_cases o : orderOf g = 2
    · have g1 : g ≠ 1 := by
        rintro rfl
        simp at o
      have le := nfix_le g g1
      have n1 := no_one_fixed hodd g o
      simp only [o, true_and, ite_true]
      split_ifs <;> omega
    · simp [o]
  have S := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => split g)
  rw [Finset.sum_add_distrib, ← card_sub, ← card_sub, ← card_sub, count_all hodd,
    count_two hodd] at S
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 1 := ⟨Nat.card F - 1, by omega⟩
  rw [hr] at S ⊢
  rw [Nat.add_sub_cancel]
  have ev : 2 ∣ (r + 1) * r := by
    rw [mul_comm]
    exact even_iff_two_dvd.1 (Nat.even_mul_succ_self r)
  have a : (r + 1) * (r + 1 + 1) = (r + 1) * r + 2 * (r + 1) := by ring
  have b : (r + 1) ^ 2 = (r + 1) * r + (r + 1) := by ring
  omega

/-! ### Exercise 12 -/

open Arche.Lessons.Astra.LinearProjectiveLine1.Ratio in
/-- x.grp.linear.projective-line.12.solution -/
theorem ex12 (F : Type*) [Field F] [DecidableEq F] (Q : Quad F) :
    (∃! g : PGL(2, F), g • Q 0 = Q 1 ∧ g • Q 1 = Q 0 ∧ g • Q 2 = Q 3 ∧ g • Q 3 = Q 2) ∧
    (∀ g : PGL(2, F), g • Q 0 = Q 1 → g • Q 1 = Q 0 → g • Q 2 = Q 3 → g • Q 3 = Q 2 →
      g ^ 2 = 1) ∧
    (cr ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).toEmbedding.trans Q) = cr Q ∧
      cr ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans Q) = cr Q ∧
      cr ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2).toEmbedding.trans Q) = cr Q) := by
  have cert := crossRatio F
  have ex : ∀ R : Quad F, ∃ g : PGL(2, F), g • R 0 = R 1 ∧ g • R 1 = R 0 ∧ g • R 2 = R 3 ∧
      g • R 3 = R 2 := by
    intro R
    obtain ⟨h, hh⟩ := (cert.2.2.2.1 (canonical (cr R)) R).1.2 (cert.2.2.2.2.1 (cr R))
    have l0 : (cr R).1 ≠ 0 := (cr R).2.1
    have l1 : (cr R).1 ≠ 1 := (cr R).2.2
    set l := (cr R).1 with hl
    let k : PGL(2, F) := mk (mat 0 l 1 0 (by simpa using l0))
    have k0 : k • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
      simp only [k, mk_smul, smul_infty_eq_ite, mat_apply]; simp
    have k1 : k • ((0 : F) : OnePoint F) = ∞ := by
      simp only [k, mk_smul, smul_some_eq_ite, mat_apply]; simp
    have k2 : k • ((1 : F) : OnePoint F) = (l : OnePoint F) := by
      simp only [k, mk_smul, smul_some_eq_ite, mat_apply]; simp
    have k3 : k • (l : OnePoint F) = ((1 : F) : OnePoint F) := by
      simp only [k, mk_smul, smul_some_eq_ite, mat_apply]; simp [l0]
    have e : ∀ i, R i = h • canonical (cr R) i := fun i => (DFunLike.congr_fun hh i).symm
    have c0 : canonical (cr R) 0 = ∞ := rfl
    have c1 : canonical (cr R) 1 = ((0 : F) : OnePoint F) := rfl
    have c2 : canonical (cr R) 2 = ((1 : F) : OnePoint F) := rfl
    have c3 : canonical (cr R) 3 = (l : OnePoint F) := rfl
    refine ⟨h * k * h⁻¹, ?_, ?_, ?_, ?_⟩ <;>
      rw [e, mul_smul, mul_smul, inv_smul_smul, e]
    · rw [c0, c1, k0]
    · rw [c1, c0, k1]
    · rw [c2, c3, k2]
    · rw [c3, c2, k3]
  have inv : ∀ (R S : Quad F) (g : PGL(2, F)), (∀ i, g • R i = S i) → cr S = cr R := by
    intro R S g h
    have : g • R = S := by
      ext i : 1
      exact h i
    rw [← this, cert.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := ex Q
    refine ⟨g, hg, fun g' hg' => ?_⟩
    apply smul_left_cancel (T := head Q)
    ext i : 1
    fin_cases i
    · exact hg'.1.trans hg.1.symm
    · exact hg'.2.1.trans hg.2.1.symm
    · exact hg'.2.2.1.trans hg.2.2.1.symm
  · intro g h0 h1 h2 h3
    apply eq_one_of_smul (T := head Q)
    ext i : 1
    fin_cases i
    · change g ^ 2 • Q 0 = Q 0
      rw [pow_two, mul_smul, h0, h1]
    · change g ^ 2 • Q 1 = Q 1
      rw [pow_two, mul_smul, h1, h0]
    · change g ^ 2 • Q 2 = Q 2
      rw [pow_two, mul_smul, h2, h3]
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨g, h0, h1, h2, h3⟩ := ex Q
      apply inv _ _ g
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · obtain ⟨g, h0, h1, h2, h3⟩ := ex ((Equiv.swap (1 : Fin 4) 2).toEmbedding.trans Q)
      change g • Q 0 = Q 2 at h0
      change g • Q 2 = Q 0 at h1
      change g • Q 1 = Q 3 at h2
      change g • Q 3 = Q 1 at h3
      apply inv _ _ g
      intro i
      fin_cases i
      · exact h0
      · exact h2
      · exact h1
      · exact h3
    · obtain ⟨g, h0, h1, h2, h3⟩ := ex (((Equiv.swap (1 : Fin 4) 3) * Equiv.swap 2 3).toEmbedding.trans Q)
      change g • Q 0 = Q 3 at h0
      change g • Q 3 = Q 0 at h1
      change g • Q 1 = Q 2 at h2
      change g • Q 2 = Q 1 at h3
      apply inv _ _ g
      intro i
      fin_cases i
      · exact h0
      · exact h2
      · exact h3
      · exact h1

/-! ### Exercise 11 -/

open Arche.Lessons.Astra.LinearProjectiveLine1.Ratio

section Eleven
variable {F : Type*} [Field F] [DecidableEq F]

/-- The six values. -/
def V (l : F) : Finset F := {l, l⁻¹, 1 - l, (1 - l)⁻¹, (l - 1) / l, l / (l - 1)}

def re (s : Equiv.Perm (Fin 4)) (Q : Quad F) : Quad F := s.toEmbedding.trans Q

lemma cr_swaps (R : Quad F) :
    (cr (re (Equiv.swap 0 1) R)).1 = (cr R).1⁻¹ ∧
    (cr (re (Equiv.swap 1 2) R)).1 = 1 - (cr R).1 ∧
    (cr (re (Equiv.swap 2 3) R)).1 = (cr R).1⁻¹ := by
  have cert := crossRatio F
  obtain ⟨h, hh⟩ := (cert.2.2.2.1 (canonical (cr R)) R).1.2 (cert.2.2.2.2.1 (cr R))
  have key (s : Equiv.Perm (Fin 4)) : cr (re s R) = cr (re s (canonical (cr R))) := by
    have : h • re s (canonical (cr R)) = re s R := by
      ext i : 1
      exact DFunLike.congr_fun hh (s i)
    rw [← this, cert.2.2.1]
  have l0 : (cr R).1 ≠ 0 := (cr R).2.1
  have c0 : canonical (cr R) 0 = ∞ := rfl
  have c1 : canonical (cr R) 1 = ((0 : F) : OnePoint F) := rfl
  have c2 : canonical (cr R) 2 = ((1 : F) : OnePoint F) := rfl
  have c3 : canonical (cr R) 3 = ((cr R).1 : OnePoint F) := rfl
  have app (s : Equiv.Perm (Fin 4)) (i : Fin 4) : re s (canonical (cr R)) i = canonical (cr R) (s i) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [key, cert.2.1]
    simp only [app, show Equiv.swap (0 : Fin 4) 1 0 = 1 by decide,
      show Equiv.swap (0 : Fin 4) 1 1 = 0 by decide, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
      show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide, c0, c1, c2, c3]
    simp
  · rw [key, cert.2.1]
    simp only [app, show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 4) 2 1 = 2 by decide, show Equiv.swap (1 : Fin 4) 2 2 = 1 by decide,
      show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide, c0, c1, c2, c3]
    simp [div_neg]
  · rw [key, cert.2.1]
    simp only [app, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide, show Equiv.swap (2 : Fin 4) 3 2 = 3 by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 by decide, c0, c1, c2, c3]
    simp

lemma V_closed (l x : F) (l0 : l ≠ 0) (l1 : l ≠ 1) (hx : x ∈ V l) : x⁻¹ ∈ V l ∧ 1 - x ∈ V l := by
  have a : l - 1 ≠ 0 := sub_ne_zero.2 l1
  have b : 1 - l ≠ 0 := sub_ne_zero.2 l1.symm
  have e1 : 1 - l⁻¹ = (l - 1) / l := by field_simp
  have e2 : 1 - (1 - l)⁻¹ = l / (l - 1) := by
    field_simp
    ring
  have e3 : 1 - (l - 1) / l = l⁻¹ := by
    field_simp
    ring
  have e4 : 1 - l / (l - 1) = (1 - l)⁻¹ := by
    field_simp
    ring
  have e5 : ((l - 1) / l)⁻¹ = l / (l - 1) := inv_div _ _
  have e6 : (l / (l - 1))⁻¹ = (l - 1) / l := inv_div _ _
  simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [e1]
  · simp
  · simp [e2]
  · simp [e3, e5]
  · simp [e4, e6]

lemma image_values (Q : Quad F) :
    Finset.univ.image (fun s => (cr (re s Q)).1) = V (cr Q).1 := by
  have l0 : (cr Q).1 ≠ 0 := (cr Q).2.1
  have l1 : (cr Q).1 ≠ 1 := (cr Q).2.2
  have comp (s t : Equiv.Perm (Fin 4)) (R : Quad F) : re (s * t) R = re t (re s R) := rfl
  apply Finset.Subset.antisymm
  · have all (s : Equiv.Perm (Fin 4)) : (cr (re s Q)).1 ∈ V (cr Q).1 := by
      have hs : s ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top _
      induction hs using Submonoid.closure_induction_right with
      | one => exact Finset.mem_insert_self _ _
      | mul_right s _ t ht ih =>
        obtain ⟨i, rfl⟩ := ht
        rw [comp]
        have w := cr_swaps (re s Q)
        have c := V_closed _ _ l0 l1 ih
        fin_cases i
        · change (cr (re (Equiv.swap 0 1) (re s Q))).1 ∈ _
          rw [w.1]; exact c.1
        · change (cr (re (Equiv.swap 1 2) (re s Q))).1 ∈ _
          rw [w.2.1]; exact c.2
        · change (cr (re (Equiv.swap 2 3) (re s Q))).1 ∈ _
          rw [w.2.2]; exact c.1
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    exact all s
  · intro x hx
    rw [Finset.mem_image]
    have a : (cr Q).1 - 1 ≠ 0 := sub_ne_zero.2 l1
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h]
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · exact ⟨Equiv.swap 0 1, Finset.mem_univ _, (cr_swaps Q).1⟩
    · exact ⟨Equiv.swap 1 2, Finset.mem_univ _, (cr_swaps Q).2.1⟩
    · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, Finset.mem_univ _, ?_⟩
      rw [comp, (cr_swaps _).1, (cr_swaps _).2.1]
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Finset.mem_univ _, ?_⟩
      rw [comp, (cr_swaps _).2.1, (cr_swaps _).1]
      field_simp
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1, Finset.mem_univ _, ?_⟩
      rw [comp, comp, (cr_swaps _).1, (cr_swaps _).2.1, (cr_swaps _).1]
      have e : 1 - (cr Q).1⁻¹ = ((cr Q).1 - 1) / (cr Q).1 := by field_simp
      rw [e, inv_div]

/-- The set-stabiliser of the four points. -/
def Stab (Q : Quad F) : Set (PGL(2, F)) := {g | ∃ s : Equiv.Perm (Fin 4), ∀ i, g • Q i = Q (s i)}

lemma stab_card (Q : Quad F) :
    Nat.card {s : Equiv.Perm (Fin 4) // cr (re s Q) = cr Q} = Nat.card (Stab Q) ∧
    Nat.card (Stab Q) * (V (cr Q).1).card = 24 := by
  have cert := crossRatio F
  have iff (s : Equiv.Perm (Fin 4)) (g : PGL(2, F)) : g • Q = re s Q ↔ ∀ i, g • Q i = Q (s i) :=
    ⟨fun h i => DFunLike.congr_fun h i, fun h => by ext i : 1; exact h i⟩
  have ex (s : {s : Equiv.Perm (Fin 4) // cr (re s Q) = cr Q}) : ∃ g : PGL(2, F), g • Q = re s.1 Q :=
    (cert.2.2.2.1 Q (re s.1 Q)).1.2 s.2.symm
  have first : Nat.card {s : Equiv.Perm (Fin 4) // cr (re s Q) = cr Q} = Nat.card (Stab Q) := by
    refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨(ex s).choose, s.1,
      (iff _ _).1 (ex s).choose_spec⟩) ⟨?_, ?_⟩)
    · intro s t h
      have e : (ex s).choose = (ex t).choose := Subtype.ext_iff.1 h
      apply Subtype.ext
      ext i : 1
      apply Q.injective
      have h1 := (iff _ _).1 (ex s).choose_spec i
      have h2 := (iff _ _).1 (ex t).choose_spec i
      rw [e] at h1
      exact h1.symm.trans h2
    · rintro ⟨g, s, hs⟩
      have e : g • Q = re s Q := (iff _ _).2 hs
      have c : cr (re s Q) = cr Q := by rw [← e, cert.2.2.1]
      refine ⟨⟨s, c⟩, Subtype.ext ?_⟩
      have h1 := (ex ⟨s, c⟩).choose_spec
      exact Arche.Lessons.CertFour.LinIwasawa.Line.smul_left_cancel (T := head Q)
        (congrArg head (h1.trans e.symm))
  refine ⟨first, ?_⟩
  classical
  have fib : ∀ x ∈ V (cr Q).1,
      (Finset.univ.filter fun s => (cr (re s Q)).1 = x).card = Nat.card (Stab Q) := by
    intro x hx
    rw [← image_values] at hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← first, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight t⁻¹) fun s => ?_)
    have key : (cr (re s Q)) = cr (re t Q) ↔ cr (re (s * t⁻¹) Q) = cr Q := by
      have e1 : (cr (re t Q) = cr (re s Q)) ↔ ∃ g : PGL(2, F), g • re t Q = re s Q :=
        (cert.2.2.2.1 _ _).1.symm
      have e2 : (cr Q = cr (re (s * t⁻¹) Q)) ↔ ∃ g : PGL(2, F), g • Q = re (s * t⁻¹) Q :=
        (cert.2.2.2.1 _ _).1.symm
      rw [eq_comm, e1, eq_comm, e2]
      refine exists_congr fun g => ?_
      constructor
      · intro h
        ext i : 1
        have := DFunLike.congr_fun h (t⁻¹ i)
        change g • Q (t (t⁻¹ i)) = Q (s (t⁻¹ i)) at this
        rwa [show t (t⁻¹ i) = i from t.apply_symm_apply i] at this
      · intro h
        ext i : 1
        have := DFunLike.congr_fun h (t i)
        change g • Q (t i) = Q (s (t⁻¹ (t i))) at this
        rwa [show t⁻¹ (t i) = i from t.symm_apply_apply i] at this
    rw [Subtype.ext_iff] at key
    exact key
  have S := Finset.card_eq_sum_card_image (fun s => (cr (re s Q)).1) Finset.univ
  rw [image_values, Finset.sum_congr rfl fib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at S
  rw [mul_comm, ← S]
  rfl

lemma generic_ne (l : F) (l0 : l ≠ 0) (l1 : l ≠ 1) (h1 : l ^ 2 ≠ 1) (h2 : 2 * l ≠ 1) (h3 : l ≠ 2)
    (h4 : l ^ 2 - l + 1 ≠ 0) : (V l).card = 6 := by
  have a : l - 1 ≠ 0 := sub_ne_zero.2 l1
  have b : 1 - l ≠ 0 := sub_ne_zero.2 l1.symm
  have n1 : l ≠ l⁻¹ := fun h => h1 (by field_simp at h; linear_combination h)
  have n2 : l ≠ 1 - l := fun h => h2 (by linear_combination h)
  have n3 : l ≠ (1 - l)⁻¹ := fun h => h4 (by field_simp at h; linear_combination -h)
  have n4 : l ≠ (l - 1) / l := fun h => h4 (by field_simp at h; linear_combination h)
  have n5 : l ≠ l / (l - 1) := fun h => h3 (by
    field_simp at h
    linear_combination h)
  have n6 : l⁻¹ ≠ 1 - l := fun h => h4 (by field_simp at h; linear_combination h)
  have n7 : l⁻¹ ≠ (1 - l)⁻¹ := fun h => h2 (by
    have := inv_injective h
    linear_combination this)
  have n8 : l⁻¹ ≠ (l - 1) / l := fun h => h3 (by field_simp at h; linear_combination -h)
  have n9 : l⁻¹ ≠ l / (l - 1) := fun h => h4 (by field_simp at h; linear_combination -h)
  have m1 : 1 - l ≠ (1 - l)⁻¹ := fun h => by
    field_simp at h
    have : l * (l - 2) = 0 := by linear_combination h
    exact h3 (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left l0))
  have m2 : 1 - l ≠ (l - 1) / l := fun h => h1 (by
    field_simp at h
    have : (1 - l) * (l + 1) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left b
    linear_combination (l - 1) * this)
  have m3 : 1 - l ≠ l / (l - 1) := fun h => h4 (by field_simp at h; linear_combination -h)
  have m4 : (1 - l)⁻¹ ≠ (l - 1) / l := fun h => h4 (by field_simp at h; linear_combination h)
  have m5 : (1 - l)⁻¹ ≠ l / (l - 1) := fun h => h1 (by
    field_simp at h
    have e : (1 - l) * (l + 1) = 0 := by linear_combination -h
    have := (mul_eq_zero.1 e).resolve_left b
    linear_combination (l - 1) * this)
  have m6 : (l - 1) / l ≠ l / (l - 1) := fun h => h2 (by field_simp at h; linear_combination -h)
  unfold V
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  all_goals repeat' constructor
  all_goals assumption

/-- The values when `λ` is `-1`, `2` or `1/2`. -/
lemma V_harmonic (l : F) (h : l = -1 ∨ l = 2 ∨ l = 2⁻¹) (h2 : (2 : F) ≠ 0) :
    V l = {-1, 2, 2⁻¹} := by
  have m : (-1 : F)⁻¹ = -1 := by rw [inv_neg, inv_one]
  have a : (1 : F) - -1 = 2 := by ring
  have b : (1 : F) - 2 = -1 := by ring
  have c : (1 : F) - 2⁻¹ = 2⁻¹ := by
    field_simp
    ring
  have d : ((-1 : F) - 1) / -1 = 2 := by ring
  have e : (-1 : F) / (-1 - 1) = 2⁻¹ := by
    rw [show (-1 : F) - 1 = -2 by ring, neg_div_neg_eq, one_div]
  have f : ((2 : F) - 1) / 2 = 2⁻¹ := by
    rw [show (2 : F) - 1 = 1 by ring, one_div]
  have g : (2 : F) / (2 - 1) = 2 := by
    rw [show (2 : F) - 1 = 1 by ring, div_one]
  have i : (2⁻¹ - 1) / (2⁻¹ : F) = -1 := by
    field_simp
    ring
  have j : (2⁻¹ : F) / (2⁻¹ - 1) = -1 := by
    rw [← inv_div, i, m]
  rcases h with rfl | rfl | rfl <;> (ext x; simp only [V, Finset.mem_insert, Finset.mem_singleton])
  · rw [m, a, d, e]; tauto
  · rw [b, m, f, g]; tauto
  · rw [inv_inv, c, inv_inv, i, j]; tauto

lemma V_cube (l : F) (l0 : l ≠ 0) (h : l ^ 2 - l + 1 = 0) : V l = {l, l⁻¹} := by
  have l1 : l ≠ 1 := by
    rintro rfl
    exact one_ne_zero (show (1 : F) = 0 by linear_combination h)
  have a : l - 1 ≠ 0 := sub_ne_zero.2 l1
  have b : 1 - l ≠ 0 := sub_ne_zero.2 l1.symm
  have i : l⁻¹ = 1 - l := by
    field_simp
    linear_combination h
  have c : (1 - l)⁻¹ = l := by rw [← i, inv_inv]
  have d : (l - 1) / l = l := by
    field_simp
    linear_combination -h
  have e : l / (l - 1) = 1 - l := by rw [← inv_div, d, i]
  ext x
  simp only [V, Finset.mem_insert, Finset.mem_singleton, d, e, ← i, inv_inv]
  tauto

lemma cube_ne_inv (l : F) (l0 : l ≠ 0) (h : l ^ 2 - l + 1 = 0) (h3 : (3 : F) ≠ 0) : l ≠ l⁻¹ := by
  intro e
  field_simp at e
  have : l = 2 := by linear_combination -h + e
  subst this
  exact h3 (by linear_combination h)

end Eleven

lemma ex11a :
    let Q : Quad (ZMod 7) := ⟨![((0 : ZMod 7) : OnePoint (ZMod 7)), ((1 : ZMod 7) : OnePoint (ZMod 7)),
      ((2 : ZMod 7) : OnePoint (ZMod 7)), ((3 : ZMod 7) : OnePoint (ZMod 7))], by
        intro i j h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (coe_eq_coe.1 h) (by decide)⟩
    (cr Q).1 = 6 ∧ V (6 : ZMod 7) = {6, 2, 4} ∧ V (cr Q).1 = {6, 2, 4} ∧
    V (3 : ZMod 7) = {3, 5} ∧ (∀ x : ZMod 7, x ^ 2 - x + 1 = 0 ↔ x = 3 ∨ x = 5) ∧
    (∀ x : ZMod 7, x ≠ 0 → x ≠ 1 → x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 3 ∨ x = 5) := by
  intro Q
  have c : (cr Q).1 = 6 := by
    rw [(crossRatio (ZMod 7)).2.1]
    change gap ((3 : ZMod 7) : OnePoint (ZMod 7)) ((1 : ZMod 7) : OnePoint (ZMod 7)) *
      gap ((2 : ZMod 7) : OnePoint (ZMod 7)) ((0 : ZMod 7) : OnePoint (ZMod 7)) /
      (gap ((3 : ZMod 7) : OnePoint (ZMod 7)) ((0 : ZMod 7) : OnePoint (ZMod 7)) *
      gap ((2 : ZMod 7) : OnePoint (ZMod 7)) ((1 : ZMod 7) : OnePoint (ZMod 7))) = 6
    simp only [gap_coe]
    rw [div_eq_iff (by decide)]
    decide
  have v3 : V (3 : ZMod 7) = {3, 5} := by
    rw [V_cube (3 : ZMod 7) (by decide) (by decide)]
    have : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
    rw [this]
  have v6 : V (6 : ZMod 7) = {6, 2, 4} := by
    have h6 : (6 : ZMod 7) = -1 := by decide
    have h4 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    rw [V_harmonic (6 : ZMod 7) (Or.inl h6) (by decide), h4, ← h6]
  exact ⟨c, v6, c ▸ v6, v3, by decide, by decide⟩

lemma ex11b (F : Type*) [Field F] [DecidableEq F] (l : F) (l0 : l ≠ 0) (l1 : l ≠ 1) :
    ((2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ((V l).card < 6 ↔ (l = -1 ∨ l = 2 ∨ l = 2⁻¹) ∨ l ^ 2 - l + 1 = 0) ∧
      (l = -1 ∨ l = 2 ∨ l = 2⁻¹ → (V l).card = 3) ∧
      (l ^ 2 - l + 1 = 0 → (V l).card = 2 ∧ V l = {l, l⁻¹})) ∧
    ((3 : F) = 0 → ((V l).card < 6 ↔ l = -1) ∧ (l = -1 → (V l).card = 1)) ∧
    ((2 : F) = 0 → ((V l).card < 6 ↔ l ^ 2 + l + 1 = 0) ∧ (l ^ 2 + l + 1 = 0 → (V l).card = 2)) := by
  have le : (V l).card ≤ 6 := Finset.card_le_six
  have sqne : l ^ 2 = 1 → l = -1 := fun h => by
    rcases sq_eq_one_iff.1 h with h | h
    · exact (l1 h).elim
    · exact h
  refine ⟨fun h2 h3 => ?_, fun h3 => ?_, fun h2 => ?_⟩
  · have harm : (l = -1 ∨ l = 2 ∨ l = 2⁻¹) → (V l).card = 3 := by
      intro h
      have a : (-1 : F) ≠ 2 := fun e => h3 (by linear_combination -e)
      have b : (-1 : F) ≠ 2⁻¹ := fun e => h2 (by
        exfalso
        have : (-1 : F) * 2 = 1 := by rw [e]; exact inv_mul_cancel₀ h2
        exact h3 (by linear_combination -this))
      have c : (2 : F) ≠ 2⁻¹ := fun e => by
        have : (2 : F) * 2 = 1 := by
          nth_rewrite 1 [e]
          exact inv_mul_cancel₀ h2
        exact h3 (by linear_combination this)
      rw [V_harmonic l h h2, Finset.card_insert_of_notMem (by simp [a, b]),
        Finset.card_pair c]
    have cube : l ^ 2 - l + 1 = 0 → (V l).card = 2 ∧ V l = {l, l⁻¹} := by
      intro h
      have e := V_cube l l0 h
      exact ⟨by rw [e, Finset.card_pair (cube_ne_inv l l0 h h3)], e⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, harm, cube⟩
    · by_contra hn
      simp only [not_or] at hn
      obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hn
      have := generic_ne l l0 l1 (fun e => n1 (sqne e))
        (fun e => n3 (eq_inv_of_mul_eq_one_right e)) n2 n4
      omega
    · rcases h with h | h
      · rw [harm h]; norm_num
      · rw [(cube h).1]; norm_num
  · have h2 : (2 : F) ≠ 0 := fun e => one_ne_zero (show (1 : F) = 0 by linear_combination h3 - e)
    have two : (2 : F) = -1 := by linear_combination h3
    have half : (2 : F)⁻¹ = -1 := by rw [two, inv_neg, inv_one]
    have one : l = -1 → (V l).card = 1 := by
      intro h
      rw [V_harmonic l (Or.inl h) h2, two, inv_neg, inv_one]
      simp
    refine ⟨⟨fun h => ?_, fun h => by rw [one h]; norm_num⟩, one⟩
    by_contra n1
    have := generic_ne l l0 l1 (fun e => n1 (sqne e))
      (fun e => n1 (by rw [eq_inv_of_mul_eq_one_right e, half]))
      (by rw [two]; exact n1)
      (fun e => n1 (by
        have : (l + 1) ^ 2 = 0 := by linear_combination e + l * h3
        exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 this)))
    omega
  · have two : l ^ 2 + l + 1 = 0 → (V l).card = 2 := by
      intro h
      have h' : l ^ 2 - l + 1 = 0 := by linear_combination h - l * h2
      have h3 : (3 : F) ≠ 0 := fun e => one_ne_zero (show (1 : F) = 0 by linear_combination e - h2)
      rw [V_cube l l0 h', Finset.card_pair (cube_ne_inv l l0 h' h3)]
    refine ⟨⟨fun h => ?_, fun h => by rw [two h]; norm_num⟩, two⟩
    by_contra n4
    have := generic_ne l l0 l1
      (fun e => by
        have m : l = -1 := sqne e
        exact l1 (by rw [m]; linear_combination -h2))
      (fun e => one_ne_zero (show (1 : F) = 0 by linear_combination l * h2 - e))
      (by rw [h2]; exact l0)
      (fun e => n4 (by linear_combination e + l * h2))
    omega

lemma ex11four (F : Type*) [Field F] (h2 : (2 : F) = 0) :
    (∃ w : F, w ^ 2 + w + 1 = 0) ↔ ∃ S : Subfield F, Nat.card S = 4 := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    have neg (x : F) : -x = x := by linear_combination -x * h2
    have w0 : w ≠ 0 := fun e => one_ne_zero (show (1 : F) = 0 by
      rw [e] at hw; linear_combination hw)
    have w1 : w ≠ 1 := fun e => one_ne_zero (show (1 : F) = 0 by
      rw [e] at hw; linear_combination hw - h2)
    have ww : w * w = w + 1 := by linear_combination hw - (w + 1) * h2
    have d (x : F) : x + x = 0 := by linear_combination x * h2
    let E : Finset F := {0, 1, w, w + 1}
    have mem (x : F) : x ∈ E ↔ x = 0 ∨ x = 1 ∨ x = w ∨ x = w + 1 := by simp [E]
    have add (x y : F) (hx : x ∈ E) (hy : y ∈ E) : x + y ∈ E := by
      rw [mem] at *
      rcases hx with h | h | h | h <;> rcases hy with k | k | k | k <;> rw [h, k]
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inl (d _)
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h2)))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inl (d _)
      · exact Or.inr (Or.inl (by linear_combination w * h2))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h2)))
      · exact Or.inr (Or.inl (by linear_combination w * h2))
      · exact Or.inl (d _)
    have mul (x y : F) (hx : x ∈ E) (hy : y ∈ E) : x * y ∈ E := by
      rw [mem] at *
      rcases hx with h | h | h | h <;> rcases hy with k | k | k | k <;> rw [h, k]
      · exact Or.inl (by ring)
      · exact Or.inl (by ring)
      · exact Or.inl (by ring)
      · exact Or.inl (by ring)
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr ww))
      · exact Or.inr (Or.inl (by linear_combination hw - h2))
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inr (Or.inl (by linear_combination hw - h2))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination hw)))
    have inv (x : F) (hx : x ∈ E) : x⁻¹ ∈ E := by
      have i1 : w⁻¹ = w + 1 := inv_eq_of_mul_eq_one_right (by linear_combination hw - h2)
      rw [mem] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [E]
      · simp [E]
      · rw [mem, i1]; simp
      · rw [← i1, inv_inv]; simp [E]
    let S : Subfield F :=
      { carrier := E
        zero_mem' := by simp [E]
        one_mem' := by simp [E]
        add_mem' := fun a b => add _ _ a b
        neg_mem' := fun {x} a => by rw [neg x]; exact a
        mul_mem' := fun a b => mul _ _ a b
        inv_mem' := fun x a => inv x a }
    refine ⟨S, ?_⟩
    have c : E.card = 4 := by
      have a : (0 : F) ≠ w + 1 := fun e => w1 (by linear_combination -e - h2)
      have b : (1 : F) ≠ w + 1 := fun e => w0 (by linear_combination -e)
      have c' : w ≠ w + 1 := fun e => one_ne_zero (show (1 : F) = 0 by linear_combination -e)
      simp only [E]
      rw [Finset.card_insert_of_notMem (by simp [w0.symm, a]),
        Finset.card_insert_of_notMem (by simp [w1.symm, b]), Finset.card_pair c']
    change Nat.card (E : Set F) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, c]
  · rintro ⟨S, hS⟩
    have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype S := Fintype.ofFinite _
    have : ∃ x : S, x ≠ 0 ∧ x ≠ 1 := by
      by_contra h
      have : Fintype.card S ≤ ({0, 1} : Finset S).card := by
        apply Finset.card_le_card
        intro x _
        by_contra hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact h ⟨x, hx⟩
      have h2 : ({0, 1} : Finset S).card ≤ 2 := Finset.card_le_two
      rw [← Nat.card_eq_fintype_card] at this
      omega
    obtain ⟨x, x0, x1⟩ := this
    have p := FiniteField.pow_card_sub_one_eq_one x x0
    rw [← Nat.card_eq_fintype_card, hS] at p
    have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination p
    have q := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 x1)
    refine ⟨(x : F), ?_⟩
    exact_mod_cast congrArg (fun y : S => (y : F)) q

lemma ex11c (F : Type*) [Field F] [DecidableEq F] (Q : Quad F) :
    (∀ g ∈ Stab Q, ∃! s : Equiv.Perm (Fin 4), ∀ i, g • Q i = Q (s i)) ∧
    (∀ (g h : PGL(2, F)) (s : Equiv.Perm (Fin 4)), (∀ i, g • Q i = Q (s i)) →
      (∀ i, h • Q i = Q (s i)) → g = h) ∧
    (∀ s : Equiv.Perm (Fin 4), (∃ g : PGL(2, F), ∀ i, g • Q i = Q (s i)) ↔ cr (re s Q) = cr Q) ∧
    Nat.card (Stab Q) * (V (cr Q).1).card = 24 ∧
    ((2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ((cr Q).1 = -1 ∨ (cr Q).1 = 2 ∨ (cr Q).1 = 2⁻¹ → Nat.card (Stab Q) = 8)) ∧
    ((3 : F) ≠ 0 → (cr Q).1 ^ 2 - (cr Q).1 + 1 = 0 → Nat.card (Stab Q) = 12) ∧
    ((3 : F) = 0 → (cr Q).1 = -1 → Nat.card (Stab Q) = 24) ∧
    ((V (cr Q).1).card = 6 → Nat.card (Stab Q) = 4 ∧
      ∀ s : Equiv.Perm (Fin 4), (∃ g : PGL(2, F), ∀ i, g • Q i = Q (s i)) ↔
        s = 1 ∨ s = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ s = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
          s = Equiv.swap 0 3 * Equiv.swap 1 2) := by
  have cert := crossRatio F
  have l0 : (cr Q).1 ≠ 0 := (cr Q).2.1
  have l1 : (cr Q).1 ≠ 1 := (cr Q).2.2
  have count := (stab_card Q).2
  have inj (g h : PGL(2, F)) (s : Equiv.Perm (Fin 4)) (a : ∀ i, g • Q i = Q (s i))
      (b : ∀ i, h • Q i = Q (s i)) : g = h := by
    apply Arche.Lessons.CertFour.LinIwasawa.Line.smul_left_cancel (T := head Q)
    ext i : 1
    exact (a i.castSucc).trans (b i.castSucc).symm
  have iff (s : Equiv.Perm (Fin 4)) :
      (∃ g : PGL(2, F), ∀ i, g • Q i = Q (s i)) ↔ cr (re s Q) = cr Q := by
    rw [eq_comm, ← (cert.2.2.2.1 _ _).1]
    refine exists_congr fun g => ⟨fun h => by ext i : 1; exact h i,
      fun h i => DFunLike.congr_fun h i⟩
  have B := ex11b F _ l0 l1
  refine ⟨?_, inj, iff, count, ?_, ?_, ?_, ?_⟩
  · rintro g ⟨s, hs⟩
    refine ⟨s, hs, fun t ht => ?_⟩
    ext i : 1
    exact Q.injective ((ht i).symm.trans (hs i))
  · intro h2 h3 h
    rw [(B.1 h2 h3).2.1 h] at count
    omega
  · intro h3 h
    have : (V (cr Q).1).card = 2 := by
      rw [V_cube _ l0 h, Finset.card_pair (cube_ne_inv _ l0 h h3)]
    rw [this] at count
    omega
  · intro h3 h
    rw [(B.2.1 h3).2 h] at count
    omega
  · intro h
    rw [h] at count
    have c4 : Nat.card (Stab Q) = 4 := by omega
    refine ⟨c4, fun s => ?_⟩
    classical
    rw [iff]
    let K : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
    have K4 : K.card = 4 := by decide
    have klein := (ex12 F Q).2.2
    have sub : K ⊆ Finset.univ.filter fun s => cr (re s Q) = cr Q := by
      intro t ht
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases ht with rfl | rfl | rfl | rfl
      · rfl
      · exact klein.1
      · exact klein.2.1
      · exact klein.2.2
    have eq : K = Finset.univ.filter fun s => cr (re s Q) = cr Q := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, (stab_card Q).1, c4, K4]
    have := Finset.ext_iff.1 eq s
    simp only [K, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at this
    exact this.symm

/-- x.grp.linear.projective-line.11.solution -/
theorem ex11 : type_of% @ex11a ∧ type_of% @ex11b ∧ type_of% @ex11four ∧ type_of% @ex11c :=
  ⟨ex11a, ex11b, ex11four, ex11c⟩

/-! ### Exercise 13 -/

section Thirteen
variable {F : Type*} [Field F]

lemma span_eq_iff {W : Type*} [AddCommGroup W] [Module F W] (x y : W) :
    Submodule.span F {x} = Submodule.span F {y} ↔ ∃ c : Fˣ, c • x = y :=
  Submodule.span_singleton_eq_span_singleton

lemma step6 (u : Module.Basis (Fin 2) F (Fin 2 → F)) (d : F) :
    Submodule.span F {d⁻¹ • u 0 + u 1} = Submodule.span F {u 0 + u 1} ↔ d = 1 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (span_eq_iff _ _).1 h
    have h0 := congrArg (fun x => u.repr x 0) hc
    have h1 := congrArg (fun x => u.repr x 1) hc
    simp [Units.smul_def] at h0 h1
    rw [h1, Units.val_one, one_mul] at h0
    exact inv_eq_one.1 h0
  · rintro rfl
    simp

lemma steps (v u : Module.Basis (Fin 2) F (Fin 2 → F)) :
    let A : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := v.equiv u (Equiv.refl _)
    let δ := LinearMap.det A.toLinearMap
    let A' := v.constr F ![δ⁻¹ • u 0, u 1]
    δ ≠ 0 ∧ A (v 0) = u 0 ∧ A (v 1) = u 1 ∧
    (Submodule.span F {v 0}).map A.toLinearMap = Submodule.span F {u 0} ∧
    (Submodule.span F {v 1}).map A.toLinearMap = Submodule.span F {u 1} ∧
    (Submodule.span F {v 0 + v 1}).map A.toLinearMap = Submodule.span F {u 0 + u 1} ∧
    LinearMap.det A' = 1 ∧
    (Submodule.span F {v 0}).map A' = Submodule.span F {u 0} ∧
    (Submodule.span F {v 1}).map A' = Submodule.span F {u 1} ∧
    (Submodule.span F {v 0 + v 1}).map A' = Submodule.span F {δ⁻¹ • u 0 + u 1} ∧
    ((Submodule.span F {v 0 + v 1}).map A' = Submodule.span F {u 0 + u 1} ↔ δ = 1) := by
  intro A δ A'
  have d0 : δ ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
  have a0 : A (v 0) = u 0 := v.equiv_apply 0 u (Equiv.refl _)
  have a1 : A (v 1) = u 1 := v.equiv_apply 1 u (Equiv.refl _)
  have b0 : A' (v 0) = δ⁻¹ • u 0 := by simp [A']
  have b1 : A' (v 1) = u 1 := by simp [A']
  have image (f : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) (x : Fin 2 → F) :
      (Submodule.span F {x}).map f = Submodule.span F {f x} := by
    rw [Submodule.map_span, Set.image_singleton]
  have sum : (Submodule.span F {v 0 + v 1}).map A' = Submodule.span F {δ⁻¹ • u 0 + u 1} := by
    rw [image, map_add, b0, b1]
  have det' : LinearMap.det A' = 1 := by
    let D := v.constr F ![δ⁻¹ • v 0, v 1]
    have e : A' = A.toLinearMap ∘ₗ D := by
      apply v.ext
      intro i
      fin_cases i
      · change A' (v 0) = A (D (v 0))
        rw [b0, show D (v 0) = δ⁻¹ • v 0 by simp [D], _root_.map_smul, a0]
      · change A' (v 1) = A (D (v 1))
        rw [b1, show D (v 1) = v 1 by simp [D], a1]
    have dD : LinearMap.det D = δ⁻¹ := by
      rw [← LinearMap.det_toMatrix v, det_fin_two]
      simp [LinearMap.toMatrix_apply, D]
    rw [e, LinearMap.det_comp, dD]
    exact mul_inv_cancel₀ d0
  refine ⟨d0, a0, a1, ?_, ?_, ?_, det', ?_, ?_, sum, ?_⟩
  · rw [image]; exact congrArg (fun x => Submodule.span F {x}) a0
  · rw [image]; exact congrArg (fun x => Submodule.span F {x}) a1
  · rw [image, map_add]
    exact congrArg₂ (fun x y => Submodule.span F {x + y}) a0 a1
  · rw [image, b0]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (inv_ne_zero d0)) _
  · rw [image, b1]
  · rw [sum]; exact step6 u δ

lemma rescale_both (u : Module.Basis (Fin 2) F (Fin 2 → F)) (d μ : F) (hd : d ≠ 0) (hμ : μ ≠ 0) :
    Submodule.span F {μ • u 0 + μ • u 1} = Submodule.span F {u 0 + u 1} ∧
    ((∃ m : F, m ^ 2 * d = 1) ↔ IsSquare d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← smul_add]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hμ) _
  · rintro ⟨m, hm⟩
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    refine ⟨m⁻¹, ?_⟩
    field_simp
    linear_combination hm
  · rintro ⟨r, rfl⟩
    have r0 : r ≠ 0 := left_ne_zero_of_mul hd
    exact ⟨r⁻¹, by field_simp⟩

lemma false_three [DecidableEq F] [Finite F] (hodd : Odd (Nat.card F)) :
    ∃ T U : Arche.Lessons.CertFour.LinIwasawa.Line.Triple F, ∀ g ∈ H F, g • T ≠ U := by
  have hi : (H F).index = 2 := by rw [index_H, squares_odd hodd]
  have : ∃ k : PGL(2, F), k ∉ H F := by
    by_contra h
    push Not at h
    have : H F = ⊤ := eq_top_iff.2 fun k _ => h k
    rw [this, Subgroup.index_top] at hi
    exact absurd hi (by decide)
  obtain ⟨k, hk⟩ := this
  refine ⟨std F, k • std F, fun g hg e => hk ?_⟩
  rwa [Arche.Lessons.CertFour.LinIwasawa.Line.smul_left_cancel e] at hg

end Thirteen

/-- x.grp.linear.projective-line.13.solution -/
theorem ex13 : type_of% @Arche.Lessons.Astra.LinearProjectiveLine1.Basis.adapted ∧
    type_of% @steps ∧ type_of% @step6 ∧ type_of% @rescale_both ∧ type_of% @false_three :=
  ⟨@Arche.Lessons.Astra.LinearProjectiveLine1.Basis.adapted, steps, step6, rescale_both, false_three⟩

/-! ### Exercise 14 -/

section Fourteen
variable {F : Type*} [Field F]

lemma span_rep (x : Fin 2 → F) (L : ℙ F (Fin 2 → F)) (hx : x ∈ L.submodule) (x0 : x ≠ 0) :
    Projectivization.mk F x x0 = L := by
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hx
  obtain ⟨a, ha⟩ := hx
  exact ((Projectivization.mk_eq_mk_iff' F x _ x0 L.rep_ne_zero).2 ⟨a, ha⟩).trans L.mk_rep

/-- Lines B, A, C, D, E for one triple. -/
lemma chain (L : Fin 3 ↪ ℙ F (Fin 2 → F)) :
    ∃ v1 v2 w : Fin 2 → F,
      (v1 ≠ 0 ∧ v1 ∈ (L 0).submodule ∧ v2 ≠ 0 ∧ v2 ∈ (L 1).submodule ∧ w ≠ 0 ∧
        w ∈ (L 2).submodule) ∧
      LinearIndependent F ![v1, v2] ∧ Submodule.span F {v1, v2} = ⊤ ∧
      ∃ α β : F, w = α • v1 + β • v2 ∧ α ≠ 0 ∧ β ≠ 0 ∧
        Submodule.span F {α • v1} = (L 0).submodule ∧
        Submodule.span F {β • v2} = (L 1).submodule ∧
        Submodule.span F {α • v1 + β • v2} = (L 2).submodule := by
  have mem (l : ℙ F (Fin 2 → F)) : l.rep ∈ l.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have span (l : ℙ F (Fin 2 → F)) (x : Fin 2 → F) (hx : x ∈ l.submodule) (x0 : x ≠ 0) :
      Submodule.span F {x} = l.submodule := by
    rw [← span_rep x l hx x0, Projectivization.submodule_mk]
  refine ⟨(L 0).rep, (L 1).rep, (L 2).rep,
    ⟨(L 0).rep_ne_zero, mem _, (L 1).rep_ne_zero, mem _, (L 2).rep_ne_zero, mem _⟩, ?_⟩
  have li : LinearIndependent F ![(L 0).rep, (L 1).rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr (L.injective.ne (by decide))
  have top : Submodule.span F {(L 0).rep, (L 1).rep} = ⊤ := by
    have h := li.span_eq_top_of_card_eq_finrank (by simp)
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at h
  refine ⟨li, top, ?_⟩
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.1 (show (L 2).rep ∈
    Submodule.span F {(L 0).rep, (L 1).rep} by rw [top]; trivial)
  have notin (i : Fin 3) (hi : (2 : Fin 3) ≠ i) (c : F) (hc : (L 2).rep = c • (L i).rep) : False := by
    have e := (Projectivization.mk_eq_mk_iff' F _ _ (L 2).rep_ne_zero (L i).rep_ne_zero).2 ⟨c, hc.symm⟩
    rw [Projectivization.mk_rep, Projectivization.mk_rep] at e
    exact hi (L.injective e)
  have β0 : β ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at h
    exact notin 0 (by decide) α h.symm
  have α0 : α ≠ 0 := by
    intro e
    rw [e, zero_smul, zero_add] at h
    exact notin 1 (by decide) β h.symm
  refine ⟨α, β, h.symm, α0, β0, ?_, ?_, ?_⟩
  · exact span _ _ (Submodule.smul_mem _ _ (mem _)) (smul_ne_zero α0 (L 0).rep_ne_zero)
  · exact span _ _ (Submodule.smul_mem _ _ (mem _)) (smul_ne_zero β0 (L 1).rep_ne_zero)
  · rw [h]
    exact span _ _ (mem _) (L 2).rep_ne_zero

/-- Lines F and G. -/
lemma joined (L M : Fin 3 ↪ ℙ F (Fin 2 → F)) :
    ∃ A : GL (Fin 2) F, ∀ i, (L i).submodule.map (Matrix.mulVecLin A.val) = (M i).submodule := by
  have data (T : Fin 3 ↪ ℙ F (Fin 2 → F)) : ∃ b : Module.Basis (Fin 2) F (Fin 2 → F),
      Submodule.span F {b 0} = (T 0).submodule ∧ Submodule.span F {b 1} = (T 1).submodule ∧
      Submodule.span F {b 0 + b 1} = (T 2).submodule := by
    obtain ⟨v1, v2, w, -, li, -, α, β, -, α0, β0, h0, h1, h2⟩ := chain T
    have li' : LinearIndependent F ![α • v1, β • v2] := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      rw [smul_smul, smul_smul] at e
      obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 li _ _ e
      exact ⟨(mul_eq_zero.1 a).resolve_right α0, (mul_eq_zero.1 b).resolve_right β0⟩
    refine ⟨basisOfLinearIndependentOfCardEqFinrank li' (by simp), ?_⟩
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ⟨h0, h1, h2⟩
  obtain ⟨b, b0, b1, b2⟩ := data L
  obtain ⟨c, c0, c1, c2⟩ := data M
  let A := Arche.Lessons.Astra.LinearProjectiveLine1.Basis.act.symm (b.equiv c (Equiv.refl _))
  have app (x : Fin 2 → F) : Matrix.mulVecLin A.val x = b.equiv c (Equiv.refl _) x := by
    have : Arche.Lessons.Astra.LinearProjectiveLine1.Basis.act A x = b.equiv c (Equiv.refl _) x := by
      simp [A]
    exact this
  have a0 : Matrix.mulVecLin A.val (b 0) = c 0 := by rw [app]; simp
  have a1 : Matrix.mulVecLin A.val (b 1) = c 1 := by rw [app]; simp
  refine ⟨A, fun i => ?_⟩
  fin_cases i
  · change (L 0).submodule.map _ = (M 0).submodule
    rw [← b0, ← c0, Submodule.map_span, Set.image_singleton, a0]
  · change (L 1).submodule.map _ = (M 1).submodule
    rw [← b1, ← c1, Submodule.map_span, Set.image_singleton, a1]
  · change (L 2).submodule.map _ = (M 2).submodule
    rw [← b2, ← c2, Submodule.map_span, Set.image_singleton, map_add, a0, a1]

/-- Line H is not always possible, and line I is false. -/
lemma not_H_I :
    (∃ A : GL (Fin 2) (ZMod 3), ¬ IsSquare (A.val.det)) ∧
    (∃ v1 v2 w : Fin 2 → ZMod 3, LinearIndependent (ZMod 3) ![v1, v2] ∧ w ≠ 0 ∧
      Submodule.span (ZMod 3) {w} ≠ Submodule.span (ZMod 3) {v1} ∧
      Submodule.span (ZMod 3) {w} ≠ Submodule.span (ZMod 3) {v2} ∧ w ≠ v1 + v2) := by
  constructor
  · refine ⟨mat (2 : ZMod 3) 0 0 1 (by decide), ?_⟩
    change ¬ IsSquare (!![(2 : ZMod 3), 0; 0, 1]).det
    rw [det_fin_two_of]
    decide
  · refine ⟨![1, 0], ![0, 1], ![1, 2], ?_, by decide, ?_, ?_, by decide⟩
    · rw [LinearIndependent.pair_iff]
      decide
    · intro h
      have m := Submodule.mem_span_singleton_self (R := ZMod 3) (![1, 2] : Fin 2 → ZMod 3)
      rw [h, Submodule.mem_span_singleton] at m
      revert m
      decide
    · intro h
      have m := Submodule.mem_span_singleton_self (R := ZMod 3) (![1, 2] : Fin 2 → ZMod 3)
      rw [h, Submodule.mem_span_singleton] at m
      revert m
      decide

end Fourteen

/-- x.grp.linear.projective-line.14.solution -/
theorem ex14 : type_of% @chain ∧ type_of% @joined ∧ type_of% @not_H_I :=
  ⟨@chain, @joined, not_H_I⟩

end Arche.Lessons.Sol.L4.B32
