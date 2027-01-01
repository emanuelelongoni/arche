import Mathlib
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.CertFour.LinIwasawa.Line

/-! Witnesses of false claims about the classical linear groups. -/

set_option linter.all false

namespace Arche.Lessons.Sol.L4.B12

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement Pointwise
open Arche.Lessons.CertFour.LinIwasawa.Line
open Matrix.ProjGenLinGroup (mk)
open Arche.Lessons.Astra.LinearPslSimple1
open Matrix (det_transpose)

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### `PSL₂` and triples on the projective line -/

section Triple
variable {F : Type*} [Field F] [DecidableEq F]

theorem card_psl2 [Finite F] (h : Odd (Nat.card F)) :
    2 * Nat.card PSL(2, F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [(Orders.formula F (n := 2) le_rfl).2, Orders.two h2]
  obtain ⟨k, hk⟩ := h
  have hg : Nat.gcd 2 (Nat.card F - 1) = 2 := by
    apply Nat.gcd_eq_left
    omega
  rw [hg]
  have he : 2 ∣ Nat.card F * (Nat.card F ^ 2 - 1) := by
    have : Even (Nat.card F ^ 2 - 1) := by
      rw [Nat.even_sub (Nat.one_le_pow _ _ (by omega))]
      simp [hk, parity_simps]
    exact Dvd.dvd.mul_left this.two_dvd _
  rw [Nat.mul_div_cancel' he]
  have : Nat.card F ^ 2 - 1 = (Nat.card F + 1) * (Nat.card F - 1) := by
    simpa using Nat.sq_sub_sq (Nat.card F) 1
  rw [this]; ring

/-- The action of `SL₂(F)` on the projective line; `-I` acts trivially, so it is the action of
`PSL₂(F)` read on representatives. -/
def act (g : SL(2, F)) (x : OnePoint F) : OnePoint F := (toGL g : GL (Fin 2) F) • x

theorem act_eq (g : SL(2, F)) (x : OnePoint F) : act g x = mk (toGL g) • x := rfl

/-- For odd characteristic some ordered triple is not carried to another one. -/
theorem odd_not_transitive (h2 : (2 : F) ≠ 0) (c : F) (hc : ¬ IsSquare c) :
    ¬ ∃ g : SL(2, F), act g ∞ = ∞ ∧ act g ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ∧
      act g ((1 : F) : OnePoint F) = ((c : F) : OnePoint F) := by
  rintro ⟨g, h1, h0, h3⟩
  have e10 : g.1 1 0 = 0 := by
    have := (smul_infty_eq_self_iff (g := (toGL g : GL (Fin 2) F))).1 h1
    simpa using this
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  rw [e10, mul_zero, sub_zero] at hdet
  have d0 : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have e01 : g.1 0 1 = 0 := by
    rw [act, smul_some_eq_ite] at h0
    simp only [mul_zero, zero_add, coe_GL_coe_matrix] at h0
    rw [if_neg d0] at h0
    have := OnePoint.coe_injective h0
    exact (div_eq_zero_iff.1 this).resolve_right d0
  rw [act, smul_some_eq_ite] at h3
  simp only [mul_one, coe_GL_coe_matrix, e10, e01, zero_add, add_zero] at h3
  rw [if_neg d0] at h3
  have := OnePoint.coe_injective h3
  apply hc
  refine ⟨g.1 0 0, ?_⟩
  rw [← this, div_eq_iff d0]
  linear_combination -(g.1 0 0) * hdet

theorem even_transitive [Finite F] (h : Even (Nat.card F)) (T T' : Triple F) :
    (∃ g : SL(2, F), ∀ i, act g (T i) = T' i) ∧
    (∀ g g' : PGL(2, F), g • T = T' → g' • T = T' → g = g') ∧
    Function.Surjective ((mk : GL (Fin 2) F →* PGL(2, F)).comp toGL) := by
  have htop : H F = ⊤ := by
    rw [← Subgroup.index_eq_one, index_H, squares_even h, Subgroup.index_top]
  have hs : Function.Surjective ((mk : GL (Fin 2) F →* PGL(2, F)).comp toGL) :=
    MonoidHom.range_eq_top.1 htop
  refine ⟨?_, fun g g' a b => smul_left_cancel (a.trans b.symm), hs⟩
  obtain ⟨k, hk⟩ := (sharp T T').exists
  obtain ⟨g, hg⟩ := hs k
  refine ⟨g, fun i => ?_⟩
  have := DFunLike.congr_fun hk i
  rw [act_eq]
  change (((mk : GL (Fin 2) F →* PGL(2, F)).comp toGL) g) • T i = T' i
  rw [hg]; exact this

end Triple

/-- grp.linear.false-psl2-three-transitive.witness -/
theorem psl2_three_transitive :
    (Nat.card PSL(2, ZMod 3) = 12 ∧ Nat.card (Triple (ZMod 3)) = 24) ∧
    (∃ T T' : Triple (ZMod 3),
      (T 0 = ((0 : ZMod 3) : OnePoint (ZMod 3)) ∧ T 1 = ((1 : ZMod 3) : OnePoint (ZMod 3)) ∧ T 2 = ∞) ∧
      (T' 0 = ((0 : ZMod 3) : OnePoint (ZMod 3)) ∧ T' 1 = ((2 : ZMod 3) : OnePoint (ZMod 3)) ∧ T' 2 = ∞) ∧
      (∀ g : PGL(2, ZMod 3), g • T = T' ↔ g = aff (Units.mk0 2 (by decide)) 0) ∧
      (det (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 2 ∧ ¬ IsSquare (2 : ZMod 3)) ∧
      ¬ ∃ g : SL(2, ZMod 3), ∀ i, act g (T i) = T' i) ∧
    (∀ (F : Type) [Field F] [Finite F] [DecidableEq F], Odd (Nat.card F) →
      2 * Nat.card PSL(2, F) = Nat.card (Triple F) ∧
      ¬ ∀ T T' : Triple F, ∃ g : SL(2, F), ∀ i, act g (T i) = T' i) ∧
    (∀ (F : Type) [Field F] [Finite F] [DecidableEq F], Even (Nat.card F) →
      Function.Surjective ((mk : GL (Fin 2) F →* PGL(2, F)).comp toGL) ∧
      ∀ T T' : Triple F, (∃ g : SL(2, F), ∀ i, act g (T i) = T' i) ∧
        ∀ g g' : PGL(2, F), g • T = T' → g' • T = T' → g = g') := by
  have h3 : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; decide
  have c1 := card_psl2 h3
  have c2 := card_triple (F := ZMod 3)
  rw [Nat.card_zmod] at c1 c2
  have hns : ¬ IsSquare (2 : ZMod 3) := by
    rintro ⟨r, hr⟩; revert hr; revert r; decide
  refine ⟨⟨by omega, c2⟩, ?_, ?_, ?_⟩
  · let T : Triple (ZMod 3) := ⟨![((0 : ZMod 3) : OnePoint (ZMod 3)), ((1 : ZMod 3) : OnePoint (ZMod 3)), ∞], by
      intro i j h; revert h; revert i j; decide⟩
    let T' : Triple (ZMod 3) := ⟨![((0 : ZMod 3) : OnePoint (ZMod 3)), ((2 : ZMod 3) : OnePoint (ZMod 3)), ∞], by
      intro i j h; revert h; revert i j; decide⟩
    have key : aff (Units.mk0 (2 : ZMod 3) (by decide)) 0 • T = T' := by
      ext i : 1
      change aff (F := ZMod 3) _ (0 : ZMod 3) • T i = T' i
      fin_cases i
      · change aff (F := ZMod 3) _ (0 : ZMod 3) • ((0 : ZMod 3) : OnePoint (ZMod 3)) = ((0 : ZMod 3) : OnePoint (ZMod 3))
        rw [aff_coe]; simp
      · change aff (F := ZMod 3) _ (0 : ZMod 3) • ((1 : ZMod 3) : OnePoint (ZMod 3)) = ((2 : ZMod 3) : OnePoint (ZMod 3))
        rw [aff_coe]; simp
      · exact aff_infty _ _
    refine ⟨T, T', ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ⟨by simp [det_fin_two_of], hns⟩, ?_⟩
    · exact fun g => ⟨fun h => smul_left_cancel (h.trans key.symm), fun h => h ▸ key⟩
    · rintro ⟨g, hg⟩
      exact odd_not_transitive (F := ZMod 3) (by decide) 2 hns ⟨g, hg 2, hg 0, hg 1⟩
  · intro F _ _ _ hF
    refine ⟨by rw [card_psl2 hF, card_triple], fun hall => ?_⟩
    have hne := one_ne_neg hF
    have h2 : (2 : F) ≠ 0 := by
      intro h; apply hne
      linear_combination h
    have : ∃ c : F, ¬ IsSquare c := by
      apply FiniteField.exists_nonsquare
      intro hc
      apply h2
      have := CharP.cast_eq_zero F (ringChar F)
      rw [hc] at this; simpa using this
    obtain ⟨c, hc⟩ := this
    have c0 : (0 : F) ≠ c := fun h => hc (h ▸ IsSquare.zero)
    have c1 : (1 : F) ≠ c := fun h => hc (h ▸ IsSquare.one)
    have inj : ∀ d : F, (0 : F) ≠ d → Function.Injective
        (![((0 : F) : OnePoint F), ((d : F) : OnePoint F), ∞] : Fin 3 → OnePoint F) := by
      intro d hd i j h
      fin_cases i <;> fin_cases j <;> simp_all [OnePoint.coe_eq_coe]
    obtain ⟨g, hg⟩ := hall ⟨_, inj 1 zero_ne_one⟩ ⟨_, inj c c0⟩
    exact odd_not_transitive h2 c hc ⟨g, hg 2, hg 0, hg 1⟩
  · intro F _ _ _ hF
    have i0 : ∀ T T' : Triple F, _ := fun T T' => even_transitive hF T T'
    have : Nonempty (Triple F) := ⟨std F⟩
    exact ⟨(i0 (std F) (std F)).2.2, fun T T' => ⟨(i0 T T').1, (i0 T T').2.1⟩⟩

/-! ### `PSL₂(ℤ)` -/

section Integers

/-- Reduction of the entries modulo `2`. -/
def red : SL(2, ℤ) →* SL(2, ZMod 2) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

theorem red_apply (g : SL(2, ℤ)) (i j : Fin 2) : (red g).1 i j = ((g.1 i j : ℤ) : ZMod 2) := rfl

def E12 (b : ℤ) : SL(2, ℤ) := ⟨!![1, b; 0, 1], by simp [det_fin_two_of]⟩
def E21 (b : ℤ) : SL(2, ℤ) := ⟨!![1, 0; b, 1], by simp [det_fin_two_of]⟩

theorem red_surjective : Function.Surjective red := by
  intro h
  have key : ∀ h : SL(2, ZMod 2), h = 1 ∨ h = red (E12 1) ∨ h = red (E21 1) ∨
      h = red (E12 1) * red (E21 1) ∨ h = red (E21 1) * red (E12 1) ∨
      h = red (E12 1) * red (E21 1) * red (E12 1) := by decide
  rcases key h with r | r | r | r | r | r
  exacts [⟨1, by rw [r, map_one]⟩, ⟨_, r.symm⟩, ⟨_, r.symm⟩, ⟨E12 1 * E21 1, by rw [r, map_mul]⟩,
    ⟨E21 1 * E12 1, by rw [r, map_mul]⟩, ⟨E12 1 * E21 1 * E12 1, by rw [r, map_mul, map_mul]⟩]

theorem center_int (g : SL(2, ℤ)) : g ∈ Subgroup.center SL(2, ℤ) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [Fintype.card_fin] at hr
    rcases sq_eq_one_iff.1 hr with rfl | rfl
    · left; apply Subtype.ext; simpa using h.symm
    · right; apply Subtype.ext; rw [← h]; simp [← Matrix.diagonal_neg, Matrix.SpecialLinearGroup.coe_neg]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, by simp⟩
    · exact ⟨-1, by simp, by simp [← Matrix.diagonal_neg, Matrix.SpecialLinearGroup.coe_neg]⟩

/-- A permutation of the three non-zero vectors of `𝔽₂²`. -/
abbrev V2 := {v : Fin 2 → ZMod 2 // v ≠ 0}

def perm2 : SL(2, ZMod 2) →* Equiv.Perm V2 where
  toFun g :=
    { toFun := fun v => ⟨g.1 *ᵥ v.1, by
        have : ∀ g : SL(2, ZMod 2), ∀ v : Fin 2 → ZMod 2, v ≠ 0 → g.1 *ᵥ v ≠ 0 := by decide
        exact this g v.1 v.2⟩
      invFun := fun v => ⟨g⁻¹.1 *ᵥ v.1, by
        have : ∀ g : SL(2, ZMod 2), ∀ v : Fin 2 → ZMod 2, v ≠ 0 → g.1 *ᵥ v ≠ 0 := by decide
        exact this g⁻¹ v.1 v.2⟩
      left_inv := fun v => by
        ext1; simp only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mulVec]
      right_inv := fun v => by
        ext1; simp only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mulVec] }
  map_one' := by
    ext1 v; apply Subtype.ext
    change (1 : SL(2, ZMod 2)).1 *ᵥ v.1 = v.1
    rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec]
  map_mul' g h := by
    ext1 v; apply Subtype.ext
    change (g * h).1 *ᵥ v.1 = g.1 *ᵥ (h.1 *ᵥ v.1)
    rw [Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]

theorem perm2_bijective : Function.Bijective perm2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    have : ∀ g : SL(2, ZMod 2), (∀ v : Fin 2 → ZMod 2, v ≠ 0 → g.1 *ᵥ v = v) → g = 1 := by decide
    exact this g fun v hv => congrArg Subtype.val (Equiv.ext_iff.1 hg ⟨v, hv⟩)
  · rw [Fintype.card_perm]
    have h1 : Fintype.card V2 = 3 := by decide
    have h2 : Fintype.card SL(2, ZMod 2) = 6 := by decide
    rw [h1, h2]; rfl

/-- The point `⟨(a, b)⟩` of `P¹(ℚ)`. -/
def pt (a b : ℤ) : OnePoint ℚ := if b = 0 then ∞ else (((a : ℚ) / b : ℚ) : OnePoint ℚ)

/-- The reduction of a point: its coprime integer coordinates modulo `2`. -/
def rd (x : OnePoint ℚ) : Fin 2 → ZMod 2 :=
  Option.elim x ![1, 0] fun q => ![(q.num : ZMod 2), (q.den : ZMod 2)]

theorem rd_pt {a b : ℤ} (h : IsCoprime a b) : rd (pt a b) = ![(a : ZMod 2), (b : ZMod 2)] := by
  unfold pt
  split_ifs with hb
  · subst hb
    rw [isCoprime_zero_right, Int.isUnit_iff] at h
    rcases h with rfl | rfl
    all_goals
      change (![1, 0] : Fin 2 → ZMod 2) = _
      ext i; fin_cases i <;> simp [ZMod.neg_eq_self_mod_two]
  · have main : ∀ a b : ℤ, IsCoprime a b → 0 < b →
        rd (((a : ℚ) / b : ℚ) : OnePoint ℚ) = ![(a : ZMod 2), (b : ZMod 2)] := by
      intro a b h hb
      have c := Int.isCoprime_iff_nat_coprime.1 h
      have n := Rat.num_div_eq_of_coprime hb c
      have d := Rat.den_div_eq_of_coprime hb c
      change ![((((a : ℚ) / b : ℚ)).num : ZMod 2), ((((a : ℚ) / b : ℚ)).den : ZMod 2)] = _
      rw [n]
      have d' : ((((a : ℚ) / b : ℚ)).den : ZMod 2) = (b : ZMod 2) := by
        rw [← Int.cast_natCast, d]
      rw [d']
    rcases lt_or_gt_of_ne hb with hb | hb
    · have e : (a : ℚ) / b = ((-a : ℤ) : ℚ) / ((-b : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
      rw [e, main (-a) (-b) h.neg_neg (by omega)]
      simp [ZMod.neg_eq_self_mod_two]
    · exact main a b h hb

theorem pt_surj (x : OnePoint ℚ) : ∃ a b : ℤ, IsCoprime a b ∧ pt a b = x := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, 0, isCoprime_one_left, by simp [pt]⟩
  | coe q =>
    refine ⟨q.num, q.den, Int.isCoprime_iff_nat_coprime.2 (by simpa using q.reduced), ?_⟩
    have : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [pt, if_neg this]
    congr 1
    exact_mod_cast q.num_div_den

/-- `SL₂(ℤ)` inside `GL₂(ℚ)`. -/
def ι : SL(2, ℤ) →* GL (Fin 2) ℚ := toGL.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ))

instance actQ : MulAction SL(2, ℤ) (OnePoint ℚ) := MulAction.compHom _ ι

theorem smul_pt (g : SL(2, ℤ)) {a b : ℤ} (h : IsCoprime a b) :
    g • pt a b = pt (g.1 0 0 * a + g.1 0 1 * b) (g.1 1 0 * a + g.1 1 1 * b) := by
  change (ι g) • pt a b = _
  have e : ∀ i j, (ι g : Matrix (Fin 2) (Fin 2) ℚ) i j = (g.1 i j : ℚ) := fun _ _ => rfl
  unfold pt
  by_cases hb : b = 0
  · subst hb
    have ha : (a : ℚ) ≠ 0 := by
      rw [isCoprime_zero_right, Int.isUnit_iff] at h
      rcases h with rfl | rfl <;> norm_num
    rw [if_pos rfl, smul_infty_eq_ite, e, e]
    simp only [mul_zero, add_zero, mul_eq_zero, Int.cast_eq_zero]
    have ha' : a ≠ 0 := by exact_mod_cast ha
    by_cases h10 : g.1 1 0 = 0
    · simp [h10]
    · rw [if_neg h10, if_neg (by simp [h10, ha'])]
      push_cast
      rw [mul_div_mul_right _ _ ha]
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [if_neg hb, smul_some_eq_ite, e, e, e, e]
    have key : ∀ x y : ℤ, (x : ℚ) * ((a : ℚ) / b) + y = ((x * a + y * b : ℤ) : ℚ) / b := by
      intro x y; push_cast; field_simp
    rw [key, key]
    simp only [div_eq_zero_iff, hb', or_false, Int.cast_eq_zero]
    split_ifs
    · rfl
    · rw [div_div_div_cancel_right₀ hb']

theorem coprime_smul (g : SL(2, ℤ)) {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (g.1 0 0 * a + g.1 0 1 * b) (g.1 1 0 * a + g.1 1 1 * b) := by
  obtain ⟨x, y, hxy⟩ := h
  have d : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  refine ⟨x * g.1 1 1 - y * g.1 1 0, y * g.1 0 0 - x * g.1 0 1, ?_⟩
  linear_combination hxy + (x * a + y * b) * d

theorem rd_smul (g : SL(2, ℤ)) (x : OnePoint ℚ) : rd (g • x) = (red g).1 *ᵥ rd x := by
  obtain ⟨a, b, h, rfl⟩ := pt_surj x
  rw [smul_pt g h, rd_pt (coprime_smul g h), rd_pt h]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, red_apply]

end Integers

/-- grp.linear.false-psl2-z-simple.witness -/
theorem psl2_int_not_simple :
    (Function.Surjective red ∧ Nat.card SL(2, ZMod 2) = 6 ∧
      red.ker.Normal ∧ red.ker.index = 6 ∧ -1 ∈ red.ker ∧ E12 2 ∈ red.ker ∧ E12 2 ≠ 1 ∧ E12 2 ≠ -1) ∧
    (∃ N : Subgroup PSL(2, ℤ), N = red.ker.map (QuotientGroup.mk' _) ∧ N.Normal ∧ N.index = 6 ∧ N ≠ ⊥) ∧
    ¬ IsSimpleGroup PSL(2, ℤ) ∧
    (Nonempty (SL(2, ZMod 2) ≃* Equiv.Perm (Fin 3)) ∧
      (∃ f : SL(2, ℤ) →* ℤˣ, Function.Surjective f) ∧ commutator SL(2, ℤ) ≠ ⊤) ∧
    ((∀ a b : ℤ, IsCoprime a b → rd (pt a b) = ![(a : ZMod 2), (b : ZMod 2)]) ∧
      (∀ x, rd x ≠ 0) ∧
      (∀ (g : SL(2, ℤ)) x, rd (g • x) = (red g).1 *ᵥ rd x) ∧
      (∀ y : Fin 2 → ZMod 2, y ≠ 0 → MulAction.IsBlock SL(2, ℤ) (rd ⁻¹' {y}) ∧
        (rd ⁻¹' {y}).Nontrivial ∧ rd ⁻¹' {y} ≠ Set.univ) ∧
      Nat.card {y : Fin 2 → ZMod 2 // y ≠ 0} = 3 ∧
      ((∞ : OnePoint ℚ) = pt 1 0 ∧ rd ∞ = rd (pt 1 2) ∧ (∞ : OnePoint ℚ) ≠ pt 1 2) ∧
      (∀ g ∈ red.ker, ∀ x, rd (g • x) = rd x) ∧
      ¬ MulAction.IsPretransitive red.ker (OnePoint ℚ) ∧
      E12 2 • ((0 : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) ∧
      ¬ MulAction.IsPreprimitive SL(2, ℤ) (OnePoint ℚ)) ∧
    (∀ a : ℤˣ, a ^ 4 = 1) := by
  have h6 : Nat.card SL(2, ZMod 2) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hi : red.ker.index = 6 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 red_surjective, Subgroup.card_top, h6]
  have hm1 : (-1 : SL(2, ℤ)) ∈ red.ker := by
    rw [MonoidHom.mem_ker]; apply Subtype.ext; ext i j
    rw [red_apply]; fin_cases i <;> fin_cases j <;> simp [ZMod.neg_eq_self_mod_two]
  have hE : E12 2 ∈ red.ker := by
    rw [MonoidHom.mem_ker]; apply Subtype.ext; ext i j
    rw [red_apply]; fin_cases i <;> fin_cases j <;> simp [E12] <;> decide
  have hE1 : E12 2 ≠ 1 := fun h => by
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [E12] at this
  have hE2 : E12 2 ≠ -1 := fun h => by
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [E12, Matrix.SpecialLinearGroup.coe_neg] at this
  have hsurj := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℤ))
  have hN : (red.ker.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).Normal :=
    Subgroup.Normal.map inferInstance _ hsurj
  have hNi : (red.ker.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).index = 6 := by
    rw [Subgroup.index_map_eq _ hsurj, hi]
    rw [QuotientGroup.ker_mk']
    intro g hg
    rcases (center_int g).1 hg with rfl | rfl
    exacts [one_mem _, hm1]
  have hNb : red.ker.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ≠ ⊥ := by
    intro h
    have : QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (E12 2) ∈ (⊥ : Subgroup PSL(2, ℤ)) :=
      h ▸ Subgroup.mem_map_of_mem _ hE
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, center_int] at this
    exact this.elim hE1 hE2
  have hz : ∀ x, rd x ≠ 0 := by
    intro x h
    obtain ⟨a, b, c, rfl⟩ := pt_surj x
    rw [rd_pt c] at h
    have ha : (a : ZMod 2) = 0 := by simpa using congrFun h 0
    have hb : (b : ZMod 2) = 0 := by simpa using congrFun h 1
    have c' := c.map (Int.castRingHom (ZMod 2))
    simp only [eq_intCast, ha, hb] at c'
    exact not_isCoprime_zero_zero c'
  have hfib : ∀ (g : SL(2, ℤ)) (y), g • (rd ⁻¹' {y}) = rd ⁻¹' {(red g).1 *ᵥ y} := by
    intro g y; ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, rd_smul, map_inv]
    constructor
    · intro h
      rw [← h, mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    · intro h
      rw [h, mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec]
  have hblock : ∀ y : Fin 2 → ZMod 2, MulAction.IsBlock SL(2, ℤ) (rd ⁻¹' {y}) := by
    intro y
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    intro g
    rw [hfib]
    by_cases h : (red g).1 *ᵥ y = y
    · left; rw [h]
    · right
      exact Set.disjoint_left.2 fun x a b => h (a.symm.trans b)
  have two : ∀ y : Fin 2 → ZMod 2, y ≠ 0 → ∃ a b c d : ℤ, IsCoprime a b ∧ IsCoprime c d ∧
      pt a b ≠ pt c d ∧ ![(a : ZMod 2), (b : ZMod 2)] = y ∧ ![(c : ZMod 2), (d : ZMod 2)] = y := by
    intro y hy
    have : y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1] := by
      revert hy; revert y; decide
    rcases this with rfl | rfl | rfl
    · refine ⟨1, 0, 1, 2, isCoprime_one_left, isCoprime_one_left, by simp [pt], ?_, ?_⟩ <;> decide
    · refine ⟨0, 1, 2, 1, isCoprime_one_right, isCoprime_one_right, by norm_num [pt], ?_, ?_⟩ <;> decide
    · refine ⟨1, 1, 3, 1, isCoprime_one_right, isCoprime_one_right, by norm_num [pt], ?_, ?_⟩ <;> decide
  have hnt : ∀ y : Fin 2 → ZMod 2, y ≠ 0 → (rd ⁻¹' {y}).Nontrivial := by
    intro y hy
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := two y hy
    exact ⟨pt a b, by simpa [rd_pt h1] using h4, pt c d, by simpa [rd_pt h2] using h5, h3⟩
  have hnu : ∀ y : Fin 2 → ZMod 2, rd ⁻¹' {y} ≠ Set.univ := by
    intro y h
    have h1 : rd (pt 1 0) = y := by
      have : pt 1 0 ∈ rd ⁻¹' {y} := h ▸ Set.mem_univ _
      simpa using this
    have h2 : rd (pt 0 1) = y := by
      have : pt 0 1 ∈ rd ⁻¹' {y} := h ▸ Set.mem_univ _
      simpa using this
    rw [rd_pt isCoprime_one_left] at h1
    rw [rd_pt isCoprime_one_right, ← h1] at h2
    have := congrFun h2 0
    simp at this
  have hker : ∀ g ∈ red.ker, ∀ x, rd (g • x) = rd x := by
    intro g hg x
    rw [rd_smul, MonoidHom.mem_ker.1 hg, Matrix.SpecialLinearGroup.coe_one, one_mulVec]
  obtain ⟨f, hf⟩ : ∃ f : SL(2, ℤ) →* ℤˣ, Function.Surjective f := by
    refine ⟨Equiv.Perm.sign.comp (perm2.comp red), fun u => ?_⟩
    have : Nontrivial V2 := ⟨⟨![1, 0], by decide⟩, ⟨![0, 1], by decide⟩, by decide⟩
    obtain ⟨p, hp⟩ := Equiv.Perm.sign_surjective V2 u
    obtain ⟨q, hq⟩ := perm2_bijective.2 p
    obtain ⟨g, hg⟩ := red_surjective q
    exact ⟨g, by simp [hg, hq, hp]⟩
  refine ⟨⟨red_surjective, h6, inferInstance, hi, hm1, hE, hE1, hE2⟩, ⟨_, rfl, hN, hNi, hNb⟩, ?_,
    ⟨?_, ⟨f, hf⟩, ?_⟩, ⟨fun a b h => rd_pt h, hz, rd_smul, fun y hy => ⟨hblock y, hnt y hy, hnu y⟩,
    ?_, ⟨by simp [pt], ?_, by simp [pt]⟩, hker, ?_, ?_, ?_⟩, ?_⟩
  · intro hs
    rcases hN.eq_bot_or_eq_top with h | h
    · exact hNb h
    · rw [h, Subgroup.index_top] at hNi; omega
  · have : Fintype.card V2 = 3 := by decide
    exact ⟨(MulEquiv.ofBijective perm2 perm2_bijective).trans
      (Fintype.equivFinOfCardEq this).permCongrHom⟩
  · intro h
    have : commutator SL(2, ℤ) ≤ f.ker := Abelianization.commutator_subset_ker f
    rw [h, top_le_iff, MonoidHom.ker_eq_top_iff] at this
    obtain ⟨g, hg⟩ := hf (-1)
    rw [this] at hg
    rw [MonoidHom.one_apply] at hg
    exact absurd hg (by decide)
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [rd_pt isCoprime_one_left]
    change (![1, 0] : Fin 2 → ZMod 2) = _
    ext i; fin_cases i <;> simp
    decide
  · intro h
    obtain ⟨g, hg⟩ := h.exists_smul_eq (pt 1 0) (pt 0 1)
    have := hker g.1 g.2 (pt 1 0)
    change rd (g • pt 1 0) = _ at this
    rw [hg, rd_pt isCoprime_one_left, rd_pt isCoprime_one_right] at this
    have := congrFun this 0
    simp at this
  · have h0 : ((0 : ℚ) : OnePoint ℚ) = pt 0 1 := by simp [pt]
    rw [h0, smul_pt _ isCoprime_one_right]
    simp [pt, E12]
  · intro h
    have hy : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
    rcases h.isTrivialBlock_of_isBlock (hblock ![1, 0]) with a | a
    · exact (hnt _ hy).not_subsingleton a
    · exact hnu _ a
  · intro a
    rcases Int.units_eq_one_or a with rfl | rfl <;> decide

/-! ### `SLₙ` on the points of `Pⁿ⁻¹` -/

section Scalars
variable {F : Type*} [Field F] {n : ℕ}

/-- `g` fixes every point of `Pⁿ⁻¹(F)`. -/
def FixesAll (g : SL(n, F)) : Prop :=
  ∀ (v : Fin n → F) (hv : v ≠ 0) (h : g.1 *ᵥ v ≠ 0),
    Projectivization.mk F (g.1 *ᵥ v) h = Projectivization.mk F v hv

theorem mulVec_ne (g : SL(n, F)) {v : Fin n → F} (hv : v ≠ 0) : g.1 *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => (g⁻¹).1 *ᵥ w) h
  simpa only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec, mulVec_zero] using this

theorem fixesAll_iff [NeZero n] (g : SL(n, F)) :
    FixesAll g ↔ ∃ a : F, a ^ n = 1 ∧ g.1 = Matrix.scalar (Fin n) a := by
  constructor
  · intro h
    have h' : ∀ v : Fin n → F, v ≠ 0 → ∃ c : F, g.1 *ᵥ v = c • v := by
      intro v hv
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ (mulVec_ne g hv) hv).1
        (h v hv (mulVec_ne g hv))
      exact ⟨a, ha.symm⟩
    have hs : ∀ i : Fin n, (Pi.single i 1 : Fin n → F) ≠ 0 := fun i h =>
      one_ne_zero (Pi.single_eq_zero_iff.1 h)
    choose c hc using fun i => h' _ (hs i)
    have col : ∀ i j, g.1 i j = c j * (Pi.single j 1 : Fin n → F) i := by
      intro i j
      have := congrFun (hc j) i
      rwa [mulVec_single_one] at this
    have eq : ∀ i j, c i = c j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have hne : (Pi.single i 1 + Pi.single j 1 : Fin n → F) ≠ 0 := fun h => by
        have := congrFun h i
        simp [hij] at this
      obtain ⟨d, hd⟩ := h' _ hne
      rw [mulVec_add, hc, hc, smul_add] at hd
      have hi := congrFun hd i
      have hj := congrFun hd j
      simp [hij, Ne.symm hij] at hi hj
      rw [hi, hj]
    have e : g.1 = Matrix.scalar (Fin n) (c 0) := by
      ext i j
      rw [col, eq j 0, Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨c 0, ?_, e⟩
    have := g.2
    rw [e] at this
    simpa [Matrix.scalar_apply] using this
  · rintro ⟨a, ha, e⟩ v hv h
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨a, ?_⟩
    rw [e, Matrix.scalar_apply]
    ext i
    simp [mulVec_diagonal]

theorem card_roots [Finite F] [NeZero n] :
    Nat.card {a : F // a ^ n = 1} = Nat.gcd n (Nat.card F - 1) := by
  have e : {a : F // a ^ n = 1} ≃ (powMonoidHom n : Fˣ →* Fˣ).ker :=
    { toFun := fun a => ⟨Units.mkOfMulEqOne a.1 (a.1 ^ (n - 1)) (by
        rw [← pow_succ', Nat.sub_add_cancel (NeZero.one_le)]; exact a.2), by
          rw [MonoidHom.mem_ker]; apply Units.ext; simpa using a.2⟩
      invFun := fun u => ⟨(u.1 : F), by
        have := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
        simpa using this⟩
      left_inv := fun a => rfl
      right_inv := fun u => by
        apply Subtype.ext; apply Units.ext; rfl }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]

theorem faithful_iff [NeZero n] :
    (∀ g : SL(n, F), FixesAll g → g = 1) ↔ ∀ a : F, a ^ n = 1 → a = 1 := by
  constructor
  · intro h a ha
    let g : SL(n, F) := ⟨Matrix.scalar (Fin n) a, by simp [Matrix.scalar_apply, ha]⟩
    have := h g ((fixesAll_iff g).2 ⟨a, ha, rfl⟩)
    have := congrFun (congrFun (congrArg Subtype.val this) 0) 0
    simpa [g, Matrix.scalar_apply] using this
  · intro h g hg
    obtain ⟨a, ha, e⟩ := (fixesAll_iff g).1 hg
    apply Subtype.ext
    rw [e, h a ha, map_one, Matrix.SpecialLinearGroup.coe_one]

theorem faithful_iff_gcd [Finite F] [NeZero n] :
    (∀ g : SL(n, F), FixesAll g → g = 1) ↔ Nat.gcd n (Nat.card F - 1) = 1 := by
  rw [faithful_iff, ← card_roots (F := F) (n := n), Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨1, one_pow _⟩⟩⟩
  · rintro ⟨hs, -⟩ a ha
    exact congrArg Subtype.val (hs.elim ⟨a, ha⟩ ⟨1, one_pow _⟩)

theorem faithful_of_gcd [Finite F] [NeZero n] (q : ℕ) (hq : Nat.card F = q) (h : Nat.gcd n (q - 1) = 1) :
    ∀ g : SL(n, F), FixesAll g → g = 1 := by
  subst hq; exact faithful_iff_gcd.2 h

end Scalars

/-- grp.linear.false-sl-faithful-on-points.witness -/
theorem sl_not_faithful :
    ((-1 : SL(2, ZMod 3)).1.det = 1 ∧ (-1 : SL(2, ZMod 3)) ≠ 1 ∧ FixesAll (-1 : SL(2, ZMod 3)) ∧
      Nat.card (ℙ (ZMod 3) (Fin 2 → ZMod 3)) = 4) ∧
    (¬ ∀ (n : ℕ) (F : Type) [Field F], ∀ g : SL(n, F), FixesAll g → g = 1) ∧
    (∀ g : SL(2, ZMod 2), FixesAll g → g = 1) ∧
    (∀ (n : ℕ) [NeZero n] (F : Type) [Field F],
      (∀ g : SL(n, F), FixesAll g ↔ ∃ a : F, a ^ n = 1 ∧ g.1 = Matrix.scalar (Fin n) a) ∧
      (∀ a : F, (Matrix.scalar (Fin n) a).det = a ^ n) ∧
      ((∀ g : SL(n, F), FixesAll g → g = 1) ↔ ∀ a : F, a ^ n = 1 → a = 1) ∧
      (Finite F → Nat.card {a : F // a ^ n = 1} = Nat.gcd n (Nat.card F - 1) ∧
        Nat.card {g : SL(n, F) // FixesAll g} = Nat.gcd n (Nat.card F - 1))) ∧
    (∀ g : SL(3, ZMod 2), FixesAll g → g = 1) ∧
    (∀ g : SL(3, ZMod 3), FixesAll g → g = 1) ∧
    (∀ (F : Type) [Field F], Nat.card F = 4 → ∀ g : SL(2, F), FixesAll g → g = 1) := by
  have h1 : (-1 : SL(2, ZMod 3)) ≠ 1 := by decide
  have h2 : FixesAll (-1 : SL(2, ZMod 3)) := by
    rw [fixesAll_iff]
    refine ⟨-1, by decide, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, map_neg, map_one]
  refine ⟨⟨(-1 : SL(2, ZMod 3)).2, h1, h2, ?_⟩, fun h => h1 (h 2 (ZMod 3) _ h2),
    faithful_of_gcd 2 (Nat.card_zmod 2) (by decide), ?_,
    faithful_of_gcd 2 (Nat.card_zmod 2) (by decide), faithful_of_gcd 3 (Nat.card_zmod 3) (by decide),
    fun F _ h => ?_⟩
  · rw [Projectivization.card_of_finrank_two (ZMod 3) (Fin 2 → ZMod 3) (by simp), Nat.card_zmod]
  · intro n _ F _
    refine ⟨fixesAll_iff, fun a => by simp [Matrix.scalar_apply], faithful_iff, fun _ => ⟨card_roots, ?_⟩⟩
    rw [← card_roots (F := F) (n := n)]
    let f : {a : F // a ^ n = 1} → {g : SL(n, F) // FixesAll g} := fun a =>
      ⟨⟨Matrix.scalar (Fin n) a.1, by simp [Matrix.scalar_apply, a.2]⟩, (fixesAll_iff _).2 ⟨a.1, a.2, rfl⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨fun a b h => ?_, fun g => ?_⟩)).symm
    · apply Subtype.ext
      have := congrFun (congrFun (congrArg (fun g => g.1.1) h) 0) 0
      simpa [f, Matrix.scalar_apply] using this
    · obtain ⟨a, ha, e⟩ := (fixesAll_iff g.1).1 g.2
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext e.symm)⟩
  · have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact faithful_of_gcd 4 h (by decide)

/-! ### `SL₂(𝔽₃)` -/

def y3 : SL(2, ZMod 3) := ⟨!![0, 2; 1, 0], by simp [det_fin_two_of]; decide⟩
def u12 : SL(2, ZMod 2) := ⟨!![1, 1; 0, 1], by decide⟩
def v12 : SL(2, ZMod 2) := ⟨!![0, 1; 1, 1], by decide⟩

/-- Counting the elements of `G` whose class in `G ⧸ N` has a property. -/
theorem card_preimage {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (p : G ⧸ N → Prop) :
    Nat.card {g : G // p (g : G ⧸ N)} = Nat.card N * Nat.card {x : G ⧸ N // p x} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N {x | p x})

theorem neg_of_order_two : ∀ g : SL(2, ZMod 3), orderOf g = 2 ↔ g = -1 := by
  intro g
  rw [orderOf_eq_prime_iff]
  revert g; decide

theorem center3 (g : SL(2, ZMod 3)) : g ∈ Subgroup.center SL(2, ZMod 3) ↔ g = 1 ∨ g = -1 := by
  rw [Subgroup.mem_center_iff]; revert g; decide

theorem card_center3 : Nat.card (Subgroup.center SL(2, ZMod 3)) = 2 := by
  have : (Subgroup.center SL(2, ZMod 3) : Set SL(2, ZMod 3)) = {1, -1} := by
    ext g; exact center3 g
  change Nat.card (Subgroup.center SL(2, ZMod 3) : Set SL(2, ZMod 3)) = 2
  rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

theorem card_sl23 : Nat.card SL(2, ZMod 3) = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_psl23 : Nat.card PSL(2, ZMod 3) = 12 := by
  have := (Subgroup.center SL(2, ZMod 3)).card_mul_index
  rw [card_center3, card_sl23, Subgroup.index] at this
  change 2 * Nat.card PSL(2, ZMod 3) = 24 at this
  omega

theorem psl_sq : Nat.card {x : PSL(2, ZMod 3) // x ^ 2 = 1} = 4 := by
  have h := card_preimage (Subgroup.center SL(2, ZMod 3)) (fun x => x ^ 2 = 1)
  have e : ∀ g : SL(2, ZMod 3), ((g : PSL(2, ZMod 3)) ^ 2 = 1) ↔ (g ^ 2 = 1 ∨ g ^ 2 = -1) := by
    intro g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, center3]
  have c : Nat.card {g : SL(2, ZMod 3) // (g : PSL(2, ZMod 3)) ^ 2 = 1} = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]; decide
  rw [card_center3] at h
  change Nat.card {g : SL(2, ZMod 3) // (g : PSL(2, ZMod 3)) ^ 2 = 1} =
    2 * Nat.card {x : PSL(2, ZMod 3) // x ^ 2 = 1} at h
  omega

theorem card_order_two {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ^ 2 = 1} = Nat.card {x : G // orderOf x = 2} + 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  have : (Finset.univ.filter fun x : G => x ^ 2 = 1) =
      insert 1 (Finset.univ.filter fun x : G => orderOf x = 2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, orderOf_eq_prime_iff]
    constructor
    · intro h
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
    · rintro (rfl | ⟨h, -⟩)
      exacts [one_pow _, h]
  rw [this, Finset.card_insert_of_notMem]
  simp

theorem no_subgroup12 (H : Subgroup SL(2, ZMod 3)) (hH : Nat.card H = 12) :
    (-1 : SL(2, ZMod 3)) ∈ H := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by omega)
  rw [← Subgroup.orderOf_coe, neg_of_order_two] at hx
  exact hx ▸ x.2

/-- grp.linear.false-sl-is-psl-times-centre.witness -/
theorem sl_not_psl_times_center :
    (Nat.card SL(2, ZMod 3) = 24 ∧ orderOf (-1 : SL(2, ZMod 3)) = 2 ∧
      (∀ g : SL(2, ZMod 3), orderOf g = 2 → g = -1)) ∧
    (∃ y : SL(2, ZMod 3), y.1 = !![0, 2; 1, 0] ∧ y ^ 2 = -1 ∧ (y : PSL(2, ZMod 3)) ^ 2 = 1 ∧
      (y : PSL(2, ZMod 3)) ≠ 1 ∧
      ∀ c : Multiplicative (ZMod 2), c ≠ 1 →
        orderOf ((y : PSL(2, ZMod 3)), (1 : Multiplicative (ZMod 2))) = 2 ∧
        orderOf ((1 : PSL(2, ZMod 3)), c) = 2 ∧ orderOf ((y : PSL(2, ZMod 3)), c) = 2) ∧
    Nat.card {x : PSL(2, ZMod 3) × Multiplicative (ZMod 2) // orderOf x = 2} = 7 ∧
    IsEmpty (SL(2, ZMod 3) ≃* PSL(2, ZMod 3) × Multiplicative (ZMod 2)) ∧
    Nonempty (Subgroup.center SL(2, ZMod 3) ≃* Multiplicative (ZMod 2)) ∧
    IsEmpty (SL(2, ZMod 3) ≃* PSL(2, ZMod 3) × Subgroup.center SL(2, ZMod 3)) ∧
    (¬ ∃ H : Subgroup SL(2, ZMod 3), Nat.card H = 12 ∧ H ⊓ Subgroup.center SL(2, ZMod 3) = ⊥) ∧
    (¬ ∃ H : Subgroup SL(2, ZMod 3), Subgroup.IsComplement' H (Subgroup.center SL(2, ZMod 3))) := by
  have hm : orderOf (-1 : SL(2, ZMod 3)) = 2 := (neg_of_order_two _).2 rfl
  have h7 : Nat.card {x : PSL(2, ZMod 3) × Multiplicative (ZMod 2) // orderOf x = 2} = 7 := by
    have h := card_order_two (G := PSL(2, ZMod 3) × Multiplicative (ZMod 2))
    have c2 : ∀ c : Multiplicative (ZMod 2), c ^ 2 = 1 := by decide
    have e : ∀ x : PSL(2, ZMod 3) × Multiplicative (ZMod 2), x ^ 2 = 1 ↔ x.1 ^ 2 = 1 := by
      intro x
      rw [Prod.ext_iff]; simp [c2]
    rw [Nat.card_congr ((Equiv.subtypeEquivRight e).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : PSL(2, ZMod 3) => x ^ 2 = 1))), Nat.card_prod,
      psl_sq] at h
    have : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]; rfl
    omega
  have hiso : IsEmpty (SL(2, ZMod 3) ≃* PSL(2, ZMod 3) × Multiplicative (ZMod 2)) := by
    refine ⟨fun f => ?_⟩
    have : Nat.card {x : PSL(2, ZMod 3) × Multiplicative (ZMod 2) // orderOf x = 2} = 1 := by
      rw [← Nat.card_congr (Equiv.subtypeEquiv f.toEquiv (p := fun g => orderOf g = 2)
        (q := fun x => orderOf x = 2) (fun g => by
          change _ ↔ orderOf (f g) = 2
          rw [MulEquiv.orderOf_eq]))]
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨_, hm⟩⟩⟩
      rw [(neg_of_order_two _).1 a.2, (neg_of_order_two _).1 b.2]
    omega
  have hZ : Nonempty (Subgroup.center SL(2, ZMod 3) ≃* Multiplicative (ZMod 2)) := by
    have : IsCyclic (Subgroup.center SL(2, ZMod 3)) := isCyclic_of_prime_card card_center3
    exact ⟨mulEquivOfCyclicCardEq (card_center3.trans (by rw [Nat.card_eq_fintype_card]; rfl))⟩
  have hsub : ¬ ∃ H : Subgroup SL(2, ZMod 3), Nat.card H = 12 ∧ H ⊓ Subgroup.center SL(2, ZMod 3) = ⊥ := by
    rintro ⟨H, hH, hd⟩
    have : (-1 : SL(2, ZMod 3)) ∈ H ⊓ Subgroup.center SL(2, ZMod 3) :=
      ⟨no_subgroup12 H hH, (center3 _).2 (Or.inr rfl)⟩
    rw [hd, Subgroup.mem_bot] at this
    exact absurd this (by decide)
  refine ⟨⟨card_sl23, hm, fun g => (neg_of_order_two g).1⟩, ?_, h7, hiso, hZ, ?_, hsub, ?_⟩
  · have e3 : y3.1 = !![0, 2; 1, 0] := rfl
    have hy : y3 ^ 2 = -1 := by decide
    have hy2 : (y3 : PSL(2, ZMod 3)) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, center3, hy]; exact Or.inr rfl
    have hy1 : (y3 : PSL(2, ZMod 3)) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff, center3]; decide
    refine ⟨y3, e3, hy, hy2, hy1, fun c hc => ?_⟩
    have c2 : ∀ c : Multiplicative (ZMod 2), c ^ 2 = 1 := by decide
    simp only [orderOf_eq_prime_iff, Prod.pow_mk, Prod.mk_eq_one, Ne, c2, hy2, one_pow, and_true,
      true_and, not_true_eq_false, hy1, hc, and_false, false_and, not_false_eq_true, and_self]
  · obtain ⟨z⟩ := hZ
    exact ⟨fun f => hiso.false (f.trans (MulEquiv.prodCongr (MulEquiv.refl _) z))⟩
  · rintro ⟨H, hH⟩
    have hc := hH.card_mul
    rw [card_center3, card_sl23] at hc
    exact hsub ⟨H, by omega, disjoint_iff.1 hH.disjoint⟩

/-! ### `SLₙ` and simplicity -/

section Simple
variable {F : Type*} [Field F] {n : ℕ}

theorem center_bot_iff [Finite F] (hn : 2 ≤ n) :
    Subgroup.center SL(n, F) = ⊥ ↔ Nat.gcd n (Nat.card F - 1) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hs : ∀ g : SL(n, F), g ∈ Subgroup.center SL(n, F) ↔ FixesAll g := by
    intro g
    rw [fixesAll_iff, Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  rw [← faithful_iff_gcd, Subgroup.eq_bot_iff_forall]
  exact forall_congr' fun g => by rw [hs]

theorem sl_simple_iff [Finite F] (hn : 2 ≤ n) (hg : Shared.Good n F) :
    IsSimpleGroup SL(n, F) ↔ Nat.gcd n (Nat.card F - 1) = 1 := by
  rw [← center_bot_iff hn]
  have hp := Shared.simple (F := F) hn hg
  constructor
  · intro hs
    rcases (Subgroup.center SL(n, F)).normal_of_characteristic.eq_bot_or_eq_top with h | h
    · exact h
    · have : Subsingleton PSL(n, F) := QuotientGroup.subsingleton_iff.2 h
      exact (not_subsingleton PSL(n, F) this).elim
  · intro h
    have e : SL(n, F) ≃* PSL(n, F) :=
      (QuotientGroup.quotientBot (G := SL(n, F))).symm.trans (QuotientGroup.quotientMulEquivOfEq h.symm)
    have : Nontrivial SL(n, F) := e.toEquiv.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective

end Simple

theorem sl2_two_not_simple (F : Type) [Field F] (h : Nat.card F = 2) : ¬ IsSimpleGroup SL(2, F) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  let e : ZMod 2 ≃+* F := ZMod.ringEquivOfPrime F Nat.prime_two (by rwa [← Nat.card_eq_fintype_card])
  intro hs
  have m : SL(2, ZMod 2) ≃* SL(2, F) :=
    { toFun := Matrix.SpecialLinearGroup.map e.toRingHom
      invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
      left_inv := fun g => by ext i j; exact e.symm_apply_apply _
      right_inv := fun g => by ext i j; exact e.apply_symm_apply _
      map_mul' := map_mul _ }
  have : Nontrivial SL(2, ZMod 2) := ⟨⟨1, u12, by decide⟩⟩
  have : IsSimpleGroup SL(2, ZMod 2) := IsSimpleGroup.isSimpleGroup_of_surjective
    m.symm.toMonoidHom m.symm.surjective
  let f : SL(2, ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp perm2
  have hk : f.ker = ⊥ ∨ f.ker = ⊤ := f.normal_ker.eq_bot_or_eq_top
  have h1 : u12 ∉ f.ker := by
    rw [MonoidHom.mem_ker]; decide
  have h2 : v12 ∈ f.ker := by
    rw [MonoidHom.mem_ker]; decide
  rcases hk with hk | hk
  · rw [hk, Subgroup.mem_bot] at h2
    exact absurd h2 (by decide)
  · exact h1 (hk ▸ Subgroup.mem_top _)

theorem sl2_simple_iff (F : Type) [Field F] [Finite F] :
    IsSimpleGroup SL(2, F) ↔ Even (Nat.card F) ∧ 4 ≤ Nat.card F := by
  have h1 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hgcd : Nat.gcd 2 (Nat.card F - 1) = 1 ↔ Even (Nat.card F) := by
    change Nat.Coprime 2 _ ↔ _
    rw [Nat.coprime_two_left, Nat.odd_sub (by omega)]
    simp [parity_simps]
  by_cases h2 : Nat.card F = 2
  · exact iff_of_false (sl2_two_not_simple F h2) (by omega)
  by_cases h3 : Nat.card F = 3
  · refine iff_of_false (fun hs => ?_) (by omega)
    have : Fintype F := Fintype.ofFinite F
    have hc := center_bot_iff (F := F) (n := 2) le_rfl
    rw [h3] at hc
    rcases (Subgroup.center SL(2, F)).normal_of_characteristic.eq_bot_or_eq_top with h | h
    · exact absurd (hc.1 h) (by decide)
    · have : IsMulCommutative SL(2, F) := ⟨⟨fun a b => by
        have := Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center SL(2, F)) a
        exact this⟩⟩
      let p : SL(2, F) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
      let q : SL(2, F) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
      have h0 : p * q = q * p := this.is_comm.comm _ _
      have := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at this
      change (1 : F) * 1 + 1 * 1 = 1 * 1 + 0 * 0 at this
      rw [one_mul, zero_mul, add_zero] at this
      exact one_ne_zero (add_eq_left.1 this)
  · rw [sl_simple_iff (F := F) le_rfl (fun _ => ⟨h2, h3⟩), hgcd]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h
      exact ⟨⟨k, hk⟩, by omega⟩
    · exact fun h => h.1

/-- grp.linear.false-sl-simple.witness -/
theorem sl_not_simple :
    (Nat.card SL(2, ZMod 5) = 120 ∧ Nat.card (Subgroup.center SL(2, ZMod 5)) = 2 ∧
      (∀ g : SL(2, ZMod 5), g ∈ Subgroup.center SL(2, ZMod 5) ↔ g = 1 ∨ g = -1) ∧
      (Subgroup.center SL(2, ZMod 5)).Normal ∧
      IsSimpleGroup PSL(2, ZMod 5) ∧ ¬ IsSimpleGroup SL(2, ZMod 5)) ∧
    (¬ ∀ (n : ℕ) (F : Type) [Field F] [Finite F], IsSimpleGroup PSL(n, F) → IsSimpleGroup SL(n, F)) ∧
    (∀ (n : ℕ) (F : Type) [Field F], 2 ≤ n → Shared.Good n F →
      ∀ (N : Subgroup SL(n, F)) [N.Normal], N ≤ Subgroup.center SL(n, F) ∨ N = ⊤) ∧
    (∀ (n : ℕ) (F : Type) [Field F] [Finite F], 2 ≤ n → Shared.Good n F →
      (IsSimpleGroup SL(n, F) ↔ Subgroup.center SL(n, F) = ⊥) ∧
      (Subgroup.center SL(n, F) = ⊥ ↔ Nat.gcd n (Nat.card F - 1) = 1)) ∧
    (∀ (F : Type) [Field F] [Finite F],
      (IsSimpleGroup SL(2, F) ↔ (∃ k, Nat.card F = 2 ^ k) ∧ 4 ≤ Nat.card F) ∧
      (IsSimpleGroup SL(3, F) ↔ ¬ 3 ∣ Nat.card F - 1)) ∧
    (∀ (n : ℕ) (F : Type) [Field F], Nat.card F = 2 → 3 ≤ n → IsSimpleGroup SL(n, F)) ∧
    (∀ (F : Type) [Field F], Nat.card F = 4 → IsSimpleGroup SL(2, F)) ∧
    IsSimpleGroup SL(3, ZMod 2) := by
  have c5 : ∀ g : SL(2, ZMod 5), g ∈ Subgroup.center SL(2, ZMod 5) ↔ g = 1 ∨ g = -1 := by
    intro g
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [Fintype.card_fin] at hr
      rcases sq_eq_one_iff.1 hr with rfl | rfl
      · left; apply Subtype.ext; simpa using h.symm
      · right; apply Subtype.ext; rw [← h]; simp [← Matrix.diagonal_neg, Matrix.SpecialLinearGroup.coe_neg]
    · rintro (rfl | rfl)
      · exact ⟨1, one_pow _, by simp⟩
      · exact ⟨-1, by simp, by simp [← Matrix.diagonal_neg, Matrix.SpecialLinearGroup.coe_neg]⟩
  have z5 : Nat.card (Subgroup.center SL(2, ZMod 5)) = 2 := by
    have : (Subgroup.center SL(2, ZMod 5) : Set SL(2, ZMod 5)) = {1, -1} := by
      ext g; exact c5 g
    change Nat.card (Subgroup.center SL(2, ZMod 5) : Set SL(2, ZMod 5)) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have s5 : IsSimpleGroup PSL(2, ZMod 5) :=
    Shared.simple le_rfl (fun _ => by rw [Nat.card_zmod]; decide)
  have n5 : ¬ IsSimpleGroup SL(2, ZMod 5) := by
    rw [sl2_simple_iff, Nat.card_zmod]; decide
  have good3 : ∀ {n : ℕ} {F : Type} [Field F], 3 ≤ n → Shared.Good n F := fun h h' => by omega
  refine ⟨⟨?_, z5, c5, inferInstance, s5, n5⟩, fun h => n5 (h 2 (ZMod 5) s5), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.card_SL_field, ZMod.card]; decide
  · intro n F _ hn hg N _
    rcases Shared.dichotomy hn N with h | h
    · exact .inl h
    · exact .inr (top_le_iff.1 (Shared.perfect hn hg ▸ h))
  · intro n F _ _ hn hg
    exact ⟨(sl_simple_iff hn hg).trans (center_bot_iff hn).symm, center_bot_iff hn⟩
  · intro F _ _
    constructor
    · rw [sl2_simple_iff]
      refine and_congr_left fun h4 => ?_
      have : Fintype F := Fintype.ofFinite F
      obtain ⟨p, hp⟩ := CharP.exists F
      obtain ⟨⟨k, hk⟩, hpp, e⟩ := FiniteField.card F p
      rw [← Nat.card_eq_fintype_card] at e
      change Nat.card F = p ^ k at e
      constructor
      · intro h
        rw [e] at h
        have : p = 2 := by
          have h2 := (Nat.even_pow.1 h).1
          exact (Nat.Prime.even_iff hpp).1 h2
        exact ⟨k, this ▸ e⟩
      · rintro ⟨m, hm⟩
        rw [hm] at h4 ⊢
        refine Nat.even_pow.2 ⟨even_two, ?_⟩
        rintro rfl
        omega
    · rw [sl_simple_iff (by omega) (good3 le_rfl), show Nat.gcd 3 (Nat.card F - 1) = 1 ↔ _ from
        Nat.prime_three.coprime_iff_not_dvd]
  · intro n F _ h hn
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    rw [sl_simple_iff (by omega) (good3 hn), h]
    exact Nat.gcd_one_right n
  · intro F _ h
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    rw [sl2_simple_iff, h]; decide
  · rw [sl_simple_iff (by omega) (good3 le_rfl), Nat.card_zmod]; decide

/-! ### `SL₂(𝔽₃)` is not `S₄` -/

/-- The four points of `P¹(𝔽₃)`: the line spanned by a non-zero vector. -/
def line3 (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 0 else if v 0 = 0 then 1 else if v 0 = v 1 then 2 else 3

def rep3 : Fin 4 → Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

def on4 (g : SL(2, ZMod 3)) (i : Fin 4) : Fin 4 := line3 (g.1 *ᵥ rep3 i)

theorem on4_mul : ∀ g h : SL(2, ZMod 3), ∀ i, on4 (g * h) i = on4 g (on4 h i) := by decide +kernel
theorem on4_one : ∀ i, on4 1 i = i := by decide

def perm3 : SL(2, ZMod 3) →* Equiv.Perm (Fin 4) where
  toFun g :=
    { toFun := on4 g
      invFun := on4 g⁻¹
      left_inv := fun i => by rw [← on4_mul, inv_mul_cancel, on4_one]
      right_inv := fun i => by rw [← on4_mul, mul_inv_cancel, on4_one] }
  map_one' := by ext1 i; exact on4_one i
  map_mul' g h := by ext1 i; exact on4_mul g h i

theorem perm3_ker : perm3.ker = Subgroup.center SL(2, ZMod 3) := by
  ext g
  rw [MonoidHom.mem_ker, center3, Equiv.ext_iff]
  change (∀ i, on4 g i = i) ↔ _
  revert g; decide +kernel

theorem perm3_range : perm3.range = alternatingGroup (Fin 4) := by
  have hle : perm3.range ≤ alternatingGroup (Fin 4) := by
    rintro _ ⟨g, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    revert g; decide +kernel
  have h1 : Nat.card perm3.range = 12 := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange perm3).toEquiv, perm3_ker]
    exact card_psl23
  have h2 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

theorem no12 (H : Subgroup SL(2, ZMod 3)) (hH : Nat.card H = 12) : False := by
  classical
  have hm := no_subgroup12 H hH
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, card_sl23] at this
    omega
  have hsq : ∀ g : SL(2, ZMod 3), g ^ 2 ∈ H := Subgroup.sq_mem_of_index_two hi
  have key : ∀ g : SL(2, ZMod 3), g ^ 3 = 1 ∨ g ^ 3 = -1 → g ∈ H := by
    intro g hg
    have h4 : (g ^ 2) ^ 2 ∈ H := hsq _
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, pow_one] at h4
    rcases hg with h | h
    · rwa [h, one_mul] at h4
    · rw [h] at h4
      have := H.mul_mem hm h4
      rwa [← mul_assoc, neg_mul_neg, one_mul, one_mul] at this
  have h18 : Nat.card {g : SL(2, ZMod 3) // g ^ 3 = 1 ∨ g ^ 3 = -1} = 18 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have : Nat.card {g : SL(2, ZMod 3) // g ^ 3 = 1 ∨ g ^ 3 = -1} ≤ Nat.card H :=
    Nat.card_le_card_of_injective (fun g => (⟨g.1, key g.1 g.2⟩ : H))
      (fun a b h => Subtype.ext (congrArg (fun x : H => x.1) h))
  omega

/-- grp.linear.false-sl2-f3-is-s4.witness -/
theorem sl23_not_s4 :
    (Nat.card SL(2, ZMod 3) = 24 ∧ Nat.card (Equiv.Perm (Fin 4)) = 24) ∧
    Nat.card {g : SL(2, ZMod 3) // orderOf g = 2} = 1 ∧
    Nat.card {g : Equiv.Perm (Fin 4) // orderOf g = 2} = 9 ∧
    IsEmpty (SL(2, ZMod 3) ≃* Equiv.Perm (Fin 4)) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ g : SL(2, ZMod 3), g ∈ Subgroup.center SL(2, ZMod 3) ↔ g = 1 ∨ g = -1) ∧
    Nonempty ((SL(2, ZMod 3) ⧸ Subgroup.center SL(2, ZMod 3)) ≃* alternatingGroup (Fin 4)) ∧
    ¬ ∃ H : Subgroup SL(2, ZMod 3), Nat.card H = 12 := by
  have h1 : Nat.card {g : SL(2, ZMod 3) // orderOf g = 2} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨_, (neg_of_order_two (-1)).2 rfl⟩⟩⟩
    rw [(neg_of_order_two _).1 a.2, (neg_of_order_two _).1 b.2]
  have h9 : Nat.card {g : Equiv.Perm (Fin 4) // orderOf g = 2} = 9 := by
    have h := card_order_two (G := Equiv.Perm (Fin 4))
    have : Nat.card {g : Equiv.Perm (Fin 4) // g ^ 2 = 1} = 10 := by
      rw [Nat.card_eq_fintype_card]; decide
    omega
  refine ⟨⟨card_sl23, by rw [Nat.card_perm, Nat.card_fin]; rfl⟩, h1, h9, ⟨fun f => ?_⟩,
    by rw [nat_card_alternatingGroup, Nat.card_fin]; rfl, center3,
    ⟨(QuotientGroup.quotientMulEquivOfEq perm3_ker.symm).trans
      ((QuotientGroup.quotientKerEquivRange perm3).trans (MulEquiv.subgroupCongr perm3_range))⟩, ?_⟩
  · have := Nat.card_congr (Equiv.subtypeEquiv f.toEquiv (p := fun g => orderOf g = 2)
      (q := fun x => orderOf x = 2) (fun g => by
        change _ ↔ orderOf (f g) = 2
        rw [MulEquiv.orderOf_eq]))
    omega
  · rintro ⟨H, hH⟩
    exact no12 H hH

/-! ### Points and lines of the Fano plane -/

section Fano

abbrev G3 := SL(3, ZMod 2)
/-- The seven points. -/
abbrev Pts := {v : Fin 3 → ZMod 2 // v ≠ 0}
/-- The non-zero points on the line with equation `f ⬝ v = 0`. -/
def lineOf (f : Fin 3 → ZMod 2) : Finset Pts := Finset.univ.filter fun v => f ⬝ᵥ v.1 = 0
/-- The lines of the Fano plane. -/
abbrev Lines := {S : Finset Pts // ∃ f : Fin 3 → ZMod 2, f ≠ 0 ∧ S = lineOf f}

theorem inv_mulVec (g : G3) (v : Fin 3 → ZMod 2) : g⁻¹.1 *ᵥ (g.1 *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec]

instance actPts : MulAction G3 Pts where
  smul g v := ⟨g.1 *ᵥ v.1, mulVec_ne g v.2⟩
  one_smul v := Subtype.ext (by
    change (1 : G3).1 *ᵥ v.1 = v.1
    rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec])
  mul_smul g h v := Subtype.ext (by
    change (g * h).1 *ᵥ v.1 = g.1 *ᵥ (h.1 *ᵥ v.1)
    rw [Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec])

theorem smul_val (g : G3) (v : Pts) : (g • v).1 = g.1 *ᵥ v.1 := rfl

/-- The image of the line `f` is the line `f g⁻¹`. -/
theorem image_line (g : G3) (f : Fin 3 → ZMod 2) :
    (lineOf f).image (g • ·) = lineOf (f ᵥ* g⁻¹.1) := by
  ext v
  have : (lineOf f).image (g • ·) = g • lineOf f := rfl
  rw [this, Finset.mem_smul_finset]
  simp only [lineOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [smul_val, ← dotProduct_mulVec, inv_mulVec]; exact hu
  · intro h
    refine ⟨g⁻¹ • v, ?_, smul_inv_smul g v⟩
    rwa [smul_val, dotProduct_mulVec]

theorem vecMul_ne (g : G3) {f : Fin 3 → ZMod 2} (hf : f ≠ 0) : f ᵥ* g.1 ≠ 0 := by
  intro h
  apply hf
  have := congrArg (fun w => w ᵥ* g⁻¹.1) h
  simpa only [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, vecMul_one, zero_vecMul] using this

instance actLines : MulAction G3 Lines where
  smul g S := ⟨S.1.image (g • ·), by
    obtain ⟨f, hf, e⟩ := S.2
    exact ⟨_, vecMul_ne g⁻¹ hf, by rw [e, image_line]⟩⟩
  one_smul S := Subtype.ext (by
    change S.1.image ((1 : G3) • ·) = S.1
    simp)
  mul_smul g h S := Subtype.ext (by
    change S.1.image ((g * h) • ·) = (S.1.image (h • ·)).image (g • ·)
    rw [Finset.image_image]; congr 1; funext v; exact mul_smul g h v)

/-- The line with equation `f`. -/
def L (f : {f : Fin 3 → ZMod 2 // f ≠ 0}) : Lines := ⟨lineOf f.1, f.1, f.2, rfl⟩

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
theorem lineOf_inj : ∀ f f' : Fin 3 → ZMod 2, f ≠ 0 → f' ≠ 0 → lineOf f = lineOf f' → f = f' := by
  decide +kernel

theorem L_bij : Function.Bijective L := by
  constructor
  · intro a b h
    exact Subtype.ext (lineOf_inj _ _ a.2 b.2 (congrArg Subtype.val h))
  · rintro ⟨S, f, hf, e⟩
    exact ⟨⟨f, hf⟩, Subtype.ext e.symm⟩

theorem smul_L (g : G3) (f) : g • L f = L ⟨f.1 ᵥ* g⁻¹.1, vecMul_ne g⁻¹ f.2⟩ :=
  Subtype.ext (image_line g f.1)

theorem smul_L_eq (g : G3) (f f') : g • L f = L f' ↔ f.1 ᵥ* g⁻¹.1 = f'.1 := by
  rw [smul_L, L_bij.1.eq_iff, Subtype.ext_iff]

def e1 : Pts := ⟨![1, 0, 0], by decide⟩
def e2 : Pts := ⟨![0, 1, 0], by decide⟩

theorem fixed_count : ∀ g : Matrix (Fin 3) (Fin 3) (ZMod 2), g.det = 1 →
    Fintype.card {v : Pts // g *ᵥ v.1 = v.1} =
      Fintype.card {f : {f : Fin 3 → ZMod 2 // f ≠ 0} // f.1 ᵥ* g = f.1} := by
  decide +kernel

theorem exists_third : ∀ a b : Fin 3 → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
    ∃ c : Fin 3 → ZMod 2, (Matrix.of ![a, b, c]).det = 1 := by decide +kernel

theorem base_pair (a b : Pts) (h : a ≠ b) : ∃ g : G3, g • e1 = a ∧ g • e2 = b := by
  obtain ⟨c, hc⟩ := exists_third a.1 b.1 a.2 b.2 (fun e => h (Subtype.ext e))
  refine ⟨⟨(Matrix.of ![a.1, b.1, c])ᵀ, by rw [det_transpose, hc]⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (Matrix.of ![a.1, b.1, c])ᵀ *ᵥ ![1, 0, 0] = a.1
    ext i; simp [mulVec, dotProduct, Fin.sum_univ_three]
  · apply Subtype.ext
    change (Matrix.of ![a.1, b.1, c])ᵀ *ᵥ ![0, 1, 0] = b.1
    ext i; simp [mulVec, dotProduct, Fin.sum_univ_three]

theorem two_pts (a b c d : Pts) (hab : a ≠ b) (hcd : c ≠ d) : ∃ g : G3, g • a = c ∧ g • b = d := by
  obtain ⟨g, g1, g2⟩ := base_pair a b hab
  obtain ⟨h, h1, h2⟩ := base_pair c d hcd
  refine ⟨h * g⁻¹, ?_, ?_⟩
  · rw [mul_smul, ← g1, inv_smul_smul, h1]
  · rw [mul_smul, ← g2, inv_smul_smul, h2]

theorem base_lines (a b : {f : Fin 3 → ZMod 2 // f ≠ 0}) (h : a ≠ b) :
    ∃ g : G3, g • L ⟨e1.1, e1.2⟩ = L a ∧ g • L ⟨e2.1, e2.2⟩ = L b := by
  obtain ⟨k, k1, k2⟩ := base_pair ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (fun e => h (Subtype.ext (Subtype.ext_iff.1 e :)))
  have key : ∀ (e : Pts) (f : {f : Fin 3 → ZMod 2 // f ≠ 0}), k • e = ⟨f.1, f.2⟩ →
      (Matrix.SpecialLinearGroup.transpose k)⁻¹ • L ⟨e.1, e.2⟩ = L f := by
    intro e f he
    rw [smul_L_eq, inv_inv]
    change e.1 ᵥ* (k.1)ᵀ = f.1
    rw [vecMul_transpose]
    exact congrArg Subtype.val he
  exact ⟨_, key e1 a k1, key e2 b k2⟩

theorem two_lines (a b c d : Lines) (hab : a ≠ b) (hcd : c ≠ d) : ∃ g : G3, g • a = c ∧ g • b = d := by
  obtain ⟨a, rfl⟩ := L_bij.2 a
  obtain ⟨b, rfl⟩ := L_bij.2 b
  obtain ⟨c, rfl⟩ := L_bij.2 c
  obtain ⟨d, rfl⟩ := L_bij.2 d
  obtain ⟨g, g1, g2⟩ := base_lines a b (fun e => hab (by rw [e]))
  obtain ⟨h, h1, h2⟩ := base_lines c d (fun e => hcd (by rw [e]))
  refine ⟨h * g⁻¹, ?_, ?_⟩
  · rw [mul_smul, ← g1, inv_smul_smul, h1]
  · rw [mul_smul, ← g2, inv_smul_smul, h2]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
theorem stab_lines_orbit : ∀ f f' : Fin 3 → ZMod 2, f ≠ 0 → f' ≠ 0 → f 0 = f' 0 →
    ∃ g : Matrix (Fin 3) (Fin 3) (ZMod 2), g.det = 1 ∧ g *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧ f ᵥ* g = f' := by
  decide +kernel

theorem stab_moves : ∀ f : Fin 3 → ZMod 2, f ≠ 0 →
    ∃ g : Matrix (Fin 3) (Fin 3) (ZMod 2), g.det = 1 ∧ g *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧ f ᵥ* g ≠ f := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
theorem fixed_eq (g : G3) :
    Nat.card (MulAction.fixedBy Pts g) = Nat.card (MulAction.fixedBy Lines g) := by
  have h1 : Nat.card (MulAction.fixedBy Pts g) = Fintype.card {v : Pts // g.1 *ᵥ v.1 = v.1} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => Subtype.ext_iff)
  have h2 : Nat.card (MulAction.fixedBy Lines g) =
      Nat.card {f : {f : Fin 3 → ZMod 2 // f ≠ 0} // f.1 ᵥ* g⁻¹.1 = f.1} := by
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨L f.1, ?_⟩) ⟨fun a b h => ?_, fun S => ?_⟩)
    · rw [MulAction.mem_fixedBy, smul_L_eq]; exact f.2
    · exact Subtype.ext (L_bij.1 (Subtype.ext_iff.1 h :))
    · obtain ⟨S, hS⟩ := S
      obtain ⟨f, rfl⟩ := L_bij.2 S
      rw [MulAction.mem_fixedBy, smul_L_eq] at hS
      exact ⟨⟨f, hS⟩, rfl⟩
  have h3 : ∀ v : Pts, g.1 *ᵥ v.1 = v.1 ↔ g⁻¹.1 *ᵥ v.1 = v.1 := by
    intro v
    constructor
    · intro h; conv_lhs => rw [← h]
      exact inv_mulVec g _
    · intro h; conv_lhs => rw [← h]
      simpa using inv_mulVec g⁻¹ v.1
  have h4 := fixed_count g⁻¹.1 g⁻¹.2
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h4
  rw [h1, h2, ← h4, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight h3)

end Fano

set_option maxHeartbeats 2000000 in
/-- grp.linear.false-same-fixed-points-means-equivalent.witness -/
theorem same_fixed_points_not_iso :
    (Function.Bijective (toGL : G3 →* GL (Fin 3) (ZMod 2)) ∧ Nat.card G3 = 168 ∧
      Nat.card Pts = 7 ∧ Nat.card Lines = 7) ∧
    (∀ g : G3, Nat.card (MulAction.fixedBy Pts g) = Nat.card (MulAction.fixedBy Lines g)) ∧
    (∀ a b c d : Pts, a ≠ b → c ≠ d → ∃ g : G3, g • a = c ∧ g • b = d) ∧
    (∀ a b c d : Lines, a ≠ b → c ≠ d → ∃ g : G3, g • a = c ∧ g • b = d) ∧
    (¬ ∃ φ : Pts ≃ Lines, ∀ (g : G3) x, φ (g • x) = g • φ x) ∧
    ((∀ S : Lines, ∃ g ∈ MulAction.stabilizer G3 e1, g • S ≠ S) ∧
      (∀ x : Pts, (∀ g ∈ MulAction.stabilizer G3 e1, g • x = x) ↔ x = e1) ∧
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G3 e1) Pts) = 2 ∧
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G3 e1) Lines) = 2) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (X Y : Type) [Finite X] [Finite Y] [MulAction G X]
        [MulAction G Y], (∀ g : G, Nat.card (MulAction.fixedBy X g) = Nat.card (MulAction.fixedBy Y g)) →
        ∃ φ : X ≃ Y, ∀ (g : G) x, φ (g • x) = g • φ x) := by
  have moves : ∀ S : Lines, ∃ g ∈ MulAction.stabilizer G3 e1, g • S ≠ S := by
    intro S
    obtain ⟨f, rfl⟩ := L_bij.2 S
    obtain ⟨g, hd, h1, h2⟩ := stab_moves f.1 f.2
    let k : G3 := ⟨g, hd⟩
    have hk : k ∈ MulAction.stabilizer G3 e1 := Subtype.ext h1
    refine ⟨k⁻¹, inv_mem hk, fun h => h2 ?_⟩
    rw [smul_L_eq, inv_inv] at h
    exact h
  have noiso : ¬ ∃ φ : Pts ≃ Lines, ∀ (g : G3) x, φ (g • x) = g • φ x := by
    rintro ⟨φ, hφ⟩
    obtain ⟨g, hg, h⟩ := moves (φ e1)
    apply h
    rw [← hφ, MulAction.mem_stabilizer_iff.1 hg]
  have bij : Function.Bijective (toGL : G3 →* GL (Fin 3) (ZMod 2)) := by
    refine ⟨toGL_injective, fun g => ?_⟩
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    refine ⟨⟨g.1, this _ ?_⟩, Units.ext rfl⟩
    exact (Matrix.isUnits_det_units g).ne_zero
  have cP : Nat.card Pts = 7 := by rw [Nat.card_eq_fintype_card]; decide
  have cL : Nat.card Lines = 7 := by
    rw [← Nat.card_congr (Equiv.ofBijective L L_bij), Nat.card_eq_fintype_card]; decide
  have orbP : ∀ v w : Pts, v ≠ e1 → w ≠ e1 → ∃ g : MulAction.stabilizer G3 e1, g • v = w := by
    intro v w hv hw
    obtain ⟨g, g1, g2⟩ := two_pts e1 v e1 w (Ne.symm hv) (Ne.symm hw)
    exact ⟨⟨g, g1⟩, g2⟩
  have two : ∀ {X : Type} [MulAction (MulAction.stabilizer G3 e1) X] (P : X → Prop) (a b : X),
      P a → ¬ P b → (∀ (g : MulAction.stabilizer G3 e1) x, P (g • x) ↔ P x) →
      (∀ x y, (P x ↔ P y) → ∃ g : MulAction.stabilizer G3 e1, g • x = y) →
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G3 e1) X) = 2 := by
    intro X _ P a b ha hb inv tr
    rw [Nat.card_eq_two_iff]
    refine ⟨Quotient.mk'' a, Quotient.mk'' b, fun h => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Quotient.exact' h
      exact hb ((inv g b).1 (by rw [show g • b = a from hg]; exact ha))
    · rw [Set.eq_univ_iff_forall]
      intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        by_cases hx : P x
        · left
          exact Quotient.sound' (tr a x (iff_of_true ha hx))
        · right
          exact Quotient.sound' (tr b x (iff_of_false hb hx))
  refine ⟨⟨bij, ?_, cP, cL⟩, fixed_eq, two_pts, two_lines, noiso, ⟨moves, ?_, ?_, ?_⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · intro x
    constructor
    · intro h
      by_contra hx
      have : ∃ w : Pts, w ≠ e1 ∧ w ≠ x := by
        have h3 : ∀ x : Pts, ∃ w : Pts, w ≠ e1 ∧ w ≠ x := by decide
        exact h3 x
      obtain ⟨w, w1, w2⟩ := this
      obtain ⟨g, hg⟩ := orbP x w hx w1
      exact w2 (hg ▸ h g.1 g.2)
    · rintro rfl g hg; exact hg
  · refine two (fun x => x = e1) e1 e2 rfl (by decide) (fun g x => ?_) (fun x y h => ?_)
    · constructor
      · intro h
        have h' := congrArg (fun z => g⁻¹ • z) h
        simp only [inv_smul_smul] at h'
        exact h'.trans (g⁻¹).2
      · rintro rfl; exact g.2
    · by_cases hx : x = e1
      · exact ⟨1, by rw [one_smul, hx, h.1 hx]⟩
      · exact orbP x y hx (fun hy => hx (h.2 hy))
  · let P : Lines → Prop := fun S => e1 ∈ S.1
    have inv : ∀ (g : MulAction.stabilizer G3 e1) S, P (g • S) ↔ P S := by
      intro g S
      change e1 ∈ S.1.image (g.1 • ·) ↔ e1 ∈ S.1
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, e⟩
        have : u = e1 := by
          apply MulAction.injective g.1
          exact e.trans (show g.1 • e1 = e1 from g.2).symm
        exact this ▸ hu
      · exact fun h => ⟨e1, h, g.2⟩
    have mem : ∀ f, P (L f) ↔ f.1 0 = 0 := by
      intro f
      change e1 ∈ lineOf f.1 ↔ _
      simp [lineOf, e1, dotProduct, Fin.sum_univ_three]
    refine two P (L ⟨![0, 1, 0], by decide⟩) (L ⟨![1, 0, 0], by decide⟩) ((mem _).2 rfl)
      (fun h => absurd ((mem _).1 h) (by decide)) inv (fun S T h => ?_)
    obtain ⟨f, rfl⟩ := L_bij.2 S
    obtain ⟨f', rfl⟩ := L_bij.2 T
    rw [mem, mem] at h
    have h0 : f.1 0 = f'.1 0 := by
      have : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
      exact this _ _ h
    obtain ⟨g, hd, h1, h2⟩ := stab_lines_orbit f.1 f'.1 f.2 f'.2 h0
    let k : G3 := ⟨g, hd⟩
    have hk : k ∈ MulAction.stabilizer G3 e1 := Subtype.ext h1
    refine ⟨⟨k⁻¹, inv_mem hk⟩, ?_⟩
    change k⁻¹ • L f = L f'
    rw [smul_L_eq, inv_inv]
    exact h2
  · intro h
    exact noiso (h G3 Pts Lines fixed_eq)

/-! ### Two simple groups of order `20160` -/

section Order20160

/-! Vectors of `𝔽₄³` are coded by numbers below `64`, two bits for each coordinate; the digits
`0, 1, 2, 3` stand for `0, 1, w, w + 1`, where `w² = w + 1`. -/

def wv (v : ℕ) : ℕ :=
  ((v >>> 1) &&& 21) ||| (((v &&& 21) ^^^ ((v >>> 1) &&& 21)) <<< 1)
def sm (s v : ℕ) : ℕ :=
  (if s &&& 1 = 0 then 0 else v) ^^^ (if s &&& 2 = 0 then 0 else wv v)
def app (c0 c1 c2 x : ℕ) : ℕ := sm (x &&& 3) c0 ^^^ sm ((x >>> 2) &&& 3) c1 ^^^ sm (x >>> 4) c2
def dg (v i : ℕ) : ℕ := (v >>> (2 * i)) &&& 3
def term (a b c i j k : ℕ) : ℕ := sm (dg a i) (sm (dg b j) (dg c k))
def dt (a b c : ℕ) : ℕ :=
  term a b c 0 1 2 ^^^ term a b c 0 2 1 ^^^ term a b c 1 0 2 ^^^ term a b c 1 2 0 ^^^
    term a b c 2 0 1 ^^^ term a b c 2 1 0
/-- `gᵏ` is a non-zero scalar, for the matrix with columns `a, b, c`. -/
def sc (k a b c : ℕ) : Bool :=
  let x := (app a b c)^[k] 1
  (x == 1 || x == 2 || x == 3) && (app a b c)^[k] 4 == x <<< 2 && (app a b c)^[k] 16 == x <<< 4
def test (k v b c : ℕ) : Bool := dt v b c == 1 && sc k v b c
def cnt (k v : ℕ) : ℕ := ((List.range 64).map fun b => (List.range 64).countP (test k v b)).sum

theorem cnt_2_1 : cnt 2 1 = 76 := by decide +kernel
theorem cnt_2_2 : cnt 2 2 = 76 := by decide +kernel
theorem cnt_2_3 : cnt 2 3 = 76 := by decide +kernel
theorem cnt_2_4 : cnt 2 4 = 12 := by decide +kernel
theorem cnt_3_1 : cnt 3 1 = 321 := by decide +kernel
theorem cnt_3_2 : cnt 3 2 = 321 := by decide +kernel
theorem cnt_3_3 : cnt 3 3 = 321 := by decide +kernel
theorem cnt_3_4 : cnt 3 4 = 96 := by decide +kernel
theorem cnt_4_1 : cnt 4 1 = 256 := by decide +kernel
theorem cnt_4_2 : cnt 4 2 = 256 := by decide +kernel
theorem cnt_4_3 : cnt 4 3 = 256 := by decide +kernel
theorem cnt_4_4 : cnt 4 4 = 192 := by decide +kernel
theorem cnt_5_1 : cnt 5 1 = 385 := by decide +kernel
theorem cnt_5_2 : cnt 5 2 = 385 := by decide +kernel
theorem cnt_5_3 : cnt 5 3 = 385 := by decide +kernel
theorem cnt_5_4 : cnt 5 4 = 384 := by decide +kernel
theorem cnt_7_1 : cnt 7 1 = 1 := by decide +kernel
theorem cnt_7_2 : cnt 7 2 = 1 := by decide +kernel
theorem cnt_7_3 : cnt 7 3 = 1 := by decide +kernel
theorem cnt_7_4 : cnt 7 4 = 288 := by decide +kernel

theorem cnt_eq (k v : ℕ) :
    Nat.card {p : Fin 64 × Fin 64 // test k v p.1 p.2 = true} = cnt k v := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ f : ℕ → ℕ, ∑ i : Fin 64, f i = ((List.range 64).map f).sum := by
    intro f
    rw [Fin.sum_univ_eq_sum_range f, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  have h' : ∀ q : ℕ → Bool, (∑ i : Fin 64, if q i = true then 1 else 0) = (List.range 64).countP q := by
    intro q
    rw [h (fun i => if q i = true then 1 else 0)]
    generalize List.range 64 = l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons, add_comm]
  unfold cnt
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => h' _

variable {K : Type} [Field K]

def φ (w : K) (s : ℕ) : K := ((s &&& 1 : ℕ) : K) + (((s >>> 1) &&& 1 : ℕ) : K) * w
def V (w : K) (n : ℕ) : Fin 3 → K := fun i => φ w (dg n i)

theorem dg_lt (n i : ℕ) : dg n i < 4 := Nat.lt_succ_of_le Nat.and_le_right
theorem xor_lt4 {a b : ℕ} (ha : a < 4) (hb : b < 4) : a ^^^ b < 4 :=
  Nat.xor_lt_two_pow (n := 2) ha hb
theorem xor_lt64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 :=
  Nat.xor_lt_two_pow (n := 6) ha hb

theorem sm_lt4 : ∀ s < 4, ∀ t < 4, sm s t < 4 := by decide
theorem sm_lt64 : ∀ s < 4, ∀ v < 64, sm s v < 64 := by decide +kernel
theorem sm_digit : ∀ s < 4, ∀ v < 64, ∀ i < 3, dg (sm s v) i = sm s (dg v i) := by decide +kernel
theorem dg_xor (a b i : ℕ) : dg (a ^^^ b) i = dg a i ^^^ dg b i := by
  unfold dg
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]

theorem app_lt {a b c x : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hx : x < 64) :
    app a b c x < 64 := by
  have h1 : x &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have h2 : (x >>> 2) &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have h3 : x >>> 4 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  exact xor_lt64 (xor_lt64 (sm_lt64 _ h1 _ ha) (sm_lt64 _ h2 _ hb)) (sm_lt64 _ h3 _ hc)

theorem iter_lt {a b c x : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hx : x < 64) (k : ℕ) :
    (app a b c)^[k] x < 64 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact app_lt ha hb hc ih

variable (w : K) (hw : w ^ 2 = w + 1) (h2 : (2 : K) = 0)
include hw h2

theorem φ_add : ∀ s < 4, ∀ t < 4, φ w (s ^^^ t) = φ w s + φ w t := by
  intro s hs t ht
  interval_cases s <;> interval_cases t <;> simp [φ, Nat.shiftRight_eq_div_pow] <;> grind

theorem φ_mul : ∀ s < 4, ∀ t < 4, φ w (sm s t) = φ w s * φ w t := by
  intro s hs t ht
  interval_cases s <;> interval_cases t <;> simp [φ, sm, wv, Nat.shiftRight_eq_div_pow] <;> grind

theorem φ_inj (w0 : w ≠ 0) (w1 : w ≠ 1) : ∀ s < 4, ∀ t < 4, φ w s = φ w t → s = t := by
  intro s hs t ht
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  interval_cases s <;> interval_cases t <;> simp [φ, Nat.shiftRight_eq_div_pow] <;> grind

theorem V_add (a b : ℕ) : V w (a ^^^ b) = V w a + V w b := by
  funext i
  simp only [V, Pi.add_apply, dg_xor]
  exact φ_add w hw h2 _ (dg_lt _ _) _ (dg_lt _ _)

theorem V_sm {s v : ℕ} (hs : s < 4) (hv : v < 64) : V w (sm s v) = φ w s • V w v := by
  funext i
  simp only [V, Pi.smul_apply, smul_eq_mul]
  rw [sm_digit s hs v hv i i.2]
  exact φ_mul w hw h2 _ hs _ (dg_lt _ _)

def Mt (a b c : ℕ) : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => V w (![a, b, c] j) i

theorem Mt_app {a b c x : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hx : x < 64) :
    Mt w a b c *ᵥ V w x = V w (app a b c x) := by
  have h1 : x &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have h2' : (x >>> 2) &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  have h3 : x >>> 4 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold app
  rw [V_add w hw h2, V_add w hw h2, V_sm w hw h2 h1 ha, V_sm w hw h2 h2' hb, V_sm w hw h2 h3 hc]
  have e0 : V w x 0 = φ w (x &&& 3) := rfl
  have e1 : V w x 1 = φ w ((x >>> 2) &&& 3) := rfl
  have e2 : V w x 2 = φ w (x >>> 4) := by
    have : ∀ x < 64, dg x 2 = x >>> 4 := by decide
    exact congrArg (φ w) (this x hx)
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1, e2]
  simp [Mt, mul_comm]

theorem Mt_pow {a b c x : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hx : x < 64) (k : ℕ) :
    (Mt w a b c) ^ k *ᵥ V w x = V w ((app a b c)^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, Mt_app w hw h2 ha hb hc (iter_lt ha hb hc hx k),
      Function.iterate_succ_apply']

theorem Mt_det (a b c : ℕ) : (Mt w a b c).det = φ w (dt a b c) := by
  have hn : ∀ x : K, -x = x := fun x => by linear_combination (-x) * h2
  have t4 : ∀ i j k, term a b c i j k < 4 := fun i j k =>
    sm_lt4 _ (dg_lt _ _) _ (sm_lt4 _ (dg_lt _ _) _ (dg_lt _ _))
  have tv : ∀ i j k : Fin 3, φ w (term a b c i j k) = V w a i * V w b j * V w c k := by
    intro i j k
    unfold term V
    rw [φ_mul w hw h2 _ (dg_lt _ _) _ (sm_lt4 _ (dg_lt _ _) _ (dg_lt _ _)),
      φ_mul w hw h2 _ (dg_lt _ _) _ (dg_lt _ _), mul_assoc]
  have x := @xor_lt4
  unfold dt
  rw [φ_add w hw h2 _ (x (x (x (x (t4 _ _ _) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)) _ (t4 _ _ _),
    φ_add w hw h2 _ (x (x (x (t4 _ _ _) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)) _ (t4 _ _ _),
    φ_add w hw h2 _ (x (x (t4 _ _ _) (t4 _ _ _)) (t4 _ _ _)) _ (t4 _ _ _),
    φ_add w hw h2 _ (x (t4 _ _ _) (t4 _ _ _)) _ (t4 _ _ _),
    φ_add w hw h2 _ (t4 _ _ _) _ (t4 _ _ _)]
  rw [show term a b c 0 1 2 = term a b c (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) from rfl,
    show term a b c 0 2 1 = term a b c (0 : Fin 3) (2 : Fin 3) (1 : Fin 3) from rfl,
    show term a b c 1 0 2 = term a b c (1 : Fin 3) (0 : Fin 3) (2 : Fin 3) from rfl,
    show term a b c 1 2 0 = term a b c (1 : Fin 3) (2 : Fin 3) (0 : Fin 3) from rfl,
    show term a b c 2 0 1 = term a b c (2 : Fin 3) (0 : Fin 3) (1 : Fin 3) from rfl,
    show term a b c 2 1 0 = term a b c (2 : Fin 3) (1 : Fin 3) (0 : Fin 3) from rfl]
  simp only [tv]
  rw [det_fin_three]
  simp only [sub_eq_add_neg, hn]
  simp only [Mt, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
  ring

variable (w0 : w ≠ 0) (w1 : w ≠ 1) (hK : Nat.card K = 4)
include w0 w1 hK

theorem V_bij : Function.Bijective (fun x : Fin 64 => V w x) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    have d : ∀ i : Fin 3, dg a i = dg b i := fun i =>
      φ_inj w hw h2 w0 w1 _ (dg_lt _ _) _ (dg_lt _ _) (congrFun h i)
    have : ∀ a b : Fin 64, (∀ i : Fin 3, dg a i = dg b i) → a = b := by decide +kernel
    exact this a b d
  · rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := K), hK]; rfl

omit w0 w1 hK in
theorem V_basis : V w 1 = Pi.single 0 1 ∧ V w 4 = Pi.single 1 1 ∧ V w 16 = Pi.single 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [V, φ, dg, Nat.shiftRight_eq_div_pow]

theorem cube {a : K} (ha : a ≠ 0) : a ^ 3 = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have := FiniteField.pow_card_sub_one_eq_one a ha
  rwa [← Nat.card_eq_fintype_card, hK] at this

theorem central_iff (g : SL(3, K)) :
    g ∈ Subgroup.center SL(3, K) ↔ ∃ a : K, a ≠ 0 ∧ g.1 = Matrix.scalar (Fin 3) a := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, e⟩
    exact ⟨r, fun h => by simp [h] at hr, e.symm⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨a, cube w hw h2 w0 w1 hK ha, e.symm⟩

theorem scalar_iff {a b c : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (k : ℕ) :
    (∃ t : K, t ≠ 0 ∧ (Mt w a b c) ^ k = Matrix.scalar (Fin 3) t) ↔ sc k a b c = true := by
  obtain ⟨b1, b4, b16⟩ := V_basis w hw h2
  have inj : ∀ x y : ℕ, x < 64 → y < 64 → V w x = V w y → x = y := by
    intro x y hx hy h
    exact congrArg Fin.val ((V_bij w hw h2 w0 w1 hK).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have col : ∀ (j : Fin 3) (x : ℕ), x < 64 → V w x = Pi.single j 1 →
      ∀ i, ((Mt w a b c) ^ k) i j = V w ((app a b c)^[k] x) i := by
    intro j x hx e i
    have := congrFun (Mt_pow w hw h2 ha hb hc hx k) i
    rwa [e, mulVec_single_one] at this
  have sv : ∀ s < 4, V w s = φ w s • V w 1 ∧ V w (s <<< 2) = φ w s • V w 4 ∧
      V w (s <<< 4) = φ w s • V w 16 := by
    intro s hs
    have e : ∀ s < 4, sm s 1 = s ∧ sm s 4 = s <<< 2 ∧ sm s 16 = s <<< 4 := by decide
    obtain ⟨p, q, r⟩ := e s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [← V_sm w hw h2 hs (by omega), p]
    · rw [← V_sm w hw h2 hs (by omega), q]
    · rw [← V_sm w hw h2 hs (by omega), r]
  have sh : ∀ s < 4, s <<< 2 < 64 ∧ s <<< 4 < 64 := by decide
  unfold sc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, t0, e⟩
    obtain ⟨s, hs⟩ := (V_bij w hw h2 w0 w1 hK).2 (t • V w 1)
    have hs' : φ w (dg s 0) = t := by
      have := congrFun hs 0
      change V w s 0 = t * V w 1 0 at this
      rw [b1, Pi.single_eq_same, mul_one] at this
      exact this
    set d := dg s 0 with hd
    have d4 : d < 4 := dg_lt _ _
    have d0 : d ≠ 0 := by
      intro h; apply t0; rw [← hs', h]; simp [φ]
    have key : ∀ x y : ℕ, x < 64 → y < 64 → V w y = φ w d • V w x → (app a b c)^[k] x = y := by
      intro x y hx hy h
      apply inj _ _ (iter_lt ha hb hc hx k) hy
      rw [← Mt_pow w hw h2 ha hb hc hx k, e, h, hs', Matrix.scalar_apply]
      funext i; simp [mulVec_diagonal]
    have x1 := key 1 d (by omega) (by omega) (sv d d4).1
    have x2 := key 4 (d <<< 2) (by omega) (sh d d4).1 (sv d d4).2.1
    have x3 := key 16 (d <<< 4) (by omega) (sh d d4).2 (sv d d4).2.2
    rw [x1, x2, x3]
    exact ⟨⟨by omega, rfl⟩, rfl⟩
  · rintro ⟨⟨hx, h4⟩, h16⟩
    set x := (app a b c)^[k] 1 with hxd
    have x4 : x < 4 := by omega
    have x0 : x ≠ 0 := by omega
    refine ⟨φ w x, fun h => x0 (φ_inj w hw h2 w0 w1 x x4 0 (by omega) (by rw [h]; simp [φ])), ?_⟩
    have c0 := col 0 1 (by omega) b1
    have c1 := col 1 4 (by omega) b4
    have c2 := col 2 16 (by omega) b16
    rw [← hxd, (sv x x4).1, b1] at c0
    rw [h4, (sv x x4).2.1, b4] at c1
    rw [h16, (sv x x4).2.2, b16] at c2
    ext i j
    rw [Matrix.scalar_apply]
    fin_cases j
    · exact (c0 i).trans (by fin_cases i <;> simp)
    · exact (c1 i).trans (by fin_cases i <;> simp)
    · exact (c2 i).trans (by fin_cases i <;> simp)

def mkSL (M : Matrix (Fin 3) (Fin 3) K) (h : M.det = 1) : SL(3, K) := ⟨M, h⟩

omit w0 w1 hK hw h2 in
/-- The number of `g` in `SL₃(K)` with first column `v` and `gᵏ` central. -/
noncomputable def Nv (k : ℕ) (v : Fin 3 → K) : ℕ :=
  Nat.card {g : SL(3, K) // g.1.col 0 = v ∧ g ^ k ∈ Subgroup.center SL(3, K)}

theorem Nv_cnt (k v : ℕ) (hv : v < 64) : Nv k (V w v) = cnt k v := by
  rw [← cnt_eq]
  unfold Nv
  have det1 : ∀ b c : ℕ, test k v b c = true → (Mt w v b c).det = 1 := by
    intro b c h
    simp only [test, Bool.and_eq_true, beq_iff_eq] at h
    rw [Mt_det w hw h2, h.1]; simp [φ]
  have hc : ∀ (b c : Fin 64) (g : SL(3, K)), g.1 = Mt w v b c →
      (g ^ k ∈ Subgroup.center SL(3, K) ↔ sc k v b c = true) := by
    intro b c g e
    rw [central_iff w hw h2 w0 w1 hK, ← scalar_iff w hw h2 w0 w1 hK hv b.2 c.2,
      Matrix.SpecialLinearGroup.coe_pow, e]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨mkSL (Mt w v p.1.1 p.1.2) (det1 _ _ p.2), ?_, ?_⟩)
    ⟨fun p q h => ?_, fun g => ?_⟩)
  · funext i; rfl
  · rw [hc p.1.1 p.1.2 _ rfl]
    have := p.2
    simp only [test, Bool.and_eq_true] at this
    exact this.2
  · have e : Mt w v p.1.1 p.1.2 = Mt w v q.1.1 q.1.2 := congrArg (fun g => g.1.1) h
    apply Subtype.ext
    apply Prod.ext
    · exact (V_bij w hw h2 w0 w1 hK).1 (funext fun i => congrFun (congrFun e i) 1)
    · exact (V_bij w hw h2 w0 w1 hK).1 (funext fun i => congrFun (congrFun e i) 2)
  · obtain ⟨g, g0, gk⟩ := g
    obtain ⟨b, hb⟩ := (V_bij w hw h2 w0 w1 hK).2 (g.1.col 1)
    obtain ⟨c, hcc⟩ := (V_bij w hw h2 w0 w1 hK).2 (g.1.col 2)
    have e : Mt w v b c = g.1 := by
      ext i j
      fin_cases j
      · exact (congrFun g0 i).symm
      · exact congrFun hb i
      · exact congrFun hcc i
    have d : (Mt w v b c).det = 1 := e ▸ g.2
    have s : sc k v b c = true := by
      rw [← hc b c g e.symm]; exact gk
    refine ⟨⟨(b, c), ?_⟩, Subtype.ext (Subtype.ext e)⟩
    simp only [test, Bool.and_eq_true, beq_iff_eq, s, and_true]
    apply φ_inj w hw h2 w0 w1
    · have x := @xor_lt4
      have t4 : ∀ i j k', term v b c i j k' < 4 := fun i j k' =>
        sm_lt4 _ (dg_lt _ _) _ (sm_lt4 _ (dg_lt _ _) _ (dg_lt _ _))
      exact x (x (x (x (x (t4 _ _ _) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)) (t4 _ _ _)
    · omega
    · rw [← Mt_det w hw h2, d]; simp [φ]

omit w hw h2 w0 w1 hK in
theorem inv_mulVec' (g : SL(3, K)) (v : Fin 3 → K) : g⁻¹.1 *ᵥ (g.1 *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec]

omit w hw h2 w0 w1 hK in
theorem conj_count (k : ℕ) (h : SL(3, K)) (u v : Fin 3 → K) (h0 : h.1 *ᵥ Pi.single 0 1 = Pi.single 0 1)
    (huv : h.1 *ᵥ u = v) : Nv k u = Nv k v := by
  have h0' : h⁻¹.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    conv_lhs => rw [← h0]
    exact inv_mulVec' h _
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj h).toEquiv fun g => ?_)
  change _ ↔ (h * g * h⁻¹).1.col 0 = v ∧ (MulAut.conj h g) ^ k ∈ _
  have c : (h * g * h⁻¹).1.col 0 = h.1 *ᵥ (g.1.col 0) := by
    rw [← mulVec_single_one, ← mulVec_single_one, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, h0']
  rw [c, ← map_pow]
  refine and_congr ?_ ?_
  · constructor
    · rintro rfl; exact huv
    · intro e
      have := congrArg (fun z => h⁻¹.1 *ᵥ z) (e.trans huv.symm)
      simpa only [inv_mulVec'] using this
  · constructor
    · intro m
      exact (inferInstance : (Subgroup.center SL(3, K)).Normal).conj_mem _ m h
    · intro m
      have := (inferInstance : (Subgroup.center SL(3, K)).Normal).conj_mem _ m h⁻¹
      simpa [MulAut.conj_apply, mul_assoc] using this

theorem total (k : ℕ) : Nat.card {g : SL(3, K) // g ^ k ∈ Subgroup.center SL(3, K)} =
    cnt k 1 + cnt k 2 + cnt k 3 + 60 * cnt k 4 := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  let e : Fin 64 ≃ (Fin 3 → K) := Equiv.ofBijective _ (V_bij w hw h2 w0 w1 hK)
  have split : Nat.card {g : SL(3, K) // g ^ k ∈ Subgroup.center SL(3, K)} = ∑ x : Fin 64, Nv k (V w x) := by
    change _ = ∑ x : Fin 64, Nv k (e x)
    rw [Equiv.sum_comp e (Nv k)]
    unfold Nv
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun g => ⟨g.1.1.col 0, g.1, rfl, g.2⟩
        invFun := fun p => ⟨p.2.1, p.2.2.2⟩
        left_inv := fun g => rfl
        right_inv := fun p => by
          obtain ⟨v, g, rfl, m⟩ := p
          rfl }
  have z : Nv k (V w 0) = 0 := by
    have v0 : V w 0 = 0 := by funext i; fin_cases i <;> simp [V, φ, dg]
    rw [v0]
    unfold Nv
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun g => ?_⟩
    have := g.1.2
    rw [det_eq_zero_of_column_eq_zero 0 (fun i => congrFun g.2.1 i)] at this
    exact zero_ne_one this
  have rest : ∀ x : Fin 64, 4 ≤ (x : ℕ) → Nv k (V w x) = cnt k 4 := by
    intro x hx
    rw [← Nv_cnt w hw h2 w0 w1 hK k 4 (by omega)]
    symm
    have nz : V w x 1 ≠ 0 ∨ V w x 2 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      have d : ∀ i, V w x i = 0 → dg x i = 0 := fun i hi =>
        φ_inj w hw h2 w0 w1 _ (dg_lt _ _) 0 (by omega) (hi.trans (by simp [φ]))
      have : ∀ x : Fin 64, 4 ≤ (x : ℕ) → dg x 1 = 0 → dg x 2 = 0 → False := by decide
      exact this x hx (d 1 h.1) (d 2 h.2)
    have mk : ∀ u : Fin 3 → K, (Matrix.of ![Pi.single 0 1, V w x, u])ᵀ.det = 1 →
        Nv k (V w 4) = Nv k (V w x) := by
      intro u hu
      refine conj_count k ⟨_, hu⟩ _ _ ?_ ?_
      · change (Matrix.of ![Pi.single 0 1, V w x, u])ᵀ *ᵥ Pi.single 0 1 = _
        rw [mulVec_single_one]; rfl
      · change (Matrix.of ![Pi.single 0 1, V w x, u])ᵀ *ᵥ V w 4 = _
        rw [(V_basis w hw h2).2.1, mulVec_single_one]; rfl
    rcases nz with h | h
    · refine mk (Pi.single 2 (V w x 1)⁻¹) ?_
      rw [det_transpose, det_fin_three]
      simp [h]
    · refine mk (Pi.single 1 (-(V w x 2)⁻¹)) ?_
      rw [det_transpose, det_fin_three]
      simp [h]
  rw [split, Fin.sum_univ_eq_sum_range (fun x => Nv k (V w x)), ← Finset.sum_range_add_sum_Ico _ (show 4 ≤ 64 by omega)]
  have big : ∑ x ∈ Finset.Ico 4 64, Nv k (V w x) = 60 * cnt k 4 := by
    rw [Finset.sum_congr rfl (fun x hx => ?_), Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 hx
    exact rest ⟨x, b⟩ a
  rw [big]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, z]
  rw [Nv_cnt w hw h2 w0 w1 hK k 1 (by omega), Nv_cnt w hw h2 w0 w1 hK k 2 (by omega),
    Nv_cnt w hw h2 w0 w1 hK k 3 (by omega)]

end Order20160

theorem exists_w (K : Type) [Field K] (hK : Nat.card K = 4) :
    ∃ w : K, w ^ 2 = w + 1 ∧ (2 : K) = 0 ∧ w ≠ 0 ∧ w ≠ 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have c4 : Fintype.card K = 4 := by rwa [← Nat.card_eq_fintype_card]
  have h2 : (2 : K) = 0 := by
    have h := FiniteField.cast_card_eq_zero K
    rw [c4] at h
    have : (2 : K) * 2 = 0 := by
      have e : ((4 : ℕ) : K) = 2 * 2 := by norm_num
      rw [← e]; exact h
    simpa using this
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1} : Finset K)) (t := Finset.univ) (by
      rw [Finset.card_univ, c4]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  refine ⟨w, ?_, h2, hw.1, hw.2⟩
  have h3 := FiniteField.pow_card_sub_one_eq_one w hw.1
  rw [c4] at h3
  have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hw.2
  · linear_combination h - (w + 1) * h2

/-- The number of solutions of `xᵏ = 1` in `PSL₃(𝔽₄)`. -/
theorem psl34 (K : Type) [Field K] (hK : Nat.card K = 4) (k n : ℕ)
    (h : cnt k 1 + cnt k 2 + cnt k 3 + 60 * cnt k 4 = 3 * n) :
    Nat.card {x : PSL(3, K) // x ^ k = 1} = n := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨w, hw, h2, w0, w1⟩ := exists_w K hK
  have z : Nat.card (Subgroup.center SL(3, K)) = 3 := by
    have e : Nat.card (Subgroup.center SL(3, K)) = Nat.card {g : SL(3, K) // FixesAll g} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
      rw [fixesAll_iff, Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
      exact exists_congr fun a => and_congr_right fun _ => eq_comm
    rw [e, ((sl_not_faithful.2.2.2.1 3 K).2.2.2 inferInstance).2, hK]
    decide
  have p := card_preimage (Subgroup.center SL(3, K)) (fun x => x ^ k = 1)
  have q : Nat.card {g : SL(3, K) // (g : PSL(3, K)) ^ k = 1} =
      Nat.card {g : SL(3, K) // g ^ k ∈ Subgroup.center SL(3, K)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g => by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff])
  change Nat.card {g : SL(3, K) // (g : PSL(3, K)) ^ k = 1} =
    Nat.card (Subgroup.center SL(3, K)) * Nat.card {x : PSL(3, K) // x ^ k = 1} at p
  rw [q, total w hw h2 w0 w1 hK, z, h] at p
  omega

theorem card_order_prime {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Nat.card {x : G // x ^ p = 1} = Nat.card {x : G // orderOf x = p} + 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  have : (Finset.univ.filter fun x : G => x ^ p = 1) =
      insert 1 (Finset.univ.filter fun x : G => orderOf x = p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, orderOf_eq_prime_iff]
    constructor
    · intro h
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
    · rintro (rfl | ⟨h, -⟩)
      exacts [one_pow _, h]
  rw [this, Finset.card_insert_of_notMem]
  simp [(Fact.out : p.Prime).ne_one.symm]

theorem card_order_four {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ^ 4 = 1} = Nat.card {x : G // orderOf x = 4} + Nat.card {x : G // x ^ 2 = 1} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have o : ∀ x : G, orderOf x = 4 ↔ x ^ 4 = 1 ∧ ¬ x ^ 2 = 1 := by
    intro x
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one x, fun h2 => ?_⟩
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
      omega
    · rintro ⟨h4, h2⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  have a : (Finset.univ.filter fun x : G => orderOf x = 4) =
      (Finset.univ.filter fun x : G => x ^ 4 = 1) \ (Finset.univ.filter fun x : G => x ^ 2 = 1) := by
    ext x; simp [o]
  rw [a, Finset.card_sdiff_add_card_eq_card]
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hx, one_pow]

/-! The alternating group `A₈`, by cycle types. -/

def types : List (Multiset ℕ) :=
  [0, {2}, {3}, {4}, {2, 2}, {5}, {3, 2}, {6}, {4, 2}, {3, 3}, {2, 2, 2}, {7}, {5, 2}, {4, 3},
    {3, 2, 2}, {8}, {6, 2}, {5, 3}, {4, 4}, {4, 2, 2}, {3, 3, 2}, {2, 2, 2, 2}]

def gen : ℕ → ℕ → List (Multiset ℕ)
  | 0, _ => [0]
  | f + 1, n => 0 :: ((List.range (n + 1)).filter (2 ≤ ·)).flatMap fun a => (gen f (n - a)).map (a ::ₘ ·)

theorem mem_gen (f : ℕ) : ∀ (n : ℕ) (m : Multiset ℕ), Multiset.card m ≤ f → (∀ a ∈ m, 2 ≤ a) →
    m.sum ≤ n → m ∈ gen f n := by
  induction f with
  | zero =>
    intro n m h _ _
    simp [gen, Multiset.card_eq_zero.1 (Nat.le_zero.1 h)]
  | succ f ih =>
    intro n m h h2 hs
    induction m using Multiset.induction with
    | empty => exact List.mem_cons_self
    | cons a t _ =>
      rw [gen]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ?_, List.mem_map.2 ⟨t, ?_, rfl⟩⟩)
      · rw [Multiset.sum_cons] at hs
        rw [List.mem_filter, List.mem_range]
        exact ⟨by omega, by simpa using h2 a (Multiset.mem_cons_self _ _)⟩
      · rw [Multiset.sum_cons] at hs
        rw [Multiset.card_cons] at h
        exact ih _ t (by omega) (fun b hb => h2 b (Multiset.mem_cons_of_mem hb)) (by omega)

theorem mem_types (g : Equiv.Perm (Fin 8)) : g.cycleType ∈ types.toFinset := by
  have key : ∀ m ∈ gen 4 8, m ∈ types.toFinset := by decide +kernel
  have h2 : ∀ a ∈ g.cycleType, 2 ≤ a := fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
  have hs : g.cycleType.sum ≤ 8 := by
    rw [Equiv.Perm.sum_cycleType]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hc : Multiset.card g.cycleType ≤ 4 := by
    have := Multiset.card_nsmul_le_sum h2
    rw [smul_eq_mul] at this
    omega
  exact key _ (mem_gen 4 8 _ hc h2 hs)

def evenOf (d : ℕ) (m : Multiset ℕ) : Prop := (-1 : ℤˣ) ^ (m.sum + Multiset.card m) = 1 ∧ m.lcm = d

instance (d : ℕ) : DecidablePred (evenOf d) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem a8_count (d : ℕ) : Nat.card {g : alternatingGroup (Fin 8) // orderOf g = d} =
    ∑ m ∈ types.toFinset.filter (evenOf d),
      (if m.sum ≤ 8 ∧ ∀ a ∈ m, 2 ≤ a then
        (8).factorial / ((8 - m.sum).factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial)
      else 0) := by
  have e : Nat.card {g : alternatingGroup (Fin 8) // orderOf g = d} =
      Nat.card {g : Equiv.Perm (Fin 8) // evenOf d g.cycleType} := by
    refine Nat.card_congr ((Equiv.subtypeEquivRight (q := fun g : alternatingGroup (Fin 8) =>
      orderOf (g : Equiv.Perm (Fin 8)) = d) (fun g => by rw [Subgroup.orderOf_coe])).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun g => g ∈ alternatingGroup (Fin 8))
        (fun g => orderOf g = d)).trans (Equiv.subtypeEquivRight fun g => ?_)))
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, evenOf,
      Equiv.Perm.lcm_cycleType]
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := Equiv.Perm.cycleType)
      (t := types.toFinset.filter (evenOf d))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have : ((Finset.univ.filter fun g : Equiv.Perm (Fin 8) => evenOf d g.cycleType).filter
        fun g => g.cycleType = m) = Finset.univ.filter fun g : Equiv.Perm (Fin 8) => g.cycleType = m := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact (Finset.mem_filter.1 hm).2
    rw [this, Equiv.Perm.card_of_cycleType, Fintype.card_fin]
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_filter] at hg ⊢
    exact ⟨mem_types g, hg.2⟩

/-- grp.linear.false-simple-groups-determined-by-order.witness -/
theorem simple_order_not_iso :
    (∀ (K : Type) [Field K], Nat.card K = 4 →
      Nat.card PSL(3, K) = 20160 ∧ Nat.card (alternatingGroup (Fin 8)) = 20160 ∧
      IsSimpleGroup PSL(3, K) ∧ IsSimpleGroup (alternatingGroup (Fin 8)) ∧
      IsEmpty (PSL(3, K) ≃* alternatingGroup (Fin 8)) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 2} = 315 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 2} = 315) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 4} = 3780 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 4} = 3780) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 7} = 5760 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 7} = 5760) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 3} = 2240 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 3} = 1232) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 5} = 8064 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 5} = 1344) ∧
      (∃ x : alternatingGroup (Fin 8), orderOf x = 6) ∧ (∃ x : alternatingGroup (Fin 8), orderOf x = 15)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], IsSimpleGroup G → IsSimpleGroup H →
      Nat.card G = Nat.card H → Nonempty (G ≃* H)) := by
  have main : ∀ (K : Type) [Field K], Nat.card K = 4 → _ := fun K _ hK => by
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have c : Nat.card PSL(3, K) = 20160 := by
      rw [(Orders.formula K (n := 3) (by omega)).2, hK]; decide +kernel
    have ca : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; decide +kernel
    have s1 : IsSimpleGroup PSL(3, K) := Shared.simple (by omega) (fun h => by omega)
    have s2 : IsSimpleGroup (alternatingGroup (Fin 8)) := alternatingGroup.isSimpleGroup (by simp)
    have p2 := psl34 K hK 2 316 (by rw [cnt_2_1, cnt_2_2, cnt_2_3, cnt_2_4])
    have p3 := psl34 K hK 3 2241 (by rw [cnt_3_1, cnt_3_2, cnt_3_3, cnt_3_4])
    have p4 := psl34 K hK 4 4096 (by rw [cnt_4_1, cnt_4_2, cnt_4_3, cnt_4_4])
    have p5 := psl34 K hK 5 8065 (by rw [cnt_5_1, cnt_5_2, cnt_5_3, cnt_5_4])
    have p7 := psl34 K hK 7 5761 (by rw [cnt_7_1, cnt_7_2, cnt_7_3, cnt_7_4])
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have o2 := card_order_prime (G := PSL(3, K)) 2
    have o3 := card_order_prime (G := PSL(3, K)) 3
    have o4 := card_order_four (G := PSL(3, K))
    have o5 := card_order_prime (G := PSL(3, K)) 5
    have o7 := card_order_prime (G := PSL(3, K)) 7
    have q2 : Nat.card {x : PSL(3, K) // orderOf x = 2} = 315 := by omega
    have q3 : Nat.card {x : PSL(3, K) // orderOf x = 3} = 2240 := by omega
    have q4 : Nat.card {x : PSL(3, K) // orderOf x = 4} = 3780 := by omega
    have q5 : Nat.card {x : PSL(3, K) // orderOf x = 5} = 8064 := by omega
    have q7 : Nat.card {x : PSL(3, K) // orderOf x = 7} = 5760 := by omega
    have a2 : Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 2} = 315 := by
      rw [a8_count]; decide +kernel
    have a3 : Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 3} = 1232 := by
      rw [a8_count]; decide +kernel
    have a4 : Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 4} = 3780 := by
      rw [a8_count]; decide +kernel
    have a5 : Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 5} = 1344 := by
      rw [a8_count]; decide +kernel
    have a7 : Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 7} = 5760 := by
      rw [a8_count]; decide +kernel
    have ex : ∀ d, 0 < Nat.card {x : alternatingGroup (Fin 8) // orderOf x = d} →
        ∃ x : alternatingGroup (Fin 8), orderOf x = d := fun d h => by
      obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 h).1
      exact ⟨x, hx⟩
    have a6 : 0 < Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 6} := by
      rw [a8_count]; decide +kernel
    have a15 : 0 < Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 15} := by
      rw [a8_count]; decide +kernel
    have ni : IsEmpty (PSL(3, K) ≃* alternatingGroup (Fin 8)) := by
      refine ⟨fun f => ?_⟩
      have := Nat.card_congr (Equiv.subtypeEquiv f.toEquiv (p := fun g => orderOf g = 5)
        (q := fun x => orderOf x = 5) (fun g => by
          change _ ↔ orderOf (f g) = 5
          rw [MulEquiv.orderOf_eq]))
      omega
    exact (⟨c, ca, s1, s2, ni, ⟨q2, a2⟩, ⟨q4, a4⟩, ⟨q7, a7⟩, ⟨q3, a3⟩, ⟨q5, a5⟩, ex 6 a6, ex 15 a15⟩ :
      Nat.card PSL(3, K) = 20160 ∧ Nat.card (alternatingGroup (Fin 8)) = 20160 ∧
      IsSimpleGroup PSL(3, K) ∧ IsSimpleGroup (alternatingGroup (Fin 8)) ∧
      IsEmpty (PSL(3, K) ≃* alternatingGroup (Fin 8)) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 2} = 315 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 2} = 315) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 4} = 3780 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 4} = 3780) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 7} = 5760 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 7} = 5760) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 3} = 2240 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 3} = 1232) ∧
      (Nat.card {x : PSL(3, K) // orderOf x = 5} = 8064 ∧
        Nat.card {x : alternatingGroup (Fin 8) // orderOf x = 5} = 1344) ∧
      (∃ x : alternatingGroup (Fin 8), orderOf x = 6) ∧ (∃ x : alternatingGroup (Fin 8), orderOf x = 15))
  refine ⟨main, fun h => ?_⟩
  have h4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by omega)
  obtain ⟨c, ca, s1, s2, ni, -⟩ := main (GaloisField 2 2) h4
  have : Finite PSL(3, GaloisField 2 2) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨f⟩ := h _ _ s1 s2 (c.trans ca.symm)
  exact ni.false f

end Arche.Lessons.Sol.L4.B12
