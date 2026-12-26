import Arche.Drills.Claims.ChooseARoot

set_option autoImplicit false

namespace Arche.Lessons.Astra.PagesFieldsAndRemainders.FourthRoot

open Module Polynomial IntermediateField
open Arche.Lessons.First.W7Extensions
open Arche.Lessons.First.W7Extensions.FourNumbers
open Arche.Drills.Claims.ChooseARoot
open Arche.Drills.Claims.ShortestEquation

noncomputable section

/-- The norm of 3 + √2 is 7. A square root in the quadratic field would give a rational
square root of 7 by taking its norm. -/
theorem nonsquare : ¬ IsSquare (3 + AdjoinSimple.gen ℚ √(2 : ℝ) : Q2) := by
  rintro ⟨z, hz⟩
  have he : (z : ℝ) ^ 2 = 3 + √2 := by
    rw [sq]
    exact congrArg Subtype.val hz.symm
  obtain ⟨a, b, hab⟩ := (Quadratic.mem_iff ns2 sq2' _).mp z.2
  rw [hab] at he
  have expand : algebraMap ℚ ℝ (a ^ 2 + 2 * b ^ 2 - 3) +
      algebraMap ℚ ℝ (2 * a * b - 1) * √2 = 0 := by
    simp only [eq_ratCast] at he ⊢
    push_cast
    linear_combination he - (b : ℝ) ^ 2 * sq2
  obtain ⟨h1, h2⟩ := Quadratic.coords_zero (Quadratic.not_mem ns2 sq2') expand
  refine (show ¬ IsSquare (7 : ℚ) by norm_num) ⟨a ^ 2 - 2 * b ^ 2, ?_⟩
  linear_combination -(a ^ 2 + 2 * b ^ 2 + 3) * h1 + 2 * (2 * a * b + 1) * h2

def quartic : ℚ[X] := (X ^ 2 - C 3) ^ 2 - C 2

theorem quartic_eval {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) :
    aeval t quartic = (t ^ 2 - 3) ^ 2 - 2 := by
  simp [quartic]

theorem minimal {b : ℝ} (hb : b ^ 2 = 3 + √2) (hm : √2 ∈ ℚ⟮b⟯) :
    IsIntegral ℚ b ∧ minpoly ℚ b = quartic := by
  have mon : quartic.Monic := by
    simpa only [sub_comp, pow_comp, X_comp, C_comp, quartic] using
      (monic_X_pow_sub_C (2 : ℚ) two_ne_zero).comp
        (monic_X_pow_sub_C 3 two_ne_zero) (by rw [natDegree_X_pow_sub_C]; decide)
  have root : aeval b quartic = 0 := by
    rw [quartic_eval, hb, add_sub_cancel_left, sq2, sub_self]
  refine ⟨⟨_, mon, root⟩, by_degree mon root ?_⟩
  obtain ⟨B, -⟩ := Quadratic.step2 nonsquare (s := b) (by
    rw [map_add, map_ofNat, AdjoinSimple.algebraMap_gen, hb])
  have upperDeg : finrank Q2 Q2⟮b⟯ = 2 := by rw [finrank_eq_card_basis B, Fintype.card_fin]
  have same : ℚ⟮√2, b⟯ = ℚ⟮b⟯ := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
    rintro x (rfl | rfl)
    · exact hm
    · exact mem_adjoin_simple_self ℚ _
  rw [← same, Problems.tower, Arche.Drills.Claims.DegreesMultiply.degree_two.2,
    upperDeg, quartic, natDegree_sub_C, natDegree_pow, natDegree_X_pow_sub_C]

/-- Restricting the bijection with the roots of the quartic to the prescribed image of √2. -/
theorem fibre {Ω : Type} [Field Ω] [Algebra ℚ Ω] {b : ℝ}
    (hi : IsIntegral ℚ b) (hp : minpoly ℚ b = quartic)
    (x : ℚ⟮b⟯) (hx : (x : ℝ) = b ^ 2 - 3) (c : Ω) (hc : c ^ 2 = 2) :
    Nat.card {τ : ℚ⟮b⟯ →+* Ω // τ x = c} = Nat.card {t : Ω // t ^ 2 = 3 + c} := by
  obtain ⟨e, he⟩ := choose_rat (Ω := Ω) hi hp
  have x' : x = AdjoinSimple.gen ℚ b ^ 2 - 3 := Subtype.ext hx
  refine Nat.card_congr (Equiv.ofBijective (fun τ => ⟨τ.1 (AdjoinSimple.gen ℚ b), ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨τ, ht⟩ := τ
    rw [x', map_sub, map_pow, map_ofNat] at ht
    linear_combination ht
  · intro τ σ h
    refine Subtype.ext (e.injective (Subtype.ext ?_))
    rw [he, he]
    exact congrArg Subtype.val h
  · rintro ⟨t, ht⟩
    have root : aeval t quartic = 0 := by
      rw [quartic_eval, ht, add_sub_cancel_left, hc, sub_self]
    have g : e.symm ⟨t, root⟩ (AdjoinSimple.gen ℚ b) = t := by rw [← he, Equiv.apply_symm_apply]
    exact ⟨⟨e.symm ⟨t, root⟩, by rw [x', map_sub, map_pow, map_ofNat, g, ht, add_sub_cancel_left]⟩,
      Subtype.ext g⟩

/-- The proposed replacement of fld.embeddings.one-root/fourth-root. -/
theorem fourth_root :
    let b := √(3 + √(2 : ℝ))
    0 < b ∧ b ^ 2 = 3 + √2 ∧ √2 ∈ ℚ⟮b⟯ ∧
    (∀ x : ℚ⟮b⟯, (x : ℝ) = √2 →
      Nat.card {τ : ℚ⟮b⟯ →+* ℝ // τ x = √2} = 2 ∧
      Nat.card {τ : ℚ⟮b⟯ →+* ℝ // τ x = -√2} = 2 ∧
      Nat.card {τ : ℚ⟮b⟯ →+* ℂ // τ x = -((√2 : ℝ) : ℂ)} = 2) ∧
    Nat.card {t : ℝ // t ^ 2 = 3 + √2} = 2 ∧
    Nat.card {t : ℝ // t ^ 2 = 3 - √2} = 2 ∧
    Nat.card {t : ℂ // t ^ 2 = 3 - ((√2 : ℝ) : ℂ)} = 2 := by
  intro b
  have pos : 0 < b := by unfold b; positivity
  have hb : b ^ 2 = 3 + √2 := Real.sq_sqrt (by positivity)
  have hs : √(2 : ℝ) = b ^ 2 - 3 := by rw [hb, add_sub_cancel_left]
  have hm : √2 ∈ ℚ⟮b⟯ := by
    rw [hs]
    exact sub_mem (pow_mem (mem_adjoin_simple_self ℚ b) 2) (ofNat_mem _ 3)
  obtain ⟨hi, hp⟩ := minimal hb hm
  have p : 0 < 3 - √(2 : ℝ) := by nlinarith [sq2]
  have d := Real.sq_sqrt p.le
  have d0 := (Real.sqrt_pos.2 p).ne'
  have r := card_square hb pos.ne'
  have s := card_square d d0
  have t : Nat.card {y : ℂ // y ^ 2 = 3 - ((√2 : ℝ) : ℂ)} = 2 := by
    refine card_square ?_ (Complex.ofReal_ne_zero.2 d0)
    rw [← Complex.ofReal_pow, d, Complex.ofReal_sub, Complex.ofReal_ofNat]
  refine ⟨pos, hb, hm, fun x hx => ?_, r, s, t⟩
  have h := fibre hi hp x (hx.trans hs) (Ω := ℝ)
  refine ⟨(h _ sq2).trans r, (h _ (by rw [neg_sq, sq2])).trans s,
    (fibre hi hp x (hx.trans hs) _ ?_).trans t⟩
  rw [neg_sq, ← Complex.ofReal_pow, sq2, Complex.ofReal_ofNat]

end
end Arche.Lessons.Astra.PagesFieldsAndRemainders.FourthRoot
