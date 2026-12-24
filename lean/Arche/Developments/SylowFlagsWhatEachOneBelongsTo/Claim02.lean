import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim01
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02

open Subgroup Pointwise Matrix Module

variable {p : ℕ} [Fact p.Prime]

/-- The plane over the field with `p` elements. -/
abbrev V (p : ℕ) := Fin 2 → ZMod p

/-- The image `h L` of a subspace. -/
def image (h : GL (Fin 2) (ZMod p)) (L : Submodule (ZMod p) (V p)) : Submodule (ZMod p) (V p) :=
  L.map (mulVecLin h.1)

lemma inv_mulVec (h : GL (Fin 2) (ZMod p)) (v : V p) : (h⁻¹).1 *ᵥ (h.1 *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

lemma mulVec_inv (h : GL (Fin 2) (ZMod p)) (v : V p) : h.1 *ᵥ ((h⁻¹).1 *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

lemma mem_image {h : GL (Fin 2) (ZMod p)} {L : Submodule (ZMod p) (V p)} {v : V p} :
    v ∈ image h L ↔ (h⁻¹).1 *ᵥ v ∈ L := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [inv_mulVec] using hw
  · exact fun hv => ⟨_, hv, by simp⟩

/-- The slides along `L`: the invertible matrices `g` with `g v = v` for `v` in `L` and
`g w - w` in `L` for every `w`. They form a group. -/
def slides (L : Submodule (ZMod p) (V p)) : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := {g | (∀ v ∈ L, g.1 *ᵥ v = v) ∧ ∀ w, g.1 *ᵥ w - w ∈ L}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun w => ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec, h1 v hv, g1 v hv]
    · rw [Units.val_mul, ← mulVec_mulVec]
      simpa using L.add_mem (g2 (h.1 *ᵥ w)) (h2 w)
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    have h1 : ∀ v ∈ L, (g⁻¹).1 *ᵥ v = v := fun v hv => by
      conv_lhs => rw [← g1 v hv]
      exact inv_mulVec g v
    refine ⟨h1, fun w => ?_⟩
    have h2 := h1 _ (g2 w)
    rw [mulVec_sub, inv_mulVec] at h2
    rw [← neg_sub, h2]
    exact L.neg_mem (g2 w)

lemma mem_slides {L : Submodule (ZMod p) (V p)} {g : GL (Fin 2) (ZMod p)} :
    g ∈ slides L ↔ (∀ v ∈ L, g.1 *ᵥ v = v) ∧ ∀ w, g.1 *ᵥ w - w ∈ L := Iff.rfl

/-- If `g` slides along `L`, then `h g h⁻¹` fixes the points of `h L` and moves every `h w` by
`h (g w - w)`, which lies in `h L`. -/
lemma conj_mem {L : Submodule (ZMod p) (V p)} {g : GL (Fin 2) (ZMod p)} (hg : g ∈ slides L)
    (h : GL (Fin 2) (ZMod p)) : h * g * h⁻¹ ∈ slides (image h L) := by
  have e (v : V p) : (h * g * h⁻¹).1 *ᵥ v = h.1 *ᵥ (g.1 *ᵥ ((h⁻¹).1 *ᵥ v)) := by
    simp only [Units.val_mul, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun v hv => ?_, fun w => ?_⟩
  · rw [e, hg.1 _ (mem_image.mp hv), mulVec_inv]
  · refine ⟨_, hg.2 ((h⁻¹).1 *ᵥ w), ?_⟩
    rw [e, mulVecLin_apply, mulVec_sub, mulVec_inv]

lemma image_one (L : Submodule (ZMod p) (V p)) : image 1 L = L := by
  ext v; simp [mem_image]

lemma image_mul (g h : GL (Fin 2) (ZMod p)) (L : Submodule (ZMod p) (V p)) :
    image (g * h) L = image g (image h L) := by
  ext v; simp [mem_image, mulVec_mulVec]

/-- `h P_L h⁻¹ = P_{h L}`. -/
theorem conj_slides (h : GL (Fin 2) (ZMod p)) (L : Submodule (ZMod p) (V p)) :
    MulAut.conj h • slides L = slides (image h L) := by
  ext g
  rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
  constructor
  · intro hg
    have := conj_mem hg h
    simpa [mul_assoc] using this
  · intro hg
    have := conj_mem hg h⁻¹
    rwa [inv_inv, ← image_mul, inv_mul_cancel, image_one] at this

/-- The lines through `0`. -/
abbrev Line (p : ℕ) [Fact p.Prime] := {L : Submodule (ZMod p) (V p) // finrank (ZMod p) L = 1}

lemma line_eq_span (L : Submodule (ZMod p) (V p)) (hL : finrank (ZMod p) L = 1) :
    ∃ v : V p, v ≠ 0 ∧ L = Submodule.span (ZMod p) {v} := by
  obtain ⟨⟨v, hv⟩, h0, h⟩ := finrank_eq_one_iff'.mp hL
  refine ⟨v, fun h1 => h0 (Subtype.ext h1), le_antisymm (fun w hw => ?_) ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨w, hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · rwa [Submodule.span_singleton_le_iff_mem]

/-- The slide `w ↦ w + c (x w₁ - y w₀) (x, y)` along the line of `(x, y)`. -/
def shear (v : V p) (c : ZMod p) : GL (Fin 2) (ZMod p) :=
  GeneralLinearGroup.mkOfDetNeZero
    !![1 - c * v 0 * v 1, c * v 0 * v 0; -(c * v 1 * v 1), 1 + c * v 0 * v 1]
    (by rw [det_fin_two_of]; ring_nf; exact one_ne_zero)

lemma shear_mulVec (v : V p) (c : ZMod p) (w : V p) :
    (shear v c).1 *ᵥ w = w + (c * (v 0 * w 1 - v 1 * w 0)) • v := by
  ext i
  fin_cases i <;> simp [shear, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The slides along a line are the `p` matrices `shear v c`, for a vector `v` on the line. -/
theorem card_slides (L : Submodule (ZMod p) (V p)) (hL : finrank (ZMod p) L = 1) :
    Nat.card (slides L) = p := by
  obtain ⟨v, hv, rfl⟩ := line_eq_span L hL
  have hm (c : ZMod p) : shear v c ∈ slides (Submodule.span (ZMod p) {v}) := by
    refine ⟨fun w hw => ?_, fun w => ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [shear_mulVec]
      have : c * (v 0 * (a • v) 1 - v 1 * (a • v) 0) = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, zero_smul, add_zero]
    · rw [shear_mulVec, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hb : Function.Bijective (fun c : ZMod p =>
      (⟨shear v c, hm c⟩ : slides (Submodule.span (ZMod p) {v}))) := by
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    constructor
    · intro c d h
      have h1 (w : V p) : (shear v c).1 *ᵥ w = (shear v d).1 *ᵥ w := by
        rw [show shear v c = shear v d from congrArg Subtype.val h]
      simp only [shear_mulVec, add_right_inj] at h1
      have h2 := smul_left_injective (ZMod p) hv (h1 ![-v 1, v 0])
      have h3 := smul_left_injective (ZMod p) hv (h1 ![0, 1])
      have h4 := smul_left_injective (ZMod p) hv (h1 ![1, 0])
      simp only [cons_val_zero, cons_val_one] at h3 h4
      rcases hv' with h0 | h0
      · exact mul_right_cancel₀ h0 (by linear_combination h3)
      · exact mul_right_cancel₀ h0 (by linear_combination -h4)
    · rintro ⟨g, hg⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg.2 ![1, 0])
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hg.2 ![0, 1])
      have hf := hg.1 v (Submodule.mem_span_singleton_self v)
      have a0 := congrFun ha 0
      have a1 := congrFun ha 1
      have b0 := congrFun hb 0
      have b1 := congrFun hb 1
      have f0 := congrFun hf 0
      have f1 := congrFun hf 1
      simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1 f0 f1
      have key : a * v 0 + b * v 1 = 0 := by
        rcases hv' with h0 | h0
        · exact mul_right_cancel₀ h0 (by linear_combination f0 + v 0 * a0 + v 1 * b0)
        · exact mul_right_cancel₀ h0 (by linear_combination f1 + v 0 * a1 + v 1 * b1)
      obtain ⟨c, hca, hcb⟩ : ∃ c, a = -(c * v 1) ∧ b = c * v 0 := by
        rcases hv' with h0 | h0
        · refine ⟨b / v 0, ?_, by field_simp⟩
          field_simp
          linear_combination key
        · refine ⟨-(a / v 1), by field_simp, ?_⟩
          field_simp
          linear_combination key
      refine ⟨c, Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
      subst hca hcb
      fin_cases i <;> fin_cases j <;> simp [shear]
      · linear_combination a0
      · linear_combination b0
      · linear_combination a1
      · linear_combination b1
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_zmod]

/-- There are `p + 1` lines. -/
theorem card_line : Nat.card (Line p) = p + 1 := by
  rw [← Nat.card_congr (Projectivization.equivSubmodule (ZMod p) (V p)),
    Projectivization.card_of_finrank_two (ZMod p) (V p) (by simp), Nat.card_zmod]

/-- A slide other than the identity fixes nothing outside its line, so different lines have
different groups of slides. -/
lemma le_of_slides_eq (L K : Submodule (ZMod p) (V p)) (hL : finrank (ZMod p) L = 1)
    (h : slides L = slides K) : K ≤ L := by
  obtain ⟨g, hg, h1⟩ : ∃ g ∈ slides L, g ≠ 1 := by
    by_contra hn
    push Not at hn
    have := card_slides L hL
    rw [(eq_bot_iff_forall _).mpr hn, card_bot] at this
    exact (Fact.out : p.Prime).one_lt.ne this
  intro w hw
  by_contra hwL
  -- `g` fixes `L` and `w`, hence the plane
  apply h1
  obtain ⟨v, hv, rfl⟩ := line_eq_span L hL
  have h2 : g.1 *ᵥ w = w := (h ▸ hg : g ∈ slides K).1 w hw
  have h3 : g.1 *ᵥ v = v := hg.1 v (Submodule.mem_span_singleton_self v)
  have hd : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro h0
    apply hwL
    rw [Submodule.mem_span_singleton]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 => hv (funext fun i => by fin_cases i <;> simp [hv0, hv1])
      have : w 0 = 0 := by simpa [hv0, hv1] using h0
      exact ⟨w 1 / v 1, funext fun i => by fin_cases i <;> simp [hv0, hv1, this]⟩
    · refine ⟨w 0 / v 0, funext fun i => ?_⟩
      fin_cases i
      · simp [hv0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -h0
  have a0 := congrFun h2 0
  have a1 := congrFun h2 1
  have b0 := congrFun h3 0
  have b1 := congrFun h3 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> apply mul_right_cancel₀ hd
  · linear_combination w 1 * b0 - v 1 * a0
  · linear_combination v 0 * a0 - w 0 * b0
  · linear_combination w 1 * b1 - v 1 * a1
  · linear_combination v 0 * a1 - w 0 * b1

lemma card_GL_two : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  have := Matrix.card_GL_field (𝔽 := ZMod p) 2
  simpa [Fin.prod_univ_two, ZMod.card] using this

lemma finrank_image (h : GL (Fin 2) (ZMod p)) (L : Submodule (ZMod p) (V p)) :
    finrank (ZMod p) (image h L) = finrank (ZMod p) L :=
  (Submodule.equivMapOfInjective _
    (fun v w hvw => by simpa [inv_mulVec] using congrArg ((h⁻¹).1 *ᵥ ·) hvw) L).finrank_eq.symm

/-- The invertible matrices act on the lines. -/
instance : MulAction (GL (Fin 2) (ZMod p)) (Line p) where
  smul h L := ⟨image h L.1, (finrank_image h L.1).trans L.2⟩
  one_smul L := Subtype.ext (image_one L.1)
  mul_smul g h L := Subtype.ext (image_mul g h L.1)

lemma index_slides (L : Line p) : ¬ p ∣ (slides L.1).index := by
  have hp : p.Prime := Fact.out
  have h1 := (slides L.1).card_mul_index
  rw [card_slides L.1 L.2, card_GL_two] at h1
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have h2 : ((m + 2) ^ 2 - 1) * ((m + 2) ^ 2 - (m + 2)) =
      (m + 2) * ((m + 1) * ((m + 2) ^ 2 - 1)) := by
    have : (m + 2) ^ 2 - (m + 2) = (m + 2) * (m + 1) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [this]; ring
  rw [h2] at h1
  rw [Nat.eq_of_mul_eq_mul_left hp.pos h1, hp.dvd_mul]
  rintro (h | h)
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · have h3 : (m + 2) ∣ (m + 2) ^ 2 := dvd_pow_self _ two_ne_zero
    have h4 := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ (by omega)) h3).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)

/-- The slides along a line, as a Sylow `p`-subgroup. -/
def sylow (L : Line p) : Sylow p (GL (Fin 2) (ZMod p)) :=
  (IsPGroup.of_card (n := 1) (by rw [card_slides L.1 L.2, pow_one])).toSylow (index_slides L)

/-- For every prime `p`: the Sylow `p`-subgroups of `GL₂(𝔽_p)` are the groups of slides along the
`p + 1` lines, one for each line, and the normaliser of each is the stabiliser of its line. -/
theorem sylow_lines :
    (∀ S : Sylow p (GL (Fin 2) (ZMod p)), ∃! L : Line p, S = sylow L) ∧
    Nat.card (Sylow p (GL (Fin 2) (ZMod p))) = p + 1 ∧
    ∀ L : Line p, normalizer (sylow L : Set (GL (Fin 2) (ZMod p))) =
      MulAction.stabilizer (GL (Fin 2) (ZMod p)) L := by
  have hn : Nonempty (Line p) := (Nat.card_pos_iff.mp (by rw [card_line]; omega)).1
  have h := Claim01.certificate (G := GL (Fin 2) (ZMod p)) (X := Line p) (p := p) Fact.out sylow
    (fun L K hne h => hne (Subtype.ext (le_antisymm
      (le_of_slides_eq K.1 L.1 K.2 (congrArg Sylow.toSubgroup h).symm)
      (le_of_slides_eq L.1 K.1 L.2 (congrArg Sylow.toSubgroup h)))))
    (fun g L => conj_slides g L.1)
  exact ⟨h.1, h.2.1.trans card_line, h.2.2⟩

instance fact_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- In the plane over the field with three elements let `P_L` be the group of slides along `L`. Then
`h P_L h⁻¹ = P_{hL}` for every invertible `h` and every `L`; for a line `L` through `0` the group
`P_L` has order `3`; different lines have different ones; there are `48` invertible matrices and
exactly four Sylow `3`-subgroups, namely the `P_L`. -/
theorem certificate :
    (∀ (h : GL (Fin 2) (ZMod 3)) (L : Submodule (ZMod 3) (V 3)),
      MulAut.conj h • slides L = slides (L.map (mulVecLin h.1))) ∧
    (∀ L : Submodule (ZMod 3) (V 3), finrank (ZMod 3) L = 1 → Nat.card (slides L) = 3) ∧
    (∀ L K : Submodule (ZMod 3) (V 3), finrank (ZMod 3) L = 1 → finrank (ZMod 3) K = 1 →
      slides L = slides K → L = K) ∧
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧
    Nat.card (Sylow 3 (GL (Fin 2) (ZMod 3))) = 4 ∧
    ∀ H : Subgroup (GL (Fin 2) (ZMod 3)), (∃ S : Sylow 3 (GL (Fin 2) (ZMod 3)), S.toSubgroup = H) ↔
      ∃ L : Submodule (ZMod 3) (V 3), finrank (ZMod 3) L = 1 ∧ H = slides L := by
  refine ⟨conj_slides, card_slides, fun L K hL hK h => le_antisymm
    (le_of_slides_eq K L hK h.symm) (le_of_slides_eq L K hL h), card_GL_two, sylow_lines.2.1,
    fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨L, hL, -⟩ := sylow_lines.1 S
    exact ⟨L.1, L.2, congrArg Sylow.toSubgroup hL⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨sylow ⟨L, hL⟩, rfl⟩

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02
