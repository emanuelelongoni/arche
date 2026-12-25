import Arche.Lessons.First.G1Between.Partition

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim3

open Arche.Lessons.First.G1Between.Partition

/-!
Certificate for the claim `m3` of `dev.geo.between.wall.sea-and-garden`: the solution of the exercise
"The rest is convex, too". The space `X` is any affine space over any ordered field `K`. The point
`(1 - t) P + t Q` is `pt t P Q`, and an average is computed from any origin `O`, as in
`geo.affine.combination`.
-/

section
variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

/-- The sum of the weights `a = (1 - r)(1 - t)` and `b = r (1 - s)` is positive. -/
theorem weights_pos {r s t : K} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : s < 1) (ht : t < 1) :
    0 < (1 - r) * (1 - t) + r * (1 - s) := by
  have hs' : 0 < 1 - s := sub_pos.2 hs
  have ht' : 0 < 1 - t := sub_pos.2 ht
  rcases hr0.eq_or_lt with h | h
  · rw [← h]
    simpa using ht
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr1) ht'.le) (mul_pos h hs')

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The identity for `Z`, seen from any origin `O`. -/
theorem identity (P Q D E O : X) {r s t a b N : K} (ha : a = (1 - r) * (1 - t))
    (hb : b = r * (1 - s)) (hN : N = a + b) (h0 : N ≠ 0) :
    pt (b / N) (pt s P D) (pt t Q E) -ᵥ O =
      ((1 - s) * (1 - t) / N) • (pt r P Q -ᵥ O) + (a * s / N) • (D -ᵥ O) +
        (b * t / N) • (E -ᵥ O) := by
  have h1 : 1 - b / N = a / N := by
    rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, hN]
    ring
  simp only [pt_vsub, h1, smul_add, smul_smul]
  have h2 : a / N * (1 - s) = (1 - s) * (1 - t) / N * (1 - r) := by rw [ha]; ring
  have h3 : b / N * (1 - t) = (1 - s) * (1 - t) / N * r := by rw [hb]; ring
  have h4 : a / N * s = a * s / N := by ring
  have h5 : b / N * t = b * t / N := by ring
  rw [h2, h3, h4, h5]
  abel

end

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- the computation: `R = (1 - r) P + r Q`, `F = (1 - s) P + s D`, `G = (1 - t) Q + t E`, with
    -- `s ≠ 1` and `t ≠ 1`, and the weights `a`, `b` and `N = a + b`
    (∀ (P Q D E R F G Z : X) (r s t a b N : K), 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      s ≠ 1 → t ≠ 1 → R = pt r P Q → F = pt s P D → G = pt t Q E →
      a = (1 - r) * (1 - t) → b = r * (1 - s) → N = a + b → Z = pt (b / N) F G →
      -- `a`, `b` are not negative and `N > 0`; `Z = (a/N) F + (b/N) G` is a point of `[F, G]`
      (0 ≤ a ∧ 0 ≤ b ∧ 0 < N ∧ a / N + b / N = 1 ∧ Z ∈ seg K F G ∧
        ∀ O : X, Z -ᵥ O = (a / N) • (F -ᵥ O) + (b / N) • (G -ᵥ O)) ∧
      -- the weights of `P` and `Q` in this average
      (a / N * (1 - s) = (1 - s) * (1 - t) / N * (1 - r) ∧
        b / N * (1 - t) = (1 - s) * (1 - t) / N * r) ∧
      -- `Z = ((1-s)(1-t)/N) R + (as/N) D + (bt/N) E`, with weights that are not negative and have
      -- the sum 1
      (0 ≤ (1 - s) * (1 - t) / N ∧ 0 ≤ a * s / N ∧ 0 ≤ b * t / N ∧
        (1 - s) * (1 - t) / N + a * s / N + b * t / N = 1 ∧
        ∀ O : X, Z -ᵥ O = ((1 - s) * (1 - t) / N) • (R -ᵥ O) + (a * s / N) • (D -ᵥ O) +
          (b * t / N) • (E -ᵥ O))) ∧
    -- the exercise
    ∀ B C : Set X, IsConvex K C → C.Nonempty → IsConvex K B → C ∩ B = ∅ →
      (∀ P, P ∉ C → ∃ D ∈ C, (seg K P D ∩ B).Nonempty) → IsConvex K Cᶜ := by
  have main : ∀ (P Q D E R F G Z : X) (r s t a b N : K), 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ t →
      t ≤ 1 → s ≠ 1 → t ≠ 1 → R = pt r P Q → F = pt s P D → G = pt t Q E →
      a = (1 - r) * (1 - t) → b = r * (1 - s) → N = a + b → Z = pt (b / N) F G →
      (0 ≤ a ∧ 0 ≤ b ∧ 0 < N ∧ a / N + b / N = 1 ∧ Z ∈ seg K F G ∧
        ∀ O : X, Z -ᵥ O = (a / N) • (F -ᵥ O) + (b / N) • (G -ᵥ O)) ∧
      (a / N * (1 - s) = (1 - s) * (1 - t) / N * (1 - r) ∧
        b / N * (1 - t) = (1 - s) * (1 - t) / N * r) ∧
      (0 ≤ (1 - s) * (1 - t) / N ∧ 0 ≤ a * s / N ∧ 0 ≤ b * t / N ∧
        (1 - s) * (1 - t) / N + a * s / N + b * t / N = 1 ∧
        ∀ O : X, Z -ᵥ O = ((1 - s) * (1 - t) / N) • (R -ᵥ O) + (a * s / N) • (D -ᵥ O) +
          (b * t / N) • (E -ᵥ O)) := by
    rintro P Q D E R F G Z r s t a b N hr0 hr1 hs0 hs1 ht0 ht1 hs ht rfl rfl rfl ha hb hN rfl
    have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs1
    have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht1
    have ha0 : 0 ≤ a := ha ▸ mul_nonneg (sub_nonneg.2 hr1) ht'
    have hb0 : 0 ≤ b := hb ▸ mul_nonneg hr0 hs'
    have hpos : 0 < N := by
      rw [hN, ha, hb]
      exact weights_pos hr0 hr1 (hs1.lt_of_ne hs) (ht1.lt_of_ne ht)
    have hsum : a / N + b / N = 1 := by rw [← add_div, ← hN, div_self hpos.ne']
    refine ⟨⟨ha0, hb0, hpos, hsum, ⟨_, div_nonneg hb0 hpos.le, ?_, rfl⟩, fun O => ?_⟩,
      ⟨by rw [ha]; ring, by rw [hb]; ring⟩, div_nonneg (mul_nonneg hs' ht') hpos.le,
      div_nonneg (mul_nonneg ha0 hs0) hpos.le, div_nonneg (mul_nonneg hb0 ht0) hpos.le, ?_,
      fun O => identity P Q D E O ha hb hN hpos.ne'⟩
    · linarith [div_nonneg ha0 hpos.le]
    · rw [pt_vsub, ← eq_sub_of_add_eq hsum]
    · rw [← add_div, ← add_div, div_eq_one_iff_eq hpos.ne', hN, ha, hb]
      ring
  refine ⟨main, ?_⟩
  intro B C hC _ hB hCB htie P hP Q hQ R ⟨r, hr0, hr1, hR⟩ hRC
  have hdis : ∀ Z, Z ∈ B → Z ∉ C := fun Z h1 h2 =>
    Set.eq_empty_iff_forall_notMem.1 hCB Z ⟨h2, h1⟩
  obtain ⟨D, hD, F, ⟨s, hs0, hs1, hF⟩, hFB⟩ := htie P hP
  obtain ⟨E, hE, G, ⟨t, ht0, ht1, hG⟩, hGB⟩ := htie Q hQ
  -- `D` and `E` are not in `B`
  have hs : s ≠ 1 := by
    rintro rfl
    rw [pt_one] at hF
    exact hdis F hFB (hF ▸ hD)
  have ht : t ≠ 1 := by
    rintro rfl
    rw [pt_one] at hG
    exact hdis G hGB (hG ▸ hE)
  obtain ⟨⟨-, -, -, -, hZ, -⟩, -, h1, h2, h3, h4, h5⟩ := main P Q D E R F G _ r s t _ _ _ hr0 hr1
    hs0 hs1 ht0 ht1 hs ht hR hF hG rfl rfl rfl rfl
  exact hdis _ (hB F hFB G hGB hZ) (three_mem hC hRC hD hE h1 h2 h3 h4 (h5 P))

end Arche.Developments.SeaAndGarden.Claim3
