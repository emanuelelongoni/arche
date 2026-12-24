import Mathlib
open Complex hiding I
open Matrix hiding mul_smul zpow_neg_one
open Matrix.SpecialLinearGroup UpperHalfPlane ModularGroup ModularForm
open scoped MatrixGroups Modular
namespace Arche.Lessons.ModularForms.Generators

def G := Subgroup.closure ({S,T} : Set SL(2, ℤ))

lemma sMem : S ∈ G := Subgroup.subset_closure (by simp)
lemma tMem : T ∈ G := Subgroup.subset_closure (by simp)

-- Restrict the proper denominator function to bottom rows realized in G.
lemma reduce (z : ℍ) : ∃ g ∈ G, g • z ∈ 𝒟 := by
  let rows : Set (Fin 2 → ℤ) := {p | ∃ g ∈ G, g 1 = p}
  have hr : rows.Nonempty := ⟨_, 1, G.one_mem, rfl⟩
  obtain ⟨p, ⟨g,hg,rfl⟩, h⟩ :=
    Filter.Tendsto.exists_within_forall_le hr (tendsto_normSq_coprime_pair z)
  have hmax : ∀ a ∈ G, (a • z).im ≤ (g • z).im := by
    intro a ha
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.im_smul_eq_div_normSq,
      div_le_div_iff_of_pos_left]
    · simpa [denom_apply] using! h (a 1) ⟨a, ha, rfl⟩
    · exact z.im_pos
    · exact normSq_denom_pos a z.im_ne_zero
    · exact normSq_denom_pos g z.im_ne_zero
  let n := -round (g • z).re
  let b := T ^ n * g
  have hb : b ∈ G := G.mul_mem (G.zpow_mem tMem _) hg
  refine ⟨b,hb,?_,?_⟩
  · by_contra! hsmall
    have hu := hmax (S*b) (G.mul_mem sMem hb)
    rw [mul_smul] at hu
    have he : (b • z).im = (g • z).im := by unfold b; rw [mul_smul, im_T_zpow_smul]
    exact (im_lt_im_S_smul hsmall).not_ge (hu.trans_eq he.symm)
  · unfold b n
    rw [mul_smul, re_T_zpow_smul, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _

lemma triangular {g : SL(2, ℤ)} (hc : g 1 0 = 0) : g ∈ G := by
  have had := g.det_coe
  replace had : g 0 0 * g 1 1 = 1 := by rw [det_fin_two, hc] at had; lia
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · have he : g = T ^ g 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    rw [he]
    exact G.zpow_mem tMem _
  · have he : g = -T ^ (-(g 0 1)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    rw [he, ← neg_one_mul, ← S_mul_S_eq]
    exact G.mul_mem (G.mul_mem sMem sMem) (G.zpow_mem tMem _)

lemma atTwo (g : SL(2, ℤ)) (h : g • (⟨⟨0,2⟩, by norm_num⟩ : ℍ) ∈ 𝒟) : g ∈ G := by
  apply triangular
  by_contra hn
  let z : ℍ := ⟨⟨0,2⟩, by norm_num⟩
  have hb : 3 ≤ 4 * (g • z).im ^ 2 := three_le_four_mul_im_sq_of_mem_fd h
  have hc : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ (g 1 0)^2 by nlinarith [sq_pos_of_ne_zero hn])
  have hd : 4 ≤ normSq (denom g z) := by
    rw [denom_apply]; simp [normSq_apply,z]
    nlinarith [sq_nonneg (g 1 1 : ℝ)]
  have he : (g • z).im ≤ 1/2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, div_le_iff₀ (by linarith : 0 < normSq (denom g z))]
    change (2 : ℝ) ≤ _
    linarith
  nlinarith [(g • z).im_pos]

/-- nt.modforms.generators.proof, steps 1–2. -/
theorem generate : G = ⊤ := by
  apply top_unique
  intro g _
  let z : ℍ := ⟨⟨0,2⟩, by norm_num⟩
  obtain ⟨d,hd,h⟩ := reduce (g • z)
  rw [← mul_smul] at h
  simpa using G.mul_mem (G.inv_mem hd) (atTwo (d*g) h)

/-- nt.modforms.generators.proof, the pointwise generator test. -/
theorem test (k : ℤ) (f : ℍ → ℂ) :
    (∀ g : SL(2, ℤ), f ∣[k] g = f) ↔
    (∀ z, f (T • z) = f z) ∧ (∀ z : ℍ, f (S • z) = (z : ℂ)^k * f z) := by
  have hw : 𝒮ℒ = Subgroup.closure ({↑S, ↑T} : Set (GL (Fin 2) ℝ)) := by
    have hg : Subgroup.closure ({S,T} : Set SL(2, ℤ)) = ⊤ := generate
    rw [MonoidHom.range_eq_map, ← hg, MonoidHom.map_closure, Set.image_pair]
    rfl
  have hs : f ∣[k] S = f ↔ ∀ z : ℍ, f (S • z) = (z : ℂ)^k * f z := by
    rw [funext_iff]
    apply forall_congr'
    intro z
    rw [SL_slash_apply, denom_S, _root_.zpow_neg, ← div_eq_mul_inv,
      div_eq_iff (zpow_ne_zero _ z.ne_zero), mul_comm]
  have ht : f ∣[k] T = f ↔ ∀ z, f (T • z) = f z := by
    simp [funext_iff, SL_slash_apply, denom_apply]
  rw [← hs, ← ht]
  exact ⟨fun h => ⟨h T,h S⟩, fun ⟨a,b⟩ g =>
    (SlashInvariantForm.slash_action_generators hw).mpr
      (fun x hx => by rcases hx with rfl | rfl <;> assumption) _ ⟨g,rfl⟩⟩

/-- nt.modforms.generators.proof, step 3. -/
theorem oddZero (k : ℤ) (hk : Odd k) (f : ℍ → ℂ)
    (h : ∀ g : SL(2, ℤ), f ∣[k] g = f) : f = 0 := by
  funext z
  have he := congrFun (h (-1)) z
  rw [SL_slash_apply, SL_neg_smul, one_smul] at he
  simp [denom, toGL, hk.neg_one_zpow] at he
  change f z = 0
  linear_combination -he / 2

end Arche.Lessons.ModularForms.Generators

