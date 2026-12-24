import Mathlib

namespace Arche.Lessons.Coverings.FalseLocal
open Set Filter Topology
open scoped unitInterval
noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

abbrev Fiber (p : E → X) (x : X) := ↥(p ⁻¹' {x})

lemma nearby (hp : IsCoveringMap p) (x : X) :
    ∀ᶠ y in 𝓝 x, Nonempty (Fiber p x ≃ Fiber p y) := by
  obtain ⟨hd,U,hx,ho,hu,H,hH⟩ := hp x
  filter_upwards [ho.mem_nhds hx] with y hy
  have chart : IsEvenlyCovered p y (Fiber p x) := ⟨hd,U,hy,ho,hu,H,hH⟩
  exact ⟨chart.fiberHomeomorph.toEquiv⟩

theorem sheets [ConnectedSpace X] (hp : IsCoveringMap p) (x y : X) :
    Nonempty (Fiber p x ≃ Fiber p y) := by
  let W := {z | Nonempty (Fiber p x ≃ Fiber p z)}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [nearby hp z] with w hw
    exact ⟨(Classical.choice hz).trans (Classical.choice hw)⟩
  have hc : IsOpen Wᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [nearby hp z] with w hw
    exact fun h => hz ⟨(Classical.choice h).trans (Classical.choice hw).symm⟩
  have h : W = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨x, ⟨Equiv.refl _⟩⟩
  change y ∈ W
  rw [h]
  exact mem_univ _

open Real
abbrev D := ↥(Ioo (0 : ℝ) 2)
def turn (t : ℝ) := Circle.exp (2 * π * t)
def project (t : D) := turn t

lemma coverTurn : IsCoveringMap turn :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) (by positivity))

lemma turns (t u : ℝ) : turn t = turn u ↔ ∃ k : ℤ, t = u + k := by
  unfold turn
  rw [Circle.exp_eq_exp]
  apply exists_congr
  intro k
  rw [mul_comm (k : ℝ), ← mul_add]
  exact mul_right_inj' (by positivity : 2 * π ≠ 0)

/-- top.coverings.false-local-homeomorphism.witness. Every open interval of length at
most one maps homeomorphically to its open image under the unrestricted formula. -/
theorem shortArc (a b : ℝ) (h : b - a ≤ 1) :
    IsOpenEmbedding (fun t : Ioo a b => turn t) := by
  apply (coverTurn.isLocalHomeomorph.comp
    (isOpen_Ioo (a := a) (b := b)).isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
  intro u v huv
  obtain ⟨k,hk⟩ := (turns u v).mp huv
  have lo : (-1:ℝ) < k := by linarith [u.property.1,v.property.2]
  have hi : (k:ℝ) < 1 := by linarith [u.property.2,v.property.1]
  norm_cast at lo hi
  rw [show k = 0 by omega] at hk
  exact Subtype.ext (by simpa using hk)

lemma onto : Function.Surjective project := by
  intro z
  obtain ⟨x,rfl⟩ := Circle.exp_surjective z
  let u := x / (2 * π)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc (by norm_num : (0:ℝ) < 1) u 0
  simp only [zsmul_eq_mul,mul_one,zero_add,mem_Ioc] at hk
  refine ⟨⟨u - k,hk.1,by linarith [hk.2]⟩, ?_⟩
  have ht : turn u = Circle.exp x := by
    unfold turn u
    rw [mul_div_cancel₀ _ (by positivity)]
  exact ((turns _ u).mpr ⟨-k,by simp [sub_eq_add_neg]⟩).trans ht

/-- top.coverings.false-local-homeomorphism.witness. The singleton fibre. -/
lemma oneFiber (t : D) : project t = 1 ↔ t.val = 1 := by
  have hz : turn 0 = 1 := by simp [turn]
  unfold project
  rw [← hz,turns]
  constructor
  · rintro ⟨k,h⟩
    have a : (0:ℝ) < k := by linarith [t.property.1]
    have b : (k:ℝ) < 2 := by linarith [t.property.2]
    norm_cast at a b
    rw [h,show k = 1 by omega]
    norm_num
  · intro h
    exact ⟨1,by simpa using h⟩

/-- top.coverings.false-local-homeomorphism.witness. The double fibre. -/
lemma negFiber (t : D) : project t = -1 ↔ t.val = 1/2 ∨ t.val = 3/2 := by
  have hz : turn (1/2) = -1 := by
    apply Subtype.ext
    rw [turn,show 2 * π * (1/2) = π by ring,Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl
  unfold project
  rw [← hz,turns]
  constructor
  · rintro ⟨k,h⟩
    have a : (-1:ℝ) < k := by linarith [t.property.1]
    have b : (k:ℝ) < 2 := by linarith [t.property.2]
    norm_cast at a b
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> norm_num at h <;> simp [h]
  · rintro (h|h)
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by rw [h]; norm_num⟩

/-- top.coverings.false-local-homeomorphism.witness. Restrict the full turn to (0,2). -/
theorem witness : Continuous project ∧ Function.Surjective project ∧
    IsLocalHomeomorph project ∧ ¬ IsCoveringMap project := by
  have hl : IsLocalHomeomorph project := coverTurn.isLocalHomeomorph.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine ⟨hl.continuous,onto,hl,fun hp => ?_⟩
  obtain ⟨e⟩ := sheets hp (-1) 1
  let a : Fiber project (-1) := ⟨⟨1/2,by constructor <;> norm_num⟩,(negFiber _).2 (.inl rfl)⟩
  let b : Fiber project (-1) := ⟨⟨3/2,by constructor <;> norm_num⟩,(negFiber _).2 (.inr rfl)⟩
  have h : e a = e b := Subtype.ext (Subtype.ext
    (((oneFiber _).1 (e a).property).trans ((oneFiber _).1 (e b).property).symm))
  have : (1:ℝ)/2 = 3/2 := congrArg (fun t : Fiber project (-1) => t.val.val) (e.injective h)
  norm_num at this

/-- top.coverings.false-local-homeomorphism.witness. A clockwise turn cannot lift. -/
theorem clockwise : ¬ ∃ g : C(I,D), (g 0).val = 1/2 ∧
    ∀ t, project (g t) = turn (1/2 - t.val) := by
  rintro ⟨g,h,hg⟩
  have eq := coverTurn.eq_of_comp_eq (continuous_subtypeVal.comp g.continuous)
    (continuous_const.sub continuous_subtypeVal) (funext hg) 0 (by simpa using h)
  have := congrFun eq 1
  simp at this
  linarith [(g 1).property.1]
end
end Arche.Lessons.Coverings.FalseLocal
