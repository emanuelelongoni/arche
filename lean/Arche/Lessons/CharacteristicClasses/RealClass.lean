import Arche.Lessons.CharacteristicClasses.Turning

/-! The class `w_1(L)` of a real line bundle: Steps 1 and 3 of top.bundles.line-classes.proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.RealClass
open Function Arche.Lessons.Singular.Chains Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.CharacteristicClasses.Cochains Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Turning
universe u v w

/-- `0` for a positive number and `1` otherwise. -/
def bit (x : ℝ) : ZMod 2 := if 0 < x then 0 else 1
lemma bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : bit (x*y) = bit x + bit y := by
  unfold bit
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with g | g
  · rw [ite_eq_left (mul_pos_of_neg_of_neg h g),ite_eq_right h.not_gt,ite_eq_right g.not_gt]; decide
  · rw [ite_eq_right (mul_neg_of_neg_of_pos h g).not_gt,ite_eq_right h.not_gt,ite_eq_left g]; decide
  · rw [ite_eq_right (mul_neg_of_pos_of_neg h g).not_gt,ite_eq_right g.not_gt,ite_eq_left h]; decide
  · rw [ite_eq_left (mul_pos h g),ite_eq_left h,ite_eq_left g]; decide

variable {Y : Type u} [TopologicalSpace Y] {L : VBundle.{u,v} ℝ Y}

/-- `x` is the value `w(σ)`: there is a section `s` of `σ^*L` without zeros that starts with
`e(σ(e_0))`, and `x = 0` if it ends with a positive multiple of `e(σ(e_1))`, and `1` otherwise. -/
def IsW (L : VBundle.{u,v} ℝ Y) (e : ∀ y, L.Fib y) (σ : C(Δ 2,Y)) (x : ZMod 2) : Prop :=
  ∃ s : ∀ z, L.Fib (σ z), IsSec L σ s ∧ s (corner 0) = e (σ (corner 0)) ∧
    ((∃ r : ℝ, 0 < r ∧ s (corner 1) = r • e (σ (corner 1))) → x = 0) ∧
    ((¬ ∃ r : ℝ, 0 < r ∧ s (corner 1) = r • e (σ (corner 1))) → x = 1)

/-- A function without zeros on the interval does not change its sign. -/
lemma bit_const {f : Δ 2 → ℝ} (hf : Continuous f) (h : ∀ z, f z ≠ 0) (a b : Δ 2) :
    bit (f a) = bit (f b) := by
  have := (convex_splx 2).isPreconnected
  have : PreconnectedSpace (Δ 2) := Subtype.preconnectedSpace this
  have key : ∀ a b, 0 < f a → 0 < f b := fun a b ha => by
    by_contra hb
    obtain ⟨c,hc⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨b,not_lt.mp hb⟩ ⟨a,ha.le⟩
    exact h c hc
  unfold bit
  by_cases ha : 0 < f a
  · rw [ite_eq_left ha,ite_eq_left (key a b ha)]
  · rw [ite_eq_right ha,ite_eq_right fun hb => ha (key b a hb)]

/-- In coordinates along `σ`, `w(σ) = u_1 - u_0`. -/
lemma isW_iff {e : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) {σ : C(Δ 2,Y)} (c : Chart L σ) (x : ZMod 2) :
    IsW L e σ x ↔ x = bit (c.lin (corner 1) (e (σ (corner 1)))) - bit (c.lin (corner 0) (e (σ (corner 0)))) := by
  have nz : ∀ z (v : L.Fib (σ z)), v ≠ 0 → c.lin z v ≠ 0 :=
    fun z v h g => h ((LinearEquiv.map_eq_zero_iff _).mp g)
  have fwd : ∀ x, IsW L e σ x → x = bit (c.lin (corner 1) (e (σ (corner 1)))) -
      bit (c.lin (corner 0) (e (σ (corner 0)))) := by
    rintro x ⟨s,hs,h₀,hp,hn⟩
    have h := c.fn (.id _) hs
    have h₁ := bit_const h.1 h.2 (corner 0) (corner 1)
    change bit (c.lin (corner 0) (s (corner 0))) = bit (c.lin (corner 1) (s (corner 1))) at h₁
    rw [← h₀,h₁]
    set a := c.lin (corner 1) (s (corner 1)) with ha
    set b := c.lin (corner 1) (e (σ (corner 1))) with hb
    have a0 : a ≠ 0 := h.2 (corner 1)
    have b0 : b ≠ 0 := nz _ _ (he _)
    have hr : s (corner 1) = (a / b) • e (σ (corner 1)) := (c.lin (corner 1)).injective (by
      rw [map_smul,smul_eq_mul,← ha,← hb,div_mul_cancel₀ _ b0])
    have hab : bit a = bit (a/b) + bit b := by rw [← bit_mul (div_ne_zero a0 b0) b0,div_mul_cancel₀ _ b0]
    rw [hab]
    by_cases hq : 0 < a / b
    · rw [hp ⟨_,hq,hr⟩]
      unfold bit at *; rw [ite_eq_left hq]; ring
    · rw [hn]
      · unfold bit at *; rw [ite_eq_right hq]
        generalize (if 0 < b then (0:ZMod 2) else 1) = q; revert q; decide
      · rintro ⟨r,hr₀,hr'⟩
        have : (a/b) = r := smul_left_injective ℝ (he (σ (corner 1))) (hr.symm.trans hr')
        exact hq (this ▸ hr₀)
  refine ⟨fwd x,?_⟩
  have : ∃ y, IsW L e σ y := by
    classical
    let s : ∀ z, L.Fib (σ z) := fun z => (c.lin z).symm (c.lin (corner 0) (e (σ (corner 0))))
    refine ⟨if (∃ r : ℝ, 0 < r ∧ s (corner 1) = r • e (σ (corner 1))) then 0 else 1,s,
      c.smul (f := fun _ => c.lin (corner 0) (e (σ (corner 0)))) continuous_const
      (fun _ => nz _ _ (he _)),LinearEquiv.symm_apply_apply _ _,fun h => ite_eq_left h,fun h => ite_eq_right h⟩
  obtain ⟨y,hy⟩ := this
  rintro rfl
  rwa [← fwd y hy]

lemma face1 (i : Fin 2) : face i (corner 0) = (corner (i.succAbove 0) : Δ 2) := face_corner i 0

/-- The cochain `w` for the choice `e`. -/
def IsWCochain (L : VBundle.{u,v} ℝ Y) (e : ∀ y, L.Fib y) (f : (CC (ZMod 2) Y ∅).M 2) : Prop :=
  ∀ σ, IsW L e σ (ev f σ)

lemma exists_cochain (hL : L.HasRank 1) {e : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) :
    ∃ f, IsWCochain L e f := by
  choose g hg using fun σ : C(Δ 2,Y) => show ∃ x, IsW L e σ x from by
    obtain ⟨c⟩ := chart_simplex hL σ
    exact ⟨_,(isW_iff he c _).mpr rfl⟩
  exact ⟨coc ∅ g (fun σ h => (h (corner 0)).elim),fun σ => by rw [ev_coc]; exact hg σ⟩

/-- Step 1: `δw = 0`. -/
lemma cocycle (hL : L.HasRank 1) {e : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) {f} (hf : IsWCochain L e f) :
    (CC (ZMod 2) Y ∅).δ 2 f = 0 := by
  refine cc_ext fun τ => ?_
  obtain ⟨c⟩ := chart_simplex hL τ
  let U : Δ 3 → ZMod 2 := fun z => bit (c.lin z (e (τ z)))
  have h : ∀ i : Fin 3, ev f (τ.comp (face i)) = U (face i (corner 1)) - U (face i (corner 0)) :=
    fun i => (isW_iff he (c.comp (face i)) _).mp (hf _)
  refine (ev_δ f τ).trans (.trans ?_ (ev_zero τ).symm)
  simp only [h,face_corner]
  refine (Fin.sum_univ_three _).trans ?_
  change (-1)^0 * (U (corner 2) - U (corner 1)) + (-1)^1 * (U (corner 2) - U (corner 0)) +
    (-1)^2 * (U (corner 1) - U (corner 0)) = 0
  ring

/-- Step 1: another choice `e' = h e` changes `w` by `δv`. -/
lemma change (hL : L.HasRank 1) {e e' : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) (he' : ∀ y, e' y ≠ 0) {f f'}
    (hf : IsWCochain L e f) (hf' : IsWCochain L e' f') : cl (cocycle hL he hf) = cl (cocycle hL he' hf') := by
  have hq : ∀ y, ∃ r : ℝ, r • e y = e' y := fun y => by
    exact (finrank_eq_one_iff_of_ne_zero' (e y) (he y)).mp (hL y) (e' y)
  choose r hr using hq
  have r0 : ∀ y, r y ≠ 0 := fun y h => he' y (by rw [← hr y,h,zero_smul])
  refine (cl_eq _ _).mpr ⟨coc ∅ (fun ρ : C(Δ 1,Y) => bit (r (ρ (corner 0)))) (fun σ h => (h (corner 0)).elim),
    cc_ext fun σ => ?_⟩
  obtain ⟨c⟩ := chart_simplex hL σ
  have key : ∀ i, bit (c.lin (corner i) (e' (σ (corner i)))) =
      bit (r (σ (corner i))) + bit (c.lin (corner i) (e (σ (corner i)))) := fun i => by
    rw [← hr,map_smul,smul_eq_mul,bit_mul (r0 _) fun g => he _ ((LinearEquiv.map_eq_zero_iff _).mp g)]
  have hsub : ev (f - f') σ = ev f σ - ev f' σ := rfl
  refine (ev_δ _ σ).trans (.trans ?_ hsub.symm)
  rw [(isW_iff he c _).mp (hf σ),(isW_iff he' c _).mp (hf' σ),key,key]
  simp only [ev_coc,ContinuousMap.comp_apply,face1]
  refine (Fin.sum_univ_two _).trans ?_
  change (-1)^0 * bit (r (σ (corner 1))) + (-1)^1 * bit (r (σ (corner 0))) = _
  generalize bit (r (σ (corner 1))) = a
  generalize bit (r (σ (corner 0))) = b
  generalize bit _ = c₁
  generalize bit _ = c₂
  revert a b c₁ c₂; decide

/-- An isomorphism transports sections without zeros. -/
lemma _root_.Arche.Lessons.CharacteristicClasses.Turning.IsSec.iso {K : Type*} [RCLike K]
    {L : VBundle.{u,v} K Y} {L' : VBundle.{u,w} K Y} (φ : Iso L L') {Z : Type} [TopologicalSpace Z]
    {g : C(Z,Y)} {s : ∀ z, L.Fib (g z)} (h : IsSec L g s) : IsSec L' g fun z => φ.lin _ (s z) :=
  isSec_iff.mpr ⟨φ.cont.comp (isSec_iff.mp h).1,fun z k => h.2 z ((LinearEquiv.map_eq_zero_iff _).mp k)⟩
/-- Sections along `σ` of `φ^*L` are sections along `φσ` of `L`. -/
lemma _root_.Arche.Lessons.CharacteristicClasses.Turning.isSec_pull {K : Type*} [RCLike K]
    {X : Type w} [TopologicalSpace X] {L : VBundle.{u,v} K Y} (φ : C(X,Y)) {Z : Type} [TopologicalSpace Z]
    {g : C(Z,X)} {s : ∀ z, L.Fib (φ (g z))} : IsSec (L.pull φ) g s ↔ IsSec L (φ.comp g) s := by
  refine (isSec_iff (L := L.pull φ) (g := g) (s := s)).trans (.trans ?_ (isSec_iff (g := φ.comp g)).symm)
  exact and_congr_left fun _ => pull_continuous_iff.trans (and_iff_right g.continuous)

/-- Step 1: an isomorphism transports the choices. -/
lemma transport {L' : VBundle.{u,w} ℝ Y} (φ : Iso L L') {e : ∀ y, L.Fib y} {f}
    (h : IsWCochain L e f) : IsWCochain L' (fun y => φ.lin y (e y)) f := fun σ => by
  obtain ⟨s,hs,h₀,hp⟩ := h σ
  have : (∃ r : ℝ, 0 < r ∧ φ.lin _ (s (corner 1)) = r • φ.lin _ (e (σ (corner 1)))) ↔
      ∃ r : ℝ, 0 < r ∧ s (corner 1) = r • e (σ (corner 1)) := by
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [← map_smul,(φ.lin _).injective.eq_iff]
  refine ⟨fun z => φ.lin _ (s z),hs.iso φ,congrArg _ h₀,?_⟩
  rw [this]; exact hp

/-- Step 3: the choice for `L` gives one for `φ^*L`. -/
lemma pulled {X : Type w} [TopologicalSpace X] (φ : C(X,Y)) (i) {e : ∀ y, L.Fib y} {f}
    (h : IsWCochain L e f) :
    IsWCochain (L.pull φ) (fun x => e (φ x)) ((chmap (push (ZMod 2) φ) i).f 2 f) := fun σ => by
  obtain ⟨s,hs,h₀,hp⟩ := h (φ.comp σ)
  rw [ev_push]
  exact ⟨s,(isSec_pull φ).mpr hs,h₀,hp⟩

/-- A section without zeros of a trivial line bundle. -/
lemma _root_.Arche.Lessons.CharacteristicClasses.Turning.global_section {K : Type*} [RCLike K]
    {L : VBundle.{u,v} K Y} (hL : L.HasRank 1) (h : L.IsTrivial) :
    ∃ s : ∀ y, L.Fib y, Continuous (fun y => (⟨y,s y⟩ : L.Total)) ∧ ∀ y, s y ≠ 0 := by
  obtain ⟨k,⟨f⟩⟩ := h
  refine ⟨fun y => (f.lin y).symm fun _ => 1,f.cont_symm.comp
    (trivial_continuous_iff.2 ⟨continuous_id,continuous_const⟩ :
      Continuous fun y : Y => (⟨y,fun _ => 1⟩ : (trivial K Y k).Total)),fun y hy => ?_⟩
  obtain rfl : k = 1 := (Module.finrank_fin_fun K).symm.trans ((f.lin y).finrank_eq.symm.trans (hL y))
  exact one_ne_zero (congrFun ((LinearEquiv.map_eq_zero_iff _).mp hy) 0)

/-- Step 3: a section without zeros on `Y` gives the cocycle `0`. -/
lemma trivial_zero {s : ∀ y, L.Fib y} (hs : Continuous (fun y => (⟨y,s y⟩ : L.Total))) (h : ∀ y, s y ≠ 0) :
    IsWCochain L s 0 := fun σ =>
  ⟨fun z => s (σ z),isSec_iff.mpr ⟨hs.comp σ.continuous,fun z => h _⟩,rfl,fun _ => rfl,
    fun g => (g ⟨1,one_pos,(one_smul _ _).symm⟩).elim⟩

lemma exists_choice {K : Type*} [RCLike K] {L : VBundle.{u,v} K Y} (hL : L.HasRank 1) :
    ∃ e : ∀ y, L.Fib y, ∀ y, e y ≠ 0 := by
  have : ∀ y, ∃ v : L.Fib y, v ≠ 0 := fun y => by
    have := Module.nontrivial_of_finrank_pos (R := K) (M := L.Fib y) (by rw [hL y]; exact one_pos)
    exact exists_ne 0
  exact ⟨fun y => (this y).choose,fun y => (this y).choose_spec⟩

/-- The class `w_1(L) ∈ H^1(Y;𝔽₂)`. -/
def w₁ (L : VBundle.{u,v} ℝ Y) (hL : L.HasRank 1) : HC (ZMod 2) Y ∅ 1 :=
  cl (cocycle hL (exists_choice hL).choose_spec (exists_cochain hL (exists_choice hL).choose_spec).choose_spec)

/-- The class of the cochain for any choice is `w_1(L)`. -/
lemma w₁_eq (hL : L.HasRank 1) {e : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) {f} (hf : IsWCochain L e f) :
    cl (cocycle hL he hf) = w₁ L hL :=
  change hL he (exists_choice hL).choose_spec hf (exists_cochain hL (exists_choice hL).choose_spec).choose_spec
lemma w₁_iso (hL : L.HasRank 1) {L' : VBundle.{u,w} ℝ Y} (hL' : L'.HasRank 1) (φ : Iso L L') :
    w₁ L hL = w₁ L' hL' := by
  obtain ⟨e,he⟩ := exists_choice hL
  obtain ⟨f,hf⟩ := exists_cochain hL he
  rw [← w₁_eq hL he hf,← w₁_eq hL' (fun y k => he y ((LinearEquiv.map_eq_zero_iff _).mp k)) (transport φ hf)]
lemma w₁_pull (hL : L.HasRank 1) {X : Type w} [TopologicalSpace X] (φ : C(X,Y)) (h : Set.MapsTo φ ∅ ∅) :
    w₁ (L.pull φ) (hL.pull φ) = pull (ZMod 2) φ h 1 (w₁ L hL) := by
  obtain ⟨e,he⟩ := exists_choice hL
  obtain ⟨f,hf⟩ := exists_cochain hL he
  rw [← w₁_eq hL he hf,← w₁_eq (hL.pull φ) (fun y => he _) (pulled φ (push_into φ h) hf)]
  rfl
lemma w₁_trivial (hL : L.HasRank 1) (h : L.IsTrivial) : w₁ L hL = 0 := by
  obtain ⟨s,hs,h₀⟩ := global_section hL h
  rw [← w₁_eq hL h₀ (trivial_zero hs h₀)]
  exact (cl_zero _).mpr (Submodule.zero_mem _)
end Arche.Lessons.CharacteristicClasses.RealClass
