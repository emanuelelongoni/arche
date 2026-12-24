import Arche.Lessons.CharacteristicClasses.ComplexCount
import Arche.Lessons.CharacteristicClasses.RealClass

/-! The class `c_1(L)` of a complex line bundle: Steps 2 and 3 of
top.bundles.line-classes.proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.ComplexClass
open Function Arche.Lessons.Singular.Chains Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.CharacteristicClasses.Cochains Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Turning Arche.Lessons.CharacteristicClasses.ComplexCount
universe u v w
variable {Y : Type u} [TopologicalSpace Y] {L : VBundle.{u,v} ℂ Y}

/-- The cochain `n` for the choices `c`. -/
def IsNCochain (c : Choice L) (f : (CC ℤ Y ∅).M 3) : Prop := ∀ τ, IsN c τ (ev f τ : ℤ)

lemma exists_cochain (hL : L.HasRank 1) (c : Choice L) : ∃ f, IsNCochain c f := by
  choose g hg using fun τ : C(Δ 3,Y) => well_defined hL c τ
  exact ⟨coc ∅ g (fun σ h => (h (corner 0)).elim),fun τ => by rw [ev_coc]; exact ((hg τ).1 _).mpr rfl⟩

/-- A function of singular simplices satisfies `δδ = 0`. -/
lemma dd {X : Type} [TopologicalSpace X] {k : ℕ} (M : C(Δ k,X) → ℝ) (τ : C(Δ (k+1+1),X)) :
    ∑ i : Fin (k+1+1), (-1 : ℝ)^(i:ℕ) * ∑ j : Fin (k+1), (-1 : ℝ)^(j:ℕ) * M ((τ.comp (face i)).comp (face j)) = 0 := by
  rcases k with _ | k
  · refine (Fin.sum_univ_two _).trans ?_
    refine (congrArg₂ (fun a b => (-1 : ℝ)^0 * a + (-1 : ℝ)^1 * b) (Fin.sum_univ_one _) (Fin.sum_univ_one _)).trans ?_
    have : (τ.comp (face 0)).comp (face 0) = (τ.comp (face 1)).comp (face 0) :=
      ContinuousMap.ext fun t => isEmptyElim t
    rw [this]; ring
  let f : (CC ℝ X ∅).M (k+1) := coc ∅ M fun _ h => (h (corner 0)).elim
  have h := congrArg (fun g => ev g τ) ((CC ℝ X ∅).δδ (k+1) f)
  refine Eq.trans ?_ h
  refine .trans ?_ (ev_δ _ τ).symm
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  refine .trans ?_ (ev_δ f _).symm
  exact Finset.sum_congr rfl fun j _ => congrArg _ (ev_coc _ _ _).symm

/-- Step 2: `δn = 0`, because `n` is `δℓ` on the faces of a tetrahedron. -/
lemma cocycle (hL : L.HasRank 1) {c : Choice L} {f} (hf : IsNCochain c f) : (CC ℤ Y ∅).δ 3 f = 0 := by
  refine cc_ext fun τ => ?_
  obtain ⟨φ⟩ := chart_simplex hL τ
  have h : ∀ i : Fin 4, ((ev f (τ.comp (face i)) : ℤ) : ℝ) =
      ∑ j : Fin 3, (-1 : ℝ)^(j:ℕ) * lam φ c ((face i).comp (face j)) := fun i => by
    refine ((isN_iff hL c (φ.comp (face i)) _).mp (hf _)).trans ?_
    refine .trans ?_ (Fin.sum_univ_three _).symm
    change _ = (-1)^0 * lam φ c ((face i).comp (face 0)) + (-1)^1 * lam φ c ((face i).comp (face 1)) +
      (-1)^2 * lam φ c ((face i).comp (face 2))
    simp only [pow_zero,pow_one,one_mul,neg_one_sq]
    rw [neg_one_mul,← sub_eq_add_neg]; rfl
  refine (ev_δ f τ).trans (.trans ?_ (ev_zero τ).symm)
  have := dd (fun ρ => lam φ c ρ) (.id (Δ 4))
  have key : ((∑ i : Fin 4, (-1 : ℤ)^(i:ℕ) * ev f (τ.comp (face i)) : ℤ) : ℝ) = 0 := by
    push_cast
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [h i]; rfl
  exact_mod_cast key

/-- Step 2: other choices change `n` by `δm`, with `m(σ) = ℓ(h_σ) - λ(σ(e_1)) + λ(σ(e_0))`. -/
lemma change (hL : L.HasRank 1) {c c' : Choice L} {f f'} (hf : IsNCochain c f) (hf' : IsNCochain c' f') :
    cl (cocycle hL hf') = cl (cocycle hL hf) := by
  have hq : ∀ y, ∃ r : ℂ, r • c.e y = c'.e y := fun y =>
    (finrank_eq_one_iff_of_ne_zero' (c.e y) (c.ne y)).mp (hL y) (c'.e y)
  choose r hr using hq
  have r0 : ∀ y, r y ≠ 0 := fun y h => c'.ne y (by rw [← hr y,h,zero_smul])
  choose l hl using fun y => ang_exists (r0 y)
  have hm : ∀ σ : C(Δ 2,Y), ∃ m : ℤ, ∃ h : Δ 2 → ℂ, (∀ z, h z ≠ 0) ∧ (∀ z, c'.s σ z = h z • c.s σ z) ∧
      Turn (fun s => h (ed s)) (m + l (σ (corner 1)) - l (σ (corner 0))) := fun σ => by
    obtain ⟨φ⟩ := chart_simplex hL σ
    obtain ⟨g₁,g₂⟩ := φ.fn (.id _) (c.sec σ)
    obtain ⟨k₁,k₂⟩ := φ.fn (.id _) (c'.sec σ)
    let h : Δ 2 → ℂ := fun z => φ.lin z (c'.s σ z) / φ.lin z (c.s σ z)
    have h0 z : h z ≠ 0 := div_ne_zero (k₂ z) (g₂ z)
    have hh z : c'.s σ z = h z • c.s σ z := (φ.lin z).injective (by
      rw [map_smul,smul_eq_mul]; exact (div_mul_cancel₀ _ (g₂ z)).symm)
    have hc (a) : h (corner a) = r (σ (corner a)) := by
      refine smul_left_injective ℂ (c.ne (σ (corner a))) ?_
      refine Eq.trans ?_ (hr _).symm
      rw [← c.corner,← c'.corner]; exact (hh _).symm
    have t := turn_ell (γ := fun s => h (ed s)) ((k₁.div g₁ g₂).comp ed.continuous) fun s => h0 _
    obtain ⟨m,hm⟩ := turn_ends (fun s => h0 _) t (a := l (σ (corner 0))) (b := l (σ (corner 1)))
      (by rw [ed0,hc]; exact hl _) (by rw [ed1,hc]; exact hl _)
    refine ⟨m,h,h0,hh,?_⟩
    rw [← hm]; convert t using 1; ring
  choose m h h0 hh ht using hm
  refine (cl_eq _ _).mpr ⟨coc ∅ m (fun σ h => (h (corner 0)).elim),cc_ext fun τ => ?_⟩
  obtain ⟨φ⟩ := chart_simplex hL τ
  have key (i : Fin 3) : lam φ c' (face i) = lam φ c (face i) +
      (m (τ.comp (face i)) + l (τ (corner (i.succAbove 1))) - l (τ (corner (i.succAbove 0)))) := by
    obtain ⟨t,t0⟩ := lam_turn φ c (face i)
    have t' := turn_mul t (ht (τ.comp (face i)))
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,face_corner,face_corner] at t'
    refine turn_unique (lam_turn φ c' (face i)).2 (lam_turn φ c' (face i)).1 ?_
    refine (congrArg (fun γ => Turn γ _) (funext fun s => ?_)).mp t'
    refine .trans ?_ (congrArg (φ.lin (face i (ed s))) (hh (τ.comp (face i)) (ed s))).symm
    rw [map_smul,smul_eq_mul,mul_comm]
  have e₁ := (isN_iff hL c φ _).mp (hf τ)
  have e₂ := (isN_iff hL c' φ _).mp (hf' τ)
  rw [key 0,key 1,key 2] at e₂
  have hsub : ev (f' - f) τ = ev f' τ - ev f τ := rfl
  refine (ev_δ _ τ).trans (.trans ?_ hsub.symm)
  simp only [ev_coc]
  refine (Fin.sum_univ_three _).trans ?_
  change (-1)^0 * m (τ.comp (face 0)) + (-1)^1 * m (τ.comp (face 1)) + (-1)^2 * m (τ.comp (face 2)) = _
  have a₁ : ((0 : Fin 3).succAbove 1) = 2 := rfl
  have a₂ : ((0 : Fin 3).succAbove 0) = 1 := rfl
  have a₃ : ((1 : Fin 3).succAbove 1) = 2 := rfl
  have a₄ : ((1 : Fin 3).succAbove 0) = 0 := rfl
  have a₅ : ((2 : Fin 3).succAbove 1) = 1 := rfl
  have a₆ : ((2 : Fin 3).succAbove 0) = 0 := rfl
  rw [a₁,a₂,a₃,a₄,a₅,a₆] at e₂
  have : ((ev f' τ - ev f τ : ℤ) : ℝ) = ((-1)^0 * m (τ.comp (face 0)) + (-1)^1 * m (τ.comp (face 1)) +
      (-1)^2 * m (τ.comp (face 2)) : ℤ) := by
    push_cast; rw [e₁,e₂]; ring
  exact_mod_cast this.symm

/-- An isomorphism transports the choices. -/
def moved {L' : VBundle.{u,w} ℂ Y} (φ : Iso L L') (c : Choice L) : Choice L' where
  e y := φ.lin y (c.e y)
  ne y h := c.ne y ((LinearEquiv.map_eq_zero_iff _).mp h)
  s σ z := φ.lin _ (c.s σ z)
  sec σ := (c.sec σ).iso φ
  start σ := congrArg _ (c.start σ)
  stop σ := congrArg _ (c.stop σ)
lemma transport {L' : VBundle.{u,w} ℂ Y} (φ : Iso L L') {c : Choice L} {f}
    (h : IsNCochain c f) : IsNCochain (moved φ c) f := fun τ => by
  obtain ⟨S,hS,h,H,t⟩ := h τ
  exact ⟨fun z => φ.lin _ (S z),hS.iso φ,h,⟨H.1,fun i t =>
    (congrArg (φ.lin (τ (face i t))) (H.2 i t)).trans (map_smul (φ.lin (τ (face i t))) _ _)⟩,t⟩

/-- Step 3: the choices for `L` give choices for `φ^*L`. -/
def pulledChoice {X : Type w} [TopologicalSpace X] (φ : C(X,Y)) (c : Choice L) : Choice (L.pull φ) where
  e x := c.e (φ x)
  ne x := c.ne _
  s σ := c.s (φ.comp σ)
  sec σ := (isSec_pull φ).mpr (c.sec _)
  start σ := c.start (φ.comp σ)
  stop σ := c.stop (φ.comp σ)
lemma pulled {X : Type w} [TopologicalSpace X] (φ : C(X,Y)) (i) {c : Choice L} {f}
    (h : IsNCochain c f) :
    IsNCochain (pulledChoice φ c) ((chmap (push ℤ φ) i).f 3 f) := fun τ => by
  obtain ⟨S,hS,h,H,t⟩ := h (φ.comp τ)
  rw [ev_push]
  exact ⟨S,(isSec_pull φ).mpr hS,h,H,t⟩

/-- Step 3: the values of one section without zeros give the cocycle `0`. -/
def constantChoice {s : ∀ y, L.Fib y} (hs : Continuous (fun y => (⟨y,s y⟩ : L.Total))) (h : ∀ y, s y ≠ 0) :
    Choice L := ⟨s,h,fun σ z => s (σ z),fun σ => isSec_iff.mpr ⟨hs.comp σ.continuous,fun z => h _⟩,
      fun _ => rfl,fun _ => rfl⟩
lemma trivial_zero {s : ∀ y, L.Fib y} (hs : Continuous (fun y => (⟨y,s y⟩ : L.Total))) (h : ∀ y, s y ≠ 0) :
    IsNCochain (constantChoice hs h) 0 := fun τ =>
  ⟨fun z => s (τ z),isSec_iff.mpr ⟨hs.comp τ.continuous,fun z => h _⟩,fun _ => 1,
    ⟨continuousOn_const,fun i t => (one_smul _ _).symm⟩,fun _ => 0,continuous_const,fun s => by
      simp [Ang,Arche.Lessons.Loops.Lifting.e0],by simp⟩

lemma exists_choice (hL : L.HasRank 1) : Nonempty (Choice L) :=
  ⟨(exists_choices hL (RealClass.exists_choice hL).choose_spec).choose⟩
/-- The class `c_1(L) ∈ H^2(Y;ℤ)`. -/
def c₁ (L : VBundle.{u,v} ℂ Y) (hL : L.HasRank 1) : HC ℤ Y ∅ 2 :=
  cl (cocycle hL (exists_cochain hL (exists_choice hL).some).choose_spec)
/-- The class of the cochain for any choices is `c_1(L)`. -/
lemma c₁_eq (hL : L.HasRank 1) {c : Choice L} {f} (hf : IsNCochain c f) : cl (cocycle hL hf) = c₁ L hL :=
  change hL (exists_cochain hL (exists_choice hL).some).choose_spec hf
lemma c₁_iso (hL : L.HasRank 1) {L' : VBundle.{u,w} ℂ Y} (hL' : L'.HasRank 1) (φ : Iso L L') :
    c₁ L hL = c₁ L' hL' := by
  obtain ⟨c⟩ := exists_choice hL
  obtain ⟨f,hf⟩ := exists_cochain hL c
  rw [← c₁_eq hL hf,← c₁_eq hL' (transport φ hf)]
lemma c₁_pull (hL : L.HasRank 1) {X : Type w} [TopologicalSpace X] (φ : C(X,Y)) (h : Set.MapsTo φ ∅ ∅) :
    c₁ (L.pull φ) (hL.pull φ) = pull ℤ φ h 2 (c₁ L hL) := by
  obtain ⟨c⟩ := exists_choice hL
  obtain ⟨f,hf⟩ := exists_cochain hL c
  rw [← c₁_eq hL hf,← c₁_eq (hL.pull φ) (pulled φ (push_into φ h) hf)]
  rfl
lemma c₁_trivial (hL : L.HasRank 1) (h : L.IsTrivial) : c₁ L hL = 0 := by
  obtain ⟨s,hs,h₀⟩ := global_section hL h
  rw [← c₁_eq hL (trivial_zero hs h₀)]
  exact (cl_zero _).mpr (Submodule.zero_mem _)
end Arche.Lessons.CharacteristicClasses.ComplexClass
