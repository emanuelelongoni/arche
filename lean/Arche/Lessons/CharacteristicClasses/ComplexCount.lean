import Arche.Lessons.CharacteristicClasses.Turning

/-! The number `n(τ)` of a complex line bundle on a triangle: Step 2 of
top.bundles.line-classes.proof, the part on one triangle. The number `ℓ` of a path is the change of
a continuous real angle, in full turns; this is the real part of the `ℓ` of the text. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.ComplexCount
open Function Arche.Lessons.Singular.Chains Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.CharacteristicClasses.Turning
universe u v w

variable {Y : Type u} [TopologicalSpace Y] {L : VBundle.{u,v} ℂ Y}

variable (L) in
/-- The choices: a vector `e(y) ≠ 0` in each fibre, and for each path `σ` a section `s_σ` of
`σ^*L` without zeros from `e(σ(e_0))` to `e(σ(e_1))`. -/
structure Choice where
  e : ∀ y, L.Fib y
  ne : ∀ y, e y ≠ 0
  s : ∀ (σ : C(Δ 2,Y)) z, L.Fib (σ z)
  sec : ∀ σ, IsSec L σ (s σ)
  start : ∀ σ, s σ (corner 0) = e (σ (corner 0))
  stop : ∀ σ, s σ (corner 1) = e (σ (corner 1))

/-- `ℂ ∖ 0` is path connected, so there are choices. -/
lemma exists_section (hL : L.HasRank 1) (σ : C(Δ 2,Y)) {v : L.Fib (σ (corner 0))}
    {w : L.Fib (σ (corner 1))} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ s, IsSec L σ s ∧ s (corner 0) = v ∧ s (corner 1) = w := by
  obtain ⟨c⟩ := chart_simplex hL σ
  let f : Δ 2 → ℂ := fun z => Complex.exp ((z.1 0 : ℂ) * Complex.log (c.lin _ v) + (z.1 1 : ℂ) * Complex.log (c.lin _ w))
  have hf : Continuous f := by
    have h (i : Fin 2) : Continuous fun z : Δ 2 => (z.1 i : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal)
    exact Complex.continuous_exp.comp (((h 0).mul continuous_const).add ((h 1).mul continuous_const))
  refine ⟨_,c.smul hf fun z => Complex.exp_ne_zero _,?_,?_⟩
  · refine (LinearEquiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (Complex.exp_log ((LinearEquiv.map_ne_zero_iff (c.lin (corner 0))).mpr hv))
    simp [f,corner]
  · refine (LinearEquiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (Complex.exp_log ((LinearEquiv.map_ne_zero_iff (c.lin (corner 1))).mpr hw))
    simp [f,corner]

lemma exists_choices (hL : L.HasRank 1) {e : ∀ y, L.Fib y} (he : ∀ y, e y ≠ 0) : ∃ c : Choice L, c.e = e := by
  choose s hs using fun σ : C(Δ 2,Y) => exists_section hL σ (he _) (he _)
  exact ⟨⟨e,he,s,fun σ => (hs σ).1,fun σ => (hs σ).2.1,fun σ => (hs σ).2.2⟩,rfl⟩

lemma Choice.corner (c : Choice L) (σ : C(Δ 2,Y)) (a : Fin 2) : c.s σ (corner a) = c.e (σ (corner a)) := by
  fin_cases a
  · exact c.start σ
  · exact c.stop σ

/-- `b = h S` on the border of the triangle, where `b` is the section formed by the chosen sections
of the three edges. -/
def Fits (c : Choice L) (τ : C(Δ 3,Y)) (S : ∀ z, L.Fib (τ z)) (h : Δ 3 → ℂ) : Prop :=
  ContinuousOn h border ∧ ∀ i t, c.s (τ.comp (face i)) t = h (face i t) • S (face i t)

/-- `x` is the number `n(τ)`: the winding number of `h` along `e_0 → e_1 → e_2 → e_0`. -/
def IsN (c : Choice L) (τ : C(Δ 3,Y)) (x : ℝ) : Prop :=
  ∃ S, IsSec L τ S ∧ ∃ h, Fits c τ S h ∧ Turn (h ∘ bord) x

lemma border_continuousOn {h : Δ 3 → ℂ} (H : ∀ i : Fin 3, Continuous fun t => h (face i t)) :
    ContinuousOn h border := by
  have hc (i : Fin 3) : IsClosedMap (face i : Δ 2 → Δ 3) := (face i).continuous.isClosedMap
  have hr (i : Fin 3) : ContinuousOn h (Set.range (face i)) := by
    have e : Topology.IsClosedEmbedding (face i) := .of_continuous_injective_isClosedMap (face i).continuous (face_inj i) (hc i)
    rw [← Set.image_univ]
    refine (e.isInducing.continuousOn_image_iff).mpr ?_
    exact (H i).continuousOn
  have hcl (i : Fin 3) : IsClosed (Set.range (face i : Δ 2 → Δ 3)) := (hc i).isClosed_range
  refine (((hr 0).union_of_isClosed (hr 1) (hcl 0) (hcl 1)).union_of_isClosed (hr 2)
    ((hcl 0).union (hcl 1)) (hcl 2)).mono fun z hz => ?_
  obtain ⟨i,t,rfl⟩ := border_face hz
  fin_cases i
  · exact Or.inl (Or.inl ⟨t,rfl⟩)
  · exact Or.inl (Or.inr ⟨t,rfl⟩)
  · exact Or.inr ⟨t,rfl⟩

/-- The quotient `h` exists for every section `S`: the sections of the three edges agree at the
corners. -/
lemma exists_fits (hL : L.HasRank 1) (c : Choice L) (τ : C(Δ 3,Y)) {S : ∀ z, L.Fib (τ z)} (hS : IsSec L τ S) :
    ∃ h, Fits c τ S h := by
  classical
  obtain ⟨φ⟩ := chart_simplex hL τ
  obtain ⟨g₁,g₂⟩ := φ.fn (.id _) hS
  let H : Fin 3 → Δ 2 → ℂ := fun i t => φ.lin (face i t) (c.s (τ.comp (face i)) t) / φ.lin (face i t) (S (face i t))
  let F : Δ 3 → ℂ := fun z => φ.lin z (c.e (τ z)) / φ.lin z (S z)
  have hF i a : H i (corner a) = F (face i (corner a)) := by
    change φ.lin (face i (corner a)) _ / _ = _
    rw [c.corner]; rfl
  have hH {i j t t'} (h : face i t = face j t') : H i t = H j t' := by
    by_cases hij : i = j
    · subst hij; rw [face_inj i h]
    · obtain ⟨a,rfl⟩ := face_meet hij h
      obtain ⟨b,rfl⟩ := face_meet (Ne.symm hij) h.symm
      rw [hF,hF,h]
  let h : Δ 3 → ℂ := fun z => if hz : ∃ p : Fin 3 × Δ 2, face p.1 p.2 = z then H hz.choose.1 hz.choose.2 else 0
  have hh i t : h (face i t) = H i t := by
    have hz : ∃ p : Fin 3 × Δ 2, face p.1 p.2 = face i t := ⟨(i,t),rfl⟩
    exact (dite_eq_left hz).trans (hH hz.choose_spec)
  refine ⟨h,border_continuousOn fun i => ?_,fun i t => ?_⟩
  · simp only [hh]
    exact ((φ.comp (face i)).fn (.id _) (c.sec _)).1.div (g₁.comp (face i).continuous) fun t => g₂ _
  · rw [hh]
    refine (φ.lin (face i t)).injective ?_
    rw [map_smul,smul_eq_mul]
    exact (div_mul_cancel₀ _ (g₂ (face i t))).symm

open Classical in
/-- The change of the angle along a path. -/
def ell (γ : I → ℂ) : ℝ := if h : ∃ x, Turn γ x then h.choose else 0
lemma turn_ell {γ : I → ℂ} (h : Continuous γ) (h₀ : ∀ s, γ s ≠ 0) : Turn γ (ell γ) := by
  have := turn_exists h h₀
  rw [ell,dite_eq_left this]
  exact this.choose_spec
lemma ell_eq {γ : I → ℂ} (h₀ : ∀ s, γ s ≠ 0) {x} (h : Turn γ x) : ell γ = x := by
  have : ∃ x, Turn γ x := ⟨x,h⟩
  rw [ell,dite_eq_left this]
  exact turn_unique h₀ this.choose_spec h

/-- The number `ℓ` of an edge, in coordinates along a simplex `τ`. -/
def lam {k : ℕ} {τ : C(Δ k,Y)} (φ : Chart L τ) (c : Choice L) (ρ : C(Δ 2,Δ k)) : ℝ :=
  ell fun s => φ.lin (ρ (ed s)) (c.s (τ.comp ρ) (ed s))
lemma lam_turn {k : ℕ} {τ : C(Δ k,Y)} (φ : Chart L τ) (c : Choice L) (ρ : C(Δ 2,Δ k)) :
    Turn (fun s => φ.lin (ρ (ed s)) (c.s (τ.comp ρ) (ed s))) (lam φ c ρ) ∧
      ∀ s, φ.lin (ρ (ed s)) (c.s (τ.comp ρ) (ed s)) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := (φ.comp ρ).fn (.id _) (c.sec (τ.comp ρ))
  exact ⟨turn_ell (h₁.comp ed.continuous) fun s => h₂ (ed s),fun s => h₂ (ed s)⟩

/-- The winding number does not depend on `S`, and it is the sum of `ℓ` over the three edges. -/
lemma turn_fits (c : Choice L) {τ : C(Δ 3,Y)} (φ : Chart L τ) {S : ∀ z, L.Fib (τ z)} (hS : IsSec L τ S)
    {h : Δ 3 → ℂ} (H : Fits c τ S h) :
    Turn (h ∘ bord) (lam φ c (face 0) - lam φ c (face 1) + lam φ c (face 2)) := by
  obtain ⟨g₁,g₂⟩ := φ.fn (.id _) hS
  have : Nonempty (Δ 3) := ⟨corner 0⟩
  obtain ⟨A,hA,hA'⟩ := turn_convex g₁ g₂
  let g : Δ 3 → ℂ := fun z => φ.lin z (S z)
  let B : Δ 3 → ℂ := fun z => h z * g z
  have hB i t : B (face i t) = φ.lin (face i t) (c.s (τ.comp (face i)) t) := by
    refine Eq.trans ?_ (congrArg (φ.lin (face i t)) (H.2 i t)).symm
    rw [map_smul]; rfl
  have edge_turn (i a b) (h : ∀ s, face i (ed s) = edge a b s) : Turn (B ∘ edge a b) (lam φ c (face i)) := by
    refine (congrArg (fun γ => Turn γ _) (funext fun s => ?_)).mp (lam_turn φ c (face i)).1
    rw [comp_apply,← h,hB]
  have Bc (a : Fin 3) : B (corner a) ≠ 0 := by
    obtain ⟨i,t,ht⟩ := border_face (z := corner a) (by
      obtain ⟨j,hj⟩ := exists_ne a
      exact ⟨j,by simp [corner,hj]⟩)
    rw [← ht,hB]
    exact ((φ.comp (face i)).fn (.id _) (c.sec _)).2 t
  have t₁ := turn_trans (Bc 1) (edge_turn 2 0 1 fun s => (face_edge s).2.2) (edge_turn 0 1 2 fun s => (face_edge s).1)
  have t₂ : Turn (B ∘ bord) _ := turn_trans (Bc 2) t₁ (turn_symm (edge_turn 1 0 2 fun s => (face_edge s).2.1))
  have t₃ : Turn (fun s => (g (bord s))⁻¹) 0 := by
    refine ⟨fun s => - A (bord s),(hA.comp bord.continuous).neg,fun s => ?_,by simp⟩
    have := hA' (bord s)
    change Ang (g (bord s)) _ at this
    unfold Ang at *
    have en : Arche.Lessons.Loops.Lifting.e (-A (bord s)) = (Arche.Lessons.Loops.Lifting.e (A (bord s)))⁻¹ := by
      rw [← zero_sub,Arche.Lessons.Loops.Lifting.esub,Arche.Lessons.Loops.Lifting.e0,one_div]
    refine (congrArg (·⁻¹) this).trans ?_
    beta_reduce
    rw [en,norm_inv,Circle.coe_inv,mul_inv,Complex.ofReal_inv]
  have t₄ := turn_mul t₂ t₃
  have : (fun s => (B ∘ bord) s * (g (bord s))⁻¹) = h ∘ bord := funext fun s => by
    exact mul_inv_cancel_right₀ (b := g (bord s)) (g₂ (bord s)) (h (bord s))
  rw [this] at t₄
  convert t₄ using 1
  ring

lemma bord_border (s : I) : bord s ∈ border := by
  have h (a b) (hab : ∃ i, i ≠ a ∧ i ≠ b) (s) : edge a b s ∈ border := by
    obtain ⟨i,ha,hb⟩ := hab
    refine ⟨i,?_⟩
    change ∑ j : Fin 2, (ed s).1 j * (corner (![a,b] j) : Δ 3).1 i = 0
    simp [corner,Fin.sum_univ_two,ha,hb]
  have : Set.range bord ⊆ border := by
    unfold bord
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro _ ((⟨s,rfl⟩ | ⟨s,rfl⟩) | ⟨s,rfl⟩)
    · exact h 0 1 ⟨2,by decide,by decide⟩ s
    · exact h 1 2 ⟨0,by decide,by decide⟩ s
    · exact h 0 2 ⟨1,by decide,by decide⟩ s
  exact this ⟨s,rfl⟩
lemma fits_ne {c : Choice L} {τ : C(Δ 3,Y)} {S : ∀ z, L.Fib (τ z)} {h : Δ 3 → ℂ} (H : Fits c τ S h)
    {z} (hz : z ∈ border) : h z ≠ 0 := by
  obtain ⟨i,t,rfl⟩ := border_face hz
  intro g
  refine (c.sec (τ.comp (face i))).2 t ?_
  rw [H.2,g,zero_smul]

/-- `n(τ) = ℓ_0 - ℓ_1 + ℓ_2`. -/
lemma isN_iff (hL : L.HasRank 1) (c : Choice L) {τ : C(Δ 3,Y)} (φ : Chart L τ) (x : ℝ) :
    IsN c τ x ↔ x = lam φ c (face 0) - lam φ c (face 1) + lam φ c (face 2) := by
  constructor
  · rintro ⟨S,hS,h,H,hx⟩
    exact turn_unique (fun s => fits_ne H (bord_border s)) hx (turn_fits c φ hS H)
  · rintro rfl
    obtain ⟨h,H⟩ := exists_fits hL c τ φ.isSec
    exact ⟨_,φ.isSec,h,H,turn_fits c φ φ.isSec H⟩

/-- `n(τ)` is an integer, and it is the winding number for every `S` and the quotient `h` for `S`. -/
lemma well_defined (hL : L.HasRank 1) (c : Choice L) (τ : C(Δ 3,Y)) :
    ∃ n : ℤ, (∀ x : ℝ, IsN c τ x ↔ x = n) ∧
      ∀ S, IsSec L τ S → (∃ h, Fits c τ S h) ∧ ∀ h, Fits c τ S h → Turn (h ∘ bord) n := by
  obtain ⟨φ⟩ := chart_simplex hL τ
  obtain ⟨h,H⟩ := exists_fits hL c τ φ.isSec
  have t := turn_fits c φ φ.isSec H
  have h₀ : ∀ s, (h ∘ bord) s ≠ 0 := fun s => fits_ne H (bord_border s)
  obtain ⟨a,ha⟩ := ang_exists (h₀ 0)
  obtain ⟨n,hn⟩ := turn_ends h₀ t ha (by
    have : (h ∘ bord) 1 = (h ∘ bord) 0 := by rw [comp_apply,comp_apply,bord.target,bord.source]
    rw [this]; exact ha)
  have hn' : lam φ c (face 0) - lam φ c (face 1) + lam φ c (face 2) = n := by rw [← hn]; ring
  refine ⟨n,fun x => by rw [isN_iff hL c φ,hn'],fun S hS => ⟨exists_fits hL c τ hS,fun h H => ?_⟩⟩
  rw [← hn']; exact turn_fits c φ hS H
end Arche.Lessons.CharacteristicClasses.ComplexCount
