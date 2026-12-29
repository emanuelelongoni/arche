import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Equation
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Gluing
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Face
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Borders Equation Rims Manifold TauCeti Topology

/-- Pull a smooth structure across a homeomorphism by using it as a
one-piece gluing. The transported manifold has the given topology. -/
theorem transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Vec 4) Y] [IsManifold 𝓘(ℝ,Vec 4) ∞ Y] (e : X ≃ₜ Y) :
    ∃ a : ChartedSpace (Vec 4) X, letI := a
      IsManifold 𝓘(ℝ,Vec 4) ∞ X ∧
        ∃ g : Diffeomorph 𝓘(ℝ,Vec 4) 𝓘(ℝ,Vec 4) X Y ∞, ∀ x, g x = e x := by
  let f := fun _ : Unit => ⇑e.symm
  have emb (j) : IsOpenEmbedding (f j) := e.symm.isOpenEmbedding
  have cover (x) : ∃ j y, f j y = x := ⟨(),e x,e.symm_apply_apply x⟩
  have tr (j k) (x y : Y) (_ : f j x = f k y) :
      ∃ T : Y → Y, ContMDiffAt 𝓘(ℝ,Vec 4) 𝓘(ℝ,Vec 4) ∞ T x ∧ f k ∘ T =ᶠ[𝓝 x] f j :=
    ⟨id,contMDiffAt_id,EventuallyEq.rfl⟩
  let a := chartedSpaceOfIsOpenEmbedding (H := Vec 4) (U := fun _ : Unit => Y) emb cover
  let : ChartedSpace (Vec 4) X := a
  have ld : IsLocalDiffeomorph 𝓘(ℝ,Vec 4) 𝓘(ℝ,Vec 4) ∞ e.symm :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (U := fun _ : Unit => Y) emb cover tr ()
  let d := ld.diffeomorphOfBijective e.symm.bijective
  refine ⟨a,isManifold_chartedSpaceOfIsOpenEmbedding (U := fun _ : Unit => Y) emb cover tr,
    d.symm,fun x => ?_⟩
  apply e.symm.injective
  exact (d.apply_symm_apply x).trans (e.symm_apply_apply x).symm

lemma base_core (n : ℕ) : base ∈ core n := by
  intro i
  cases i with
  | none =>
    rw [outside]
    simp [base]
    norm_num
    positivity
  | some j =>
    rw [core_inside]
    right
    norm_num [base]

def origin (n : ℕ) : body n :=
  ⟨(base,pole),.inl ⟨core_P n (base_core n),pole_frontier⟩⟩

lemma top_norm (u : Plane) (h : u ∈ ball (0:Plane) 1) : ‖Shared.top u‖ = 1 := by
  simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
  simp only [Shared.top,Prod.norm_def,norm_one,max_eq_right h.2.le,max_eq_right h.1.le]

lemma face_mem {x : Plane × Plane} (h : x ∈ faceDomain n) : face x ∈ body n :=
  .inl ⟨core_P n (interior_subset h.1),(cube_frontier _).mpr (top_norm _ h.2)⟩

open scoped Classical in
def faceMap (n : ℕ) (x : Plane × Plane) : body n :=
  if h : x ∈ faceDomain n then ⟨face x,face_mem h⟩ else origin n

lemma face_eq {x : Plane × Plane} (h : x ∈ faceDomain n) : (faceMap n x).val = face x := by
  rw [faceMap,dite_eq_left h]

def back (z : body n) : Plane × Plane := (z.val.1,z.val.2.1,z.val.2.2.1)
def patch (n : ℕ) : Set (body n) := {z | back z ∈ faceDomain n ∧ 0 < z.val.2.2.2}

lemma open_patch (n : ℕ) : IsOpen (patch n) := by
  have cb : Continuous (back (n := n)) := by unfold back; fun_prop
  exact ((isOpen_interior.prod isOpen_ball).preimage cb).inter
    (isOpen_lt (continuous_const (y := (0:ℝ)))
      (by fun_prop : Continuous (fun z : body n => z.val.2.2.2)))

lemma to_patch {x : Plane × Plane} (h : x ∈ faceDomain n) : faceMap n x ∈ patch n := by
  unfold patch
  simp only [mem_ofPred_eq,back,face_eq h,face,Shared.top]
  exact ⟨h,zero_lt_one⟩

lemma top_side {z : body n} (h : z ∈ patch n) : z.val.2.2.2 = 1 := by
  obtain ⟨p,_,r⟩ := (body_iff _).mp z.property
  have k : z.val.1 ∈ core n := interior_subset h.1.1
  have e := r.resolve_right fun b => by
    obtain ⟨i,a⟩ := (rim_iff _ p).mp b
    exact (flat_pos i _ (k i)).ne' a
  have w : (z.val.2.1,z.val.2.2.1) ∈ ball (0:Plane) 1 := h.1.2
  simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at w
  rw [Prod.norm_def,Prod.norm_def] at e
  have last : ‖z.val.2.2.2‖ = 1 := by
    rcases max_choice ‖z.val.2.1‖ (max ‖z.val.2.2.1‖ ‖z.val.2.2.2‖) with l|l <;>
      rcases max_choice ‖z.val.2.2.1‖ ‖z.val.2.2.2‖ with a|a <;> grind
  rwa [Real.norm_of_nonneg h.2.le] at last

/-- The forward and inverse coordinate formulas in the ambient space. -/
def normalizeTop (x : Plane × Plane) : Five :=
  (x.1,(Shared.length (Shared.top x.2))⁻¹ • Shared.top x.2)
def quotients (z : Five) : Plane × Plane :=
  (z.1,z.2.1 / z.2.2.2,z.2.2.1 / z.2.2.2)

lemma length_top (u : Plane) : 0 < Shared.length (Shared.top u) := by
  apply Real.sqrt_pos.mpr
  simp only [Shared.top,Shared.sq]
  positivity

lemma norm_smooth : ContDiff ℝ ∞ normalizeTop := by
  have t : ContDiff ℝ ∞ (fun x : Plane × Plane => Shared.top x.2) := by
    unfold Shared.top; fun_prop
  have p := smooth_sq.comp t
  have v (x : Plane × Plane) : Shared.sq (Shared.top x.2) ≠ 0 :=
    (Real.sqrt_pos.mp (length_top x.2)).ne'
  have l : ContDiff ℝ ∞ (fun x : Plane × Plane => Shared.length (Shared.top x.2)) :=
    p.sqrt v
  exact contDiff_fst.prodMk ((l.inv fun x => (length_top x.2).ne').smul t)

lemma back_norm (x : Plane × Plane) : quotients (normalizeTop x) = x := by
  have h := (length_top x.2).ne'
  simp only [quotients,normalizeTop,Shared.top,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
  ext
  all_goals first | rfl | (change Shared.length (x.2.1,x.2.2,1) ≠ 0 at h; field_simp)

lemma quot_smooth {z : Five} (h : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ quotients z := by
  unfold quotients
  fun_prop

variable [ChartedSpace (Vec 4) (body n)] [IsManifold 𝓘(ℝ, Vec 4) ∞ (body n)]
  {F : body n → Five} (emb : IsSmoothEmbedding 𝓘(ℝ,Vec 4) 𝓘(ℝ,Five) ∞ F)
  (eq : ∀ z, z.val.1 ∈ core n → F z = (z.val.1,(Shared.length z.val.2)⁻¹ • z.val.2))

omit [ChartedSpace (Vec 4) (body n)] [IsManifold 𝓘(ℝ, Vec 4) ∞ (body n)] in
include eq in
lemma forward {x : Plane × Plane} (h : x ∈ faceDomain n) :
    F (faceMap n x) = normalizeTop x := by
  have a : (faceMap n x).val.1 ∈ core n := by rw [face_eq h]; exact interior_subset h.1
  rw [eq _ a,face_eq h]; rfl

omit [ChartedSpace (Vec 4) (body n)] [IsManifold 𝓘(ℝ, Vec 4) ∞ (body n)] in
lemma right {z : body n} (h : z ∈ patch n) : faceMap n (back z) = z := by
  apply Subtype.ext
  rw [face_eq h.1]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (top_side h).symm))

omit [IsManifold 𝓘(ℝ, Vec 4) ∞ (body n)] in
include emb eq in
theorem chart :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,Plane × Plane) 𝓘(ℝ,Vec 4) (Plane × Plane) (body n) ∞,
      e.source = faceDomain n ∧ ∀ x ∈ faceDomain n, (e x).val = face x := by
  have c : ContMDiffOn 𝓘(ℝ,Plane × Plane) 𝓘(ℝ,Vec 4) ∞ (faceMap n) (faceDomain n) :=
    emb.contMDiffOn_iff_comp.mpr (norm_smooth.contMDiff.contMDiffOn.congr
      (fun _ hx => forward eq hx))
  have b : ContMDiffOn 𝓘(ℝ,Vec 4) 𝓘(ℝ,Plane × Plane) ∞ back (patch n) := by
    have e (z : body n) (hz : z ∈ patch n) : F z = normalizeTop (back z) := by
      exact (congrArg F (right hz).symm).trans (forward eq hz.1)
    have l (z : body n) (hz : z ∈ patch n) : (F z).2.2.2 ≠ 0 := by
      rw [e z hz]
      change (Shared.length (Shared.top (back z).2))⁻¹ * 1 ≠ 0
      rw [mul_one]
      exact inv_ne_zero (length_top _).ne'
    have h : ContMDiffOn 𝓘(ℝ,Vec 4) 𝓘(ℝ,Plane × Plane) ∞ (quotients ∘ F) (patch n) :=
      fun z hz => ((quot_smooth (l z hz)).contMDiffAt.comp z
        (emb.contMDiff z)).contMDiffWithinAt
    exact h.congr fun z hz => by rw [Function.comp_apply,e z hz,back_norm]
  exact ⟨{ toFun := faceMap n
           invFun := back
           source := faceDomain n
           target := patch n
           map_source' := fun _ h => to_patch h
           map_target' := fun _ h => h.1
           left_inv' := fun x h => by rw [back,face_eq h]; rfl
           right_inv' := fun _ h => right h
           open_source := isOpen_interior.prod isOpen_ball
           open_target := open_patch n
           contMDiffOn_toFun := c
           contMDiffOn_invFun := b }, rfl, fun _ h => face_eq h⟩

/-- The transported smooth structure, in which the specified patch
really is a diffeomorphism onto an open set. -/
theorem atlas (n : ℕ) : ∃ a : ChartedSpace (Vec 4) (body n), letI := a
    IsManifold 𝓘(ℝ,Vec 4) ∞ (body n) ∧
    ∃ e : PartialDiffeomorph 𝓘(ℝ,Plane × Plane) 𝓘(ℝ,Vec 4) (Plane × Plane) (body n) ∞,
      e.source = faceDomain n ∧ ∀ x ∈ faceDomain n, (e x).val = face x := by
  obtain ⟨θ,hθ,_⟩ := Gluing.homeo n
  obtain ⟨a,m,e⟩ := Equation.manifold n
  let : ChartedSpace (Vec 4) (level n) := a
  have : IsManifold 𝓘(ℝ,Vec 4) ∞ (level n) := m
  obtain ⟨b,v,g,hg⟩ := transfer θ
  let : ChartedSpace (Vec 4) (body n) := b
  have : IsManifold 𝓘(ℝ,Vec 4) ∞ (body n) := v
  have eg : IsSmoothEmbedding 𝓘(ℝ,Vec 4) 𝓘(ℝ,Vec 4) ∞ g :=
    ⟨g.isImmersion,g.toHomeomorph.isEmbedding⟩
  refine ⟨b,v,chart (e.comp eg (by simp)) ?_⟩
  intro z hz
  rw [Function.comp_apply,hg]
  exact hθ z hz

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Face
