import Arche.Lessons.VectorFields.PoincareHopf
import Arche.Lessons.Degree.HairyBallDegree

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Combing

open Set Complex Arche.Lessons.VectorFields Arche.Lessons.Degree.HairyBallDegree
open Rotation SelfIntersection TriangleCorner Surfaces
open scoped Real ComplexConjugate RealInnerProductSpace Classical

noncomputable section

abbrev Plane := ℝ × ℝ

/-- Plane motions giving the torus (ε = 1) or Klein bottle (ε = -1). -/
def deck (ε : ℝ) (k l : ℤ) (x : Plane) : Plane := (x.1 + k, ε^k * x.2 + l)

/-- A field in covering coordinates is equivariant under the deck derivatives. -/
def combable (ε : ℝ) : Prop :=
  ∃ v : Plane → Plane, Continuous v ∧ (∀ x, v x ≠ 0) ∧
    ∀ k l x, fderiv ℝ (deck ε k l) x (v x) = v (deck ε k l x)

lemma horizontal (ε : ℝ) : combable ε := by
  refine ⟨fun _ => (1,0), continuous_const, fun _ => by simp, fun k l x => ?_⟩
  have h : HasFDerivAt (deck ε k l) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ε^k • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hasFDerivAt_fst.add_const _).prodMk ((hasFDerivAt_snd.const_mul _).add_const _)
  rw [h.fderiv]
  simp

variable {ι : Type*} [Fintype ι] (M : Surface ι)

def width (a : ι × Fin 3) := angle (M.fst a) (M.lst a) (M.corner a.1 (a.2+2))

def phase (θ : ℝ) : ℂ := exp (θ * I)

def relative (f : M.Field) (r : ℝ) (a : ι × Fin 3) (t : ℝ) :=
  f.v a.1 (arc (M.fst a) (M.lst a) r t) * conj (arc (M.fst a) (M.lst a) r t - M.fst a)

/-- A nonvanishing extension across P in oriented disk coordinates. The sectors
meet end to start and together describe one full turn of the radius. In the
radial frame their boundary values come from the field w on the disk. -/
def extendsAt (f : M.Field) (r : ℝ) (P : M.Corner) : Prop :=
  ∃ (w : ℂ → ℂ) (α : ι × Fin 3 → ℝ → ℝ),
    ContinuousOn w (Metric.closedBall 0 1) ∧
    (∀ x ∈ Metric.closedBall (0:ℂ) 1, w x ≠ 0) ∧
    (∀ a, M.cls a = P → ContinuousOn (α a) (Icc 0 (width M a)) ∧
      ∀ t ∈ Icc 0 (width M a), relative M f r a t =
        w (phase (α a t)) * conj (phase (α a t))) ∧
    (∀ g : ℂ → ℝ, ∑ a with M.cls a = P,
      (g (phase (α a (width M a))) - g (phase (α a 0))) = 0) ∧
    (∑ a with M.cls a = P, (α a (width M a) - α a 0)) = 2 * π

variable {M}

/-- The disk field has a single continuous argument. Its changes along the
sectors cancel, leaving minus one turn relative to the radius. -/
lemma zero_index {f : M.Field} {r : ℝ} {P : M.Corner} (h : extendsAt M f r P) :
    M.ind f r P = 0 := by
  obtain ⟨w,α,cw,nw,boundary,cancel,full⟩ := h
  obtain ⟨θ,hθ⟩ := convexAngle (isCompact_closedBall _ _) (convex_closedBall _ _) cw nw
  have turn (a : ι × Fin 3) (ha : M.cls a = P) :
      M.rho f r a = ((θ (phase (α a (width M a))) - θ (phase (α a 0))) -
        (α a (width M a) - α a 0)) / (2 * π) := by
    obtain ⟨ca,eq⟩ := boundary a ha
    have le : 0 ≤ width M a := (angle_pos (PoincareHopf.pos_at (M := M) a)).1.le
    let u := fun t => phase (α a t)
    have cu : ContinuousOn u (Icc 0 (width M a)) := by
      unfold u phase
      fun_prop
    have mu : MapsTo u (Icc 0 (width M a)) (Metric.closedBall 0 1) := by
      intro t _
      simp [u, phase, Metric.mem_closedBall]
    have nu : ∀ t ∈ Icc 0 (width M a), u t ≠ 0 := fun _ _ => Complex.exp_ne_zero _
    have au : Angle u (Icc 0 (width M a)) (α a) :=
      ⟨ca, fun _ _ => by simp [u, phase]⟩
    have nc : ∀ t ∈ Icc 0 (width M a), conj (u t) ≠ 0 :=
      fun t ht => (map_ne_zero _).mpr (nu t ht)
    have cc : ContinuousOn (fun t => conj (u t)) (Icc 0 (width M a)) :=
      Complex.continuous_conj.comp_continuousOn cu
    change rot (relative M f r a) 0 (width M a) = _
    have e : rot (relative M f r a) 0 (width M a) =
        rot (fun t => w (u t) * conj (u t)) 0 (width M a) := rot_congr eq
    rw [e, rot_mul (c := fun t => w (u t)) le (cw.comp cu mu)
      (fun _ ht => nw _ (mu ht)) cc nc, rot_conj le cu nu,
      rot_along nw hθ le cu mu, rot_eq le nu au]
    unfold u
    ring
  unfold Surface.ind
  rw [Finset.sum_congr rfl (fun a ha => turn a (Finset.mem_filter.mp ha).2),
    ← Finset.sum_div, Finset.sum_sub_distrib, cancel θ, full]
  have := Real.pi_pos
  field_simp
  ring

/-- For each corner we allow its own chart radius. -/
def combed (N : Surface ι) : Prop :=
  ∃ f : N.Field, ∀ P : N.Corner, ∃ r, N.Small r ∧ extendsAt N f r P

theorem obstruction (N : Surface ι) [Fintype N.Corner]
    (h : (Fintype.card N.Corner - N.edges + Fintype.card ι : ℝ) ≠ 0) :
    ¬ combed N := by
  rintro ⟨f,ext⟩
  obtain ⟨⟨r,hr⟩,_,_,some⟩ := PoincareHopf.poincareHopf f
  obtain ⟨P,hP⟩ := some h r hr
  obtain ⟨s,hs,he⟩ := ext P
  exact hP ((PoincareHopf.ind_radius f hr hs P).trans (zero_index he))

/-- The sphere, the two flat quotients, and the obstruction for oriented
triangulated surfaces of Euler characteristic 2 (sphere) or -2 (genus two). -/
theorem certificate :
    (¬ ∃ v : Metric.sphere (0 : V 2) 1 → V 2, Continuous v ∧
      ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) ∧
    combable 1 ∧ combable (-1) ∧
    ∀ (N : Surface ι) [Fintype N.Corner],
      (Fintype.card N.Corner - N.edges + Fintype.card ι : ℝ) ∈ ({2,-2} : Set ℝ) →
      ¬ combed N := by
  refine ⟨fun h => ?_, horizontal 1, horizontal (-1), fun N _ h => obstruction N ?_⟩
  · have ho := (hairy_ball 2 (by decide)).mp h
    exact (by decide : ¬ Odd 2) ho
  · rcases h with h | h
    · rw [h]; norm_num
    · change (Fintype.card N.Corner - N.edges + Fintype.card ι : ℝ) = -2 at h
      rw [h]; norm_num

end

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Combing
