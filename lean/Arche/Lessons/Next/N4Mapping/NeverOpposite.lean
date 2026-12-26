import Arche.Lessons.Next.N4Mapping.CompactFilms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-!
Maps to a sphere that are never opposite are homotopic: the segment between the two values does not
meet the centre, so it can be pushed to the sphere.
-/

namespace Arche.Lessons.Next.N4Mapping.NeverOpposite
open Set unitInterval

/-- The sphere `S^n` in the Euclidean space of dimension `n + 1`. -/
abbrev Sphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n : ℕ}

theorem norm_one (p : Sphere n) : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.2

/-- Step 1, first claim: the segment between two points that are not opposite avoids `0`. -/
theorem segment_ne_zero {p q : Sphere n} (h : q ≠ -p) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) • (p : EuclideanSpace ℝ (Fin (n + 1))) + t • (q : EuclideanSpace ℝ (Fin (n + 1)))
      ≠ 0 := by
  intro e
  have e1 : (1 - t) • (p : EuclideanSpace ℝ (Fin (n + 1))) = -(t • (q : EuclideanSpace ℝ _)) :=
    eq_neg_of_add_eq_zero_left e
  have lengths := congrArg norm e1
  rw [norm_neg, norm_smul, norm_smul, norm_one, norm_one, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by linarith), mul_one, mul_one] at lengths
  have half : t = 1 / 2 := by linarith
  subst half
  apply h
  apply Subtype.ext
  have e2 : (1 / 2 : ℝ) • ((q : EuclideanSpace ℝ (Fin (n + 1))) + p) = 0 := by
    linear_combination (norm := module) e
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp e2).resolve_left (by norm_num))

/-- Step 1, second claim: the distance is at most `2`, and it is `2` only for opposite points. -/
theorem dist_lt_two_iff (p q : Sphere n) : dist p q < 2 ↔ p ≠ -q := by
  have le : dist p q ≤ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [norm_one, norm_one]; norm_num)
  rw [lt_iff_le_and_ne, and_iff_right le, not_iff_not]
  constructor
  · intro h
    -- equality in the triangle inequality for `p` and `-q`
    have h2 : ‖(p : EuclideanSpace ℝ (Fin (n + 1))) + -(q : EuclideanSpace ℝ _)‖
        = ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ + ‖-(q : EuclideanSpace ℝ (Fin (n + 1)))‖ := by
      rw [norm_neg, norm_one, norm_one, ← sub_eq_add_neg, ← dist_eq_norm, ← Subtype.dist_eq, h]
      norm_num
    have ray := sameRay_iff_norm_add.mpr h2
    apply Subtype.ext
    exact (sameRay_iff_of_norm_eq (by
      rw [coe_neg_sphere, norm_neg, norm_one, norm_one])).mp ray
  · rintro rfl
    rw [Subtype.dist_eq, dist_eq_norm]
    have : ((-q : Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) - q
        = (-2 : ℝ) • (q : EuclideanSpace ℝ (Fin (n + 1))) := by
      simp only [Metric.sphere, coe_neg_sphere]; module
    rw [this, norm_smul, norm_one]; norm_num

section
variable {X : Type*} [TopologicalSpace X]

/-- Step 2: the segment pushed to the sphere. -/
noncomputable def push (f g : C(X, Sphere n)) (h : ∀ x, f x ≠ -g x) :
    ContinuousMap.Homotopy f g where
  toFun z :=
    ⟨‖(1 - (z.1 : ℝ)) • (f z.2 : EuclideanSpace ℝ (Fin (n + 1))) + (z.1 : ℝ) • (g z.2 :
        EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
      ((1 - (z.1 : ℝ)) • (f z.2 : EuclideanSpace ℝ (Fin (n + 1))) + (z.1 : ℝ) • (g z.2 :
        EuclideanSpace ℝ (Fin (n + 1)))), by
      have ne := segment_ne_zero (p := f z.2) (q := g z.2)
        (fun e => h z.2 (by rw [e, neg_neg])) z.1.2.1 z.1.2.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have c : Continuous fun z : I × X => (1 - (z.1 : ℝ)) • (f z.2 : EuclideanSpace ℝ (Fin (n + 1)))
        + (z.1 : ℝ) • (g z.2 : EuclideanSpace ℝ (Fin (n + 1))) := by fun_prop
    exact (c.norm.inv₀ fun z => norm_ne_zero_iff.mpr (segment_ne_zero (p := f z.2) (q := g z.2)
        (fun e => h z.2 (by rw [e, neg_neg])) z.1.2.1 z.1.2.2)).smul c
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

/-- Part (a). -/
theorem homotopic_of_never_opposite (f g : C(X, Sphere n)) (h : ∀ x, f x ≠ -g x) :
    f.Homotopic g := ⟨push f g h⟩

theorem homotopic_of_close (f g : C(X, Sphere n)) (h : ∀ x, dist (f x) (g x) < 2) :
    f.Homotopic g := homotopic_of_never_opposite f g fun x => (dist_lt_two_iff _ _).mp (h x)

/-- To be homotopic is an equivalence relation. -/
def homotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X, Y) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- The kinds of maps `X → Y`: the classes of homotopic maps. -/
abbrev Kind (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Quotient (homotopySetoid X Y)

/-- Each stage of a homotopy is homotopic to its beginning. -/
theorem homotopic_stage {Y : Type*} [TopologicalSpace Y] {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) (s : I) : f.Homotopic (H.curry s) :=
  ⟨{ toFun := fun z => H (s * z.1, z.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp
     map_one_left := fun x => by simp }⟩

end

section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Step 3: a class of homotopic maps is open. -/
theorem class_open (f : C(K, Sphere n)) : IsOpen {g : C(K, Sphere n) | f.Homotopic g} := by
  rw [Metric.isOpen_iff]
  intro g hg
  refine ⟨2, by norm_num, fun h hh => hg.trans (homotopic_of_close g h fun x => ?_)⟩
  rw [Metric.mem_ball, dist_comm] at hh
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hh

/-- Step 3: the complement is the union of the other classes, so it is open too. -/
theorem class_closed (f : C(K, Sphere n)) : IsClosed {g : C(K, Sphere n) | f.Homotopic g} := by
  have e : {g : C(K, Sphere n) | f.Homotopic g}ᶜ
      = ⋃ g ∈ {g : C(K, Sphere n) | ¬ f.Homotopic g}, {h | g.Homotopic h} := by
    ext h
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun hh => ⟨h, hh, .refl h⟩, fun ⟨g, hg, gh⟩ fh => hg (fh.trans gh.symm)⟩
  rw [← isOpen_compl_iff, e]
  exact isOpen_biUnion fun g _ => class_open g

/-- A homotopy is a path of maps: this is `top.mapping.compact-films` (b). -/
theorem path_of_homotopy [Nonempty K] {Y : Type*} [MetricSpace Y] {f g : C(K, Y)}
    (H : ContinuousMap.Homotopy f g) : Continuous fun s => H.curry s :=
  CompactFilms.continuous_iff_film.mpr (H.continuous.comp continuous_swap)

/-- Step 3: a homotopy is a path in the space of maps, and all its points lie in the class. -/
theorem class_path [Nonempty K] (f : C(K, Sphere n)) :
    IsPathConnected {g : C(K, Sphere n) | f.Homotopic g} := by
  refine ⟨f, .refl f, fun {g} hg => ?_⟩
  obtain ⟨H⟩ := hg
  refine ⟨{ toFun := fun s => H.curry s, continuous_toFun := path_of_homotopy H, source' := ?_,
            target' := ?_ }, fun s => homotopic_stage H s⟩
  · ext1 x; exact H.map_zero_left x
  · ext1 x; exact H.map_one_left x

end

/-- Certifies `top.mapping.never-opposite.proof`. -/
theorem never_opposite (n : ℕ) :
    (∀ (X : Type*) [TopologicalSpace X] (f g : C(X, Sphere n)),
      ((∀ x, f x ≠ -g x) → f.Homotopic g) ∧
      ((∀ x, f x ≠ -g x) ↔ ∀ x, dist (f x) (g x) < 2)) ∧
    ∀ (K : Type*) [TopologicalSpace K] [CompactSpace K] [Nonempty K],
      (∀ f g : C(K, Sphere n), IsGreatest (range fun x => dist (f x) (g x)) (dist f g)) ∧
      ∀ f : C(K, Sphere n), IsOpen {g | f.Homotopic g} ∧ IsClosed {g | f.Homotopic g} ∧
        IsPathConnected {g | f.Homotopic g} :=
  ⟨fun _ _ f g => ⟨homotopic_of_never_opposite f g,
    forall_congr' fun _ => (dist_lt_two_iff _ _).symm⟩,
   fun _ _ _ _ => ⟨CompactFilms.dist_greatest, fun f => ⟨class_open f, class_closed f, class_path f⟩⟩⟩

end Arche.Lessons.Next.N4Mapping.NeverOpposite
