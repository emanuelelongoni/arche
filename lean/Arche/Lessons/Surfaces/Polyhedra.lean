import Arche.Lessons.Surfaces.ConvexSurface

namespace Arche.Lessons.Surfaces.Polyhedra
open Real EuclideanGeometry ConvexSurface
noncomputable section

/-- A closed surface composed of plane triangles. `V`, `E`, `F` are the corners, the sides and
the triangles after the gluing. The triangles lie in any Euclidean space `A`. They need not fit
together there. The side with the number `i` is opposite to the corner with the number `i`. -/
structure Mesh (V E F A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [Fintype F] [DecidableEq E] where
  point : F → Fin 3 → A
  triangle : ∀ f, AffineIndependent ℝ (point f)
  vertex : F → Fin 3 → V
  side : F → Fin 3 → E
  two : ∀ e, (Finset.univ.filter fun x : F × Fin 3 => side x.1 x.2 = e).card = 2

section General
variable {V E F A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] (m : Mesh V E F A)

/-- The angle of the triangle `f` at its corner `i`. -/
def angleAt (f : F) (i : Fin 3) : ℝ := ∠ (m.point f (i+1)) (m.point f i) (m.point f (i+2))
/-- The sum of all angles at `v`, and what is missing to a full angle. -/
def incident (v : V) : ℝ := ∑ x : F × Fin 3, if m.vertex x.1 x.2 = v then angleAt m x.1 x.2 else 0
def defect (v : V) : ℝ := 2 * π - incident m v

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma angleSum (f : F) : ∑ i, angleAt m f i = π := by
  have ne : m.point f 0 ≠ m.point f 1 := (m.triangle f).injective.ne (by decide)
  rw [Fin.sum_univ_three]
  change ∠ (m.point f 1) (m.point f 0) (m.point f 2) + ∠ (m.point f 2) (m.point f 1) (m.point f 0) +
    ∠ (m.point f 0) (m.point f 2) (m.point f 1) = π
  linear_combination angle_add_angle_add_angle_eq_pi (m.point f 2) ne

omit [Fintype E] in
/-- Add all angles by corners and by triangles. -/
lemma total : ∑ v, incident m v = π * Fintype.card F := by
  unfold incident
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp [angleSum, mul_comm]

omit [Fintype V] [DecidableEq V] in
include m in
/-- Each triangle has three sides and each side belongs to two triangles. -/
lemma sideCount : 3 * (Fintype.card F : ℝ) = 2 * Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (F × Fin 3)))
    (t := (Finset.univ : Finset E)) (f := fun x => m.side x.1 x.2) (fun _ _ => by simp)
  simp only [m.two, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h
  have h' : (Fintype.card F : ℝ) * 3 = Fintype.card E * 2 := by exact_mod_cast h
  linarith

/-- geo.surfaces.polyhedra.proof, the general formula. -/
theorem sumDefect : ∑ v, defect m v =
    2 * π * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F) := by
  have missing : ∑ v, defect m v = 2 * π * Fintype.card V - π * Fintype.card F := by
    simp [defect, Finset.sum_sub_distrib, total m, mul_comm]
  rw [missing]
  linear_combination -π * sideCount m
end General

/-! ### Convex polyhedra -/

variable {P : Set Space} {K : Geometry.SimplicialComplex ℝ Space}

/-- The side opposite to a corner. -/
def opposite [DecidableEq Space] (t : Tri K) (i : Fin 3) : Side K :=
  ⟨t.1.erase (pt t i), K.down_closed t.2.1 (Finset.erase_subset _ _) (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (pt_mem t i), t.2.2]; norm_num)), by
    rw [Finset.card_erase_of_mem (pt_mem t i), t.2.2]⟩

/-- The triangles with a given side correspond to the corners opposite to it. -/
lemma opposite_two [DecidableEq Space] [Fintype (Tri K)] [DecidableEq (Side K)]
    (h : Surface P K) (s : Side K) :
    (Finset.univ.filter fun x : Tri K × Fin 3 => opposite x.1 x.2 = s).card = 2 := by
  classical
  obtain ⟨o, ho⟩ := h.solid
  obtain ⟨γ, g⟩ := exists_gauge h ho
  rw [← side_two h g s]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · rintro ⟨t, i⟩ hx
    have e : t.1.erase (pt t i) = s.1 := congrArg Subtype.val (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e ▸ Finset.erase_subset _ _⟩
  · rintro ⟨t, i⟩ hx ⟨u, j⟩ hy e
    obtain rfl : t = u := e
    have e1 := congrArg Subtype.val (Finset.mem_filter.mp hx).2
    have e2 := congrArg Subtype.val (Finset.mem_filter.mp hy).2
    have e3 : t.1.erase (pt t i) = t.1.erase (pt t j) := e1.trans e2.symm
    have : pt t i = pt t j := Finset.erase_injOn t.1 (pt_mem t i) (pt_mem t j) e3
    rw [pt_inj t this]
  · intro t ht
    have sub := (Finset.mem_filter.mp ht).2
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (t.1 \ s.1).card = 1 by
      rw [Finset.card_sdiff_of_subset sub, t.2.2, s.2.2])
    have yt : y ∈ t.1 \ s.1 := by rw [hy]; simp
    obtain ⟨i, rfl⟩ := pt_surj t (Finset.mem_sdiff.mp yt).1
    refine ⟨(t, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, rfl⟩
    change t.1.erase (pt t i) = s.1
    rw [Finset.erase_eq, ← hy, Finset.sdiff_sdiff_eq_self sub]

/-- The surface of a convex polyhedron as a closed surface composed of triangles. -/
def convexMesh [DecidableEq Space] [Fintype (Tri K)] [DecidableEq (Side K)] (h : Surface P K) :
    Mesh (Corner K) (Side K) (Tri K) Space where
  point := pt
  triangle := pt_aff
  vertex := corner
  side := opposite
  two := opposite_two h

/-- Euler's formula for a convex polyhedron. -/
theorem euler [DecidableEq Space] [Fintype (Corner K)] [Fintype (Side K)] [Fintype (Tri K)]
    [DecidableEq (Side K)] (h : Surface P K) :
    (Fintype.card (Corner K) : ℝ) - Fintype.card (Side K) + Fintype.card (Tri K) = 2 := by
  obtain ⟨o, ho⟩ := h.solid
  obtain ⟨γ, g⟩ := exists_gauge h ho
  linarith [(fan h g).legendre, sideCount (convexMesh h)]

open Classical in
/-- geo.surfaces.polyhedra.proof. The formula for every closed surface composed of triangles, and
the example: if the triangulation `K` divides the surface of a convex polyhedron, its triangles
form such a surface with the evident corners and sides, `V - E + F = 2`, and the sum is `4π`. -/
theorem polyhedra :
    (∀ (V E F A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [Fintype V] [Fintype E]
      [Fintype F] (m : Mesh V E F A), ∑ v, defect m v =
        2 * π * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F)) ∧
    ∀ (P : Set Space) (K : Geometry.SimplicialComplex ℝ Space), Surface P K →
      ∃ (_ : Fintype (Corner K)) (_ : Fintype (Side K)) (_ : Fintype (Tri K))
        (m : Mesh (Corner K) (Side K) (Tri K) Space),
        (∀ t, Set.range (m.point t) = (t.1 : Set Space)) ∧
        (∀ t i, (m.vertex t i).1 = m.point t i ∧ (m.side t i).1 = t.1.erase (m.point t i)) ∧
        (Fintype.card (Corner K) : ℝ) - Fintype.card (Side K) + Fintype.card (Tri K) = 2 ∧
        ∑ v, defect m v = 4 * π := by
  refine ⟨fun V E F A _ _ _ _ _ m => sumDefect m, fun P K h => ?_⟩
  have f1 : Finite (Side K) := (h.finite.subset fun s (hs : s ∈ {s | s ∈ K.faces ∧ s.card = 2}) => hs.1)
  have f2 : Finite (Tri K) := (h.finite.subset fun s (hs : s ∈ {s | s ∈ K.faces ∧ s.card = 3}) => hs.1)
  have f0 : Finite (Corner K) :=
    (h.finite.preimage (Finset.singleton_injective.injOn (s := {v | {v} ∈ K.faces})))
  let i0 := Fintype.ofFinite (Corner K)
  let i1 := Fintype.ofFinite (Side K)
  let i2 := Fintype.ofFinite (Tri K)
  refine ⟨i0, i1, i2, convexMesh h, pt_range, fun t i => ⟨rfl, rfl⟩, euler h, ?_⟩
  rw [sumDefect, euler h]
  ring

end
end Arche.Lessons.Surfaces.Polyhedra
