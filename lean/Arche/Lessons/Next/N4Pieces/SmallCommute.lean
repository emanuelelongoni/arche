import Arche.Lessons.Next.N4Pieces.Group
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# If small elements commute

Certifies `x.top.connected.small-commute.solution`. The facts on `O(2)` are used in the file
`Rotations` too.
-/

namespace Arche.Lessons.Next.N4Pieces.SmallCommute

open Topology Set Matrix Real

section Connected

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]

/-- Step 1. The elements of `V` and their inverses commute with each other, hence so do the products
of such elements, and these are all elements of `G`. -/
theorem abelian {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (h : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (a b : G) :
    a * b = b * a := by
  have generators : ∀ x y : G, (x ∈ V ∨ x⁻¹ ∈ V) → (y ∈ V ∨ y⁻¹ ∈ V) → Commute x y := by
    rintro x y (hx | hx) (hy | hy)
    · exact h x hx y hy
    · exact Commute.inv_right_iff.mp (h x hx _ hy)
    · exact Commute.inv_left_iff.mp (h _ hx y hy)
    · exact Commute.inv_inv_iff.mp (h _ hx _ hy)
  obtain ⟨l, hl, rfl⟩ := Group.generated hV a
  obtain ⟨m, hm, rfl⟩ := Group.generated hV b
  exact Commute.list_prod_left _ _ fun x hx =>
    Commute.list_prod_right _ _ fun y hy => generators x y (hl x hx) (hm y hy)

/-- Step 2. The elements at which `f` and `g` agree form a subgroup that contains `V`, hence all
products of elements of `V` and inverses of such elements. -/
theorem agree {K : Type*} [Group K] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (f g : G →* K)
    (h : ∀ x ∈ V, f x = g x) : f = g := by
  let E : Subgroup G :=
    { carrier := {x | f x = g x}
      one_mem' := (map_one f).trans (map_one g).symm
      mul_mem' := fun {x y} (hx : f x = g x) (hy : f y = g y) => by
        change f (x * y) = g (x * y)
        rw [map_mul, map_mul, hx, hy]
      inv_mem' := fun {x} (hx : f x = g x) => by
        change f x⁻¹ = g x⁻¹
        rw [map_inv, map_inv, hx] }
  have hE : ∀ x ∈ V, x ∈ E := h
  ext a
  obtain ⟨l, hl, rfl⟩ := Group.generated hV a
  exact E.list_prod_mem fun x hx => (hl x hx).elim (hE x) fun h' => inv_mem_iff.mp (hE _ h')

omit [IsTopologicalGroup G] in
/-- Step 4. The image of the connected group is a connected subset of a discrete space, so it has one
element, and it contains the neutral element. -/
theorem trivial_on_discrete {K : Type*} [Group K] [TopologicalSpace K] [DiscreteTopology K]
    (f : G →* K) (hf : Continuous f) (a : G) : f a = 1 := by
  have one_value : (range f).Subsingleton := (isPreconnected_range hf).subsingleton
  exact one_value (mem_range_self a) ⟨1, map_one f⟩

end Connected

/-- The group `O(2)` of the real `2 × 2` matrices `A` with `AᵀA = 1`. -/
abbrev O2 := orthogonalGroup (Fin 2) ℝ

/-- The rotation of the plane by the angle `t`. -/
noncomputable def turn (t : ℝ) : O2 :=
  ⟨!![cos t, -sin t; sin t, cos t], by
    rw [mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sin_sq_add_cos_sq t]⟩

theorem turn_add (a b : ℝ) : turn (a + b) = turn a * turn b := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, cos_add, sin_add] <;> ring

theorem turn_zero : turn 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem turn_neg (t : ℝ) : turn (-t) = (turn t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← turn_add, neg_add_cancel, turn_zero])

theorem turn_comm (a b : ℝ) : turn a * turn b = turn b * turn a := by
  rw [← turn_add, add_comm, turn_add]

/-- A rotation by an angle strictly between `0` and `180` degrees is not its own inverse. -/
theorem turn_ne_inv {t : ℝ} (h0 : 0 < t) (h1 : t < π) : (turn t)⁻¹ ≠ turn t := by
  rw [← turn_neg]
  intro h
  have e : sin (-t) = sin t := by
    simpa [turn] using congrArg (fun A : O2 => (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
  rw [sin_neg] at e
  linarith [sin_pos_of_pos_of_lt_pi h0 h1]

theorem det_turn (t : ℝ) : (turn t).1.det = 1 := by
  simp [turn, det_fin_two]
  nlinarith [sin_sq_add_cos_sq t]

/-- The determinant has only the values `1` and `-1` on `O(2)`. -/
theorem det_values (A : O2) : A.1.det = 1 ∨ A.1.det = -1 := by
  have e := congrArg det ((mem_orthogonalGroup_iff' _ _).mp A.2)
  rw [det_mul, det_transpose, det_one] at e
  exact mul_self_eq_one_iff.mp e

/-- The first column of `A` and the determinant decide the second column. -/
theorem second_column (A : O2) :
    A.1 0 0 ^ 2 + A.1 1 0 ^ 2 = 1 ∧ A.1 0 1 = -A.1 1 0 * A.1.det ∧
      A.1 1 1 = A.1 0 0 * A.1.det := by
  have hA := (mem_orthogonalGroup_iff' _ _).mp A.2
  have norm : A.1 0 0 ^ 2 + A.1 1 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congrArg (fun T => T 0 0) hA
  have perp : A.1 0 0 * A.1 0 1 + A.1 1 0 * A.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun T => T 0 1) hA
  rw [det_fin_two]
  exact ⟨norm, by linear_combination A.1 0 0 * perp - A.1 0 1 * norm,
    by linear_combination A.1 1 0 * perp - A.1 1 1 * norm⟩

/-- The elements of `O(2)` with the determinant `1` are the rotations. -/
theorem rotation_of_det {A : O2} (h : A.1.det = 1) : ∃ t : ℝ, A = turn t := by
  obtain ⟨norm, b, d⟩ := second_column A
  rw [h, mul_one] at b d
  let z : ℂ := ⟨A.1 0 0, A.1 1 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, norm, Real.sqrt_one]
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have co : cos z.arg = A.1 0 0 := by rw [Complex.cos_arg hn, hz, div_one]
  have si : sin z.arg = A.1 1 0 := by rw [Complex.sin_arg, hz, div_one]
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, co, si, b, d]

/-- A reflection `s` changes the rotation `r` into `srs⁻¹ = r⁻¹`. -/
theorem reflect {s : O2} (h : s.1.det = -1) (t : ℝ) : s * turn t * s⁻¹ = (turn t)⁻¹ := by
  obtain ⟨-, b, d⟩ := second_column s
  rw [h] at b d
  rw [mul_inv_eq_iff_eq_mul, ← turn_neg]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Fin.sum_univ_two, b, d] <;> ring

/-- The determinant is continuous on `O(2)`. -/
theorem continuous_det : Continuous fun A : O2 => A.1.det := continuous_subtypeVal.matrix_det

/-- The reflection in the first axis. -/
def mirror : O2 := ⟨!![1, 0; 0, -1], by
  rw [mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem det_mirror : mirror.1.det = -1 := by simp [mirror, det_fin_two]

/-- The determinant as a homomorphism from `O(2)` to the group of the real numbers different from
`0`. -/
noncomputable def detHom : O2 →* ℝˣ := (detMonoidHom.comp (Submonoid.subtype _)).toHomUnits

theorem detHom_val (A : O2) : (detHom A : ℝ) = A.1.det := rfl

/-- Step 3. The rotations form a subgroup of `O(2)`, the set where the determinant is positive. -/
noncomputable def rotations : Subgroup O2 where
  carrier := {A | 0 < A.1.det}
  one_mem' := by simp
  mul_mem' {A B} (hA : 0 < A.1.det) (hB : 0 < B.1.det) := by
    change 0 < (A.1 * B.1).det
    rw [det_mul]
    exact mul_pos hA hB
  inv_mem' {A} (hA : 0 < A.1.det) := by
    have e : (detHom A⁻¹ : ℝ) = (detHom A : ℝ)⁻¹ := by rw [map_inv, Units.val_inv_eq_inv_val]
    change 0 < (detHom A⁻¹ : ℝ)
    rw [e]
    exact inv_pos.mpr hA

theorem mem_rotations {A : O2} : A ∈ rotations ↔ ∃ t, A = turn t := by
  constructor
  · intro (h : 0 < A.1.det)
    refine rotation_of_det ((det_values A).resolve_right fun h' => ?_)
    linarith
  · rintro ⟨t, rfl⟩
    change 0 < (turn t).1.det
    rw [det_turn]
    exact one_pos

theorem det_of_notMem {s : O2} (hs : s ∉ rotations) : s.1.det = -1 :=
  (det_values s).resolve_left fun h => hs (by change 0 < s.1.det; rw [h]; exact one_pos)

theorem isOpen_rotations : IsOpen (rotations : Set O2) := isOpen_lt continuous_const continuous_det

/-- Certifies `x.top.connected.small-commute.solution`. In a connected topological group `G` with a
neighbourhood `V` of `1`: (a) if the elements of `V` commute, `G` is abelian; (b) homomorphisms that
agree on `V` are equal; (d) a continuous homomorphism to a discrete group is trivial.
(c) In `O(2)` the rotations, which are the elements with a positive determinant, form an open
subgroup, so a neighbourhood of `1`, and commute with each other. But no other element `s`, that is,
no reflection, commutes with the rotation `r` by `90` degrees, since `srs⁻¹ = r⁻¹ ≠ r`. The
determinant and the constant homomorphism agree on the rotations and differ at each reflection. There
are reflections, and `O(2)` is not connected. -/
theorem small_commute :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G],
      (∀ V ∈ 𝓝 (1 : G), (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) → ∀ a b : G, a * b = b * a) ∧
      (∀ (K : Type*) [Group K] (f g : G →* K), ∀ V ∈ 𝓝 (1 : G),
        (∀ x ∈ V, f x = g x) → f = g) ∧
      ∀ (K : Type*) [Group K] [TopologicalSpace K] [DiscreteTopology K] (f : G →* K),
        Continuous f → ∀ a, f a = 1) ∧
    (IsOpen (rotations : Set O2) ∧ (rotations : Set O2) ∈ 𝓝 1 ∧
      (∀ A : O2, (A ∈ rotations ↔ 0 < A.1.det) ∧ (A ∈ rotations ↔ ∃ t, A = turn t)) ∧
      (∀ A ∈ rotations, ∀ B ∈ rotations, A * B = B * A) ∧
      (∀ s ∉ rotations, s * turn (π / 2) * s⁻¹ = (turn (π / 2))⁻¹ ∧
        (turn (π / 2))⁻¹ ≠ turn (π / 2) ∧ s * turn (π / 2) ≠ turn (π / 2) * s) ∧
      (∀ A ∈ rotations, detHom A = (1 : O2 →* ℝˣ) A) ∧
      (∀ s ∉ rotations, detHom s ≠ (1 : O2 →* ℝˣ) s) ∧
      (∃ s, s ∉ rotations) ∧ ¬ ConnectedSpace O2) := by
  have hmirror : mirror ∉ rotations := fun (h : 0 < mirror.1.det) => by
    rw [det_mirror] at h
    linarith
  refine ⟨fun G _ _ _ _ => ⟨fun V hV h => abelian hV h, fun K _ f g V hV h => agree hV f g h,
      fun K _ _ _ f hf => trivial_on_discrete f hf⟩, isOpen_rotations,
    isOpen_rotations.mem_nhds rotations.one_mem, fun A => ⟨Iff.rfl, mem_rotations⟩, ?_, ?_, ?_, ?_,
    ⟨mirror, hmirror⟩, fun _ => ?_⟩
  · intro A hA B hB
    obtain ⟨a, rfl⟩ := mem_rotations.mp hA
    obtain ⟨b, rfl⟩ := mem_rotations.mp hB
    exact turn_comm a b
  · intro s hs
    have conj := reflect (det_of_notMem hs) (π / 2)
    have ne := turn_ne_inv (t := π / 2) (by positivity) (by linarith [pi_pos])
    exact ⟨conj, ne, fun h => ne (conj.symm.trans (mul_inv_eq_iff_eq_mul.mpr h))⟩
  · intro A hA
    obtain ⟨a, rfl⟩ := mem_rotations.mp hA
    exact Units.ext (det_turn a)
  · intro s hs h
    have e : s.1.det = 1 := congrArg Units.val h
    rw [det_of_notMem hs] at e
    norm_num at e
  · exact hmirror (Group.open_subgroup rotations isOpen_rotations ▸ Subgroup.mem_top mirror)

end Arche.Lessons.Next.N4Pieces.SmallCommute
