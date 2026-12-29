import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Core
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree
import Mathlib.Analysis.Convex.PathConnected

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Straight
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

/-- Linear interpolation. -/
def mix (t : unitInterval) (u v : ℝ) := (1-t.val)*u+t.val*v
@[simp] lemma mix_same (t : unitInterval) (u : ℝ) : mix t u u = u := by unfold mix; ring

lemma mix_le (t : unitInterval) {x y z : ℝ} (a : x ≤ z) (b : y ≤ z) :
    mix t x y ≤ z := by
  calc
    _ ≤ mix t z z := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left b t.property.1)
    _ = _ := mix_same _ _

lemma le_mix (t : unitInterval) {x y z : ℝ} (a : z ≤ x) (b : z ≤ y) :
    z ≤ mix t x y := by
  calc
    _ = mix t z z := (mix_same _ _).symm
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left b t.property.1)

lemma mix_lt (t : unitInterval) {x y z : ℝ} (a : x < z) (b : y < z) : mix t x y < z :=
  lt_of_le_of_lt (mix_le t (le_max_left x y) (le_max_right x y)) (max_lt a b)
lemma lt_mix (t : unitInterval) {x y z : ℝ} (a : z < x) (b : z < y) : z < mix t x y :=
  lt_of_lt_of_le (lt_min a b) (le_mix t (min_le_left x y) (min_le_right x y))

lemma coords_segment (x y : Plane) (t : unitInterval) :
    Path.segment x y t = (mix t x.1 y.1,mix t x.2 y.2) := by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  rfl

variable {U : Set (core n)}
def Good (U : Set (core n)) (x y : Plane) :=
  ∀ t, ∃ h : Path.segment x y t ∈ core n, (⟨_,h⟩ : core n) ∈ U

def line {x y : core n} (h : Good U x.val y.val) : Path x y :=
  (Path.segment x.val y.val).codRestrict (x := x) (y := y) (fun t => (h t).choose)

lemma line_in {x y : core n} (h : Good U x.val y.val) : stays (line (x := x) (y := y) h) U :=
  fun t => (h t).choose_spec

lemma bend {x y : core n} (z : Plane) (a : Good U x.val z) (b : Good U z y.val) :
    ∃ p : Path x y, stays p U := by
  let w : core n := ⟨z,by simpa using (a 1).choose⟩
  exact ⟨(line (x := x) (y := w) a).trans (line (y := y) b),
    join_in (line_in _) (line_in _)⟩

lemma deform (u v : C(U,core n)) (h : ∀ q : U, Good U (u q).val (v q).val) :
    u.Homotopic v := by
  refine ⟨{ toFun := fun x => ⟨_,(h x.2 x.1).choose⟩
            continuous_toFun := ?_
            map_zero_left := fun q => Subtype.ext (Path.segment _ _).source
            map_one_left := fun q => Subtype.ext (Path.segment _ _).target }⟩
  apply Continuous.subtype_mk
  simp only [coords_segment,mix]
  fun_prop

theorem contract (o : core n) (z : Plane → Plane) (cz : Continuous z)
    (a : ∀ x ∈ U, Good U x.val (z x.val)) (b : ∀ x ∈ U, Good U (z x.val) o.val) :
    (∀ x ∈ U, ∃ p : Path o x, stays p U) ∧
    ∀ {x y : core n} (p q : Path x y), stays p U → stays q U → arr p = arr q := by
  constructor
  · intro x hx
    obtain ⟨p,hp⟩ := bend (x := x) (y := o) (z x.val) (a x hx) (b x hx)
    exact ⟨p.symm,reverse_in hp⟩
  have m (x : U) : z x.val.val ∈ core n := by simpa using (a _ x.property 1).choose
  let g : C(U,core n) := ⟨fun x => ⟨_,m x⟩,
    (cz.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _⟩
  have h := (deform (ContinuousMap.subtypeVal U) g (fun q => a q.val q.property)).trans
    (deform g (ContinuousMap.const U o) (fun q => b q.val q.property))
  intro x y p q hp hq
  obtain ⟨hx,hy⟩ := track p U hp
  let i : U := ⟨x,hx⟩
  let j : U := ⟨y,hy⟩
  let s := p.codRestrict (x := i) (y := j) (fun t => hp t)
  let r := q.codRestrict (x := i) (y := j) (fun t => hq t)
  exact move h s r (congrArg arr (Path.ext (funext fun _ => rfl)))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Straight
