import Arche.Lessons.LatticePolytopes.SharedPlane
import Arche.Lessons.PlaneGeometry.Pick

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDeterminant1.EmptyTriangle
open MeasureTheory Arche.Lessons.LatticePolytopes.SharedPlane
open Arche.Lessons.PlaneGeometry.Pick (A X Y box coords boxCount flipCoord)

/-- The closed triangle has no lattice points other than its vertices.
Reflecting in the midpoint of the opposite edge gives the same restriction
on the upper half of the tile. The half-open tile thus contains only zero. -/
theorem certificate (t : Fin 3 → Z) (ht : D (fun i => real (t i)) ≠ 0)
    (only : ∀ z : Z, real z ∈ tri (fun i => real (t i)) → ∃ i, z = t i) :
    volume (tri (fun i => real (t i))) = ENNReal.ofReal (1 / 2) := by
  let u := t 1 - t 0
  let v := t 2 - t 0
  have det : D (fun i => real (t i)) = ((A u v).det : ℝ) := by
    simp [A, Matrix.det_fin_two, u, v, D, real]
  have h : (A u v).det ≠ 0 := by
    rw [det] at ht
    exact_mod_cast ht
  have co := coords u v h
  -- Barycentric coordinate argument from LatticePolytopes.Unimodular.smallest.
  have three (z : Z) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
      (e : ∀ i, (z i : ℝ) = x * u i + y * v i) :
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    have m : real (t 0 + z) ∈ tri (fun i => real (t i)) := by
      rw [mem_tri]
      refine ⟨![1 - x - y, x, y], ?_, by simp [Fin.sum_univ_three]; ring, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · funext k
        have := e k
        simp only [u, v, Pi.sub_apply, Int.cast_sub] at this
        simp [Fin.sum_univ_three, real, this]; ring
    have val := (co z x y).mpr e
    obtain ⟨i, hi⟩ := only _ m
    fin_cases i
    · have : z = 0 := by simpa using hi
      have := (co z 0 0).mpr (by simp [this])
      left; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
    · have : z = u := by simp only [u]; rw [eq_sub_iff_add_eq, add_comm]; exact hi
      have := (co z 1 0).mpr (by simp [this])
      right; left; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
    · have : z = v := by simp only [v]; rw [eq_sub_iff_add_eq, add_comm]; exact hi
      have := (co z 0 1).mpr (by simp [this])
      right; right; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
  have tile : box u v = {0} := by
    ext z
    constructor
    · rintro ⟨hx,hx',hy,hy'⟩
      by_cases small : X u v z + Y u v z ≤ 1
      · have eq := (co z _ _).mp ⟨rfl,rfl⟩
        rcases three z _ _ hx hy small eq with ⟨a,b⟩ | alt | alt
        · rw [Set.mem_singleton_iff]
          funext i
          simpa [a,b] using eq i
        · linarith
        · linarith
      · have eq := (co (u+v-z) _ _).mp (flipCoord u v h z)
        rcases three (u+v-z) (1-X u v z) (1-Y u v z)
          (by linarith) (by linarith) (by linarith) eq with alt|alt|alt <;> linarith
    · rintro (rfl : z = 0)
      simp [box,X,Y]
  have count := boxCount u v h
  rw [tile,Set.ncard_singleton] at count
  rw [area,det]
  have e : (A u v).det = 1 ∨ (A u v).det = -1 := by omega
  rcases e with e | e <;> norm_num [e]

end Arche.Lessons.Astra.ClaimsDeterminant1.EmptyTriangle
