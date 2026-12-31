import Arche.Lessons.Astra.GeoEight1.Linear
import Arche.Lessons.Astra.GeoEight1.Entire

open Arche.Lessons.Packing.Density
namespace Arche.Lessons.Astra.GeoEight1.OneSign
open Shared

lemma grid (n : ℕ) : ∃ P : Set (E n), Packing P ∧ upperDensity P = V n / 2^n := by
  let A := (2 : ℝ) • (1 : Mat n)
  let v : Fin 1 → E n := fun _ => 0
  have hp : Packing (Periodic.unionSet A v) := by
    intro x hx y hy hne
    obtain ⟨i,m,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,k,rfl⟩ := Set.mem_iUnion.mp hy
    have ne : m ≠ k := fun e => hne (by rw [e])
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    change 2 ≤ dist (0 + Periodic.point A m) (0 + Periodic.point A k)
    rw [zero_add, zero_add, dist_eq_norm]
    apply le_trans _ (PiLp.norm_apply_le _ a)
    simp only [A, PiLp.sub_apply, Periodic.coord, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ha with h | h
    · have h' : (m a : ℝ) + 1 ≤ k a := by exact_mod_cast Int.add_one_le_of_lt h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (k a : ℝ) + 1 ≤ m a := by exact_mod_cast Int.add_one_le_of_lt h
      exact le_trans (by linarith) (le_abs_self _)
  have d : A.det = 2^n := by simp [A]
  have hd : Pairwise fun i j => Disjoint (Periodic.coset A (v i)) (Periodic.coset A (v j)) :=
    fun i j h => (h (Subsingleton.elim _ _)).elim
  refine ⟨_,hp,?_⟩
  rw [Periodic.density (by rw [d]; positivity) hd hp,d,abs_of_pos (by positivity)]
  simp

theorem certificate {n : ℕ} [NeZero n] {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    (f : E n → ℝ) (hf : Continuous f) {C : ℝ} (df : Decay f C)
    (ht : ∀ y, hat f y = ((ε * f y : ℝ) : ℂ)) :
    ¬ ∃ r : ℝ, 0 < r ∧ (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
      (∀ y, 0 ≤ ε * f y) ∧ 0 < ε * f 0 := by
  rintro ⟨r,hr,hn,hp,h0⟩
  rcases he with rfl | rfl
  · simp only [one_mul] at hp h0 ht
    have h := Entire.impossible hf hr (fun x hx => le_antisymm (hn x hx) (hp x)) ht
    exact h0.ne' h
  · obtain ⟨P,hP,hD⟩ := grid n
    have dg : Decay (fun y => -1 * f y) C := fun y => by simpa using df y
    have h := Linear.certificate hf ht df dg hr hn hp h0 P hP
    have hv : 0 < V n := V_pos
    rw [hD, show f 0 / (-1 * f 0) = -1 from (div_eq_iff h0.ne').mpr (by ring)] at h
    linarith [show 0 < V n / 2^n by positivity, show 0 < V n * (r/2)^n by positivity]

end Arche.Lessons.Astra.GeoEight1.OneSign
