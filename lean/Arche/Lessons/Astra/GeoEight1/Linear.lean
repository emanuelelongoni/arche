import Arche.Lessons.Astra.GeoEight1.Equality
import Arche.Lessons.Astra.GeoEight1.Sum
import Arche.Lessons.Astra.GeoEight1.Periodic

open Matrix Set
open Arche.Lessons.Packing.Density
namespace Arche.Lessons.Astra.GeoEight1.Linear
open Shared Decay Equality
variable {n N : ℕ} {A : Mat n} {f g : E n → ℝ} {C r : ℝ}

lemma scaled (hA : A.det ≠ 0) (v : Fin N → E n)
    (hd : Pairwise fun i j => Disjoint (Periodic.coset A (v i)) (Periodic.coset A (v j)))
    (hp : Packing (Periodic.unionSet A v)) (hr : 0 < r)
    (i j : Fin N) (m : Z n) (h : ¬ (i = j ∧ m = 0)) :
    r ≤ ‖pt ((r/2) • A) m + ((r/2) • v i - (r/2) • v j)‖ := by
  have hi : v i + pt A m ∈ Periodic.coset A (v i) := ⟨m,rfl⟩
  have hj : v j ∈ Periodic.coset A (v j) := ⟨0, by change v j + pt A 0 = v j; simp⟩
  have ne : v i + pt A m ≠ v j := by
    intro e
    by_cases hij : i = j
    · subst j
      exact h ⟨rfl, injective hA (by simpa using e)⟩
    exact disjoint_left.mp (hd hij) hi (e.symm ▸ hj)
  have he := hp (mem_iUnion.mpr ⟨i,hi⟩) (mem_iUnion.mpr ⟨j,hj⟩) ne
  have scale : pt ((r/2) • A) m = (r/2) • pt A m := by
    ext k
    simp [pt, smul_mulVec]
  change 2 ≤ dist (v i + pt A m) (v j) at he
  rw [dist_eq_norm] at he
  rw [scale, ← smul_sub, ← smul_add, add_comm, sub_add_eq_add_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith

lemma periodic (hA : A.det ≠ 0) (hN : 0 < N) (v : Fin N → E n)
    (hd : Pairwise fun i j => Disjoint (Periodic.coset A (v i)) (Periodic.coset A (v j)))
    (hp : Packing (Periodic.unionSet A v))
    (hf : Continuous f) (ht : ∀ y, hat f y = (g y : ℂ))
    (df : Decay f C) (dg : Decay g C) (hr : 0 < r)
    (neg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (pos : ∀ y, 0 ≤ g y) (pg : 0 < g 0) :
    N * V n / |A.det| ≤ V n * (r/2)^n * (f 0 / g 0) := by
  let B := (r/2) • A
  have d : |B.det| = (r/2)^n * |A.det| := by
    rw [show B = _ from rfl, det_smul, Fintype.card_fin, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < r/2)]
  have da := abs_pos.mpr hA
  have db : 0 < |B.det| := by rw [d]; positivity
  have hb := abs_pos.mp db
  have h := Sum.bound hN db (pt B) (pt (Bᵀ)⁻¹) (pt_zero _) (pt_zero _)
    (fun i => (r/2) • v i) (scaled hA v hd hp hr) f g neg pos pg
    (summable hb df) (by simpa using summable (dual hb) dg 0) (shift hb hf ht df dg)
  rw [d, div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ da]
  linarith only [mul_le_mul_of_nonneg_right h (V_pos (n := n)).le]

theorem certificate (hf : Continuous f) (ht : ∀ y, hat f y = (g y : ℂ))
    (df : Decay f C) (dg : Decay g C) (hr : 0 < r)
    (neg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (pos : ∀ y, 0 ≤ g y) (pg : 0 < g 0)
    (P : Set (E n)) (hp : Packing P) :
    upperDensity P ≤ V n * (r/2)^n * (f 0 / g 0) := by
  by_contra! h
  obtain ⟨L,N,v,hL,hN,hd,hp',he,_⟩ := Periodic.approx hp h
  have d : (L • (1 : Mat n)).det = L^n := by simp
  have hb := periodic (by rw [d]; positivity : (L • (1 : Mat n)).det ≠ 0)
    hN v hd hp' hf ht df dg hr neg pos pg
  rw [d, abs_of_pos (by positivity)] at hb
  exact he.not_ge hb

end Arche.Lessons.Astra.GeoEight1.Linear
