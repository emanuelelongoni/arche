import Arche.Lessons.Approximation.Legendre
import Arche.Lessons.Packing.Slices

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared
noncomputable section

open Arche.Lessons.Approximation.Legendre
open Polynomial

lemma step (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n+1 : ℝ) * (P (n+1)).eval t =
    (2*n+1 : ℝ) * t * (P n).eval t - n * (P (n-1)).eval t := by
  simpa only [eval_mul, eval_C, eval_X, eval_sub] using
    congrArg (eval t) (recurrence n hn)

lemma p0 (t : ℝ) : (P 0).eval t = 1 := by simp [P]

lemma p1 (t : ℝ) : (P 1).eval t = t := by
  norm_num [P, base, derivative_pow]
  ring

open Arche.Lessons.Packing.Slices

lemma isP (k : ℕ) : IsP 3 k (P k) := by
  refine ⟨?_, endpoint k, ?_⟩
  · have ne : P k ≠ 0 := fun h => by simpa [h] using endpoint k
    rw [degree_eq_natDegree ne, (leading k).1]
  · intro p hp
    simpa [mul_comm] using lower k p hp

open Metric Set
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)

def Touching (a : E 3) (C : Set (E 3)) : Prop :=
  (∀ c ∈ C, (closedBall c 1 ∩ closedBall a 1).Nonempty ∧
    Disjoint (interior (closedBall c 1)) (interior (closedBall a 1))) ∧
  ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (interior (closedBall c 1)) (interior (closedBall d 1))

lemma distances (a : E 3) (C : Set (E 3)) : Touching a C ↔
    (∀ c ∈ C, dist c a = 2) ∧ ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d := by
  have far (c d : E 3) :
      Disjoint (interior (closedBall c 1)) (interior (closedBall d 1)) ↔ 2 ≤ dist c d := by
    rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero,
      disjoint_ball_ball_iff one_pos one_pos]
    norm_num
  have meet (c : E 3) : (closedBall c 1 ∩ closedBall a 1).Nonempty ↔ dist c a ≤ 2 := by
    rw [← not_disjoint_iff_nonempty_inter, disjoint_closedBall_closedBall_iff zero_le_one zero_le_one]
    norm_num
  simp only [Touching, meet, far, ← le_antisymm_iff]

def Code {n : ℕ} (x : Fin n → E 3) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1 / 2)

lemma transfer {m : ℕ} (bound : ∀ {n : ℕ} (x : Fin n → E 3), Code x → n ≤ m)
    (a : E 3) (C : Set (E 3)) (h : Touching a C) : C.Finite ∧ C.ncard ≤ m := by
  obtain ⟨eq, far⟩ := (distances a C).mp h
  have small (s : Finset (E 3)) (hs : ↑s ⊆ C) : s.card ≤ m := by
    let u (i : Fin s.card) := (s.equivFin.symm i).val
    have hu (i) : u i ∈ C := hs (s.equivFin.symm i).property
    have d (i) : ‖u i - a‖ = 2 := (dist_eq_norm _ _).symm.trans (eq _ (hu i))
    apply bound (fun i => (1 / 2 : ℝ) • (u i - a))
    constructor
    · intro i
      rw [norm_smul, d]
      norm_num
    intro i j ne
    have sep := far _ (hu i) _ (hu j) (fun e => ne (s.equivFin.symm.injective (Subtype.ext e)))
    have sq := norm_sub_sq_real (u i - a) (u j - a)
    rw [sub_sub_sub_cancel_right, d, d, ← dist_eq_norm] at sq
    rw [real_inner_smul_left, real_inner_smul_right]
    nlinarith
  have finite : C.Finite := by
    by_contra inf
    obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq inf (m+1)
    have := small s hs
    omega
  refine ⟨finite, ?_⟩
  rw [Set.ncard_eq_toFinset_card C finite]
  exact small finite.toFinset (by simp)

lemma attain {m : ℕ} (x : Fin m → E 3) (h : Code x) (a : E 3) :
    ∃ C, Touching a C ∧ C.ncard = m := by
  let c (i) := a + (2 : ℝ) • x i
  have far (i j) (ne : i ≠ j) : 2 ≤ dist (c i) (c j) := by
    have d := norm_sub_sq_real (x i) (x j)
    rw [h.1, h.1] at d
    unfold c
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [h.2 i j ne, norm_nonneg (x i - x j)]
  have inj : Function.Injective c := by
    intro i j e
    by_contra ne
    have := far i j ne
    rw [e, dist_self] at this
    norm_num at this
  refine ⟨Set.range c, (distances _ _).mpr ⟨?_, ?_⟩, by simp [Set.ncard_range_of_injective inj]⟩
  · rintro _ ⟨i,rfl⟩
    simp [c, dist_eq_norm, norm_smul, h.1]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact far i j (fun e => ne (congrArg c e))

end
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared
