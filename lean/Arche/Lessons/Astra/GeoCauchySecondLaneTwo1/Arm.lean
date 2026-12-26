import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Shared

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Arm
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.GeoCauchy.Polygon
open Arche.Lessons.GeoCauchy.ArmRemove Arche.Lessons.Illuminations.ArmAnyChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Rigid (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) : Prop :=
  ∀ (p : ℕ → E) (p' : ℕ → F), Convex n p → (∀ i < n, ‖p' i‖ = 1) →
  (∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = angle (p' i) (p' (i + 1))) →
  (∀ i, 0 < i → i + 1 < n → corner n p i ≤ angF (p' i) (p' (i + 1)) (p' (i - 1))) →
  dist' (p 0) (p (n - 1)) = angle (p' 0) (p' (n - 1)) →
    ∃ T : E →ₗᵢ[ℝ] F, ∀ i < n, T (p i) = p' i

/-- Extend the cut construction in ArmAnyChain.step, retaining its two
expressions for the meeting point to recover the omitted vertices. -/
private lemma extendChain {n : ℕ} (hn : 3 ≤ n) (ih : Rigid F n) : Rigid F (n + 1) := by
  intro p p' C u' s a close
  rw [Nat.add_sub_cancel] at close
  have u := C.unit
  obtain ⟨N, l, m, c, d, hN, hl, hm, hc, hd, e1, e2⟩ := meet
    (C.pos 1 2 n (by omega) (by omega) (by omega)) (C.pos 0 1 2 (by omega) (by omega) (by omega))
    (C.pos 0 1 n (by omega) (by omega) (by omega)) (C.pos 0 2 n (by omega) (by omega) (by omega))
  have u0 := u 0 (by omega)
  have u1 := u 1 (by omega)
  have u2 := u 2 (by omega)
  have u0' := u' 0 (by omega)
  have u1' := u' 1 (by omega)
  have u2' := u' 2 (by omega)
  have i01 : ⟪p 1, p 0⟫ = ⟪p' 1, p' 0⟫ := by
    rw [real_inner_comm, inner_of_side u0 u1 u0' u1' (s 0 (by omega)), real_inner_comm]
  have i12 : ⟪p 1, p 2⟫ = ⟪p' 1, p' 2⟫ := inner_of_side u1 u2 u1' u2' (s 1 (by omega))
  -- Step 3
  have old : dist' N (p n) = dist' N (p 0) + dist' (p 0) (p n) :=
    arc (by rintro z; have := u n (by omega); simp [z] at this) hl hm e1
  -- Step 4
  have CN := cut_convex hn C hN hl hd e1 e2
  -- Step 5: the point `N'`, its length and its distances from `p' 1` and `p' 2`
  obtain ⟨N', e2'⟩ : ∃ N', N' = d • p' 1 - c • p' 2 := ⟨_, rfl⟩
  have hN' : ‖N'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hN, e2, e2', norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, u1, u2, u1', u2', i12]
  have n1 : ⟪p 1, N⟫ = ⟪p' 1, N'⟫ := by
    simp only [e2, e2', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, u1, u1',
      i12]
  have n2 : ⟪N, p 2⟫ = ⟪N', p' 2⟫ := by
    simp only [e2, e2', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, u2, u2',
      i12]
  -- the triangles `p 0, p 1, N` and `p' 0, p' 1, N'`
  have m1 : corner (n + 1) p 1 = angF (p 1) (p 2) (p 0) := corner_mid p one_pos (by omega)
  have nz := proj_ne (show 0 < det (p 1) (p 2) (p 0) by
    rw [← det_cycle]; exact C.pos 0 1 2 (by omega) (by omega) (by omega))
  have nzN : projF (p 1) N ≠ 0 := by
    rw [e2, projF_left u1]; exact smul_ne_zero (neg_ne_zero.mpr hc.ne') nz.1
  obtain ⟨H', H⟩ := hingeF u1 u0 hN u1' u0' hN' nz.2 nzN i01 n1
  have b : angF (p 1) (p 0) N = π - corner (n + 1) p 1 := by rw [e2, angF_left u1 _ _ d hc, m1]
  have b' : angF (p' 1) (p' 0) N' = π - angF (p' 1) (p' 2) (p' 0) := by
    rw [e2', angF_left u1' _ _ d hc]
  rw [b, b', sub_le_sub_iff_left, angle_comm (p' 0), angle_comm (p 0)] at H H'
  have a1 : corner (n + 1) p 1 ≤ angF (p' 1) (p' 2) (p' 0) := a 1 one_pos (by omega)
  have near : angle N' (p' 0) ≤ dist' N (p 0) := H.mpr a1
  -- the chains `N, p 2, …` and `N', p' 2, …`
  have ang1 (i : ℕ) (i0 : 0 < i) (hi : i + 1 < n) :
      corner n (cut N p) i = corner (n + 1) p (i + 1) := by
    rw [corner_mid _ i0 hi, corner_mid p (by omega) (by omega), e2]
    exact cut_ang u2 c hd i0
  have ang2 (i : ℕ) (i0 : 0 < i) :
      angF (cut N' p' i) (cut N' p' (i + 1)) (cut N' p' (i - 1)) =
        angF (p' (i + 1)) (p' (i + 1 + 1)) (p' i) := by
    rw [e2']; exact cut_ang u2' c hd i0
  have units : ∀ i < n, ‖cut N' p' i‖ = 1 :=
    fun i hi => by
      unfold cut; split_ifs
      exacts [hN', u' _ (by omega)]
  have sides : ∀ i, i+1 < n → dist' (cut N p i) (cut N p (i+1)) = angle (cut N' p' i) (cut N' p' (i+1)) :=
    fun i hi => by
      unfold cut
      rw [ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : i + 1 ≠ 0)]
      split_ifs with h
      · subst h
        unfold dist' angle
        rw [hN, hN', u2, u2', n2]
      · exact s (i + 1) (by omega)
  have angles : ∀ i, 0 < i → i+1 < n → corner n (cut N p) i ≤ angF (cut N' p' i) (cut N' p' (i+1)) (cut N' p' (i-1)) :=
    fun i i0 hi => by
      rw [ang1 i i0 hi, ang2 i i0]
      exact a (i + 1) (by omega) (by omega)
  have far := arm_any_chain n (cut N p) (cut N' p') CN units sides angles
  have end1 : cut N p (n - 1) = p n := by
    unfold cut; rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  have end2 : cut N' p' (n - 1) = p' n := by
    unfold cut; rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  rw [end1, end2, show cut N p 0 = N from rfl, show cut N' p' 0 = N' from rfl] at far
  -- Step 6: the triangle inequality
  have tri : angle N' (p' n) ≤ angle N' (p' 0) + angle (p' 0) (p' n) :=
    angle_le_angle_add_angle _ _ _
  have eqN : dist' N (p n) = angle N' (p' n) := by linarith [far.1]
  have eq0 : dist' N (p 0) = angle N' (p' 0) := by linarith [far.1]
  have rigid := ih (cut N p) (cut N' p') CN units sides angles
  rw [end1, end2, show cut N p 0 = N from rfl, show cut N' p' 0 = N' from rfl] at rigid
  obtain ⟨T, ht⟩ := rigid eqN
  have tN : T N = N' := ht 0 (by omega)
  have tailEq (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ n) : T (p i) = p' i := by
    have hh := ht (i-1) (by omega)
    simpa [cut, show i - 1 ≠ 0 by omega, Nat.sub_add_cancel (by omega : 1 ≤ i)] using hh
  have t1 : T (p 1) = p' 1 := by
    rw [e2, e2', map_sub, map_smul, map_smul, tailEq 2 le_rfl (by omega)] at tN
    exact smul_right_injective F hd.ne' (sub_left_inj.mp tN)
  -- Uniqueness on the shorter arc: its two endpoint inner products
  -- determine this unit vector, since the original lies in their span.
  have iN := inner_of_side hN u0 hN' u0' eq0
  have in0 := inner_of_side u0 (u n (by omega)) u0' (u' n (by omega)) close
  have it : ⟪T (p 0), p' 0⟫ = 1 := by
    apply mul_left_cancel₀ hl.ne'
    have hh : l • T (p 0) = N' + m • p' n := by
      rw [e1, map_sub, map_smul, map_smul, tailEq n (by omega) le_rfl] at tN
      exact sub_eq_iff_eq_add.mp tN
    rw [← real_inner_smul_left, hh, inner_add_left, real_inner_smul_left,
      ← iN, real_inner_comm (p' 0), ← in0, e1, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      u0, real_inner_comm (p 0)]
    ring
  have t0 : T (p 0) = p' 0 := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real (T (p 0)) (p' 0), T.norm_map (p 0)]
  refine ⟨T, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|hi'
  · exact t0
  · exact t1
  · exact tailEq i hi' (by omega)

private lemma baseCase : Rigid F 3 := by
  intro p q C u sides _ close
  apply Shared.triangle p q C
  have v := C.unit
  have h01 := inner_of_side (v 0 (by decide)) (v 1 (by decide))
    (u 0 (by decide)) (u 1 (by decide)) (sides 0 (by decide))
  have h12 := inner_of_side (v 1 (by decide)) (v 2 (by decide))
    (u 1 (by decide)) (u 2 (by decide)) (sides 1 (by decide))
  have h02 := inner_of_side (v 0 (by decide)) (v 2 (by decide))
    (u 0 (by decide)) (u 2 (by decide)) close
  intro i hi j hj
  by_cases he : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, v i hi, u i hi]
  interval_cases i <;> interval_cases j <;> first
    | contradiction
    | assumption
    | rwa [real_inner_comm, real_inner_comm (q _)]

theorem rigid (n : ℕ) (hn : 3 ≤ n) : Rigid F n := by
  induction n, hn using Nat.le_induction with
  | base => exact baseCase
  | succ n h ih => exact extendChain h ih

/-- Number a closed chain starting immediately after the exceptional side.
The two exceptions are the first and last corners of this numbering. -/
def ClosedRigid (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) : Prop :=
  ∀ (p : ℕ → E) (q : ℕ → F), Convex n p → (∀ i < n, ‖q i‖ = 1) →
    ∀ r < n, let a := fun i => p ((i + r) % n)
             let b := fun i => q ((i + r) % n)
             (∀ i < n, dist' (a i) (a (nxt n i)) = angle (b i) (b (nxt n i))) →
             (∀ i, 0 < i → i + 1 < n →
               corner n a i ≤ angF (b i) (b (i + 1)) (b (i - 1))) →
             ∃ T : E →ₗᵢ[ℝ] F, ∀ i < n, T (p i) = q i

theorem certificate (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ)
    (hn : 3 ≤ n) : Rigid F n ∧ ClosedRigid F n := by
  refine ⟨rigid n hn, ?_⟩
  intro p q C u r hr a b sides angles
  obtain ⟨T, ht⟩ := rigid (F := F) n hn a b (rotate C r)
    (fun i _ => u _ (Nat.mod_lt _ (by omega)))
    (fun i hi => by simpa [nxt, hi.ne] using sides i (by omega))
    angles (by
      have h := sides (n-1) (by omega)
      rw [show nxt n (n-1) = 0 by simp [nxt, Nat.sub_add_cancel (by omega : 1 ≤ n)]] at h
      unfold dist' at *
      rw [angle_comm, angle_comm (b 0)]
      exact h)
  refine ⟨T, fun i hi => ?_⟩
  by_cases le : r ≤ i
  · simpa [a,b,Nat.sub_add_cancel le,Nat.mod_eq_of_lt hi] using ht (i-r) (by omega)
  · simpa [a,b,show i+n-r+r = i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      using ht (i+n-r) (by omega)

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Arm
