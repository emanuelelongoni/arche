import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Polygons

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Lists
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Polygons

variable {N : ℂ → ℝ} {n i : ℕ} {t : ℕ → ℝ} {p : ℕ → ℂ} {x : ℂ}

lemma outside (h : IsNorm ℝ N) (hx : N x = 1) : x ∉ interior (ball N) := by
  intro hi
  have ct : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
  have mem : ball N ∈ 𝓝 ((1:ℝ) • x) := by
    rw [one_smul]; exact mem_interior_iff_mem_nhds.mp hi
  have near : ∀ᶠ r : ℝ in 𝓝[>] 1, r ∈ Ioi (1:ℝ) ∧ r • x ∈ ball N :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ct.continuousAt.preimage_mem_nhds mem))
  obtain ⟨r,hr,inB⟩ := near.exists
  have gt := mem_Ioi.mp hr
  change N (r • x) ≤ 1 at inB
  rw [homogeneous h (by linarith),hx,mul_one] at inB
  exact gt.not_ge inB

lemma hull_in_ball (h : IsNorm ℝ N) (t : ℕ → ℝ) (n : ℕ) :
    hull n (Shared.unit N ∘ t) ⊆ ball N := by
  refine convexHull_min ?_ (ball_convex h)
  rintro _ ⟨i,_,rfl⟩
  exact unit_mem h _

/-- Step 2. Every listed point lies on the boundary of the hull.
A vertex in the interior would be inside the open unit ball. -/
theorem polygon (h : IsNorm ℝ N) (ord : Turn n t)
    (hi : (0:ℂ) ∈ interior (hull n (Shared.unit N ∘ t))) :
    Polygon n t (Shared.unit N ∘ t) := by
  refine ⟨ord,fun i _ => (unit_radial h).ray _,?_,hi,?_⟩
  · simp only [Function.comp_apply, ord.last, (unit_radial h).period (t 0)]
  · exact fun i _ e => outside h (unit_norm h (t i)) (interior_mono (hull_in_ball h t n) e)

/-- Insert a parameter after index i. -/
def insertAt (t : ℕ → ℝ) (i : ℕ) (s : ℝ) (k : ℕ) :=
  if k ≤ i then t k else if k = i+1 then s else t (k-1)

lemma before {k : ℕ} (e : k ≤ i) (t : ℕ → ℝ) (s : ℝ) : insertAt t i s k = t k :=
  ite_eq_left e

lemma middle (t : ℕ → ℝ) (i : ℕ) (s : ℝ) : insertAt t i s (i+1) = s := by
  simp [insertAt]

lemma after {k : ℕ} (e : i < k) (t : ℕ → ℝ) (s : ℝ) : insertAt t i s (k+1) = t k := by
  simp only [insertAt,ite_eq_right (show ¬ k+1 ≤ i by omega),
    ite_eq_right (show ¬ k+1 = i+1 by omega),Nat.add_sub_cancel]

lemma new_turn (ord : Turn n t) (hi : i < n) {s : ℝ} (l : t i ≤ s) (r : s ≤ t (i+1)) :
    Turn (n+1) (insertAt t i s) := by
  constructor
  · intro j hj k hk jk
    change j ≤ n+1 at hj
    change k ≤ n+1 at hk
    unfold insertAt
    split_ifs <;> first
        | exact ord.mono (show j ≤ n by omega) (show k ≤ n by omega) (by omega)
        | exact ord.mono (show j ≤ n by omega) (show k-1 ≤ n by omega) (by omega)
        | exact ord.mono (show j-1 ≤ n by omega) (show k-1 ≤ n by omega) (by omega)
        | exact (ord.mono (show j ≤ n by omega) hi.le (by omega)).trans l
        | exact r.trans (ord.mono hi (show k-1 ≤ n by omega) (by omega))
        | exact le_rfl
        | omega
  · rw [after hi, before (Nat.zero_le _), ord.last]

lemma longer (h : IsNorm ℝ N) (hi : i < n) (t : ℕ → ℝ) (s : ℝ) (X : ℝ → ℂ) :
    travel N n (X ∘ t) ≤ travel N (n+1) (X ∘ insertAt t i s) := by
  induction n, hi using Nat.le_induction with
  | base =>
    have same : travel N i (X ∘ t) = travel N i (X ∘ insertAt t i s) := by
      apply Finset.sum_congr rfl
      intro j hj
      have e := Finset.mem_range.mp hj
      simp only [Function.comp_apply,before e.le,before (show j+1 ≤ i from e)]
    unfold travel at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, same]
    simp only [Function.comp_apply, before le_rfl, middle,after i.lt_succ_self]
    linarith only [tri h (X (t i)) (X s) (X (t (i+1)))]
  | succ k hk ih =>
    unfold travel at *
    rw [Finset.sum_range_succ _ (k+1), Finset.sum_range_succ _ k]
    simp only [Function.comp_apply, after (show i < k from hk), after (show i < k+1 by omega)]
    exact add_le_add_left ih _

lemma insert (h : IsNorm ℝ N) (ord : Turn n t) (hx : N x = 1) :
    ∃ u, Turn (n+1) u ∧ x ∈ hull (n+1) (Shared.unit N ∘ u) ∧
      hull n (Shared.unit N ∘ t) ⊆ hull (n+1) (Shared.unit N ∘ u) ∧
      travel N n (Shared.unit N ∘ t) ≤ travel N (n+1) (Shared.unit N ∘ u) := by
  obtain ⟨s,⟨a,b⟩,ray⟩ := Angles.ray_after (t 0) (x := x)
    (by intro e; rw [e,h.zero] at hx; exact zero_ne_one hx)
  rw [← ord.last] at b
  obtain ⟨j,hj,l,r⟩ := bracket a b
  refine ⟨insertAt t j s, new_turn ord hj l r.le,?_,?_,longer h hj t s _⟩
  · have m := hull_mem (Shared.unit N ∘ insertAt t j s) (Nat.succ_le_succ hj.le)
    rw [Function.comp_apply,middle,unit_unique h ray hx] at m
    exact m
  · apply convexHull_min _ (hconv _ _)
    rintro _ ⟨k,hk,rfl⟩
    change k ≤ n at hk
    rcases le_or_gt k j with e|e
    · have m := hull_mem (Shared.unit N ∘ insertAt t j s) (show k ≤ n+1 by omega)
      rwa [Function.comp_apply,before e] at m
    · have m := hull_mem (Shared.unit N ∘ insertAt t j s) (Nat.succ_le_succ hk)
      rwa [Function.comp_apply,after e] at m

lemma between {C : Set ℂ} (cv : Convex ℝ C) {a b : ℂ}
    (l : a-b ∈ C) (r : a+b ∈ C) {u : ℝ} (hu : |u| ≤ 1) : a + u • b ∈ C := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have e : ((1-u)/2) • (a-b) + ((1+u)/2) • (a+b) = a + u • b := by module
  exact e ▸ cv l r (show 0 ≤ (1-u)/2 by linarith)
    (show 0 ≤ (1+u)/2 by linarith) (by linarith)

/-- Four points on two independent lines surround a neighborhood of 0. -/
lemma surrounds {C : Set ℂ} (cv : Convex ℝ C) {u v : ℂ} (d : det u v ≠ 0)
    (hu : u ∈ C) (hu' : -u ∈ C) (hv : v ∈ C) (hv' : -v ∈ C) : (0:ℂ) ∈ interior C := by
  have small (L : ℂ →ₗ[ℝ] ℝ) : ∀ᶠ z : ℂ in 𝓝 0, |2*L z| ≤ 1 := by
    have ct : Continuous (fun z => |2*L z|) :=
      (continuous_const.mul L.continuous_of_finiteDimensional).abs
    exact (ct.continuousAt.eventually_lt_const (show |2*L 0| < 1 by simp)).mono fun _ e => e.le
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [small (Angles.first u v), small (Angles.second u v)] with z l r
  have x := between (a := 0) (b := u) cv (by simpa) (by simpa) l
  have y := between (a := 0) (b := v) cv (by simpa) (by simpa) r
  rw [zero_add] at x y
  have h := cv x y (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  rw [smul_smul,smul_smul,← mul_assoc,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul,one_mul,Angles.basis d z] at h
  exact h

lemma anchors (h : IsNorm ℝ N) :
    ∃ u v, N u = 1 ∧ N v = 1 ∧ 0 < det u v := by
  exact ⟨_,_,unit_norm h 0,unit_norm h (π/2),Angles.pos ((unit_radial h).ray 0)
    ((unit_radial h).ray (π/2)) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩

/-- Step 3. Add two independent antipodal pairs in their correct places.
Each insertion preserves the old hull and does not decrease the length. -/
lemma enclose (h : IsNorm ℝ N) (ord : Turn n t) :
    ∃ m u, Polygon m u (Shared.unit N ∘ u) ∧ travel N n (Shared.unit N ∘ t) ≤
      travel N m (Shared.unit N ∘ u) := by
  obtain ⟨x,y,hx,hy,d⟩ := anchors h
  obtain ⟨t₁,o₁,m₁,_,e₁⟩ := insert h ord hx
  obtain ⟨t₂,o₂,m₂,s₂,e₂⟩ := insert h o₁ ((h.neg x).trans hx)
  obtain ⟨t₃,o₃,m₃,s₃,e₃⟩ := insert h o₂ hy
  obtain ⟨t₄,o₄,m₄,s₄,e₄⟩ := insert h o₃ ((h.neg y).trans hy)
  refine ⟨_,t₄,polygon h o₄ ?_, e₁.trans (e₂.trans (e₃.trans e₄))⟩
  exact surrounds (hconv _ _) d.ne' (s₄ (s₃ (s₂ m₁))) (s₄ (s₃ m₂)) (s₄ m₃) m₄

theorem upper (h : IsNorm ℝ N) (Q : Polygon n t p) (sub : ball N ⊆ hull n p)
    {L : ℝ} (mem : L ∈ lengths N) : L ≤ travel N n p := by
  obtain ⟨k,s,ord,rfl⟩ := mem
  obtain ⟨m,u,R,le⟩ := enclose h ord
  exact le.trans (Polygons.mono h R Q ((hull_in_ball h u m).trans sub))

lemma nonempty (_h : IsNorm ℝ N) : (lengths N).Nonempty := by
  let t (i : ℕ) := (i:ℝ)*(2*π)
  refine ⟨_,1,t,⟨?_,by simp [t]⟩,rfl⟩
  intro i _ j _ ij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ij) Real.two_pi_pos.le

/-- Step 4. The list may contain additional points along straight sides. -/
theorem polygon_ball (h : IsNorm ℝ N) (ord : Turn n t)
    (e : ball N = hull n (Shared.unit N ∘ t)) :
    circumference N = travel N n (Shared.unit N ∘ t) := by
  have q := polygon h ord (by rw [← e]; exact ball_interior h)
  have ub : ∀ L ∈ lengths N, L ≤ travel N n (Shared.unit N ∘ t) := fun _ => upper h q e.subset
  exact le_antisymm (csSup_le (nonempty h) ub)
    (le_csSup ⟨_,fun _ => upper h q e.subset⟩ ⟨n,t,ord,rfl⟩)

lemma of_ball {x : ℂ} (h : IsNorm ℝ N) (hx : x ∈ ball N) (bd : x ∉ interior (ball N)) : N x = 1 := by
  apply le_antisymm hx
  by_contra! strict
  have neigh : ∀ᶠ y in 𝓝 x, N y < 1 := (continuous_norm h).continuousAt.eventually_lt_const strict
  exact bd (mem_interior_iff_mem_nhds.mpr (neigh.mono fun _ hy => hy.le))

lemma agree (h : IsNorm ℝ N) {t : ℕ → ℝ} (ray : ∀ i ≤ n, Ray (t i) (p i))
    (units : ∀ i ≤ n, N (p i) = 1) :
    travel N n (Shared.unit N ∘ t) = travel N n p ∧
    hull n (Shared.unit N ∘ t) = hull n p := by
  have eq : EqOn (Shared.unit N ∘ t) p (Iic n) :=
    fun i hi => unit_unique h (ray i hi) (units i hi)
  refine ⟨?_,congrArg (convexHull ℝ) eq.image_eq⟩
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [eq (show i+1 ∈ Iic n from lt),eq (show i ∈ Iic n from lt.le)]

theorem perimeter (h : IsNorm ℝ N) (P : Polygon n t p) (e : ball N = hull n p) :
    circumference N = travel N n p := by
  have units (i : ℕ) (hi : i ≤ n) : N (p i) = 1 := by
    refine of_ball h ?_ ?_ <;> rw [e]
    · exact hull_mem p hi
    · exact P.boundary i hi
  obtain ⟨tr,hull_eq⟩ := agree h P.ray units
  exact (polygon_ball h P.toTurn (e.trans hull_eq.symm)).trans tr

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Lists
