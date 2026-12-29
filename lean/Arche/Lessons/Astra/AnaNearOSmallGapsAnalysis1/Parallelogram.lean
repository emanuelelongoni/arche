import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Four

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Parallelogram
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Angles Four

variable {N : ℂ → ℝ} {a b x y : ℂ}

/-- Four corners with independent diagonals sharing their midpoint.
The midpoint is not assumed to be the origin. -/
def IsParallelogram (C : Set ℂ) : Prop :=
  ∃ a b c d : ℂ, a+c = b+d ∧ det (a-c) (b-d) ≠ 0 ∧ C = convexHull ℝ {a,b,c,d}

lemma centre (h : IsNorm ℝ N) {s : ℂ} (mirror : ∀ z ∈ ball N, s-z ∈ ball N) : s = 0 := by
  by_contra e
  have p := h.pos e
  have q := inv_pos.mpr p
  have neg : -((N s)⁻¹ • s) ∈ ball N := by
    change N _ ≤ 1
    rw [h.neg,homogeneous h q.le,inv_mul_cancel₀ p.ne']
  have m : N (s - -((N s)⁻¹ • s)) ≤ 1 := mirror _ neg
  rw [sub_neg_eq_add,show s + (N s)⁻¹ • s = (1 + (N s)⁻¹) • s by rw [add_smul,one_smul],
    homogeneous h (by positivity), add_mul,one_mul,inv_mul_cancel₀ p.ne'] at m
  linarith

lemma centred (h : IsNorm ℝ N) (P : IsParallelogram (ball N)) :
    ∃ a b, det a b ≠ 0 ∧ ball N = diamond a b := by
  obtain ⟨a,b,c,d,s,ind,e⟩ := P
  have cv : Convex ℝ {z | a+c-z ∈ ball N} := by
    intro x hx y hy r t hr ht rt
    change a+c-(r • x+t • y) ∈ ball N
    rw [show a+c-(r • x+t • y) = r • (a+c-x) + t • (a+c-y) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,rt,one_smul]]
    exact ball_convex h hx hy hr ht rt
  have ctr : a+c = 0 := by
    apply centre h
    change ball N ⊆ {z | a+c-z ∈ ball N}
    conv_lhs => rw [e]
    refine convexHull_min ?_ cv
    intro z hz
    change a+c-z ∈ ball N
    rw [e]
    apply subset_convexHull ℝ
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · simp
    · rw [s]; simp
    · simp
    · rw [s]; simp
  have hc : c = -a := by rw [eq_neg_iff_add_eq_zero, add_comm, ctr]
  have hd : d = -b := by rw [eq_neg_iff_add_eq_zero, add_comm, ← s, ctr]
  subst c d
  refine ⟨a,b,?_,e⟩
  rw [sub_neg_eq_add,sub_neg_eq_add,← two_smul ℝ a,← two_smul ℝ b,det_left,det_right] at ind
  exact fun z => ind (by rw [z,mul_zero,mul_zero])

/-- The midpoint of a supported side has norm one. -/
lemma double (h : IsNorm ℝ N) (hx : x ∈ ball N) (hy : y ∈ ball N)
    (L : ℂ →ₗ[ℝ] ℝ) (le : ∀ z ∈ ball N, |L z| ≤ 1) (ex : L x = 1) (ey : L y = 1) :
    N (x+y) = 2 := by
  have mid : (1/2:ℝ) • (x+y) ∈ ball N := by
    rw [smul_add]
    exact ball_convex h hx hy (by norm_num) (by norm_num) (by norm_num)
  have bd := (support_both L le (x := (1/2:ℝ) • (x+y)) (by
    rw [map_smul,map_add,ex,ey,smul_eq_mul]; norm_num)).1
  have one := Lists.of_ball h mid bd
  rw [homogeneous h (by norm_num : (0:ℝ) ≤ 1/2)] at one
  linarith

lemma oriented (h : IsNorm ℝ N) (d : 0 < det a b) (e : ball N = diamond a b) :
    circumference N = 8 := by
  obtain ⟨t,P⟩ := around d
  rw [Lists.perimeter h P (by rw [hull_quad,e]),Four.perimeter h]
  obtain ⟨aa,ab,ba,bb⟩ := values d.ne'
  have ha : a ∈ ball N := by rw [e]; apply subset_convexHull ℝ; simp
  have hb : b ∈ ball N := by rw [e]; apply subset_convexHull ℝ; simp
  have hn : -a ∈ ball N := by rw [e]; apply subset_convexHull ℝ; simp
  have plus := double h ha hb (first a b + second a b) (by
      rw [e]; apply Four.bound <;> simp [aa,ab,ba,bb])
    (by simp [aa,ba]) (by simp [ab,bb])
  have minus := double h hb hn (second a b - first a b) (by
      rw [e]; apply Four.bound <;> simp [aa,ab,ba,bb])
    (by simp [ab,bb]) (by simp [aa,ba])
  rw [sub_eq_add_neg,minus,plus]
  norm_num

theorem eight (h : IsNorm ℝ N) (P : IsParallelogram (ball N)) : circumference N = 8 := by
  obtain ⟨a,b,d,e⟩ := centred h P
  rcases d.lt_or_gt with lo | hi
  · exact oriented (a := b) (b := a) h (by rw [swap]; linarith) (by rw [swap_diamond,e])
  · exact oriented h hi e

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Parallelogram
