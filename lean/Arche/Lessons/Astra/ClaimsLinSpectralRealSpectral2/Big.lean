import Mathlib.Analysis.InnerProductSpace.Spectrum

open Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Big

lemma basis {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (C : InnerProductSpace.Core ℝ V) (T : Module.End ℝ V)
    (h : ∀ x y, C.inner (T x) y = C.inner x (T y)) :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℝ V) (r : Fin d → ℝ),
      ∀ i, T (B i) = r i • B i := by
  let _ : NormedAddCommGroup V := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore C.toCore
  have hs : T.IsSymmetric := h
  exact ⟨_,(hs.eigenvectorBasis rfl).toBasis,hs.eigenvalues rfl,hs.apply_eigenvectorBasis rfl⟩

variable {n : ℕ} (a : Fin n → ℝ) (k : Fin n → Fin n → ℝ)
abbrev Room (n : ℕ) := Fin n → ℝ
def dot (x y : Room n) := ∑ i, a i * x i * y i

@[instance_reducible] def metricCore (ha : ∀ i, 0 < a i) : InnerProductSpace.Core ℝ (Room n) where
  inner := dot a
  conj_inner_symm := by
    intro x y
    simp [dot]
    apply sum_congr rfl
    intros
    ring
  re_inner_nonneg := by
    intro x
    change 0 ≤ dot a x x
    exact sum_nonneg fun i _ => by rw [mul_assoc,← sq]; exact mul_nonneg (ha i).le (sq_nonneg _)
  add_left := by intros; simp [dot,mul_add,add_mul,sum_add_distrib]
  smul_left := by
    intros
    simp [dot,mul_sum]
    apply sum_congr rfl
    intros
    ring
  definite := by
    intro x h
    have z := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i => a i * x i * x i)
      (fun i _ => by rw [mul_assoc,← sq]; exact mul_nonneg (ha i).le (sq_nonneg _))).mp h
    funext i
    simpa [(ha i).ne'] using z i (mem_univ i)

/-- The diagonal contribution is zero, so the sum may include all indices. -/
def M : Module.End ℝ (Room n) where
  toFun x i := x i + (1 / a i) * ∑ j, k i j * (x j - x i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,add_sub_add_comm,mul_add,sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intros
    ring

lemma symmetric (ha : ∀ i, 0 < a i) (hk : ∀ i j, i ≠ j → k i j = k j i) (x y : Room n) :
    dot a (M a k x) y = dot a x (M a k y) := by
  have swap : (∑ i, ∑ j, k i j * x j * y i) = ∑ i, ∑ j, k i j * x i * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; rfl
    rw [hk j i h]
  have step (v w : Room n) : dot a (M a k v) w = dot a v w +
      ((∑ i, ∑ j, k i j * v j * w i) - ∑ i, ∑ j, k i j * v i * w i) := by
    rw [dot,dot,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change a i * (v i + (1/a i) * ∑ j, k i j * (v j - v i)) * w i = _
    rw [mul_add,← mul_assoc (a i) (1/a i),mul_one_div_cancel (ha i).ne',one_mul,add_mul,sum_mul]
    congr 1
    simp [mul_sub,sub_mul,sum_sub_distrib]
  have comm (v w : Room n) : dot a v w = dot a w v := by
    exact sum_congr rfl fun i _ => by ring
  rw [comm x (M a k y),step,step,comm y x,swap]
  simp only [mul_right_comm (k _ _) (y _) (x _)]


def P : Module.End ℝ (Room n) where
  toFun x := ((∑ i, a i * x i) / ∑ i, a i) • (1 : Room n)
  map_add' x y := by simp [mul_add,sum_add_distrib,add_div,add_smul]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_smul]
    rw [← mul_div_assoc,mul_sum]
    simp [mul_left_comm]

lemma single [NeZero n] (ha : ∀ i, 0 < a i) (hk : ∀ i j, i ≠ j → k i j = k j i)
    (fixed : ∀ x, M a k x = x → ∃ c : ℝ, x = c • (1 : Room n))
    (small : ∀ r : ℝ, Module.End.HasEigenvalue (M a k) r → r ≠ 1 → -1 < r ∧ r < 1)
    (x : Room n) (hx : x ≠ 0) (r : ℝ) (h : M a k x = r • x) :
    Tendsto (fun m : ℕ => (M a k ^ m) x) atTop (𝓝 (P a x)) := by
  have pow (m : ℕ) : (M a k ^ m) x = r^m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]
  simp_rw [pow]
  by_cases e : r = 1
  · subst r
    rw [one_smul] at h
    obtain ⟨c,rfl⟩ := fixed x h
    have pos : 0 < ∑ i, a i := sum_pos (fun i _ => ha i) univ_nonempty
    have p : P a 1 = 1 := by
      change ((∑ i, a i * (1 : Room n) i) / ∑ i, a i) • (1 : Room n) = 1
      simp [pos.ne']
    simp only [one_pow,one_smul,map_smul,p]
    exact tendsto_const_nhds
  have ht : M a k 1 = 1 := by ext i; simp [M]
  have eq := symmetric a k ha hk x 1
  rw [h,ht] at eq
  have hsum : r * (∑ i, a i * x i) = ∑ i, a i * x i := by
    simpa [dot,mul_sum,mul_left_comm] using eq
  have z := (mul_eq_zero.mp (show (r-1) * (∑ i, a i * x i) = 0 by
    rw [sub_mul,one_mul,hsum,sub_self])).resolve_left (sub_ne_zero.mpr e)
  have p : P a x = 0 := by simp [P,z]
  have he : Module.End.HasEigenvalue (M a k) r :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h,hx⟩
  rw [p]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr (small r he e))).smul
    (tendsto_const_nhds (x := x))

theorem big_rooms [NeZero n] (ha : ∀ i, 0 < a i)
    (hk : ∀ i j, i ≠ j → k i j = k j i) :
    (∀ x y, dot a (M a k x) y = dot a x (M a k y)) ∧
    ((∀ x, M a k x = x → ∃ c : ℝ, x = c • (1 : Room n)) →
    (∀ r : ℝ, Module.End.HasEigenvalue (M a k) r → r ≠ 1 → -1 < r ∧ r < 1) →
    ∀ t, Tendsto (fun m : ℕ => (M a k ^ m) t) atTop
      (𝓝 (((∑ i, a i * t i) / ∑ i, a i) • (1 : Room n)))) := by
  refine ⟨symmetric a k ha hk, ?_⟩
  intro fixed small t
  obtain ⟨d,B,r,hr⟩ := basis (metricCore a ha) (M a k) (symmetric a k ha hk)
  change Tendsto (fun m : ℕ => (M a k ^ m) t) atTop (𝓝 (P a t))
  have lim := tendsto_finsetSum (f := fun i (m : ℕ) => (B.repr t i) • ((M a k ^ m) (B i)))
    (a := fun i => (B.repr t i) • P a (B i)) univ fun i _ =>
      (single a k ha hk fixed small (B i) (B.ne_zero i) (r i) (hr i)).const_smul (B.repr t i)
  simp_rw [← map_smul,← map_sum,B.sum_repr] at lim
  exact lim

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Big
