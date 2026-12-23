import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.LowerBound
open Arche.Lessons.Optimisation.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {G : E → E} {L m : ℝ}

open Finset
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def pad (x : V n) (i : ℕ) : ℝ := if h : i < n then x ⟨i,h⟩ else 0
def node (x : V n) : ℕ → ℝ
  | 0 => 0
  | i+1 => pad x i

def B (n : ℕ) : V n →L[ℝ] V (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i : Fin (n+1) => pad x i - node x i
    map_add' := by
      intro x y
      ext ⟨i,hi⟩
      cases i <;> simp [node,pad] <;> split_ifs <;> (try simp_all) <;> ring
    map_smul' := by
      intro c x
      ext ⟨i,hi⟩
      cases i <;> simp [node,pad] <;> split_ifs <;> (try simp_all); ring }

lemma edge (x : V n) (i : Fin (n+1)) : B n x i = pad x i - node x i := rfl

lemma size (x : V n) : ‖x‖^2 = ∑ i ∈ range n, (pad x i)^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun i => (pad x i)^2)]
  simp [pad,Real.norm_eq_abs]

lemma energy (x : V n) : ‖B n x‖ ≤ 2*‖x‖ := by
  have a : ∑ i : Fin (n+1), (pad x i)^2 = ‖x‖^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (pad x i)^2), sum_range_succ, size]
    simp [pad]
  have b : ∑ i : Fin (n+1), (node x i)^2 = ‖x‖^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (node x i)^2), sum_range_succ', size]
    simp [node]
  have sq : ‖B n x‖^2 ≤ ∑ i : Fin (n+1), (2*(pad x i)^2+2*(node x i)^2) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro i _
    rw [edge,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (pad x i + node x i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, a,b] at sq
  nlinarith [norm_nonneg x]

def R (x : V n) := B n x - EuclideanSpace.single 0 (1 : ℝ)
def q (L : ℝ) (x : V n) := L/8*(‖R x‖^2-1)
def grad (L : ℝ) (x : V n) := (L/4) • (B n).adjoint (R x)

lemma regular (L : ℝ) : COne (q L : V n → ℝ) (grad L) := by
  constructor
  · intro x
    have d : HasFDerivAt R (B n) x := (B n).hasFDerivAt.sub_const _
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (d.norm_sq.sub_const 1).const_mul (L/8) using 1
    · rfl
    ext v
    simp [grad,ContinuousLinearMap.adjoint_inner_left]
    ring
  · unfold grad R
    fun_prop

lemma smoothQ (hl : 0 < L) : Smooth (grad L : V n → V n) L := by
  refine ⟨hl,fun x y => ?_⟩
  let A : Module.End ℝ (V n) := (B n).adjoint.toLinearMap.comp (B n).toLinearMap
  have act (u : V n) : A u = (B n).adjoint (B n u) := rfl
  have sym : A.IsSymmetric := by
    intro u v
    rw [act,act,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  let d := Module.finrank ℝ (V n)
  let e := sym.eigenvectorBasis (n := d) rfl
  let lam := sym.eigenvalues (n := d) rfl
  have spec (i : Fin d) : 0 ≤ lam i ∧ lam i ≤ 4 := by
    have eq : ⟪A (e i),e i⟫ = ‖B n (e i)‖^2 := by
      rw [act,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
    have ei : A (e i) = lam i • e i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using sym.apply_eigenvectorBasis (n := d) rfl i
    have unit : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
    rw [ei,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at eq
    rw [eq]
    exact ⟨sq_nonneg _,by nlinarith [energy (e i),norm_nonneg (B n (e i))]⟩
  have est (v : V n) : ‖A v‖ ≤ 4*‖v‖ := by
    have sq : ‖A v‖^2 ≤ 4^2*‖v‖^2 := by
      rw [← e.repr.norm_map (A v),← e.repr.norm_map v, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq,mul_sum]
      apply sum_le_sum
      intro i _
      have eq : e.repr (A v) i = lam i * e.repr v i :=
        by simpa only [RCLike.ofReal_real_eq_id,id_eq] using
          sym.eigenvectorBasis_apply_self_apply (n := d) rfl v i
      rw [eq,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spec i).1 (spec i).2 _) (sq_nonneg _)
    nlinarith [norm_nonneg v]
  unfold grad R
  rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, ← map_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← act]
  linarith [mul_le_mul_of_nonneg_left (est (x-y)) hl.le]

lemma convexQ (hl : 0 < L) : Conv (q L : V n → ℝ) := by
  apply (tangent (linesOf (regular L))).mpr
  intro x y
  unfold grad q
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    show B n (y-x) = R y - R x by simp [R],inner_sub_right,real_inner_self_eq_norm_sq]
  have p := sq_nonneg ‖R y - R x‖
  rw [norm_sub_sq_real,real_inner_comm] at p
  linarith [mul_nonneg hl.le p]

def short (x : V n) (j : ℕ) := ∀ i : Fin n, j ≤ i.val → x i = 0

def ramp (n r : ℕ) : V n :=
  WithLp.toLp 2 fun i : Fin n => if i.val < r then 1-((i.val : ℝ)+1)/(r+1 : ℝ) else 0

lemma residual (r : ℕ) (hr : r ≤ n) (i : Fin (n+1)) :
    R (ramp n r) i = if i.val ≤ r then -1/((r : ℝ)+1) else 0 := by
  obtain ⟨i,hi⟩ := i
  simp only [R,PiLp.sub_apply,edge]
  cases i with
  | zero =>
    simp [pad,node,ramp,EuclideanSpace.single]
    split_ifs <;> first | omega | (have : r = 0 := (by omega); simp [this]) | ring
  | succ j =>
    have ne : (⟨j+1,hi⟩ : Fin (n+1)) ≠ 0 := by simp [Fin.ext_iff]
    simp [pad,node,ramp,EuclideanSpace.single,ne,show j < n by omega]
    split_ifs <;> first | omega | ring1 | (have : r = j+1 := (by omega); subst r; push_cast; field_simp; ring)



lemma component (x : V n) (i : Fin n) :
    grad L x i = L/4 * (R x i.castSucc - R x i.succ) := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have a (j : Fin n) : pad e j.castSucc = if j=i then 1 else 0 := by
    simp [pad,e,EuclideanSpace.single]
  have b (j : Fin n) : node e j.succ = if j=i then 1 else 0 := a j
  have c : pad e (Fin.last n) = 0 := by simp [pad]
  have p := ContinuousLinearMap.adjoint_inner_left (B n) e (R x)
  rw [PiLp.inner_apply (R x)] at p
  simp only [edge,Real.inner_apply,mul_sub,sum_sub_distrib] at p
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => R x j * node e j),c] at p
  simp only [a,b] at p
  simp [show node e 0 = 0 from rfl, e, EuclideanSpace.inner_single_right] at p
  simp [grad,p]

lemma restrictedStationary (L : ℝ) (r : ℕ) (hr : r ≤ n) (x : V n) (hx : short x r) :
    ⟪grad L (ramp n r),x-ramp n r⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro i _
  by_cases hi : i.val < r
  · simp [component,residual r hr, hi.le, show i.val+1 ≤ r from hi]
  · simp [hx i (le_of_not_gt hi),ramp,hi]

lemma restricted (hl : 0 < L) (r : ℕ) (hr : r ≤ n) (x : V n) (hx : short x r) :
    q L (ramp n r) ≤ q L x := by
  have z := restrictedStationary L r hr x hx
  simpa [z] using support (regular L) (convexQ hl) (ramp n r) x

lemma value (r : ℕ) (hr : r ≤ n) :
    q L (ramp n r) = -L/8*(1-1/((r : ℝ)+1)) := by
  have st := restrictedStationary 4 r hr (0 : V n) (by simp [short])
  rw [zero_sub,inner_neg_right,neg_eq_zero,grad,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left] at st
  norm_num at st
  have e : ‖R (ramp n r)‖^2 = 1/((r : ℝ)+1) := by
    rw [← real_inner_self_eq_norm_sq]
    conv => lhs; rhs; unfold R
    rw [inner_sub_right,st,EuclideanSpace.inner_single_right,residual r hr]
    simp [neg_div]
  rw [q,e]
  ring

lemma propagate {j : ℕ} {x : V n} (hx : short x j) : short (grad L x) (j+1) := by
  have z (i : Fin (n+1)) (hi : j+1 ≤ i.val) : R x i = 0 := by
    have ne : i ≠ 0 := by rintro rfl; simp at hi
    rw [R,PiLp.sub_apply,edge]
    have p (s : ℕ) (hs : j ≤ s) : pad x s = 0 := by
      unfold pad
      split
      · exact hx _ hs
      · rfl
    have u : node x i = 0 := by
      cases h : i.val with
      | zero => omega
      | succ k => exact p k (by omega)
    simp [p _ (by omega : j ≤ i.val),u,EuclideanSpace.single,ne]
  intro i hi
  rw [component,z _ hi,z _ (by simp; omega),sub_self,mul_zero]

lemma hidden (x : ℕ → V n) (start : x 0 = 0)
    (step : ∀ j, x j ∈ Submodule.span ℝ ((fun i => grad L (x i)) '' Set.Iio j))
    (j : ℕ) : short (x j) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j = 0
    · simp [hj,start,short]
    refine Submodule.span_induction (p := fun v _ => short v j) ?_ ?_ ?_ ?_ (step j)
    · rintro _ ⟨i,hi,rfl⟩ s hs
      exact propagate (L := L) (ih i hi) s (le_trans (show i+1 ≤ j from hi) hs)
    · simp [short]
    · intro u v _ _ hu hv s hs
      simp [hu s hs,hv s hs]
    · intro c v _ hv s hs
      simp [hv s hs]


lemma radius (n : ℕ) : ‖ramp n n‖^2 ≤ ((n : ℝ)+1)/3 := by
  have squares (s : ℕ) : ∑ i ∈ range s, ((i : ℝ)+1)^2 =
      (s : ℝ)*(s+1)*(2*s+1)/6 := by
    induction s with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih]; push_cast; ring
  have eq : ‖ramp n n‖^2 = (∑ i ∈ range n, ((i : ℝ)+1)^2)/((n : ℝ)+1)^2 := by
    rw [size,← sum_range_reflect (fun i => ((i : ℝ)+1)^2), Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    have u := mem_range.mp hi
    simp [pad,ramp,u]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [eq,squares,div_le_iff₀ (by positivity)]
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith [sq_nonneg (n : ℝ)]

/-- ana.optimisation.lower-bound.proof, the chain with n = 2k+1. -/
theorem chain (k : ℕ) (hk : 1 ≤ k) (hl : 0 < L) :
    ∃ (f : V (2*k+1) → ℝ) (G : V (2*k+1) → V (2*k+1)) (a : V (2*k+1)),
    COne f G ∧ Conv f ∧ Smooth G L ∧ (∀ y, f a ≤ f y) ∧
    ∀ x : ℕ → V (2*k+1), x 0 = 0 →
      (∀ j, x j ∈ Submodule.span ℝ ((fun i => G (x i)) '' Set.Iio j)) →
      3*L*‖x 0-a‖^2/(32*((k : ℝ)+1)^2) ≤ f (x k)-f a := by
  let n := 2*k+1
  refine ⟨q L,grad L,ramp n n,regular L,convexQ hl,smoothQ hl,?_,?_⟩
  · intro y
    exact restricted hl n le_rfl y (by intro i hi; exact (i.isLt.not_ge hi).elim)
  intro x start step
  have kn : k ≤ n := by unfold n; omega
  have b := restricted hl k kn (x k) (hidden x start step k)
  rw [value k kn] at b
  rw [start,zero_sub,norm_neg,value n le_rfl]
  apply le_trans _ (sub_le_sub b (le_refl _))
  have rad := radius n
  unfold n at *
  push_cast at *
  calc
    _ ≤ 3*L*((2*(k : ℝ)+1+1)/3)/(32*((k : ℝ)+1)^2) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rad (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end
end Arche.Lessons.Optimisation.LowerBound
