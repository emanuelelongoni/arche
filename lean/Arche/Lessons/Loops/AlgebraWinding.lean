import Mathlib
import Arche.Lessons.Loops.Degree
noncomputable section
namespace Arche.Lessons.Loops.AlgebraWinding
open Degree Lifting Finset
open scoped unitInterval

def lower (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∑ i ∈ range n, a i * z^i
@[fun_prop] lemma cl (a n) : Continuous (lower a n) := by unfold lower; fun_prop

lemma estimate (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (R : ℝ) (hr : 1 ≤ R)
    (big : ∑ i ∈ range n, ‖a i‖ < R) (z : Circle) :
    ‖lower a n (R * (z:ℂ))‖ < ‖((R:ℂ) * z)^n‖ := by
  have p : 0 < R := by linarith
  have e : ‖(R:ℂ) * z‖ = R := by simp [abs_of_pos p]
  rw [norm_pow,e]
  calc
    _ ≤ ∑ i ∈ range n, ‖a i * ((R:ℂ)*z)^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, ‖a i‖ * R^(n-1) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow,e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by have := mem_range.mp hi; omega))
        (norm_nonneg _)
    _ = (∑ i ∈ range n, ‖a i‖) * R^(n-1) := (sum_mul ..).symm
    _ < R * R^(n-1) := mul_lt_mul_of_pos_right big (by positivity)
    _ = R^n := by rw [← pow_succ', Nat.sub_add_cancel hn]

def normal (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), Metric.mem_sphere.mpr (by
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)])⟩
lemma cn {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous (fun x => normal (f x) (h x)) := by
  unfold normal
  exact Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h x)))) _

lemma monicRoot (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ z, z^n + lower a n z = 0 := by
  let R := (∑ i ∈ range n, ‖a i‖) + 1
  have hr : 1 ≤ R := le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
  have rp : 0 < R := by linarith
  let w := fun z : Circle => (R:ℂ) * z
  let H := fun p : I × Circle => w p.2 ^ n + (p.1.val:ℂ) * lower a n (w p.2)
  have nz (p) : H p ≠ 0 := by
    have lt := estimate a n hn R hr (lt_add_one _) p.2
    have t : ‖(p.1.val:ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg p.1.property.1] using p.1.property.2
    intro eq
    have E := congrArg norm (eq_neg_of_add_eq_zero_left eq)
    rw [norm_neg,norm_mul] at E
    exact (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t) lt).ne E.symm
  let F : C(Circle,Circle) := ⟨fun z => z^n,by fun_prop⟩
  let G : C(Circle,Circle) := ⟨fun z => normal (H (1,z)) (nz _),cn (f := fun z => H (1,z))
    (by unfold H w; fun_prop) _⟩
  have hom : F.Homotopic G := by
    refine ⟨{ toFun := fun p => normal (H p) (nz p)
              continuous_toFun := cn (by unfold H w; fun_prop) nz
              map_zero_left := ?_
              map_one_left := fun _ => rfl }⟩
    intro z
    apply Subtype.ext
    change H (0,z) / (‖H (0,z)‖:ℂ) = ((z^n : Circle):ℂ)
    simp [H,w,mul_pow,norm_pow,abs_of_pos rp]
    field_simp
    exact div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr rp.ne'))
  have en (m : ℕ) (s : I) : e (m*s.val) = lap s ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,eadd,ih,pow_succ]; rfl
  have num := compute F (a := fun s => n*s.val) (by fun_prop) (en n)
  have deg := invariant F G hom
  by_contra! h
  let P := fun x : Disc => ((R:ℂ)*x.val)^n + lower a n ((R:ℂ)*x.val)
  have ne (x) : P x ≠ 0 := h _
  have ext : Extends G := by
    refine ⟨⟨fun x => normal (P x) (ne x),cn (by unfold P; fun_prop) ne⟩,fun z => ?_⟩
    apply Subtype.ext
    change P (boundary z) / (‖P (boundary z)‖:ℂ) = H (1,z) / (‖H (1,z)‖:ℂ)
    simp [P,boundary,H,w]
  rw [deg,(extension_iff G).mp ext] at num
  simp [hn.ne'] at num

/-- ana.complex.fundamental-algebra.proof-by-winding -/
theorem root (c : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (hc : c n ≠ 0) :
    ∃ z : ℂ, ∑ i ∈ range (n+1), c i * z^i = 0 := by
  obtain ⟨z,h⟩ := monicRoot (fun i => c i / c n) n hn
  refine ⟨z,?_⟩
  rw [sum_range_succ,add_comm]
  unfold lower at h
  have E := congrArg (fun t => c n * t) h
  simp only [mul_add,mul_sum,← mul_assoc,mul_div_cancel₀ _ hc,mul_zero] at E
  exact E
end Arche.Lessons.Loops.AlgebraWinding

