import Mathlib
namespace Arche.Lessons.NoncommutativeRings.FalseWeyl

open Polynomial
noncomputable section
variable (K : Type*) [Field K]
abbrev q : Module.End K K[X] := LinearMap.mul K K[X] X
abbrev A := Algebra.adjoin K ({derivative, q K} : Set (Module.End K K[X]))

lemma power (n : ℕ) (f : K[X]) : (q K ^ n) f = X^n * f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
    rfl

/-- ring.noncomm.false-weyl.witness: multiplication by X^ℓ generates a proper ideal. -/
theorem counterexample (ℓ : ℕ) [CharP K ℓ] (h : 0 < ℓ) : ¬ IsSimpleRing (A K) := by
  have hp : Commute (q K ^ ℓ) derivative := by
    change (q K ^ ℓ)*derivative = derivative*(q K ^ ℓ)
    apply LinearMap.ext
    intro f
    simp [mul_apply_eq_comp, power, derivative_mul, derivative_X_pow]
  have hq := (Commute.refl (q K)).pow_left ℓ
  let z : A K := ⟨q K ^ ℓ, (A K).pow_mem (Algebra.subset_adjoin (by simp)) ℓ⟩
  have central (a : A K) : z*a = a*z := by
    apply Subtype.ext
    change Commute (q K ^ ℓ) a.val
    obtain ⟨a,ha⟩ := a
    change Commute (q K ^ ℓ) a
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    | algebraMap r => exact (Algebra.commutes r _).symm
    | add _ _ _ _ u v => exact u.add_right v
    | mul _ _ _ _ u v => exact u.mul_right v
  let I : Ideal (A K) := Ideal.span {z}
  have two : I.IsTwoSided := by
    constructor
    intro a b ha
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr ⟨r*b, by rw [mul_assoc, ← central, mul_assoc]⟩
  have nz : I ≠ ⊥ := by
    intro e
    have hz : z ∈ I := Ideal.subset_span (by simp)
    rw [e, Submodule.mem_bot] at hz
    have bad : (q K ^ ℓ) 1 = 0 := congrArg (fun a : A K => a.val 1) hz
    simp [power] at bad
  have proper : I ≠ ⊤ := by
    intro e
    have ho : (1 : A K) ∈ I := by rw [e]; trivial
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ho
    rw [← central] at hr
    have bad : (q K ^ ℓ) (r.val 1) = 1 := congrArg (fun a : A K => a.val 1) hr
    rw [power] at bad
    have := congrArg (Polynomial.eval (0 : K)) bad
    simp [zero_pow h.ne'] at this
  intro hs
  exact proper (((isSimpleRing_iff_isTwoSided_imp.mp hs).2 I two).resolve_left nz)
-- Coefficients in the monomial basis 1, X, ..., X^(ℓ-1) modulo X^ℓ.
def deriv (ℓ : ℕ) : Module.End K (Fin ℓ → K) where
  toFun v i := if h : i.val + 1 < ℓ then (↑(i.val + 1) : K) * v ⟨_,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val + 1 < ℓ <;> simp [h,mul_add]
  map_smul' t v := by
    funext i
    by_cases h : i.val + 1 < ℓ <;> simp [h,mul_left_comm]

def shift (ℓ : ℕ) : Module.End K (Fin ℓ → K) where
  toFun v i := if i.val = 0 then 0 else v ⟨i.val-1,by omega⟩
  map_add' v w := by
    funext i
    by_cases h : i.val = 0 <;> simp [h]
  map_smul' t v := by
    funext i
    by_cases h : i.val = 0 <;> simp [h]

/-- ring.noncomm.false-weyl.witness: the truncated polynomial matrices. -/
theorem matrices (ℓ : ℕ) [CharP K ℓ] :
    ∃ p q : Matrix (Fin ℓ) (Fin ℓ) K, p*q-q*p = 1 := by
  let p := deriv K ℓ
  let t := shift K ℓ
  have rel : p*t-t*p = 1 := by
    apply LinearMap.ext
    intro v
    funext i
    have pt : p (t v) i = (↑(i.val+1) : K)*v i := by
      by_cases h : i.val+1 < ℓ
      · simp [p,t,deriv,shift,h]
      · have e : (↑(i.val+1) : K) = 0 := by
          rw [show i.val+1 = ℓ by omega,CharP.cast_eq_zero K ℓ]
        simp only [p,deriv,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right h,e,zero_mul]
    have tp : t (p v) i = (i.val:K)*v i := by
      by_cases h : i.val = 0
      · simp [t,shift,h]
      · have e : i.val-1+1 = i.val := by omega
        simp [p,t,deriv,shift,h,e,i.isLt]
        left
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (Nat.cast : ℕ → K) e
    change p (t v) i - t (p v) i = v i
    rw [pt,tp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
  let F : Module.End K (Fin ℓ → K) ≃ₐ[K] Matrix (Fin ℓ) (Fin ℓ) K :=
    LinearMap.toMatrixAlgEquiv'
  exact ⟨F p,F t,by rw [← map_mul,← map_mul,← map_sub,rel,map_one]⟩

/-- ring.noncomm.false-weyl.witness: the trace obstruction in characteristic zero. -/
theorem impossible [CharZero K] (n : ℕ) (hn : 0 < n) (p t : Matrix (Fin n) (Fin n) K) :
    p*t-t*p ≠ 1 := by
  intro e
  have h := congrArg Matrix.trace e
  rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self,Matrix.trace_one,Fintype.card_fin] at h
  exact (Nat.cast_ne_zero.mpr hn.ne') h.symm

end
end Arche.Lessons.NoncommutativeRings.FalseWeyl
