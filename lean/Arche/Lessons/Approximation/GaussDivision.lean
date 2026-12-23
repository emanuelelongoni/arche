import Mathlib

open Polynomial Finset Lagrange MeasureTheory
noncomputable section
namespace Arche.Lessons.Approximation.GaussDivision

variable {n : ℕ} (μ : Measure ℝ) [NullSingletonClass μ] [NeZero μ]
  (mom : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) μ)

omit [NullSingletonClass μ] [NeZero μ] in
include mom in
lemma finiteMoment (p : ℝ[X]) : Integrable (fun t => p.eval t) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial k a => simpa [← C_mul_X_pow_eq_monomial] using (mom k).const_mul a

def I (mom : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t, p.eval t ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (finiteMoment μ mom p) (finiteMoment μ mom q)
  map_smul' a p := by simp [integral_const_mul]

lemma positive {p : ℝ[X]} (hp : p ≠ 0) : 0 < I μ mom (p * p) := by
  apply (integral_pos_iff_support_of_nonneg _ (finiteMoment μ mom (p*p))).2
  · have hs : Function.support (fun t => (p*p).eval t) = {t | p.IsRoot t}ᶜ := by
      ext t
      simp [Function.support, Polynomial.IsRoot]
    rw [hs, measure_of_measure_compl_eq_zero (by rw [compl_compl]; exact (finite_setOfPred_isRoot hp).measure_zero μ)]
    exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  · intro t
    simp [mul_self_nonneg]

def Exact (F : ℝ[X] →ₗ[ℝ] ℝ) (x w : Fin n → ℝ) :=
  ∀ f : ℝ[X], f.natDegree < 2*n → F f = ∑ i, w i * f.eval (x i)

variable (hn : 0 < n) (x : Fin n → ℝ) (hx : Function.Injective x)
  (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n)
  (hz : ∀ i, p.eval (x i) = 0)
  (ho : ∀ q : ℝ[X], q.natDegree < n → I μ mom (p*q) = 0)

local notation "B" => Lagrange.basis univ x

include hx in
lemma delta (i j : Fin n) : (B i).eval (x j) = if j = i then 1 else 0 := by
  split
  · subst j
    exact eval_basis_self hx.injOn (mem_univ i)
  · exact eval_basis_of_ne (Ne.symm (by assumption)) (mem_univ j)

include hx hn in
lemma small (i : Fin n) : (B i).natDegree < n := by
  rw [natDegree_basis hx.injOn (mem_univ i), card_univ, Fintype.card_fin]
  omega

include hn hp hd ho in
lemma uniqueNodes (y v : Fin n → ℝ) (he : Exact (I μ mom) y v) :
    nodal univ y = p := by
  let a := nodal univ y
  have da : a.natDegree = n := by simp [a, natDegree_nodal]
  have oa (g : ℝ[X]) (hg : g.natDegree < n) : I μ mom (a*g) = 0 := by
    rw [he _ (natDegree_mul_le.trans_lt (by omega))]
    simp [a, eval_nodal_at_node]
  have d : (a-p).natDegree < n :=
    IsMonicOfDegree.natDegree_sub_lt hn.ne' ⟨da, nodal_monic⟩ ⟨hd,hp⟩
  by_contra h
  have hpos := positive μ mom (sub_ne_zero.mpr (show a ≠ p from h))
  rw [sub_mul, map_sub, oa _ d, ho _ d] at hpos
  linarith

lemma obstruction (y : Fin n → ℝ) :
    ∃ f : ℝ[X], f.natDegree = 2*n ∧ ∀ v : Fin n → ℝ,
      I μ mom f ≠ ∑ i, v i * f.eval (y i) := by
  let a := nodal univ y
  have ha : a ≠ 0 := nodal_ne_zero
  refine ⟨a*a, ?_, fun v => ?_⟩
  · simp [natDegree_mul ha ha, a, natDegree_nodal, two_mul]
  · simpa [a, eval_nodal_at_node] using (positive μ mom ha).ne'

omit [NullSingletonClass μ] [NeZero μ] in
include hn hx hp hd hz ho in
lemma division : Exact (I μ mom) x (fun i => I μ mom (B i)) := by
  intro f hf
  let r := f %ₘ p
  let q := f /ₘ p
  have dq : q.natDegree < n := by unfold q; rw [ natDegree_divByMonic f hp]; omega
  have dr : r.natDegree < n := by
    have h := natDegree_modByMonic_lt f hp (by intro e; simp [e] at hd; omega)
    exact h.trans_eq hd
  have split : r + p*q = f := modByMonic_add_div f p
  have hI : I μ mom f = I μ mom r := by rw [← split, map_add, ho q dq, add_zero]
  have values (i) : r.eval (x i) = f.eval (x i) := by rw [← split]; simp [hz]
  have interp := Lagrange.eq_interpolate (s := univ) (f := r) hx.injOn
    (by simpa using degree_le_natDegree.trans_lt (Nat.cast_lt.mpr dr : (r.natDegree : WithBot ℕ) < n))
  rw [hI, interp, interpolate_apply, map_sum]
  apply sum_congr rfl
  intro i _
  rw [values, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

include hn hx hp hd hz ho in
/-- ana.approx.gauss-quadrature.proof-by-division -/
theorem gauss :
    ∃ w : Fin n → ℝ, Exact (I μ mom) x w ∧ (∀ i, 0 < w i) ∧
      (∀ y v, Exact (I μ mom) y v → ∃ σ : Equiv.Perm (Fin n),
        (∀ i, y i = x (σ i)) ∧ ∀ i, v i = w (σ i)) ∧
      ∀ y : Fin n → ℝ, ∃ f : ℝ[X], f.natDegree = 2*n ∧ ∀ v : Fin n → ℝ,
        I μ mom f ≠ ∑ i, v i * f.eval (y i) := by
  let w := fun i => I μ mom (B i)
  have he : Exact (I μ mom) x w := division μ mom hn x hx p hp hd hz ho
  refine ⟨w, he, ?_, ?_, obstruction μ mom⟩
  · intro i
    have d := small hn x hx i
    have h := positive μ mom (basis_ne_zero hx.injOn (mem_univ i))
    rw [he _ (natDegree_mul_le.trans_lt (by omega))] at h
    simpa [delta x hx] using h
  · intro y v hv
    have hnode := uniqueNodes μ mom hn p hp hd ho y v hv
    have hit (i) : ∃ j, y j = x i := by
      have h := hz i
      rw [← hnode, eval_nodal, prod_eq_zero_iff] at h
      obtain ⟨j, _, hj⟩ := h
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
    choose τ hτ using hit
    have inj : Function.Injective τ := fun i j e => hx (by rw [← hτ, ← hτ j, e])
    let e := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp inj)
    refine ⟨e.symm, ?_, ?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact hτ j
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      change v (e j) = I μ mom (B j)
      rw [hv _ (small hn x hx j |>.trans_le (by omega)), ← Equiv.sum_comp e]
      have h (k) : y (e k) = x k := hτ k
      simp [h, delta x hx]

end Arche.Lessons.Approximation.GaussDivision
