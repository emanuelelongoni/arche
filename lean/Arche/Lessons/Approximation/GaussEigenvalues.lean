import Mathlib

open Polynomial Finset Lagrange MeasureTheory
noncomputable section
namespace Arche.Lessons.Approximation.GaussEigenvalues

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


include hx hp hd hz in
lemma characteristic : nodal univ x = p := by
  apply eq_of_degree_le_of_eval_index_eq univ hx.injOn
  · simp [degree_nodal]
  · simp [degree_nodal, degree_eq_natDegree hp.ne_zero, hd]
  · exact nodal_monic.leadingCoeff.trans hp.leadingCoeff.symm
  · intro i hi
    rw [eval_nodal_at_node hi, hz]

-- The weak eigenvector equation for compressed multiplication.
omit [NullSingletonClass μ] [NeZero μ] in
include hx hp hd hz ho in
lemma eigen (i : Fin n) (q : ℝ[X]) (dq : q.natDegree < n) :
    I μ mom (B i * (X*q)) = x i * I μ mom (B i * q) := by
  have factor : (X - C (x i)) * B i = C (nodalWeight univ x i) * p := by
    rw [basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),
      ← nodal_erase_eq_nodal_div (mem_univ i), mul_left_comm,
      ← nodal_eq_mul_nodal_erase (mem_univ i), characteristic x hx p hp hd hz]
  have h : B i * (X*q) - C (x i) * (B i * q) =
      C (nodalWeight univ x i) * (p*q) := by
    rw [← mul_assoc _ p q, ← factor]
    ring
  apply_fun I μ mom at h
  rw [map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
    ho q dq, smul_zero, smul_eq_mul] at h
  exact sub_eq_zero.mp h

omit [NullSingletonClass μ] [NeZero μ] in
include hn hx hp hd hz ho in
lemma orth (i j : Fin n) (h : i ≠ j) : I μ mom (B i * B j) = 0 := by
  have hi := eigen μ mom x hx p hp hd hz ho i _ (small hn x hx j)
  have hj := eigen μ mom x hx p hp hd hz ho j _ (small hn x hx i)
  rw [mul_comm (B j) (B i), show B j * (X * B i) = B i * (X * B j) by ring] at hj
  exact (mul_eq_zero.mp (show (x i - x j) * I μ mom (B i * B j) = 0 by
    rw [sub_mul, ← hi, ← hj, sub_self])).resolve_left (sub_ne_zero.mpr (hx.ne h))

omit [NullSingletonClass μ] [NeZero μ] in
include hn hx hp hd hz ho in
lemma diagonal (i : Fin n) : I μ mom (B i) = I μ mom (B i * B i) := by
  have hs : ∑ j, B j = 1 := sum_basis hx.injOn ⟨i, mem_univ i⟩
  calc
    _ = I μ mom (B i * ∑ j, B j) := by rw [hs, mul_one]
    _ = _ := by
      rw [mul_sum, map_sum, sum_eq_single i]
      · intro j _ hj
        exact orth μ mom hn x hx p hp hd hz ho i j (Ne.symm hj)
      · simp

include hn hx hp hd hz ho in
lemma classify (f : ℝ[X]) (df : f.natDegree < n) (hf : f ≠ 0) (a : ℝ)
    (eig : ∀ q : ℝ[X], q.natDegree < n →
      I μ mom (f * (X*q)) = a * I μ mom (f*q)) :
    ∃ i, a = x i ∧ f = C (f.eval (x i)) * B i := by
  have coeff (i) (hi : a ≠ x i) : I μ mom (f * B i) = 0 := by
    have h := eigen μ mom x hx p hp hd hz ho i f df
    rw [mul_comm (B i) f, show B i * (X*f) = f * (X*B i) by ring,
      eig _ (small hn x hx i)] at h
    exact (mul_eq_zero.mp (show (a-x i)*I μ mom (f*B i) = 0 by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hi)
  have expand := Lagrange.eq_interpolate (s := univ) (f := f) hx.injOn
    (by simpa using degree_le_natDegree.trans_lt (Nat.cast_lt.mpr df : (f.natDegree : WithBot ℕ) < n))
  rw [interpolate_apply] at expand
  have vanish (i) (hi : a ≠ x i) : f.eval (x i) = 0 := by
    have h := coeff i hi
    conv_lhs at h => rw [expand, sum_mul, map_sum]
    rw [sum_eq_single i] at h
    · rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right
        (positive μ mom (basis_ne_zero hx.injOn (mem_univ i))).ne'
    · intro j _ hj
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, orth μ mom hn x hx p hp hd hz ho j i hj, smul_zero]
    · simp
  by_cases hit : ∃ i, a = x i
  · obtain ⟨i,hi⟩ := hit
    refine ⟨i,hi,expand.trans ?_⟩
    rw [sum_eq_single i]
    · intro j _ hj
      simp [vanish j (hi ▸ hx.ne (Ne.symm hj))]
    · simp
  · push Not at hit
    exact (hf (expand.trans (sum_eq_zero fun j _ => by simp [vanish j (hit j)]))).elim

include hn hx hp hd hz ho in
lemma normalize (i : Fin n) :
    ∃ u : ℝ[X], I μ mom (u*u) = 1 ∧ I μ mom u ^ 2 = I μ mom (B i * B i) ∧
      u.natDegree < n ∧ (∀ j, j ≠ i → u.eval (x j) = 0) ∧
      ∀ q : ℝ[X], q.natDegree < n → I μ mom (u*(X*q)) = x i * I μ mom (u*q) := by
  let d := I μ mom (B i * B i)
  have hd' : 0 < d := positive μ mom (basis_ne_zero hx.injOn (mem_univ i))
  have hs := Real.sq_sqrt hd'.le
  have hnz := (Real.sqrt_pos.mpr hd').ne'
  refine ⟨(Real.sqrt d)⁻¹ • B i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * d) = 1
    field_simp
    linarith
  · rw [map_smul, smul_eq_mul, diagonal μ mom hn x hx p hp hd hz ho]
    change ((Real.sqrt d)⁻¹ * d)^2 = d
    field_simp
    rw [hs]
  · rw [smul_eq_C_mul]
    exact natDegree_mul_le.trans_lt (by simpa using small hn x hx i)
  · intro j hj
    simp [eval_smul, delta x hx, hj]
  · intro q dq
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      eigen μ mom x hx p hp hd hz ho i q dq, smul_eq_mul, smul_eq_mul]
    ring

omit [NullSingletonClass μ] [NeZero μ] in
include hn hx hp hd hz ho in
lemma spectral : Exact (I μ mom) x (fun i => I μ mom (B i * B i)) := by
  have power (i : Fin n) (l : ℕ) (hl : l ≤ n) :
      I μ mom (B i * X^l) = x i ^ l * I μ mom (B i * B i) := by
    induction l with
    | zero => simpa using diagonal μ mom hn x hx p hp hd hz ho i
    | succ k ih =>
      rw [pow_succ' X, eigen μ mom x hx p hp hd hz ho i _ (by simp; omega),
        ih (by omega), pow_succ', mul_assoc]
  have moment (k : ℕ) (hk : k < 2*n) :
      I μ mom (X^k) = ∑ i, I μ mom (B i * B i) * x i ^ k := by
    let j := k / 2
    let l := k - j
    have hj : j < n := by unfold j; omega
    have hl : l ≤ n := by unfold l j; omega
    have split : k = j + l := by unfold l j; omega
    have expand : (X : ℝ[X])^j = ∑ i, C (x i ^ j) * B i := by
      have h := Lagrange.eq_interpolate (s := univ) (f := X^j) hx.injOn
        (by simp [hj])
      simpa [interpolate_apply] using h
    rw [split, pow_add, expand, sum_mul, map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, power i l hl, pow_add]
    ring
  intro f hf
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  simp_rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  conv_rhs => enter [2,i,2]; rw [f.as_sum_range_C_mul_X_pow, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro k hk
  rw [moment k (by have := mem_range.mp hk; omega), mul_sum]
  exact sum_congr rfl fun i _ => by ring

include hn hx hp hd hz ho in
/-- ana.approx.gauss-quadrature.proof-by-eigenvalues -/
theorem gauss :
    ∃ w : Fin n → ℝ, Exact (I μ mom) x w ∧ (∀ i, 0 < w i) ∧
      (∀ y v, Exact (I μ mom) y v → ∃ σ : Equiv.Perm (Fin n),
        (∀ i, y i = x (σ i)) ∧ ∀ i, v i = w (σ i)) ∧
      ∀ y : Fin n → ℝ, ∃ f : ℝ[X], f.natDegree = 2*n ∧ ∀ v : Fin n → ℝ,
        I μ mom f ≠ ∑ i, v i * f.eval (y i) := by
  choose u hu using normalize μ mom hn x hx p hp hd hz ho
  let w := fun i => I μ mom (u i) ^ 2
  have he : Exact (I μ mom) x w := by
    rw [show w = fun i => I μ mom (B i * B i) from funext fun i => (hu i).2.1]
    exact spectral μ mom hn x hx p hp hd hz ho
  have isolate (i : Fin n) (v : Fin n → ℝ) (hv : Exact (I μ mom) x v) :
      1 = v i * ((u i).eval (x i) * (u i).eval (x i)) := by
    have d := (hu i).2.2.1
    rw [← (hu i).1, hv _ (natDegree_mul_le.trans_lt (by omega)), sum_eq_single i]
    · rw [eval_mul]
    · intro j _ hj
      simp [(hu i).2.2.2.1 j hj]
    · simp
  have pos (i : Fin n) : 0 < (u i).eval (x i) * (u i).eval (x i) := by
    refine lt_of_le_of_ne (mul_self_nonneg _) ?_
    intro z
    have h := isolate i w he
    rw [← z, mul_zero] at h
    exact one_ne_zero h
  refine ⟨w, he, ?_, ?_, obstruction μ mom⟩
  · intro i
    exact pos_of_mul_pos_left (show 0 < w i * _ by rw [← isolate i w he]; norm_num) (pos i).le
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
    · have reordered : Exact (I μ mom) x (fun j => v (e j)) := by
        intro f df
        rw [hv f df, ← Equiv.sum_comp e]
        exact sum_congr rfl fun j _ => by rw [show y (e j) = x j from hτ j]
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact mul_right_cancel₀ (pos j).ne' ((isolate j _ reordered).symm.trans (isolate j w he))

end Arche.Lessons.Approximation.GaussEigenvalues
