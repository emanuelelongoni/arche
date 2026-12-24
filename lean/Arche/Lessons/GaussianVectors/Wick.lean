import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
namespace Arche.Lessons.GaussianVectors.Wick
open Shared
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The value of a polynomial with complex coefficients at a real point. -/
def val (x : ι → ℝ) (g : MvPolynomial ι ℂ) : ℂ := eval (fun i => (x i : ℂ)) g

lemma integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x^n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp
  · have := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow (by omega)
    exact (integrable_norm_iff (by fun_prop)).mp (by simpa using this)

/-- Step 1 on the line: integration by parts with the density, whose derivative is
`-x` times the density. -/
lemma line (n : ℕ) : ∫ x : ℝ, x*x^n ∂gaussianReal 0 1 = ∫ x : ℝ, n*x^(n-1) ∂gaussianReal 0 1 := by
  let φ := gaussianPDFReal 0 1
  have d (x : ℝ) : HasDerivAt φ (-x*φ x) x := by
    have e : φ = fun x => (√(2*Real.pi*(1:NNReal)))⁻¹*Real.exp (-(x-0)^2/(2*(1:NNReal))) :=
      gaussianPDFReal_def 0 1
    have h : HasDerivAt (fun x : ℝ => -(x-0)^2/(2*(1:NNReal))) (-x) x := by
      have := ((((hasDerivAt_id x).sub_const 0).pow 2).neg).div_const (2*((1:NNReal):ℝ))
      refine this.congr_deriv ?_
      simp only [id,NNReal.coe_one]; push_cast; ring
    rw [e]
    exact (h.exp.const_mul _).congr_deriv (by simp only; ring)
  have i (k : ℕ) : Integrable (fun x => x^k*φ x) := by
    have := integrable_pow k
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at this
    simpa [φ,mul_comm] using this
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x^n)
    (u' := fun x => n*x^(n-1)) (v := φ) (v' := fun x => -x*φ x)
    (fun x _ => hasDerivAt_pow n x) (fun x _ => d x)
    (by refine (i (n+1)).neg.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.neg_apply,Pi.mul_apply]; ring)
    (by refine ((i (n-1)).const_mul (n:ℝ)).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply]; ring) (i n)
  calc _ = -∫ x, x^n*(-x*φ x) := by
        rw [← integral_neg]; congr 1; funext x; simp only [smul_eq_mul,φ]; ring
    _ = _ := by
        rw [parts,neg_neg]; congr 1; funext x; simp only [smul_eq_mul,φ]; ring

lemma val_monomial (s : κ →₀ ℕ) (c : ℂ) (z : κ → ℝ) :
    val z (monomial s c) = c*∏ j, ((z j^s j : ℝ) : ℂ) := by
  rw [val,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  push_cast; rfl

lemma std_integrable (G : MvPolynomial κ ℂ) : Integrable (fun z => val z G) (stdLaw κ) := by
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    simp_rw [val_monomial]
    exact (Integrable.fintype_prod (μ := fun _ : κ => gaussianReal 0 1)
      (f := fun j (x : ℝ) => ((x^s j : ℝ) : ℂ)) fun j => (integrable_pow _).ofReal).const_mul c
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun z => ?_)
    simp [val]

/-- Step 1 for a standard vector: `E(Z_l G(Z)) = E(∂_l G(Z))` for every polynomial `G`. -/
lemma std_parts [DecidableEq κ] (l : κ) (G : MvPolynomial κ ℂ) :
    ∫ z, val z (X l*G) ∂stdLaw κ = ∫ z, val z (pderiv l G) ∂stdLaw κ := by
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    have split (f : κ → ℝ → ℂ) : ∫ z, c*∏ j, f j (z j) ∂stdLaw κ =
        c*((∫ x, f l x ∂gaussianReal 0 1)*∏ j ∈ univ.erase l, ∫ x, f j x ∂gaussianReal 0 1) := by
      rw [integral_const_mul,integral_fintype_prod_eq_prod,mul_prod_erase _
        (fun j => ∫ x, f j x ∂gaussianReal 0 1) (mem_univ l)]
    have left (z : κ → ℝ) : val z (X l*monomial s c) =
        c*∏ j, (if j = l then ((z j*z j^s j : ℝ) : ℂ) else ((z j^s j : ℝ) : ℂ)) := by
      rw [val,map_mul,eval_X]
      change _*val z (monomial s c) = _
      rw [val_monomial,← mul_prod_erase _ _ (mem_univ l),← mul_prod_erase univ (fun j =>
        (if j = l then ((z j*z j^s j : ℝ) : ℂ) else ((z j^s j : ℝ) : ℂ))) (mem_univ l),ite_eq_left rfl,
        prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)]
      push_cast; ring
    have right (z : κ → ℝ) : val z (pderiv l (monomial s c)) =
        c*∏ j, (if j = l then ((s j*z j^(s j-1) : ℝ) : ℂ) else ((z j^s j : ℝ) : ℂ)) := by
      rw [pderiv_monomial,val_monomial,← mul_prod_erase _ _ (mem_univ l),
        ← mul_prod_erase univ (fun j => (if j = l then ((s j*z j^(s j-1) : ℝ) : ℂ) else
        ((z j^s j : ℝ) : ℂ))) (mem_univ l),ite_eq_left rfl,
        prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)]
      have : ∏ j ∈ univ.erase l, ((z j^((s-Finsupp.single l 1 : κ →₀ ℕ) j) : ℝ) : ℂ) =
          ∏ j ∈ univ.erase l, ((z j^s j : ℝ) : ℂ) := prod_congr rfl fun j hj => by
        simp [(ne_of_mem_erase hj).symm]
      rw [this]
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_same]
      push_cast; ring
    simp_rw [left,right]
    rw [split (fun j x => if j = l then ((x*x^s j : ℝ) : ℂ) else ((x^s j : ℝ) : ℂ)),
      split (fun j x => if j = l then ((s j*x^(s j-1) : ℝ) : ℂ) else ((x^s j : ℝ) : ℂ))]
    simp only [ite_true]
    rw [integral_complex_ofReal,integral_complex_ofReal,line]
    congr 2
    exact prod_congr rfl fun j hj => by simp only [ite_eq_right (ne_of_mem_erase hj)]
  | add p q hp hq =>
    have e (z : κ → ℝ) : val z (X l*(p+q)) = val z (X l*p)+val z (X l*q) := by simp [val,mul_add]
    have f (z : κ → ℝ) : val z (pderiv l (p+q)) = val z (pderiv l p)+val z (pderiv l q) := by
      simp [val]
    simp_rw [e,f]
    rw [integral_add (std_integrable _) (std_integrable _),
      integral_add (std_integrable _) (std_integrable _),hp,hq]

/-- The linear form `∑ a_i x_i`. -/
def form (a : ι → ℂ) : MvPolynomial ι ℂ := ∑ i, C (a i)*X i

lemma pderiv_form [DecidableEq ι] (a : ι → ℂ) (i : ι) : pderiv i (form a) = C (a i) := by
  simp [form,pderiv_X,Pi.single_apply]

omit [Fintype κ] in
/-- The chain rule for `g(Az)`. -/
lemma chain [DecidableEq κ] (f : ι → MvPolynomial κ ℂ) (g : MvPolynomial ι ℂ) (l : κ) :
    pderiv l (aeval f g) = ∑ j, pderiv l (f j)*aeval f (pderiv j g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq,mul_add,sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hp,map_add,pderiv_X,mul_add,
      sum_add_distrib]
    congr 1
    · rw [sum_eq_single i (fun j _ h => by simp [h.symm]) (by simp)]
      simp; ring
    · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

omit [Fintype ι] in
/-- The substitution `x = Az` in a polynomial. -/
lemma val_linear {k : ℕ} (A : Matrix ι (Fin k) ℝ) (g : MvPolynomial ι ℂ) (z : Fin k → ℝ) :
    val (0+A *ᵥ z) g = val z (aeval (fun i => form fun l => (A i l : ℂ)) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [val]
  | add p q hp hq => simp only [val,map_add] at hp hq ⊢; rw [hp,hq]
  | mul_X p i hp =>
    have : val z (form fun l => (A i l : ℂ)) = (((0+A *ᵥ z) i : ℝ) : ℂ) := by
      simp [form,val,mulVec,dotProduct]
    simp only [val,map_mul,eval_X,aeval_X] at hp this ⊢
    rw [hp,this]

/-- Step 1: `E(X_i g(X)) = ∑ C_ij E(∂_j g(X))` for every polynomial `g`. -/
theorem parts [DecidableEq ι] {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss 0 K ν)
    (i : ι) (g : MvPolynomial ι ℂ) :
    ∫ x, val x (X i*g) ∂ν = ∑ j, (K i j : ℂ)*∫ x, val x (pderiv j g) ∂ν := by
  obtain ⟨k,_,A,rfl,rfl⟩ := h
  let f (i : ι) : MvPolynomial (Fin k) ℂ := form fun l => (A i l : ℂ)
  have sub := val_linear A
  have mv (g : MvPolynomial ι ℂ) (ρ : Measure (ι → ℝ)) : AEStronglyMeasurable (fun x => val x g) ρ :=
    ((MvPolynomial.continuous_eval g).comp (by fun_prop :
      Continuous fun (x : ι → ℝ) i => (x i : ℂ))).aestronglyMeasurable
  have pull (g : MvPolynomial ι ℂ) : ∫ x, val x g ∂((stdLaw (Fin k)).map fun z => 0+A *ᵥ z) =
      ∫ z, val z (aeval f g) ∂stdLaw (Fin k) := by
    rw [integral_map (by fun_prop) (mv _ _)]; simp_rw [sub]; rfl
  have one (l : Fin k) : ∫ z, val z (X l*aeval f g) ∂stdLaw (Fin k) =
      ∑ j, (A j l : ℂ)*∫ z, val z (aeval f (pderiv j g)) ∂stdLaw (Fin k) := by
    rw [std_parts,chain]
    have (z : Fin k → ℝ) : val z (∑ j, pderiv l (f j)*aeval f (pderiv j g)) =
        ∑ j, (A j l : ℂ)*val z (aeval f (pderiv j g)) := by simp [val,f,pderiv_form]
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => (std_integrable _).const_mul _]
    simp_rw [integral_const_mul]
  have first (z : Fin k → ℝ) : val z (aeval f (X i*g)) = ∑ l, (A i l : ℂ)*val z (X l*aeval f g) := by
    simp [val,f,form,sum_mul,mul_assoc]
  simp_rw [pull,first]
  rw [integral_finsetSum _ fun l _ => (std_integrable _).const_mul _]
  simp_rw [integral_const_mul,one,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun l _ => by simp only [transpose_apply]; ring

lemma gauss_integrable {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss 0 K ν)
    (g : MvPolynomial ι ℂ) : Integrable (fun x => val x g) ν := by
  obtain ⟨k,_,A,rfl,rfl⟩ := h
  have mv (ρ : Measure (ι → ℝ)) : AEStronglyMeasurable (fun x => val x g) ρ :=
    ((MvPolynomial.continuous_eval g).comp (by fun_prop :
      Continuous fun (x : ι → ℝ) i => (x i : ℂ))).aestronglyMeasurable
  rw [integrable_map_measure (mv _) (by fun_prop)]
  exact (std_integrable _).congr (Filter.Eventually.of_forall fun z => (val_linear A g z).symm)

/-- The covariance of two linear forms with complex coefficients. -/
def cov (K : Matrix ι ι ℝ) (a b : ι → ℂ) : ℂ := ∑ i, ∑ j, a i*K i j*b j

omit [Fintype ι] in
lemma pderiv_prod {τ : Type*} [DecidableEq τ] [DecidableEq ι] (S : Finset τ)
    (f : τ → MvPolynomial ι ℂ) (j : ι) :
    pderiv j (∏ l ∈ S, f l) = ∑ l ∈ S, pderiv j (f l)*∏ r ∈ S.erase l, f r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha,Derivation.leibniz,ih,sum_insert ha,erase_insert ha,smul_eq_mul,
      smul_eq_mul,mul_sum,add_comm,mul_comm (∏ l ∈ S, f l)]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have : l ≠ a := fun e => ha (e ▸ hl)
    rw [erase_insert_of_ne this.symm,prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

/-- Step 2, the recursion: the first factor finds a partner. For later use the factors are linear
combinations of the coordinates with complex coefficients; the coordinates are a special case. -/
theorem recursion {τ : Type*} [DecidableEq τ] {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (h : IsGauss 0 K ν) (a : τ → ι → ℂ) (t : τ) (S : Finset τ) :
    ∫ x, val x (form (a t)*∏ l ∈ S, form (a l)) ∂ν =
      ∑ l ∈ S, cov K (a t) (a l)*∫ x, val x (∏ r ∈ S.erase l, form (a r)) ∂ν := by
  classical
  have e (x : ι → ℝ) : val x (form (a t)*∏ l ∈ S, form (a l)) =
      ∑ i, a t i*val x (X i*∏ l ∈ S, form (a l)) := by
    simp [val,form,sum_mul,mul_assoc]
  have d (j : ι) : ∫ x, val x (pderiv j (∏ l ∈ S, form (a l))) ∂ν =
      ∑ l ∈ S, a l j*∫ x, val x (∏ r ∈ S.erase l, form (a r)) ∂ν := by
    have (x : ι → ℝ) : val x (pderiv j (∏ l ∈ S, form (a l))) =
        ∑ l ∈ S, a l j*val x (∏ r ∈ S.erase l, form (a r)) := by
      rw [pderiv_prod]; simp [val,pderiv_form]
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => (gauss_integrable h _).const_mul _]
    simp_rw [integral_const_mul]
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (gauss_integrable h _).const_mul _]
  simp_rw [integral_const_mul,parts h,d]
  simp_rw [cov,sum_mul,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- A pairing of `S`: a permutation `α` with `α² = 1` that moves exactly the elements of `S`.
The pairs are the sets `{i, α i}`. -/
def pairings {τ : Type*} [Fintype τ] [DecidableEq τ] (S : Finset τ) : Finset (Equiv.Perm τ) :=
  univ.filter fun α => α*α = 1 ∧ ∀ i, α i ≠ i ↔ i ∈ S

/-- The product over the pairs `{i, α i}`, each written with `i < α i`. -/
def weight {τ R : Type*} [Fintype τ] [LinearOrder τ] [CommSemiring R] (c : τ → τ → R)
    (α : Equiv.Perm τ) : R := ∏ i with i < α i, c i (α i)

/-- Step 2: a pairing of `S` consists of the partner `j` of the first element and a pairing
of the rest. -/
lemma firstPartner {τ R : Type*} [Fintype τ] [LinearOrder τ] [CommSemiring R] (c : τ → τ → R)
    {S : Finset τ} {m : τ} (hm : m ∈ S) (least : ∀ j ∈ S, m ≤ j) :
    ∑ α ∈ pairings S, weight c α =
      ∑ j ∈ S.erase m, c m j*∑ β ∈ pairings ((S.erase m).erase j), weight c β := by
  simp_rw [mul_sum]
  rw [sum_sigma']
  symm
  have invol {α : Equiv.Perm τ} (h : α*α = 1) (i : τ) : α (α i) = i := by
    rw [← Equiv.Perm.mul_apply,h]; rfl
  refine sum_bij' (fun p _ => p.2*Equiv.swap m p.1) (fun α _ => ⟨α m,α*Equiv.swap m (α m)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,β⟩ h
    simp only [mem_sigma,mem_erase,pairings,mem_filter,mem_univ,true_and] at h ⊢
    obtain ⟨⟨jm,jS⟩,sq,mv⟩ := h
    have bm : β m = m := by by_contra k; exact ((mv m).mp k).2.1 rfl
    have bj : β j = j := by by_contra k; exact ((mv j).mp k).1 rfl
    have bb := invol sq
    refine ⟨Equiv.ext fun i => ?_,fun i => ?_⟩
    · simp only [Equiv.Perm.mul_apply,Equiv.Perm.one_apply,Equiv.swap_apply_def]
      have := bb i
      split_ifs <;> grind
    · have := mv i
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
      split_ifs <;> grind
  · intro α h
    simp only [mem_sigma,mem_erase,pairings,mem_filter,mem_univ,true_and] at h ⊢
    obtain ⟨sq,mv⟩ := h
    have aa := invol sq
    have am := (mv m).mpr hm
    refine ⟨⟨am,(mv _).mp fun e => am (α.injective e)⟩,Equiv.ext fun i => ?_,fun i => ?_⟩
    · simp only [Equiv.Perm.mul_apply,Equiv.Perm.one_apply,Equiv.swap_apply_def]
      have := aa i
      have := aa m
      split_ifs <;> grind
    · have := mv i
      have := aa m
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
      split_ifs <;> grind
  · rintro ⟨j,β⟩ h
    simp only [mem_sigma,mem_erase,pairings,mem_filter,mem_univ,true_and] at h
    obtain ⟨_,_,mv⟩ := h
    have bj : β j = j := by by_contra k; exact ((mv j).mp k).1 rfl
    simp [bj,mul_assoc]
  · intro α _
    simp [mul_assoc]
  · rintro ⟨j,β⟩ h
    simp only [mem_sigma,mem_erase,pairings,mem_filter,mem_univ,true_and] at h
    obtain ⟨⟨jm,jS⟩,sq,mv⟩ := h
    have bm : β m = m := by by_contra k; exact ((mv m).mp k).2.1 rfl
    have bj : β j = j := by by_contra k; exact ((mv j).mp k).1 rfl
    have lt : m < j := lt_of_le_of_ne (least j jS) (Ne.symm jm)
    have set : (univ.filter fun i => i < (β*Equiv.swap m j) i) =
        insert m (univ.filter fun i => i < β i) := by
      ext i
      rw [mem_filter,mem_insert,mem_filter]
      simp only [mem_univ,true_and,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
      split_ifs <;> grind
    simp only [weight]
    rw [set,prod_insert (by simp [bm])]
    congr 1
    · simp [bj]
    · refine prod_congr rfl fun i hi => ?_
      have hi := (mem_filter.mp hi).2
      have im : i ≠ m := fun e => by rw [e,bm] at hi; exact lt_irrefl _ hi
      have ij : i ≠ j := fun e => by rw [e,bj] at hi; exact lt_irrefl _ hi
      simp [Equiv.swap_apply_of_ne_of_ne im ij]

/-- The empty set has one pairing. -/
lemma pairings_empty {τ : Type*} [Fintype τ] [DecidableEq τ] : pairings (∅ : Finset τ) = {1} := by
  ext α
  simp only [pairings,mem_filter,mem_univ,true_and,notMem_empty,iff_false,not_not,mem_singleton]
  exact ⟨fun h => Equiv.ext h.2,fun h => by simp [h]⟩

variable {τ : Type*} [Fintype τ] [LinearOrder τ]

omit [Fintype τ] in
/-- Step 2, odd number of factors. -/
theorem odd {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss 0 K ν) (a : τ → ι → ℂ)
    (S : Finset τ) (hS : Odd S.card) : ∫ x, val x (∏ l ∈ S, form (a l)) ∂ν = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    have ne : S.Nonempty := card_pos.mp hS.pos
    obtain ⟨m,hm⟩ := ne
    rw [← mul_prod_erase S _ hm,recursion h]
    refine sum_eq_zero fun j hj => ?_
    have c1 := card_erase_of_mem hm
    have c2 := card_erase_of_mem hj
    have p := card_pos.mpr ⟨j,hj⟩
    rw [ih _ (by omega) _ (by rw [c2,c1]; rw [Nat.odd_iff] at hS ⊢; omega) rfl,mul_zero]

/-- Step 2, even number of factors. -/
theorem even {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss 0 K ν) (a : τ → ι → ℂ)
    (S : Finset τ) (hS : Even S.card) : ∫ x, val x (∏ l ∈ S, form (a l)) ∂ν =
      ∑ α ∈ pairings S, weight (fun i j => cov K (a i) (a j)) α := by
  have := h.prob
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [pairings_empty,weight,val]
    · have hm := S.min'_mem ne
      rw [← mul_prod_erase S _ hm,recursion h,firstPartner _ hm fun j hj => S.min'_le j hj]
      refine sum_congr rfl fun j hj => ?_
      have c1 := card_erase_of_mem hm
      have c2 := card_erase_of_mem hj
      have p := card_pos.mpr ⟨j,hj⟩
      rw [ih _ (by omega) _ (by rw [c2,c1]; rw [Nat.even_iff] at hS ⊢; omega) rfl]

/-- The number of pairings of `n` elements, `n` even, is `(n-1)(n-3)⋯1`. -/
lemma number (S : Finset τ) (hS : Even S.card) :
    (pairings S).card = Nat.doubleFactorial (S.card-1) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [← hn,pairings_empty]
    · have hm := S.min'_mem ne
      have r := firstPartner (R := ℕ) (fun _ _ => 1) hm fun j hj => S.min'_le j hj
      simp only [weight,prod_const_one,sum_const,smul_eq_mul,mul_one,one_mul] at r
      have c1 := card_erase_of_mem hm
      have pos := card_pos.mpr ne
      have two : 2 ≤ n := by rw [Nat.even_iff] at hS; omega
      rw [r,sum_congr rfl fun j hj => ih (n-2) (by omega) _
        (by rw [card_erase_of_mem hj,c1]; rw [Nat.even_iff] at hS ⊢; omega)
        (by rw [card_erase_of_mem hj,c1]; omega),sum_const,c1,hn,smul_eq_mul]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le two
      rcases k with _|k
      · simp
      · rw [show 2+(k+1)-1 = k+2 by omega,show 2+(k+1)-2-1 = k by omega,Nat.doubleFactorial]

/-- The formula for coordinates of a Gaussian vector, which may be repeated. -/
lemma coordinates [DecidableEq ι] {n : ℕ} {K : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (h : IsGauss 0 K ν) (f : Fin n → ι) :
    (Odd n → ∫ x, ∏ q, x (f q) ∂ν = 0) ∧
    (Even n → ∫ x, ∏ q, x (f q) ∂ν =
      ∑ α : Equiv.Perm (Fin n) with α*α = 1 ∧ ∀ q, α q ≠ q, ∏ q with q < α q, K (f q) (f (α q))) := by
  let a (q : Fin n) : ι → ℂ := Pi.single (f q) 1
  have fa (q : Fin n) : form (a q) = X (f q) := by simp [form,a,Pi.single_apply]
  have ca (q r : Fin n) : cov K (a q) (a r) = (K (f q) (f r) : ℂ) := by
    simp [cov,a,Pi.single_apply]
  have v (x : ι → ℝ) : val x (∏ q, form (a q)) = ((∏ q, x (f q) : ℝ) : ℂ) := by simp [val,fa]
  have all : (univ.filter fun α : Equiv.Perm (Fin n) => α*α = 1 ∧ ∀ q, α q ≠ q) =
      pairings univ := by ext α; simp [pairings]
  constructor
  · intro o
    have := odd h a univ (by simpa using o)
    simp_rw [v] at this
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  · intro e
    have := even h a univ (by simpa using e)
    simp_rw [v,weight,ca] at this
    rw [integral_complex_ofReal] at this
    rw [all]
    exact_mod_cast this

/-- prob.gaussian.wick.proof. A pairing of `{1,…,n}` is a permutation `α` without fixed points
and with `α² = 1`; its pairs are the sets `{q, α q}`, and each is written once, with `q < α q`. -/
theorem wick :
    (∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)), IsGauss 0 K ν →
      (∀ i j, ∫ x, x i*x j ∂ν = K i j) ∧
      -- (a)
      (Odd n → ∫ x, ∏ q, x q ∂ν = 0) ∧
      -- (b)
      (Even n → ∫ x, ∏ q, x q ∂ν =
        ∑ α : Equiv.Perm (Fin n) with α*α = 1 ∧ ∀ q, α q ≠ q, ∏ q with q < α q, K q (α q))) ∧
    -- the example with four factors
    (∀ (K : Matrix (Fin 4) (Fin 4) ℝ) (ν : Measure (Fin 4 → ℝ)), IsGauss 0 K ν →
      ∫ x, x 0*x 1*x 2*x 3 ∂ν = K 0 1*K 2 3+K 0 2*K 1 3+K 0 3*K 1 2) ∧
    -- repeated variables
    (∀ (m n : ℕ) (K : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (Fin m → ℝ)), IsGauss 0 K ν →
      ∀ f : Fin n → Fin m, (Odd n → ∫ x, ∏ q, x (f q) ∂ν = 0) ∧
        (Even n → ∫ x, ∏ q, x (f q) ∂ν = ∑ α : Equiv.Perm (Fin n) with α*α = 1 ∧ ∀ q, α q ≠ q,
          ∏ q with q < α q, K (f q) (f (α q)))) ∧
    -- all variables equal
    (∀ n : ℕ, Even n → ∫ z : ℝ, z^n ∂gaussianReal 0 1 =
        (univ.filter fun α : Equiv.Perm (Fin n) => α*α = 1 ∧ ∀ q, α q ≠ q).card ∧
      (univ.filter fun α : Equiv.Perm (Fin n) => α*α = 1 ∧ ∀ q, α q ≠ q).card =
        Nat.doubleFactorial (n-1)) := by
  refine ⟨fun n K ν h => ⟨fun i j => ?_,coordinates h id⟩,fun K ν h => ?_,
    fun m n K ν h f => coordinates h f,fun n e => ⟨?_,?_⟩⟩
  · simpa using (Vector.vector.1.2 _ _ _ h).2.2.2.2 i j
  · have := (coordinates h id).2 (by decide)
    rw [show (univ.filter fun α : Equiv.Perm (Fin 4) => α*α = 1 ∧ ∀ q, α q ≠ q) =
      {Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
        Equiv.swap 0 3*Equiv.swap 1 2} by decide,sum_insert (by decide),sum_insert (by decide),
      sum_singleton,
      show (univ.filter fun q : Fin 4 => q < (Equiv.swap 0 1*Equiv.swap 2 3 : Equiv.Perm _) q) =
        {0,2} by decide,
      show (univ.filter fun q : Fin 4 => q < (Equiv.swap 0 2*Equiv.swap 1 3 : Equiv.Perm _) q) =
        {0,1} by decide,
      show (univ.filter fun q : Fin 4 => q < (Equiv.swap 0 3*Equiv.swap 1 2 : Equiv.Perm _) q) =
        {0,1} by decide,prod_pair (by decide),prod_pair (by decide),prod_pair (by decide),
      show (Equiv.swap 0 1*Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 by decide,
      show (Equiv.swap 0 1*Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (Equiv.swap 0 2*Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 2 by decide,
      show (Equiv.swap 0 2*Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (Equiv.swap 0 3*Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 3 by decide,
      show (Equiv.swap 0 3*Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide] at this
    simp only [Fin.prod_univ_four,id] at this
    rw [this]; ring
  · have h := Vector.of_std (0 : Fin 1 → ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    simp only [Matrix.one_mul,transpose_one,one_mulVec,zero_add,Measure.map_id'] at h
    have := (coordinates h (fun _ : Fin n => 0)).2 e
    simp only [prod_const,card_univ,Fintype.card_fin,Matrix.one_apply_eq,one_pow,sum_const,
      nsmul_eq_mul,mul_one] at this
    rw [← this,integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1)
      (f := fun x : ℝ => x^n) (by fun_prop)]
  · have := number (univ : Finset (Fin n)) (by simpa using e)
    simpa [pairings] using this

end
end Arche.Lessons.GaussianVectors.Wick
