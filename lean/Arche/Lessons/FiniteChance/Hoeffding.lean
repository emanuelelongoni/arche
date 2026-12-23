import Mathlib
import Arche.Lessons.FiniteChance.Space
noncomputable section
open Finset Real
namespace Arche.Lessons.FiniteChance.Hoeffding
open scoped Classical
variable {Ω : Type} [Fintype Ω] (P : Space.Law Ω)
def avg (X : Ω → ℝ) := ∑ x, P.w x * X x
def mass (A : Finset Ω) := ∑ x ∈ A, P.w x

lemma taylor (f g h : ℝ → ℝ) (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (h x) x) (z : f 0 = 0) (dz : g 0 = 0)
    (C : ℝ) (bound : ∀ x, h x ≤ C) (s : ℝ) : f s ≤ C*s^2/2 := by
  let F x := f x - C*x^2/2
  let G x := g x - C*x
  have dF (x) : HasDerivAt F (G x) x := by
    unfold F G
    convert (df x).sub ((((hasDerivAt_id' x).pow 2).const_mul C).div_const 2) using 1
    ring
  have dec : Antitone G := antitone_of_hasDerivAt_nonpos
    (fun x => (dg x).sub ((hasDerivAt_id' x).const_mul C)) (fun x => by
      simpa using sub_nonpos.mpr (bound x))
  have gz : G 0 = 0 := by simp [G,dz]
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  have top : F s ≤ F 0 := by
    rcases lt_trichotomy s 0 with hs|hs|hs
    · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F G hs cont.continuousOn (fun x _ => dF x)
      have := dec hx.2.le
      rw [gz, e, le_div_iff₀ (by linarith : 0 < 0-s)] at this
      linarith
    · rw [hs]
    · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F G hs cont.continuousOn (fun x _ => dF x)
      have := dec hx.1.le
      rw [gz, e, div_le_iff₀ (by linarith : 0 < s-0)] at this
      linarith
  simpa [F,z,sub_nonpos] using top

def moment (X : Ω → ℝ) (k : ℕ) (s : ℝ) :=
  ∑ x, P.w x * X x ^ k * exp (s * X x)

lemma dm (X : Ω → ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (moment P X k) (moment P X (k+1) s) s := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro x _
  convert ((hasDerivAt_id' s).mul_const (X x)).exp.const_mul (P.w x * X x ^ k) using 1
  ring

/-- prob.finite.hoeffding.proof (a). Differentiate twice and bound tilted variance. -/
theorem one (X : Ω → ℝ) (a b : ℝ) (hb : ∀ x, X x ∈ Set.Icc a b)
    (hz : avg P X = 0) (s : ℝ) :
    avg P (fun x => exp (s*X x)) ≤ exp (s^2*(b-a)^2/8) := by
  let m := moment P X
  have pos (u) : 0 < m 0 u := by
    have ex : ∃ x, 0 < P.w x := by
      by_contra! h
      have := sum_nonpos (s := univ) (fun x _ => h x)
      rw [P.total] at this
      norm_num at this
    obtain ⟨x,hp⟩ := ex
    have hx := mem_univ x
    simp only [m,moment,pow_zero,mul_one]
    exact sum_pos' (fun y _ => mul_nonneg (P.pos y) (exp_pos _).le)
      ⟨x,hx,mul_pos hp (exp_pos _)⟩
  let g u := m 1 u / m 0 u
  have dg (u) : HasDerivAt g (m 2 u / m 0 u - (g u)^2) u := by
    unfold g
    convert (dm P X 1 u).div (dm P X 0 u) (pos u).ne' using 1
    change _ = (m 2 u * m 0 u - m 1 u * m 1 u) / (m 0 u)^2
    field_simp
  have variance (u) : m 2 u / m 0 u - (g u)^2 ≤ (b-a)^2/4 := by
    let c := (a+b)/2
    have mid : m 2 u - 2*c*m 1 u + c^2*m 0 u ≤ (b-a)^2/4*m 0 u := by
      simp only [m,moment,mul_sum,← sum_sub_distrib,← sum_add_distrib,pow_zero,pow_one]
      apply sum_le_sum
      intro x _
      have sq : (X x-c)^2 ≤ (b-a)^2/4 := by
        unfold c
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb x).1) (sub_nonneg.mpr (hb x).2)]
      nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg (P.pos x) (exp_pos (u*X x)).le)]
    have e : (m 2 u - 2*c*m 1 u + c^2*m 0 u) / m 0 u ≤ (b-a)^2/4 :=
      (div_le_iff₀ (pos u)).mpr mid
    rw [add_div, sub_div, mul_div_cancel_right₀ _ (pos u).ne', mul_div_assoc] at e
    unfold g
    nlinarith [sq_nonneg (m 1 u / m 0 u - c)]
  have z : m 0 0 = 1 := by simp [m,moment,P.total]
  have dz : g 0 = 0 := by simp [g,z,show m 1 0 = 0 by simpa [m,moment,avg] using hz]
  have L := taylor (fun u => log (m 0 u)) g _ (fun u => (dm P X 0 u).log (pos u).ne')
    dg (by simp [z]) dz _ variance s
  rw [show avg P (fun x => exp (s*X x)) = m 0 s by simp [avg,m,moment],
    ← Real.log_le_iff_le_exp (pos s)]
  linarith

lemma markov (X : Ω → ℝ) (s t : ℝ) (hs : 0 ≤ s) :
    mass P (univ.filter fun x => t ≤ X x) ≤ exp (-s*t) * avg P (fun x => exp (s*X x)) := by
  rw [mass, sum_filter, avg, mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm, ← exp_add]
  split_ifs with h
  · exact le_mul_of_one_le_right (P.pos x) (Real.one_le_exp_iff.mpr (by nlinarith))
  · exact mul_nonneg (P.pos x) (exp_pos _).le

variable {ι : Type*} [Fintype ι]
-- Independence in the product-test-function formulation.
def Independent (X : ι → Ω → ℝ) := ∀ f : ι → ℝ → ℝ,
  avg P (fun x => ∏ i, f i (X i x)) = ∏ i, avg P (fun x => f i (X i x))

/-- prob.finite.hoeffding.proof (b). Center, apply exponential Markov and factor. -/
theorem independentSum (X : ι → Ω → ℝ) (ind : Independent P X)
    (a b : ι → ℝ) (bounds : ∀ i x, X i x ∈ Set.Icc (a i) (b i))
    (c : ℝ) (hc : c = ∑ i, (b i-a i)^2) (hp : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    mass P (univ.filter fun x => t ≤ (∑ i, X i x) - avg P (fun y => ∑ i, X i y)) ≤
      exp (-2*t^2/c) := by
  let Z i x := X i x - avg P (X i)
  have center (i) : avg P (Z i) = 0 := by
    change (∑ x, P.w x * (X i x - avg P (X i))) = 0
    simp only [mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul]
    exact sub_self _
  have linear : avg P (fun y => ∑ i, X i y) = ∑ i, avg P (X i) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  let s := 4*t/c
  rw [linear]
  refine (markov P (fun x => (∑ i, X i x) - ∑ i, avg P (X i)) s t (by unfold s; positivity)).trans ?_
  simp only [← sum_sub_distrib,mul_sum,Real.exp_sum]
  rw [ind (fun i z => exp (s*(z-avg P (X i))))]
  have each (i) : avg P (fun x => exp (s*Z i x)) ≤ exp (s^2*(b i-a i)^2/8) := by
    have e := one P (Z i) (a i-avg P (X i)) (b i-avg P (X i))
      (fun x => ⟨sub_le_sub (bounds i x).1 le_rfl, sub_le_sub (bounds i x).2 le_rfl⟩)
      (center i) s
    simpa only [sub_sub_sub_cancel_right] using e
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => sum_nonneg fun x _ => mul_nonneg (P.pos x) (exp_pos _).le)
    (fun i _ => each i)) (exp_pos (-s*t)).le).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← sum_div, ← mul_sum, ← hc]
  apply le_of_eq
  congr 1
  unfold s
  field_simp
  ring

/-- prob.finite.hoeffding.proof (c). Fair signs have zero mean and width two. -/
theorem signs {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (ind : Independent P X)
    (val : ∀ i x, X i x = 1 ∨ X i x = -1)
    (fair : ∀ i, mass P (univ.filter fun x => X i x = 1) = 1/2)
    (t : ℝ) (ht : 0 ≤ t) :
    mass P (univ.filter fun x => t ≤ ∑ i, X i x) ≤ exp (-t^2/(2*n)) := by
  have zero (i) : avg P (X i) = 0 := by
    have e : avg P (X i) = 2 * mass P (univ.filter fun x => X i x = 1) - ∑ x, P.w x := by
      rw [avg,mass,sum_filter,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rcases val i x with h|h <;> norm_num [h]; ring
    rw [e,fair,P.total]
    norm_num
  have z : avg P (fun x => ∑ i, X i x) = 0 := by
    simp only [avg,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => zero i
  have h := independentSum P X ind (fun _ => -1) (fun _ => 1)
    (fun i x => by rcases val i x with e|e <;> norm_num [e])
    (4*n) (by simp; ring) (by positivity) t ht
  rw [z,show -2*t^2/(4*n) = -t^2/(2*n) by ring] at h
  simpa using h

/-- prob.finite.hoeffding.proof (c), allowing arbitrary values on null outcomes. -/
theorem fairSigns {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (ind : Independent P X)
    (plus : ∀ i, mass P (univ.filter fun x => X i x = 1) = 1/2)
    (minus : ∀ i, mass P (univ.filter fun x => X i x = -1) = 1/2)
    (t : ℝ) (ht : 0 ≤ t) :
    mass P (univ.filter fun x => t ≤ ∑ i, X i x) ≤ exp (-t^2/(2*n)) := by
  let Y i x : ℝ := if X i x = 1 then 1 else -1
  have supported (x : Ω) (hx : P.w x ≠ 0) (i : Fin n) : Y i x = X i x := by
    let U := univ.filter fun z => X i z = 1
    let V := univ.filter fun z => X i z = -1
    have d : Disjoint U V := by
      simp only [disjoint_left,U,V,mem_filter]
      intro z h k
      linarith [h.2,k.2]
    have mem : x ∈ U ∪ V := by
      by_contra h
      have l := sum_le_sum_of_subset_of_nonneg (subset_univ (insert x (U ∪ V)))
        (fun y _ _ => P.pos y)
      rw [sum_insert h,sum_union d,P.total] at l
      change P.w x + (mass P U + mass P V) ≤ 1 at l
      rw [show mass P U = 1/2 from plus i,show mass P V = 1/2 from minus i] at l
      exact hx (by linarith [P.pos x])
    simp only [U,V,mem_union,mem_filter,mem_univ,true_and] at mem
    rcases mem with e|e <;> norm_num [Y,e]
  have dy : Independent P Y := fun f => ind (fun i z => f i (if z = 1 then 1 else -1))
  have py (i) : mass P (univ.filter fun x => Y i x = 1) = 1/2 := by
    simpa [Y,show (-1:ℝ) ≠ 1 by norm_num] using plus i
  refine le_trans (le_of_eq ?_) (signs P hn Y dy (by intro i x; unfold Y; split <;> simp) py t ht)
  unfold mass
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : P.w x = 0
  · simp [hx]
  · simp only [supported x hx]

/-- prob.finite.hoeffding.proof. All three conclusions for any finite law. -/
theorem hoeffding :
    (∀ (X : Ω → ℝ) (a b : ℝ), (∀ x, X x ∈ Set.Icc a b) → avg P X = 0 →
      ∀ s : ℝ, avg P (fun x => exp (s*X x)) ≤ exp (s^2*(b-a)^2/8)) ∧
    (∀ (n : ℕ) (X : Fin n → Ω → ℝ), Independent P X → ∀ a b : Fin n → ℝ,
      (∀ i x, X i x ∈ Set.Icc (a i) (b i)) → ∀ c : ℝ, c = ∑ i, (b i-a i)^2 →
      0 < c → ∀ t : ℝ, 0 ≤ t →
      mass P (univ.filter fun x => t ≤ (∑ i, X i x) - avg P (fun y => ∑ i, X i y)) ≤
        exp (-2*t^2/c)) ∧
    (∀ n : ℕ, 0 < n → ∀ X : Fin n → Ω → ℝ, Independent P X →
      (∀ i, mass P (univ.filter fun x => X i x = 1) = 1/2) →
      (∀ i, mass P (univ.filter fun x => X i x = -1) = 1/2) →
      ∀ t : ℝ, 0 ≤ t →
        mass P (univ.filter fun x => t ≤ ∑ i, X i x) ≤ exp (-t^2/(2*n))) :=
  ⟨one P,fun _ => independentSum P,fun _ => fairSigns P⟩
