import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsConstructible1.Twins

open Polynomial Real

/-- The same two coefficients work at both inputs: changing the sign of
the radical commutes with evaluation of any polynomial over F. -/
lemma simultaneous (F : Subfield ℝ) (d p q : F) (hd : 0 < (d : ℝ)) (P : F[X]) :
    ∃ a b : F, aeval (p + q * √(d : ℝ)) P = (a : ℝ) + b * √(d : ℝ) ∧
      aeval ((p : ℝ) - q * √(d : ℝ)) P = (a : ℝ) - b * √(d : ℝ) := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨c,0,by simp; rfl⟩
  | add P Q hP hQ =>
    obtain ⟨a,b,u,v⟩ := hP
    obtain ⟨s,t,r,w⟩ := hQ
    exact ⟨a+s,b+t,by simp [u,v,r,w]; constructor <;> ring⟩
  | monomial n c ih =>
    obtain ⟨a,b,u,v⟩ := ih
    refine ⟨a*p + b*q*d,a*q+b*p,?_⟩
    rw [pow_succ,← mul_assoc, map_mul, u, map_mul, v, aeval_X, aeval_X]
    push_cast
    constructor <;> linear_combination (b : ℝ) * q * Real.sq_sqrt hd.le

lemma outside {F : Subfield ℝ} (d : F) (hd : 0 < (d : ℝ)) (ns : ¬ IsSquare d) :
    √(d : ℝ) ∉ F := by
  intro h
  apply ns
  refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
  exact (Real.mul_self_sqrt hd.le).symm

/-- Equations cannot tell twins apart. -/
theorem twins (F : Subfield ℝ) (d p q : F) (hd : 0 < (d : ℝ)) (ns : ¬ IsSquare d)
    (P : F[X]) (root : aeval ((p : ℝ) + q * √(d : ℝ)) P = 0) :
    aeval ((p : ℝ) - q * √(d : ℝ)) P = 0 := by
  obtain ⟨a,b,u,v⟩ := simultaneous F d p q hd P
  rw [root] at u
  have hb : (b : ℝ) = 0 := by
    by_contra hn
    have e : √(d : ℝ) = -(a : ℝ) / b := (eq_div_iff hn).mpr (by linarith)
    exact outside d hd ns (e.symm ▸ F.div_mem (F.neg_mem a.property) b.property)
  rw [hb,zero_mul,add_zero] at u
  rw [v,hb,zero_mul,sub_zero,u.symm]

/-- Finite staircases. Each step takes the smallest real subfield
containing the previous one and the chosen positive square root. -/
inductive Stair : Subfield ℝ → Prop
  | ground : Stair (algebraMap ℚ ℝ).fieldRange
  | step {F : Subfield ℝ} (prev : Stair F) (d : F) (pos : 0 < (d : ℝ)) :
      Stair (Subfield.closure (insert (√(d : ℝ)) (F : Set ℝ)))

lemma normal {F : Subfield ℝ} (d : F) (hd : 0 < (d : ℝ)) (ns : ¬ IsSquare d)
    {z : ℝ} (hz : z ∈ Subfield.closure (insert (√(d : ℝ)) (F : Set ℝ))) :
    ∃ p q : F, z = (p : ℝ) + q * √(d : ℝ) := by
  induction hz using Subfield.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact ⟨0,1,by simp⟩
    · exact ⟨⟨x,h⟩,0,by simp⟩
  | one => exact ⟨1,0,by simp⟩
  | add x y _ _ u v =>
    obtain ⟨p,q,rfl⟩ := u
    obtain ⟨s,t,rfl⟩ := v
    exact ⟨p+s,q+t,by push_cast; ring⟩
  | neg x _ u =>
    obtain ⟨p,q,rfl⟩ := u
    exact ⟨-p,-q,by push_cast; ring⟩
  | inv x _ u =>
    by_cases h : x = 0
    · exact ⟨0,0,by simp [h]⟩
    obtain ⟨p,q,rfl⟩ := u
    have hn : (p : ℝ) - q * √(d : ℝ) ≠ 0 := by
      intro he
      by_cases hq : (q : ℝ) = 0
      · simp [hq] at he h
        exact h he
      have e : √(d : ℝ) = (p : ℝ) / q := (eq_div_iff hq).mpr (by linarith)
      exact outside d hd ns (e.symm ▸ F.div_mem p.property q.property)
    have eq : (p : ℝ)^2 - q^2 * (d : ℝ) = ((p : ℝ) + q * √(d : ℝ)) *
        ((p : ℝ) - q * √(d : ℝ)) := by
      linear_combination (q : ℝ)^2 * Real.sq_sqrt hd.le
    refine ⟨p / (p^2-q^2*d), -q / (p^2-q^2*d), ?_⟩
    push_cast
    rw [eq]
    field_simp
    ring
  | mul x y _ _ u v =>
    obtain ⟨p,q,rfl⟩ := u
    obtain ⟨s,t,rfl⟩ := v
    refine ⟨p*s + q*t*d, p*t+q*s, ?_⟩
    push_cast
    linear_combination (q : ℝ) * t * Real.sq_sqrt hd.le

lemma third {a b c d x y : ℝ} (ha : a ≠ 0) (ne : x ≠ y)
    (hx : a*x^3 + b*x^2 + c*x + d = 0) (hy : a*y^3 + b*y^2 + c*y + d = 0) :
    let z := -b/a - (x+y)
    a*z^3 + b*z^2 + c*z + d = 0 := by
  intro z
  have e : a*(x^2 + x*y + y^2) + b*(x+y) + c = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(a*(x^2+x*y+y^2)+b*(x+y)+c) = 0 from
      by linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr ne)
  have sum : a*(z+x+y)+b = 0 := by unfold z; field_simp; ring
  linear_combination hx + (z-x)*e + (z-x)*(z-y)*sum

lemma formula (P : ℚ[X]) (hp : P.natDegree = 3) (x : ℝ) :
    aeval x P = (P.coeff 3 : ℝ)*x^3 + (P.coeff 2 : ℝ)*x^2 +
      (P.coeff 1 : ℝ)*x + (P.coeff 0 : ℝ) := by
  rw [aeval_eq_sum_range, hp]
  simp [Finset.sum_range_succ, Rat.smul_def]
  ring

/-- Descend by taking the third root: the sum of the two twins lies
one floor below, hence so does the remaining root. -/
theorem third_solution (P : ℚ[X]) (hp : P.natDegree = 3) (none : ∀ q : ℚ, P.eval q ≠ 0)
    {E : Subfield ℝ} (stair : Stair E) : ∀ z ∈ E, aeval z P ≠ 0 := by
  induction stair with
  | ground =>
    rintro z ⟨q,rfl⟩ hz
    rw [aeval_algebraMap_apply] at hz
    exact none q ((algebraMap ℚ ℝ).injective (hz.trans (map_zero _).symm))
  | @step F _ d hd ih =>
    intro z hz root
    by_cases old : √(d : ℝ) ∈ F
    · have h : Subfield.closure (insert (√(d : ℝ)) (F : Set ℝ)) ≤ F :=
        Subfield.closure_le.mpr (Set.insert_subset_iff.mpr ⟨old,Set.Subset.rfl⟩)
      exact ih z (h hz) root
    have ns : ¬ IsSquare d := by
      rintro ⟨r,e⟩
      apply old
      have sq : (d : ℝ) = (r : ℝ)^2 := by rw [e]; push_cast; ring
      rw [sq,Real.sqrt_sq_eq_abs]
      rcases le_total 0 (r : ℝ) with h|h
      · rw [abs_of_nonneg h]; exact r.property
      · rw [abs_of_nonpos h]; exact F.neg_mem r.property
    obtain ⟨p,q,rfl⟩ := normal d hd ns hz
    have other := twins F d p q hd ns (P.map (algebraMap ℚ F))
      (by rw [aeval_map_algebraMap]; exact root)
    rw [aeval_map_algebraMap] at other
    have ne : (p : ℝ) + q * √(d : ℝ) ≠ (p : ℝ) - q * √(d : ℝ) := by
      intro e
      have eq : (p : ℝ) + q * √(d : ℝ) = p := by linarith
      rw [eq] at root
      exact ih _ p.property root
    have ha : (P.coeff 3 : ℝ) ≠ 0 := by
      have h : P.coeff 3 ≠ 0 := by
        rw [← hp]
        exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hp)
      exact_mod_cast h
    rw [formula P hp] at root other
    have hz' := third ha ne root other
    dsimp only at hz'
    rw [show (p : ℝ) + q * √(d : ℝ) + (p - q * √(d : ℝ)) = (p : ℝ) + p by ring] at hz'
    refine ih _ (F.sub_mem (F.div_mem (F.neg_mem (SubfieldClass.ratCast_mem F (P.coeff 2)))
      (SubfieldClass.ratCast_mem F (P.coeff 3))) (F.add_mem p.property p.property)) ?_
    rw [formula P hp]
    exact hz'

end Arche.Lessons.Astra.ClaimsConstructible1.Twins
