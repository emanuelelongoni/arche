import Mathlib
namespace Arche.Lessons.EllipticCurves.Reduction
variable {p : ℕ} [Fact p.Prime]

lemma dominant {q r : ℚ} (hq : q ≠ 0) (lt : padicValRat p q < padicValRat p r) :
    q+r ≠ 0 ∧ padicValRat p (q+r) = padicValRat p q := by
  have n : q+r ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e, padicValRat.neg] at lt
    exact lt_irrefl _ lt
  refine ⟨n,?_⟩
  by_cases hr : r=0
  · simp [hr]
  exact padicValRat.add_eq_of_lt n hq hr lt

/-- nt.elliptic.reduction.proof (a), including the valuations in the new chart. -/
theorem denominators {x y : ℚ} {a b : ℤ} (e : y^2=x^3+a*x+b)
    (hx : padicValRat p x < 0) :
    ∃ s : ℤ, 1 ≤ s ∧ padicValRat p x = -2*s ∧ padicValRat p y = -3*s ∧
      padicValRat p (x/y)=s ∧ padicValRat p (1/y)=3*s ∧
      1/y=(x/y)^3+a*(x/y)*(1/y)^2+b*(1/y)^3 := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  have low : padicValRat p (x^3) = 3*padicValRat p x := by rw [padicValRat.pow]; norm_num
  have mid : padicValRat p (x^3) < padicValRat p (a*x) := by
    rw [low]
    by_cases ha : (a:ℚ)=0
    · simp [ha]; omega
    rw [padicValRat.mul ha nx, padicValRat.of_int]
    omega
  obtain ⟨nn,he⟩ := dominant (pow_ne_zero 3 nx) mid
  have last : padicValRat p (x^3+a*x) < padicValRat p b := by
    rw [he,low,padicValRat.of_int]
    omega
  obtain ⟨ny,hy⟩ := dominant nn last
  rw [← e] at ny hy
  rw [padicValRat.pow, he, low] at hy
  norm_num at hy
  have yn : y ≠ 0 := fun h => ny (by simp [h])
  refine ⟨padicValRat p x - padicValRat p y, by omega, by omega, by omega,
    padicValRat.div nx yn, ?_, ?_⟩
  · rw [padicValRat.div one_ne_zero yn]
    simp
    omega
  · field_simp
    linear_combination e

/-- nt.elliptic.reduction.proof step 2, the divided difference before cancellation. -/
theorem secant {a b t u w z : ℚ} (h : w=t^3+a*t*w^2+b*w^3)
    (k : z=u^3+a*u*z^2+b*z^3) :
    (w-z)*(1-a*u*(w+z)-b*(w^2+w*z+z^2))=(t-u)*(t^2+t*u+u^2+a*w^2) := by
  linear_combination h-k

/-- nt.elliptic.reduction.proof step 2, coefficients after inserting the line. -/
theorem line (a b l m t : ℚ) :
    t^3+a*t*(l*t+m)^2+b*(l*t+m)^3-(l*t+m) =
    (1+a*l^2+b*l^3)*t^3+(2*a*l*m+3*b*l^2*m)*t^2+
      (a*m^2+3*b*l*m^2-l)*t+(b*m^3-m) := by ring

-- padicValRat assigns zero to zero, so include zero explicitly.
def High (p : ℕ) (n : ℤ) (q : ℚ) : Prop := q=0 ∨ n ≤ padicValRat p q

variable {n m : ℤ} {q z : ℚ}
omit [Fact p.Prime] in
lemma High.lower (h : High p n q) (e : m ≤ n) : High p m q :=
  h.imp_right (le_trans e)

lemma High.mul (h : High p n q) (k : High p m z) : High p (n+m) (q*z) := by
  by_cases a : q=0
  · exact Or.inl (by rw [a,zero_mul])
  by_cases b : z=0
  · exact Or.inl (by rw [b,mul_zero])
  right
  rw [padicValRat.mul a b]
  exact add_le_add (h.resolve_left a) (k.resolve_left b)

lemma High.add (h : High p n q) (k : High p n z) : High p n (q+z) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases k with rfl|k
  · rw [add_zero]; exact Or.inr h
  by_cases e : q+z=0
  · exact Or.inl e
  exact Or.inr ((le_min h k).trans (padicValRat.min_le_padicValRat_add e))

omit [Fact p.Prime] in
lemma High.neg (h : High p n q) : High p n (-q) := by
  simpa [High,padicValRat.neg] using h

omit [Fact p.Prime] in
lemma High.int (a : ℤ) : High p 0 a :=
  Or.inr (by rw [padicValRat.of_int]; omega)

lemma High.unit (h : High p n q) (hn : 0<n) :
    1+q ≠ 0 ∧ padicValRat p (1+q)=0 := by
  rcases h with rfl|h
  · simp
  simpa using dominant (p:=p) (q:=1) (r:=q) one_ne_zero (by simpa using hn.trans_le h)

lemma High.divide (h : High p n q) (k : High p m z) (hm : 0 < m) :
    High p n (q/(1+z)) := by
  rcases h with rfl|h
  · exact Or.inl (zero_div _)
  by_cases e : q=0
  · exact Or.inl (by rw [e,zero_div])
  right
  rwa [padicValRat.div e (k.unit hm).1,(k.unit hm).2,sub_zero]

/-- nt.elliptic.reduction.proof step 2, slope, intercept and Vieta bounds
for the divided difference, also specialised to a repeated point. -/
theorem bounds (a b : ℤ) {r : ℤ} (hr : 1 ≤ r) {t u w v : ℚ}
    (ht : High p r t) (hu : High p r u) (hw : High p (3*r) w) (hv : High p (3*r) v) :
    let D := 1-a*u*(w+v)-b*(w^2+w*v+v^2)
    let l := (t^2+t*u+u^2+a*w^2)/D
    let c := w-l*t
    let B := 1+a*l^2+b*l^3
    let S := -(2*a*l*c+3*b*l^2*c)/B
    D ≠ 0 ∧ High p (2*r) l ∧ High p (3*r) c ∧ B ≠ 0 ∧ High p (5*r) S ∧
      High p r (S-t-u) ∧ High p (3*r) (l*(S-t-u)+c) := by
  intro D l c B S
  have ha := High.int (p:=p) a
  have hb := High.int (p:=p) b
  have ww := hw.mul hw
  have vv := hv.mul hv
  have den := (((ha.mul hu).mul (hw.add hv)).neg).add
    ((hb.mul ((ww.add (hw.mul hv)).add vv)).neg.lower (by omega))
  have de : D=1+(-(a*u*(w+v)) + -(b*(w*w+w*v+v*v))) := by unfold D; ring
  have hl : High p (2*r) l := by
    unfold l
    rw [de,sq,sq,sq]
    exact (((((ht.mul ht).add (ht.mul hu)).add (hu.mul hu)).add
      ((ha.mul ww).lower (by omega))).divide den (by omega)).lower (by omega)
  have hc : High p (3*r) c := by
    unfold c
    rw [sub_eq_add_neg]
    exact hw.add (((hl.mul ht).neg).lower (by omega))
  have ll := hl.mul hl
  have lead := (ha.mul ll).add ((hb.mul (ll.mul hl)).lower (by omega))
  have be : B=1+(a*(l*l)+b*(l*l*l)) := by unfold B; ring
  have hs : High p (5*r) S := by
    unfold S
    rw [be,sq]
    have h2 : High p 0 2 := by exact_mod_cast (High.int (p:=p) 2)
    have h3 : High p 0 3 := by exact_mod_cast (High.int (p:=p) 3)
    have first := ((h2.mul ha).mul hl).mul hc
    have second := ((h3.mul hb).mul ll).mul hc
    exact (((first.add (second.lower (by omega))).neg.divide lead (by omega))).lower (by omega)
  have third : High p r (S-t-u) := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact ((hs.lower (by omega)).add ht.neg).add hu.neg
  exact ⟨de.symm ▸ (den.unit (by omega)).1,hl,hc,be.symm ▸ (lead.unit (by omega)).1,
    hs,third,((hl.mul third).lower (by omega)).add hc⟩

end Arche.Lessons.EllipticCurves.Reduction
