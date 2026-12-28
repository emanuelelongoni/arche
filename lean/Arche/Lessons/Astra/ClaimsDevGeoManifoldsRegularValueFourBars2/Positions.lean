import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Positions

/-- Coordinates relative to the fixed hinge D. The hinges P, Q are (x,y), (u,v)
and A is (-d,0). -/
abbrev Pos (a b c d : ℝ) := {p : ℝ × ℝ × ℝ × ℝ //
  (p.1+d)^2+p.2.1^2 = a^2 ∧ (p.1-p.2.2.1)^2+(p.2.1-p.2.2.2)^2 = b^2 ∧
    p.2.2.1^2+p.2.2.2^2 = c^2}

/-- Squared diagonal and two signed doubled areas, each scaled by two. -/
abbrev Model (a b c d : ℝ) := {p : ℝ × ℝ × ℝ //
  p.2.1^2 = (p.1-(a-d)^2)*((a+d)^2-p.1) ∧
  p.2.2^2 = (p.1-(b-c)^2)*((b+c)^2-p.1)}

variable {a b c d : ℝ}

lemma bounds {s y l r : ℝ} (h : y^2 = (s-l)*(r-s)) (hl : l ≤ r) :
    l ≤ s ∧ s ≤ r := by
  constructor
  · by_contra! e
    exact (sq_nonneg y).not_gt (h.trans_lt
      (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  · by_contra! e
    exact (sq_nonneg y).not_gt (h.trans_lt
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

def encode (p : Pos a b c d) : Model a b c d :=
  ⟨(p.1.1^2+p.1.2.1^2, 2*d*p.1.2.1, 2*(p.1.1*p.1.2.2.2-p.1.2.1*p.1.2.2.1)), by
    rcases p with ⟨⟨x,y,u,v⟩, h1,h2,h3⟩
    dsimp at *
    constructor
    · linear_combination -((x+d)^2+y^2+a^2-2*(x^2+y^2+d^2))*h1
    · have e : x^2+y^2+c^2-b^2 = 2*(x*u+y*v) := by linear_combination h2-h3
      linear_combination (x^2+y^2+c^2-b^2+2*(x*u+y*v))*e + 4*(x^2+y^2)*h3⟩

lemma reconstruct {x y s t k : ℝ} (hs : x^2+y^2 = s) (hn : 0 < s)
    (hk : k^2 = (s-(b-c)^2)*((b+c)^2-s)) (ht : t = s+c^2-b^2) :
    let u := (x*t-y*k)/(2*s)
    let v := (y*t+x*k)/(2*s)
    (x-u)^2+(y-v)^2 = b^2 ∧ u^2+v^2 = c^2 ∧ 2*(x*v-y*u) = k := by
  have e : t^2+k^2 = 4*s*c^2 := by rw [ht,hk]; ring
  have f : ((x*t-y*k)/(2*s))^2 + ((y*t+x*k)/(2*s))^2 = c^2 := by
    field_simp
    linear_combination (t^2+k^2)*hs + s*e
  have g : 2*(x*((x*t-y*k)/(2*s))+y*((y*t+x*k)/(2*s))) = t := by
    field_simp
    linear_combination t*hs
  refine ⟨?_, f, ?_⟩
  · linear_combination hs + f - g - ht
  · field_simp
    linear_combination k*hs

lemma point {s w : ℝ} (hd : 0 < d) (hw : w^2 = (s-(a-d)^2)*((a+d)^2-s)) :
    let x := (a^2-d^2-s)/(2*d)
    let y := w/(2*d)
    (x+d)^2+y^2 = a^2 ∧ x^2+y^2 = s := by
  dsimp
  constructor <;> field_simp <;> linear_combination hw

lemma pos (ha : 0 < a) (hd : a < d) (q : Model a b c d) : 0 < q.val.1 :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (by linarith : a-d ≠ 0))
    (bounds q.property.1 (by nlinarith)).1

def decode (ha : 0 < a) (hd : a < d) (q : Model a b c d) : Pos a b c d :=
  let s := q.val.1
  let w := q.val.2.1
  let k := q.val.2.2
  let x := (a^2-d^2-s)/(2*d)
  let y := w/(2*d)
  let t := s+c^2-b^2
  ⟨(x,y,(x*t-y*k)/(2*s),(y*t+x*k)/(2*s)), by
    have e := point (ha.trans hd) q.property.1
    have r := reconstruct e.2 (pos ha hd q) q.property.2 (t := t) rfl
    exact ⟨e.1,r.1,r.2.1⟩⟩

lemma recover {x y u v : ℝ} (h1 : (x+d)^2+y^2 = a^2)
    (h2 : (x-u)^2+(y-v)^2 = b^2) (h3 : u^2+v^2 = c^2)
    (hd : 0 < d) (hs : 0 < x^2+y^2) :
    let s := x^2+y^2
    let w := 2*d*y
    let k := 2*(x*v-y*u)
    let X := (a^2-d^2-s)/(2*d)
    let Y := w/(2*d)
    let t := s+c^2-b^2
    (X,Y,(X*t-Y*k)/(2*s),(Y*t+X*k)/(2*s)) = (x,y,u,v) := by
  have e : (a^2-d^2-(x^2+y^2))/(2*d) = x := by field_simp; linear_combination -h1
  have f : 2*d*y/(2*d) = y := by field_simp
  have g : x^2+y^2+c^2-b^2 = 2*(x*u+y*v) := by linear_combination h2-h3
  dsimp
  rw [e,f,g]
  simp only [Prod.mk.injEq, true_and]
  constructor <;> field_simp <;> ring

def coordinates (ha : 0 < a) (hd : a < d) : Pos a b c d ≃ₜ Model a b c d where
  toFun := encode
  invFun := decode ha hd
  left_inv p := Subtype.ext (recover p.property.1 p.property.2.1 p.property.2.2
    (ha.trans hd) (pos ha hd (encode p)))
  right_inv q := by
    have e := point (ha.trans hd) q.property.1
    have r := reconstruct e.2 (pos ha hd q) q.property.2 rfl
    apply Subtype.ext
    exact Prod.ext e.2 (Prod.ext (mul_div_cancel₀ _ (by positivity : 2*d ≠ 0)) r.2.2)
  continuous_toFun := by unfold encode; fun_prop
  continuous_invFun := by
    have h : 0 < d := ha.trans hd
    unfold decode
    fun_prop (disch := intros; first | positivity | exact mul_ne_zero (by norm_num) (pos ha hd _).ne')
