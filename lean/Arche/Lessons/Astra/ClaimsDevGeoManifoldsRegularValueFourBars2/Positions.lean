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
    exact Prod.ext e.2 (Prod.ext (mul_div_cancel₀ _ (by have := ha.trans hd; positivity : 2*d ≠ 0)) r.2.2)
  continuous_toFun := by unfold encode; fun_prop
  continuous_invFun := by
    have h : 0 < d := ha.trans hd
    have hn (q : Model a b c d) : 2*q.val.1 ≠ 0 := mul_ne_zero two_ne_zero (pos ha hd q).ne'
    unfold decode
    dsimp only
    apply Continuous.subtype_mk
    fun_prop (disch := first | exact hn | intro q; exact hn q | positivity)

abbrev U := {z : ℝ × ℝ // z.1^2+z.2^2 = 1}

def unitCircle : Circle ≃ₜ U where
  toFun z := ⟨((z : ℂ).re, (z : ℂ).im), by
    simpa [Complex.normSq_apply, sq] using
      (Complex.normSq_eq_norm_sq (z : ℂ)).trans (by simp : ‖(z : ℂ)‖ ^ 2 = 1)⟩
  invFun z := ⟨⟨z.val.1,z.val.2⟩, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_def]
    simp [Complex.normSq_apply, ← sq, z.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtypeVal

abbrev One := Model 4 4 5 6
abbrev Two := Model 1 4 4 4

lemma one_iff (s w k : ℝ) :
    (w^2 = (s-((4:ℝ)-6)^2)*((4+6)^2-s) ∧ k^2 = (s-(4-5)^2)*((4+5)^2-s)) ↔
    w^2 = (s-4)*(100-s) ∧ k^2 = (s-1)*(81-s) := by norm_num

lemma oneBounds (q : One) : 4 ≤ q.val.1 ∧ q.val.1 ≤ 81 := by
  have h := (one_iff _ _ _).mp q.property
  exact ⟨(bounds h.1 (by norm_num)).1,(bounds h.2 (by norm_num)).2⟩

def oneBack (z : U) : One :=
  let s := 4+77*z.val.1^2
  ⟨(s,z.val.1*Real.sqrt (77*(100-s)),z.val.2*Real.sqrt (77*(s-1))), by
    have e := z.property
    have f : 81-s = 77*z.val.2^2 := by unfold s; linarith
    apply (one_iff ..).mpr
    rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg z.val.2]),
      mul_pow, Real.sq_sqrt (by unfold s; nlinarith [sq_nonneg z.val.1]), f]
    unfold s
    constructor <;> ring⟩

lemma oneScale (q : One) :
    (q.val.2.1 / Real.sqrt (77*(100-q.val.1)))^2 = (q.val.1-4)/77 ∧
    (q.val.2.2 / Real.sqrt (77*(q.val.1-1)))^2 = (81-q.val.1)/77 := by
  have h := (one_iff _ _ _).mp q.property
  obtain ⟨l,r⟩ := oneBounds q
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), h.1,h.2]
  have e : 0 < 100-q.val.1 := by linarith
  have f : 0 < q.val.1-1 := by linarith
  constructor <;> field_simp

def oneFwd (q : One) : U :=
  ⟨(q.val.2.1 / Real.sqrt (77*(100-q.val.1)), q.val.2.2 / Real.sqrt (77*(q.val.1-1))), by
    dsimp
    rw [(oneScale q).1,(oneScale q).2]
    ring⟩

def oneEquiv : U ≃ One where
  toFun := oneBack
  invFun := oneFwd
  left_inv z := by
    have h := oneBounds (oneBack z)
    change 4 ≤ 4+77*z.val.1^2 ∧ 4+77*z.val.1^2 ≤ 81 at h
    apply Subtype.ext
    exact Prod.ext (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by linarith)).ne')
      (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by linarith)).ne')
  right_inv q := by
    have h := oneBounds q
    have e : 4+77*(oneFwd q).val.1^2 = q.val.1 := by
      unfold oneFwd
      dsimp
      rw [(oneScale q).1]
      ring
    apply Subtype.ext
    dsimp only [oneBack]
    rw [e]
    exact Prod.ext rfl (Prod.ext (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by linarith)).ne')
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by linarith)).ne'))

def circleOne : Circle ≃ₜ One :=
  Continuous.homeoOfEquivCompactToT2 (f := unitCircle.toEquiv.trans oneEquiv) (by
    change Continuous (oneBack ∘ unitCircle)
    apply Continuous.comp _ unitCircle.continuous
    unfold oneBack
    dsimp only
    apply Continuous.subtype_mk
    fun_prop)

lemma twoEq (q : Two) : q.val.2.1^2 = (q.val.1-9)*(25-q.val.1) ∧
    q.val.2.2^2 = q.val.1*(64-q.val.1) := by
  have h := q.property
  norm_num at h
  exact h

def branch (i : Fin 2) : ℝ := if i = 0 then -1 else 1

lemma branchSq (i : Fin 2) : branch i ^ 2 = 1 := by unfold branch; split <;> norm_num

def twoBack (p : Fin 2 × U) : Two :=
  let s := 17+8*p.2.val.1
  ⟨(s,8*p.2.val.2,branch p.1 * Real.sqrt (s*(64-s))), by
    have h : 8^2*p.2.val.2^2 = (s-9)*(25-s) := by
      unfold s
      linear_combination 64*p.2.property
    rw [← mul_pow] at h
    obtain ⟨l,r⟩ := bounds h (by norm_num)
    norm_num
    exact ⟨h, by rw [mul_pow,branchSq, one_mul, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]⟩⟩

lemma twoBij : Function.Bijective twoBack := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have eq := congrArg Subtype.val h
    simp only [twoBack, Prod.mk.injEq] at eq
    obtain ⟨e,f,g⟩ := eq
    have e' : x = y := Subtype.ext (Prod.ext (by linarith : x.val.1 = y.val.1)
      (by linarith : x.val.2 = y.val.2))
    subst y
    have h' := bounds (twoEq (twoBack (i,x))).1 (by norm_num)
    change 9 ≤ 17+8*x.val.1 ∧ 17+8*x.val.1 ≤ 25 at h'
    have t : branch i = branch j := mul_right_cancel₀
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))).ne' g
    have ij : i = j := by fin_cases i <;> fin_cases j <;> norm_num [branch] at *
    rw [ij]
  · intro q
    obtain ⟨h,k⟩ := twoEq q
    let z : U := ⟨((q.val.1-17)/8,q.val.2.1/8), by dsimp; linear_combination h/64⟩
    have e : 17+8*z.val.1 = q.val.1 := by dsimp [z]; ring
    have f : 8*z.val.2 = q.val.2.1 := by dsimp [z]; ring
    refine ⟨(if q.val.2.2 < 0 then 0 else 1,z), ?_⟩
    apply Subtype.ext
    dsimp only [twoBack]
    rw [e,f,← k, Real.sqrt_sq_eq_abs]
    split
    · rename_i n
      simp [branch, abs_of_neg n]
    · rename_i n
      simp [branch, abs_of_nonneg (not_lt.mp n)]

def circleTwo : Fin 2 × Circle ≃ₜ Two :=
  Continuous.homeoOfEquivCompactToT2
    (f := ((Homeomorph.refl (Fin 2)).prodCongr unitCircle).toEquiv.trans
      (Equiv.ofBijective twoBack twoBij)) (by
    change Continuous (twoBack ∘ ((Homeomorph.refl (Fin 2)).prodCongr unitCircle))
    apply Continuous.comp _ (Homeomorph.continuous _)
    have hb : Continuous branch := continuous_of_discreteTopology
    unfold twoBack
    dsimp only
    apply Continuous.subtype_mk
    fun_prop)

theorem certificate :
    Nonempty (Pos 1 4 4 4 ≃ₜ Fin 2 × Circle) ∧ Nonempty (Pos 4 4 5 6 ≃ₜ Circle) ∧
    IsEmpty (Pos 1 2 3 8) := by
  refine ⟨⟨(coordinates (by norm_num) (by norm_num)).trans circleTwo.symm⟩,
    ⟨(coordinates (by norm_num) (by norm_num)).trans circleOne.symm⟩, ⟨fun p => ?_⟩⟩
  let q := encode p
  have l := (bounds q.property.1 (by norm_num)).1
  have r := (bounds q.property.2 (by norm_num)).2
  linarith

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Positions
