import Mathlib
open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.Parallels

def vert (c : ℝ) : Set ℍ := {z | z.re = c}
def sq (z : ℍ) (c : ℝ) := (z.re-c)^2+z.im^2
def circ (c r : ℝ) : Set ℍ := {z | sq z c = r^2}
def Line (m : Set ℍ) := (∃ c, m = vert c) ∨ ∃ c r, 0 < r ∧ m = circ c r
def family (z : ℍ) (m : Set ℍ) (b : Prop) :=
  {l | Line l ∧ z ∈ l ∧ (Disjoint l m ↔ b)}

def point (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩
lemma positive (z : ℍ) (c : ℝ) : 0 < sq z c :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)

def through (z : ℍ) (c : ℝ) : Set ℍ := {w | sq w c = sq z c}

lemma throughLine (z : ℍ) (c : ℝ) : Line (through z c) := by
  right
  refine ⟨c,√(sq z c), Real.sqrt_pos.2 (positive z c), ?_⟩
  unfold circ through
  rw [Real.sq_sqrt (positive z c).le]

lemma distinct (z : ℍ) : Function.Injective (through z) := by
  intro c d h
  let r := √(sq z c)
  have hr : 0 < r := Real.sqrt_pos.2 (positive z c)
  have eq := Real.sq_sqrt (positive z c).le
  change r^2 = sq z c at eq
  have aux (x y : ℝ) (hy : 0 < y) (e : (x-c)^2+y^2 = sq z c) :
      (x-d)^2+y^2 = sq z d := by
    have mem : point x y hy ∈ through z c := e
    rw [h] at mem
    exact mem
  have a := aux c r hr (by linarith)
  have b := aux (c+3*r/5) (4*r/5) (by positivity) (by linarith)
  apply mul_right_cancel₀ hr.ne'
  linarith

lemma standard (z : ℍ) (hz : 0 < z.re) (b : Prop) :
    (family z (vert 0) b).Infinite := by
  let k := (z.re^2+z.im^2)/(2*z.re)
  have hk : k*(2*z.re) = z.re^2+z.im^2 := div_mul_cancel₀ _ (by positivity)
  have test (c : ℝ) : Disjoint (through z c) (vert 0) ↔ k ≤ c := by
    rw [Set.disjoint_left]
    constructor
    · intro h
      by_contra! hlt
      have pos : 0 < sq z c - c^2 := by
        unfold sq
        nlinarith [mul_lt_mul_of_pos_right hlt hz]
      apply h (a := point 0 _ (Real.sqrt_pos.mpr pos)) _ rfl
      change (0-c)^2 + (√(sq z c - c^2))^2 = sq z c
      rw [Real.sq_sqrt pos.le]; ring
    · intro h w hw hw0
      change sq w c = sq z c at hw
      change w.re = 0 at hw0
      unfold sq at hw
      rw [hw0] at hw
      nlinarith [mul_le_mul_of_nonneg_right h hz.le, sq_pos_of_pos w.im_pos]
  by_cases hb : b
  · have many := (Set.Ici_infinite k).image (distinct z).injOn
    apply many.mono
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨throughLine z c,rfl,(test c).trans (iff_of_true hc hb)⟩
  let center (y : ℝ) := (z.re^2+z.im^2-y^2)/(2*z.re)
  have he (y) : center y * (2*z.re) = z.re^2+z.im^2-y^2 :=
    div_mul_cancel₀ _ (by positivity)
  have inj : InjOn (fun y => through z (center y)) (Ioi 0) := by
    intro x hx y hy eq
    have e := distinct z eq
    have a := he x
    rw [e] at a
    change 0 < x at hx
    change 0 < y at hy
    nlinarith [he y]
  apply ((Set.Ioi_infinite (0 : ℝ)).image inj).mono
  rintro _ ⟨y,hy,rfl⟩
  have meet : point 0 y hy ∈ through z (center y) := by
    change (0-center y)^2+y^2 = (z.re-center y)^2+z.im^2
    linarith [he y]
  exact ⟨throughLine z _,rfl,iff_of_false
    (fun h => Set.disjoint_left.mp h meet (show point 0 y hy ∈ vert 0 from rfl)) hb⟩

/-- Completing the square for a nonempty proper locus. -/
lemma locus (A B C : ℝ) (m : Set ℍ)
    (e : ∀ z : ℍ, z ∈ m ↔ A * sq z 0 + B*z.re + C = 0)
    (hne : m.Nonempty) (hp : m ≠ univ) : Line m := by
  obtain ⟨w,hw⟩ := hne
  replace hw := (e w).mp hw
  by_cases ha : A = 0
  · have hb : B ≠ 0 := by
      intro h
      apply hp
      ext z
      simp [e, ha, h, show C = 0 by simpa [ha,h] using hw]
    left
    refine ⟨w.re, ?_⟩
    ext z
    rw [e]
    change _ ↔ z.re = w.re
    rw [ha] at hw ⊢
    exact ⟨fun h => mul_left_cancel₀ hb (by linarith), fun h => by rw [h]; linarith⟩
  let c := -B/(2*A)
  have hc : c*(2*A) = -B := div_mul_cancel₀ _ (by positivity)
  suffices m = through w c by rw [this]; exact throughLine w c
  ext z
  rw [e]
  change _ ↔ sq z c = sq w c
  unfold sq at *
  constructor
  · intro h
    apply mul_left_cancel₀ ha
    linear_combination h - hw + (w.re-z.re)*hc
  · intro h
    linear_combination A*h + hw + (z.re-w.re)*hc

lemma pull (F : ℍ → ℍ) (sur : Function.Surjective F)
    (lines : ∀ l, Line l → (F ⁻¹' l).Nonempty → F ⁻¹' l ≠ univ → Line (F ⁻¹' l))
    (z : ℍ) (m : Set ℍ) (b : Prop) (h : (family (F z) m b).Infinite) :
    (family z (F ⁻¹' m) b).Infinite := by
  apply (h.image (Set.preimage_injective.mpr sur).injOn).mono
  rintro _ ⟨l,⟨hl,hz,hd⟩,rfl⟩
  have prop : F ⁻¹' l ≠ univ := by
    intro he
    have all (x : ℍ) : x ∈ l := by
      obtain ⟨y,rfl⟩ := sur x
      exact show y ∈ F ⁻¹' l by rw [he]; trivial
    rcases hl with ⟨c,rfl⟩|⟨c,r,hr,rfl⟩
    · have h : c+1 = c := all (point (c+1) 1 one_pos)
      linarith
    · have h : (c-c)^2+(r+1)^2 = r^2 := all (point c (r+1) (by positivity))
      nlinarith
  refine ⟨lines l hl ⟨z,hz⟩ prop,hz,Iff.trans ?_ hd⟩
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := sur x
    exact fun a b => h (a := y) a b
  · exact fun h x => h (a := F x)

def affine (a d : ℝ) (z : ℍ) := point (a*z.re+d) z.im z.im_pos

lemma vertical (z : ℍ) (c : ℝ) (hz : z.re ≠ c) (b : Prop) :
    (family z (vert c) b).Infinite := by
  obtain ⟨a,ha,hpos⟩ : ∃ a : ℝ, a^2 = 1 ∧ 0 < a*(z.re-c) := by
    rcases lt_or_gt_of_ne hz with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  let F := affine a (-a*c)
  have fx (w : ℍ) : (F w).re = a*w.re + -a*c := rfl
  have sur : Function.Surjective F := by
    intro w
    refine ⟨point (a*w.re+c) w.im w.im_pos, UpperHalfPlane.ext (Complex.ext ?_ rfl)⟩
    change a*(a*w.re+c)+ -a*c = w.re
    linear_combination w.re*ha
  have em : vert c = F ⁻¹' vert 0 := by
    ext w
    change w.re = c ↔ a*w.re+ -a*c = 0
    rw [show a*w.re+ -a*c = a*(w.re-c) by ring, mul_eq_zero,
      or_iff_right (show a ≠ 0 by intro h; rw [h] at ha; norm_num at ha), sub_eq_zero]
  rw [em]
  apply pull F sur _ z _ b (standard _ (by rw [fx]; linarith) b)
  rintro _ (⟨u,rfl⟩|⟨u,r,_,rfl⟩) hn hp
  · apply locus 0 a (-a*c-u) _ _ hn hp
    intro w
    change a*w.re+ -a*c = u ↔ _
    constructor <;> intro h <;> linarith
  · apply locus 1 (2*(-a*c-u)*a) ((-a*c-u)^2-r^2) _ _ hn hp
    intro w
    change (a*w.re+ -a*c-u)^2+w.im^2 = r^2 ↔ _
    unfold sq
    constructor <;> intro h
    · linear_combination h - w.re^2*ha
    · linear_combination h + w.re^2*ha

def invPt (z : ℍ) := point (z.re / sq z 0) (z.im / sq z 0)
  (div_pos z.im_pos (positive z 0))

lemma invSq (z : ℍ) : sq (invPt z) 0 = 1 / sq z 0 := by
  change (z.re / sq z 0 - 0)^2 + (z.im / sq z 0)^2 = _
  have hn := (positive z 0).ne'
  field_simp
  unfold sq
  ring

lemma invert (z : ℍ) (c : ℝ) (r : ℝ) (hr : 0 < r)
    (hz : z ∉ circ c r) (b : Prop) : (family z (circ c r) b).Infinite := by
  let u := c-r
  let F (w : ℍ) := invPt (affine 1 (-u) w)
  have sur : Function.Surjective F := by
    intro w
    refine ⟨point ((invPt w).re+u) (invPt w).im (invPt w).im_pos, ?_⟩
    have e : affine 1 (-u) (point ((invPt w).re+u) (invPt w).im (invPt w).im_pos) = invPt w := by
      apply UpperHalfPlane.ext
      refine Complex.ext ?_ rfl
      change 1*((invPt w).re+u)+ -u = (invPt w).re
      ring
    unfold F
    rw [e]
    have hn := (positive w 0).ne'
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change w.re / sq w 0 / sq (invPt w) 0 = w.re
      rw [invSq]; field_simp
    · change w.im / sq w 0 / sq (invPt w) 0 = w.im
      rw [invSq]; field_simp
  have fx (w : ℍ) : (F w).re = (w.re-u)/sq w u := by
    change (1*w.re+ -u)/((1*w.re+ -u-0)^2+w.im^2) = _
    simp [sq,sub_eq_add_neg]
  have fs (w : ℍ) : sq (F w) 0 = 1/sq w u := by
    unfold F
    rw [invSq]
    change 1/((1*w.re+ -u-0)^2+w.im^2) = _
    simp [sq,sub_eq_add_neg]
  have em : circ c r = F ⁻¹' vert (1/(2*r)) := by
    ext w
    change sq w c = r^2 ↔ (F w).re = _
    rw [fx, div_eq_div_iff (positive w u).ne' (by positivity)]
    unfold sq
    dsimp [u]
    constructor <;> intro h <;> linarith
  rw [em] at hz ⊢
  apply pull F sur _ z _ b (vertical (F z) _ hz b)
  rintro _ (⟨v,rfl⟩|⟨v,s,_,rfl⟩) hn hp
  · apply locus (-v) (1+2*v*u) (-u-v*u^2) _ _ hn hp
    intro w
    change (F w).re = v ↔ _
    rw [fx,div_eq_iff (positive w u).ne']
    unfold sq
    constructor <;> intro h <;> linarith
  · let k := v^2-s^2
    apply locus k (-2*v-2*k*u) (1+2*v*u+k*u^2) _ _ hn hp
    intro w
    change sq (F w) v = s^2 ↔ _
    rw [show sq (F w) v = sq (F w) 0 - 2*v*(F w).re+v^2 by unfold sq; ring, fs, fx]
    have ne := (positive w u).ne'
    field_simp
    unfold sq
    dsimp [k]
    constructor <;> intro h <;> linarith

/-- geo.hyperbolic.parallels.proof. True selects disjoint lines, False secants. -/
theorem parallels (m : Set ℍ) (hm : Line m) (z : ℍ) (hz : z ∉ m) :
    (family z m True).Infinite ∧ (family z m False).Infinite := by
  rcases hm with ⟨c,rfl⟩|⟨c,r,hr,rfl⟩
  · exact ⟨vertical z c hz _, vertical z c hz _⟩
  · exact ⟨invert z c r hr hz _, invert z c r hr hz _⟩

lemma changeLine (g : SL(2, ℝ)) (m : Set ℍ) (hm : Line m) :
    Line ((fun z : ℍ => g • z) ⁻¹' m) := by
  obtain ⟨A,B,C,eq,hn,hp⟩ : ∃ A B C : ℝ,
      (∀ w : ℍ, w ∈ m ↔ A*sq w 0+B*w.re+C = 0) ∧ m.Nonempty ∧ m ≠ univ := by
    rcases hm with ⟨c,rfl⟩|⟨c,r,hr,rfl⟩
    · refine ⟨0,1,-c,?_,⟨point c 1 one_pos,rfl⟩,?_⟩
      · intro w; simp [vert,sub_eq_add_neg, ← sub_eq_zero]
      · intro e
        have h : point (c+1) 1 one_pos ∈ vert c := by rw [e]; trivial
        change c+1 = c at h
        linarith
    · refine ⟨1,-2*c,c^2-r^2,?_,⟨point c r hr,?_⟩,?_⟩
      · intro w; change sq w c = r^2 ↔ _
        unfold sq
        constructor <;> intro h <;> linarith
      · change (c-c)^2+r^2 = r^2; ring
      · intro e
        have h : point c (r+1) (by positivity) ∈ circ c r := by rw [e]; trivial
        change (c-c)^2+(r+1)^2 = r^2 at h
        nlinarith
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  apply locus (A*a^2+B*a*c+C*c^2) (2*A*a*b+B*(a*d+b*c)+2*C*c*d)
    (A*b^2+B*b*d+C*d^2)
  · intro z
    rw [mem_preimage,eq]
    have expr : (↑(g • z) : ℂ) = ((a : ℂ)*z+b)/((c : ℂ)*z+d) :=
      coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) _
    have n : sq (g • z) 0 = Complex.normSq (↑(g • z)) := by
      simp [sq,Complex.normSq_apply,pow_two]
    have ne : Complex.normSq ((c : ℂ)*z+d) ≠ 0 := normSq_denom_ne_zero g z.im_pos.ne'
    rw [n,← coe_re (g • z),expr,map_div₀,Complex.div_re]
    rw [← mul_eq_zero_iff_left ne]
    simp only [← mul_div_assoc,← add_div]
    rw [mul_add,mul_div_cancel₀ _ ne]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,coe_re,coe_im,sq]
    constructor <;> intro h <;> linarith
  · obtain ⟨z,hz⟩ := hn
    exact ⟨g⁻¹ • z,by simpa using hz⟩
  · intro he
    apply hp
    ext z
    have e : g⁻¹ • z ∈ (fun v : ℍ => g • v) ⁻¹' m := by rw [he]; trivial
    simpa using e
