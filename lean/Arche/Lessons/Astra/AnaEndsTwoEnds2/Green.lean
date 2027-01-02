import Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd
import Arche.Lessons.Astra.AnaEndsTwoEnds2.GreenFormula
import Arche.Lessons.Astra.AnaEndsTwoEnds2.Identity

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Green
open Shared Set MeasureTheory
noncomputable section

def liftR (u : ℝ → ℝ) : F := fun x => u x

def Fits (P : Coeff) (q : ℝ → ℝ) (d : BC) (x : ℝ) (u v : ℝ → ℝ) :=
  Sol P (liftR q) 0 (liftR u) (liftR v) ∧ d.holds P x (liftR u) (liftR v) ∧ ¬ EqOn u 0 P.I

def Regular (P : Coeff) (q : ℝ → ℝ) (l r : BC) :=
  ∀ g h, Adm P (liftR q) l r 0 g h → EqOn g 0 P.I

def c (P : Coeff) (u v y z : ℝ → ℝ) := v P.a * y P.a - u P.a * z P.a

def kernel (P : Coeff) (u v y z : ℝ → ℝ) (x s : ℝ) :=
  u (min x s) * y (max x s) / c P u v y z

variable {P : Coeff} {q u v y z : ℝ → ℝ} {l r : BC}

lemma lift_ne (h : ¬ EqOn u 0 P.I) : ¬ EqOn (liftR u) 0 P.I := by
  intro e
  apply h
  intro x hx
  simpa [liftR] using e hx

lemma lift_cont (h : ContinuousOn q P.I) : ContinuousOn (liftR q) P.I :=
  Complex.continuous_ofReal.comp_continuousOn h

lemma c_cast : (c P u v y z : ℂ) = -W (liftR u) (liftR v) (liftR y) (liftR z) P.a := by
  simp [c, W, liftR, neg_sub]

lemma cast_kernel (x s : ℝ) : (kernel P u v y z x s : ℂ) =
    GreenFormula.K (c P u v y z) (liftR u) (liftR y) x s := by
  simp [kernel, GreenFormula.K, liftR]

lemma const (hq : ContinuousOn q P.I) (hl : Fits P q l P.a u v)
    (hr : Fits P q r P.b y z) (x : ℝ) (hx : x ∈ P.I) :
    v x * y x - u x * z x = c P u v y z := by
  apply Complex.ofReal_injective
  rw [c_cast, ← Identity.constant (lift_cont hq) hl.1 hr.1 x hx]
  simp [W,liftR,neg_sub]

lemma ne (hq : ContinuousOn q P.I) (reg : Regular P q l r) (hl : Fits P q l P.a u v)
    (hr : Fits P q r P.b y z) : c P u v y z ≠ 0 := by
  intro h
  have e := c_cast (P := P) (u := u) (v := v) (y := y) (z := z)
  rw [h, Complex.ofReal_zero, eq_comm, neg_eq_zero] at e
  obtain ⟨b,hb,hu,hv⟩ := Identity.prop (lift_cont hq) hl.1 hr.1
    (lift_ne hl.2.2) (lift_ne hr.2.2) e
  apply lift_ne hl.2.2
  apply reg _ _ ⟨hl.1, hl.2.1, ?_⟩
  have endR := hr.2.1
  unfold BC.holds at *
  rw [hu P.right, hv P.right, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at endR
  apply mul_left_cancel₀ hb
  linear_combination endR

lemma solve (hq : ContinuousOn q P.I) (reg : Regular P q l r) (hl : Fits P q l P.a u v)
    (hr : Fits P q r P.b y z) {f : F} (hf : ContinuousOn f P.I) :
    ∃ V : F, Adm P (liftR q) l r f (fun x => ∫ s in P.a..P.b, (kernel P u v y z x s : ℂ) * f s) V := by
  simp_rw [cast_kernel]
  have e (x) (hx : x ∈ P.I) :
      W (liftR u) (liftR v) (liftR y) (liftR z) x = -(c P u v y z : ℂ) := by
    rw [Identity.constant (lift_cont hq) hl.1 hr.1 x hx, c_cast, neg_neg]
  have a := GreenFormula.solution hl.1 hr.1 hl.2.1 hr.2.1 e
    (Complex.ofReal_ne_zero.mpr (ne hq reg hl hr)) hf
  have s := GreenFormula.split (c P u v y z : ℂ) hl.1.cu hr.1.cu hf
  refine ⟨GreenFormula.V P (c P u v y z) (liftR u) (liftR v) (liftR y) (liftR z) f, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨(a.1 x hx).1.congr s (s hx), ?_⟩
    simpa only [s hx] using (a.1 x hx).2
  · unfold BC.holds
    rw [s P.left]
    exact a.2.1
  · unfold BC.holds
    rw [s P.right]
    exact a.2.2

lemma unique (reg : Regular P q l r) {f g h G H : F}
    (hg : Adm P (liftR q) l r f g h) (hG : Adm P (liftR q) l r f G H) :
    EqOn g G P.I := by
  have d := hg.1.sub hG.1
  rw [sub_self] at d
  have zero : EqOn (g-G) 0 P.I := by
    refine reg _ _ ⟨d, ?_, ?_⟩
    · simp only [BC.holds, Pi.sub_apply, mul_sub]
      have e := hg.2.1
      have E := hG.2.1
      unfold BC.holds at e E
      linear_combination e - E
    · simp only [BC.holds, Pi.sub_apply, mul_sub]
      have e := hg.2.2
      have E := hG.2.2
      unfold BC.holds at e E
      linear_combination e - E
  exact fun x hx => sub_eq_zero.mp (zero hx)

lemma continuous (hl : Fits P q l P.a u v) (hr : Fits P q r P.b y z) :
    ContinuousOn (kernel P u v y z).uncurry (P.I ×ˢ P.I) := by
  have h := Complex.continuous_re.comp_continuousOn
    (GreenFormula.continuousK (c P u v y z : ℂ) hl.1.cu hr.1.cu)
  apply h.congr
  intro t _
  simp only [Function.comp_apply, Function.uncurry, ← cast_kernel, Complex.ofReal_re]

lemma independent (hq : ContinuousOn q P.I) (reg : Regular P q l r) (hl : Fits P q l P.a u v)
    (hr : Fits P q r P.b y z) {U V Y Z : ℝ → ℝ}
    (hl' : Fits P q l P.a U V) (hr' : Fits P q r P.b Y Z)
    (x s : ℝ) (hx : x ∈ P.I) (hs : s ∈ P.I) :
    kernel P U V Y Z x s = kernel P u v y z x s := by
  obtain ⟨d,_,du,dv⟩ := Identity.prop (lift_cont hq) hl.1 hl'.1
    (lift_ne hl.2.2) (lift_ne hl'.2.2) (Identity.same hl.2.1 hl'.2.1 P.left)
  obtain ⟨e,_,ey,ez⟩ := Identity.prop (lift_cont hq) hr.1 hr'.1
    (lift_ne hr.2.2) (lift_ne hr'.2.2)
    ((Identity.constant (lift_cont hq) hr.1 hr'.1 _ P.right).symm.trans
      (Identity.same hr.2.1 hr'.2.1 P.right))
  have hmin : min x s ∈ P.I := min_rec' (fun t => t ∈ P.I) hx hs
  have hmax : max x s ∈ P.I := max_rec' (fun t => t ∈ P.I) hx hs
  have h0 := Complex.ofReal_ne_zero.mpr (ne hq reg hl hr)
  have h1 := Complex.ofReal_ne_zero.mpr (ne hq reg hl' hr')
  apply Complex.ofReal_injective
  rw [cast_kernel,cast_kernel,GreenFormula.K,GreenFormula.K,div_eq_div_iff h1 h0]
  rw [du hmin,ey hmax,c_cast,c_cast]
  unfold W
  rw [du P.left,dv P.left,ey P.left,ez P.left]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

def unitRope : Coeff where
  a := 0
  b := 1
  lt := zero_lt_one
  p := fun _ => 1
  dp := fun _ => 0
  pos _ _ := one_pos
  cp := continuousOn_const
  deriv x _ := hasDerivWithinAt_const x _ _

def held : BC := ⟨1,0, Or.inl one_ne_zero⟩

lemma ropeRegular : Regular unitRope 0 held held := by
  intro g h a
  have L : g 0 = 0 := by simpa [BC.holds,held,unitRope] using a.2.1
  have R : g 1 = 0 := by simpa [BC.holds,held,unitRope] using a.2.2
  have dv (x) (hx : x ∈ unitRope.I) : HasDerivWithinAt h ((0 : F) x) unitRope.I x := by
    simpa [liftR] using (a.1 x hx).2
  have v (x) (hx : x ∈ unitRope.I) : h x = h 0 := by
    have e := ftc hx.1 (Icc_subset_Icc le_rfl hx.2) dv continuousOn_const
    exact sub_eq_zero.mp (by simpa [unitRope] using e.symm)
  have du (x) (hx : x ∈ unitRope.I) :
      HasDerivWithinAt g ((fun _ => h 0) x) unitRope.I x := by
    simpa [v x hx,Coeff.r,unitRope] using (a.1 x hx).1
  have e := ftc unitRope.lt.le (Subset.refl _) du continuousOn_const
  have h0 : h 0 = 0 := by simpa [unitRope,L,R] using e
  intro x hx
  have eq := ftc hx.1 (Icc_subset_Icc le_rfl hx.2) du continuousOn_const
  simpa [h0,unitRope,L] using eq.symm

def Rope : Prop :=
    Regular unitRope 0 held held ∧
    Fits unitRope 0 held 0 id (fun _ => 1) ∧
    Fits unitRope 0 held 1 (fun x => 1-x) (fun _ => -1) ∧
    c unitRope id (fun _ => 1) (fun x => 1-x) (fun _ => -1) = 1 ∧
    ∀ x s, kernel unitRope id (fun _ => 1) (fun x => 1-x) (fun _ => -1) x s =
      min x s * (1 - max x s)

lemma rope : Rope := by
  refine ⟨ropeRegular, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [liftR,Coeff.r,unitRope,Pi.zero_apply,id_eq,Complex.ofReal_zero,
      Complex.ofReal_one,inv_one,one_mul,zero_mul,sub_zero]
    exact ⟨(hasDerivWithinAt_id x _).ofReal_comp,hasDerivWithinAt_const _ _ _⟩
  · simp [BC.holds,held,liftR]
  · intro h
    simpa [unitRope] using h unitRope.right
  · intro x hx
    simp only [liftR,Coeff.r,unitRope,Pi.zero_apply,Complex.ofReal_zero,
      Complex.ofReal_one,inv_one,one_mul,zero_mul,sub_zero]
    exact ⟨((hasDerivWithinAt_id x _).const_sub 1).ofReal_comp,hasDerivWithinAt_const _ _ _⟩
  · simp [BC.holds,held,liftR]
  · intro h
    simpa [unitRope] using h unitRope.left
  · simp [c,unitRope]
  · simp [kernel,c,unitRope]

/-- Fitting the two sides. The flux of the right branch minus the flux of the
left branch at the source equals minus one. -/
def Result (P : Coeff) (q : ℝ → ℝ) (l r : BC) (u v y z : ℝ → ℝ) : Prop :=
    c P u v y z ≠ 0 ∧
    (∀ x ∈ P.I, v x * y x - u x * z x = c P u v y z) ∧
    (∀ s ∈ P.I, u s * z s / c P u v y z - v s * y s / c P u v y z = -1) ∧
    (∀ x s, kernel P u v y z x s =
      if x ≤ s then u x * y s / c P u v y z else u s * y x / c P u v y z) ∧
    (∀ f : F, ContinuousOn f P.I →
      ∃ V : F, Adm P (liftR q) l r f
        (fun x => ∫ s in P.a..P.b, (kernel P u v y z x s : ℂ) * f s) V ∧
        ∀ g h, Adm P (liftR q) l r f g h →
          EqOn g (fun x => ∫ s in P.a..P.b, (kernel P u v y z x s : ℂ) * f s) P.I) ∧
    ContinuousOn (kernel P u v y z).uncurry (P.I ×ˢ P.I) ∧
    (∀ x s, kernel P u v y z x s = kernel P u v y z s x) ∧
    (∀ U V Y Z, Fits P q l P.a U V → Fits P q r P.b Y Z →
      ∀ x ∈ P.I, ∀ s ∈ P.I, kernel P U V Y Z x s = kernel P u v y z x s)

theorem certificate (P : Coeff) (q : ℝ → ℝ) (l r : BC)
    (hq : ContinuousOn q P.I) (reg : Regular P q l r) :
    (∃ u v, Fits P q l P.a u v) ∧ (∃ y z, Fits P q r P.b y z) ∧
    (∀ u v y z, Fits P q l P.a u v → Fits P q r P.b y z → Result P q l r u v y z) ∧ Rope := by
  refine ⟨OneEnd.realEnd hq P.left l, OneEnd.realEnd hq P.right r, ?_, rope⟩
  intro u v y z hl hr
  have hn := ne hq reg hl hr
  refine ⟨hn, const hq hl hr, ?_, ?_, ?_, continuous hl hr, ?_, ?_⟩
  · intro s hs
    rw [← sub_div, ← neg_sub, const hq hl hr s hs, neg_div, div_self hn]
  · intro x s
    split
    · next h => rw [kernel,min_eq_left h,max_eq_right h]
    · next h => rw [kernel,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
  · intro f hf
    obtain ⟨V,h⟩ := solve hq reg hl hr hf
    exact ⟨V,h,fun _ _ k => unique reg k h⟩
  · intro x s
    rw [kernel,kernel,min_comm x s,max_comm x s]
  · intro U V Y Z hl' hr' x hx s hs
    exact independent hq reg hl hr hl' hr' x s hx hs

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Green
