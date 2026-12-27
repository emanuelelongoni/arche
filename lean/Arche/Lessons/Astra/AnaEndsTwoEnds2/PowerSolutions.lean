import Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerEval

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerSolutions
open PowerFormal PowerRadius PowerSeries PowerEval Set Filter
open scoped Topology
noncomputable section

variable {a b c d k : S} {r t K : ℂ} {R x : ℝ} {u u₁ u₂ v v₁ v₂ : ℝ → ℂ}

def Solves (b c : S) (R : ℝ) (u : ℝ → ℂ) :=
  ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
    (x:ℂ)^2 * deriv (deriv u) x + x * ev b x * deriv u x + ev c x * u x = 0

def Independent (R : ℝ) (u v : ℝ → ℂ) :=
  ∀ A B : ℂ, (∀ x ∈ Ioo 0 R, A*u x + B*v x = 0) → A = 0 ∧ B = 0

def power (r : ℂ) (x : ℝ) := Complex.exp (r * Real.log x)
def sol (r : ℂ) (a : S) (x : ℝ) := power r x * ev a x
def second (K : ℂ) (r t : ℂ) (a d : S) (x : ℝ) :=
  K * sol r a x * Real.log x + sol t d x

lemma logD (p : 0 < x) :
    HasDerivAt (fun y => (Real.log y:ℂ)) (1 / x) x := by
  simpa using (Real.hasDerivAt_log p.ne').ofReal_comp

lemma powerD (p : 0 < x) : HasDerivAt (power r) (power r x*r/x) x := by
  convert ((logD p).const_mul r).cexp using 1
  · rfl
  unfold power; ring

lemma powerShift {m : ℕ} (hm : r - t = m) (p : 0 < x) :
    power r x = power t x * (x:ℂ)^m := by
  unfold power
  rw [show r = t + m by linear_combination hm,add_mul,Complex.exp_add,
    Complex.exp_natCast_mul,← Complex.ofReal_exp,Real.exp_log p]

lemma solD (ha : Good R a) (hx : x ∈ Ioo 0 R) :
    HasDerivAt (sol r a) (sol r (E r a) x / x) x := by
  convert (powerD (r := r) hx.1).mul (evD ha hx) using 1
  · rfl
  rw [sol,E,evAdd ha.euler ((constGood R r).mul ha) hx,
    evMul (constGood R r) ha hx,evC]; ring

/-- The slots are u, xu', x²u''. -/
structure Jet (R : ℝ) (u u₁ u₂ : ℝ → ℂ) : Prop where
  first : ∀ x ∈ Ioo 0 R, HasDerivAt u (u₁ x / x) x
  next : ∀ x ∈ Ioo 0 R, HasDerivAt u₁ ((u₂ x + u₁ x) / x) x

lemma solJet (ha : Good R a) (r : ℂ) :
    Jet R (sol r a) (sol r (E r a)) (sol r (E (r-1) (E r a))) where
  first _ hx := solD ha hx
  next x hx := by
    have h : E r (E r a) = E (r-1) (E r a) + E r a := by
      unfold E; rw [map_sub,map_one]; ring
    have hd := solD (r := r) (ha.E r) hx
    rw [h,sol,evAdd ((ha.E r).E _) (ha.E r) hx,mul_add] at hd
    exact hd

lemma Jet.solves (h : Jet R u u₁ u₂)
    (e : ∀ x ∈ Ioo 0 R, u₂ x + ev b x * u₁ x + ev c x * u x = 0) : Solves b c R u := by
  intro x hx
  have px : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have dh : HasDerivAt (deriv u) (u₂ x / (x:ℂ)^2) x := by
    have dd := (h.next x hx).div (hasDerivAt_id' x).ofReal_comp px
    refine HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => u₁ y / y) ?_ ?_
    · convert dd using 1; simp; field_simp; ring
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h.first y hy).deriv
  refine ⟨(h.first x hx).differentiableAt,dh.differentiableAt,?_⟩
  rw [dh.deriv,(h.first x hx).deriv]
  field_simp
  linear_combination e x hx

lemma Jet.logAdd (hu : Jet R u u₁ u₂) (hv : Jet R v v₁ v₂) (K : ℂ) :
    Jet R (fun x => K*u x*Real.log x + v x)
      (fun x => K*(u₁ x*Real.log x + u x) + v₁ x)
      (fun x => K*(u₂ x*Real.log x + 2*u₁ x-u x) + v₂ x) where
  first x hx := by
    convert (((hu.first x hx).const_mul K).mul (logD hx.1)).add (hv.first x hx) using 1
    ring
  next x hx := by
    convert ((((hu.next x hx).mul (logD hx.1)).add (hu.first x hx)).const_mul K).add
      (hv.next x hx) using 1
    ring

lemma evalL (ha : Good R a) (hb : Good R b) (hc : Good R c) (r : ℂ)
    (hx : x ∈ Ioo 0 R) :
    sol r (E (r-1) (E r a)) x + ev b x * sol r (E r a) x + ev c x * sol r a x =
      power r x * ev (L b c r a) x := by
  unfold sol L
  rw [evAdd (((ha.E r).E _).add ((ha.E r).mul hb)) (ha.mul hc) hx,
     evAdd ((ha.E r).E _) ((ha.E r).mul hb) hx,
     evMul (ha.E r) hb hx,evMul ha hc hx]
  ring

lemma evalExtra (ha : Good R a) (hb : Good R b) (r : ℂ) (hx : x ∈ Ioo 0 R) :
    2 * sol r (E r a) x + (ev b x - 1) * sol r a x = power r x * ev (extra b r a) x := by
  have h : extra b r a = C (2:ℂ)*E r a + (b-C (1:ℂ))*a := by
    rw [map_ofNat,map_one]; rfl
  unfold sol
  rw [h,evAdd ((constGood R 2).mul (ha.E r)) ((hb.sub (constGood R 1)).mul ha) hx,
    evMul (constGood R 2) (ha.E r) hx,evMul (hb.sub (constGood R 1)) ha hx,
    evSub hb (constGood R 1) hx,evC,evC]
  ring

lemma solves (ha : Good R a) (hb : Good R b) (hc : Good R c) (la : L b c r a = 0) :
    Solves b c R (sol r a) := by
  apply (solJet ha r).solves
  intro x hx
  rw [evalL ha hb hc r hx,la,evZero,mul_zero]

lemma second_solves (ha : Good R a) (hd : Good R d) (hb : Good R b) (hc : Good R c)
    (hk : Good R k) (la : L b c r a = 0) (ld : L b c t d + k*extra b r a = 0)
    (rel : ∀ x ∈ Ioo 0 R, K * power r x = power t x * ev k x) :
    Solves b c R (second K r t a d) := by
  apply ((solJet ha r).logAdd (solJet hd t) K).solves
  intro x hx
  have hL : Good R (L b c t d) :=
    (((hd.E t).E _).add ((hd.E t).mul hb)).add (hd.mul hc)
  have h := congrArg (fun p => ev p x) ld
  change ev _ x = ev _ x at h
  rw [evAdd hL (hk.mul (ha.extra hb r)) hx,evMul hk (ha.extra hb r) hx,evZero] at h
  have e := evalL ha hb hc r hx
  rw [la,evZero,mul_zero] at e
  linear_combination K * (Real.log x : ℂ) * e + evalL hd hb hc t hx +
    K * evalExtra ha hb r hx + ev (extra b r a) x * rel x hx + power t x * h

lemma Jet.independent (hu : Jet R u u₁ u₂) (hv : Jet R v v₁ v₂)
    (hx : x ∈ Ioo 0 R) (det : u x * v₁ x - u₁ x * v x ≠ 0) :
    Independent R u v := by
  intro A B h
  have d := ((hu.first x hx).const_mul A).add ((hv.first x hx).const_mul B)
  have e : HasDerivAt (fun _ : ℝ => (0:ℂ)) (A * (u₁ x / x) + B * (v₁ x / x)) x := by
    apply d.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h y hy).symm
  have eq := e.unique (hasDerivAt_const x (0:ℂ))
  have px : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  field_simp at eq
  constructor
  · apply mul_right_cancel₀ det
    linear_combination v₁ x * h x hx - v x * eq
  · apply mul_right_cancel₀ det
    linear_combination u x * eq - u₁ x * h x hx

lemma independent (hR : 0 < R) (ha : Good R a) (hd : Good R d) (hk : Good R k)
    (w : constantCoeff (wr r t a d k) ≠ 0)
    (rel : ∀ x ∈ Ioo 0 R, K * power r x = power t x * ev k x) :
    Independent R (sol r a) (second K r t a d) := by
  have hw : Good R (wr r t a d k) :=
    (ha.mul ((hd.E t).add (hk.mul ha))).sub ((ha.E r).mul hd)
  have hn : ev (wr r t a d k) 0 ≠ 0 := by rwa [ev0]
  have evn : ∀ᶠ x in 𝓝[>] (0:ℝ), ev (wr r t a d k) x ≠ 0 := ((cont hw hR).eventually_ne hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,nx,hx⟩ := (evn.and (Ioo_mem_nhdsGT hR)).exists
  apply (solJet ha r).independent ((solJet ha r).logAdd (solJet hd t) K) hx
  have nz := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero (r * Real.log x))
    (Complex.exp_ne_zero (t * Real.log x))) nx
  rw [wr,evSub (ha.mul ((hd.E t).add (hk.mul ha))) ((ha.E r).mul hd) hx,
    evMul ha ((hd.E t).add (hk.mul ha)) hx,evAdd (hd.E t) (hk.mul ha) hx,
    evMul hk ha hx,evMul (ha.E r) hd hx] at nz
  convert nz using 1
  unfold sol
  change _ = power r x * power t x * _
  linear_combination power r x * (ev a x)^2 * rel x hx

lemma plain_independent (hR : 0 < R) (ha : Good R a) (hd : Good R d)
    (a0 : constantCoeff a = 1) (d0 : constantCoeff d = 1) (ne : r ≠ t) :
    Independent R (sol r a) (sol t d) := by
  have w : constantCoeff (wr r t a d 0) ≠ 0 := by
    simpa [wr,E,D,a0,d0] using sub_ne_zero.mpr ne.symm
  simpa [show second 0 r t a d = sol t d by ext x; simp [second]] using independent (K := 0) hR ha hd (zeroGood R) w
    (fun _ _ => by simp)

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerSolutions
