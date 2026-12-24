import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Arche.Lessons.CircleMaps.Continuity
import Arche.Lessons.CircleMaps.Degree
namespace Arche.Lessons.CircleMaps.Arnold
open Set Filter Topology Function Real Shared
noncomputable section

/-- The function of the text. -/
def F (a b x : ℝ) : ℝ := x + a + b/(2*π)*sin (2*π*x)
variable {b : ℝ}

lemma F_deriv (a b x : ℝ) : HasDerivAt (F a b) (1 + b*cos (2*π*x)) x := by
  have h := ((hasDerivAt_id x).add_const a).add
    (((hasDerivAt_id x).const_mul (2*π)).sin.const_mul (b/(2*π)))
  refine h.congr_deriv ?_
  simp only [id,mul_one]
  field_simp
lemma F_cont (a b : ℝ) : Continuous (F a b) := by unfold F; fun_prop
lemma F_one (a b x : ℝ) : F a b (x+1) = F a b x + 1 := by
  unfold F
  rw [show 2*π*(x+1) = 2*π*x+2*π by ring,sin_add_two_pi]
  ring

/-- Step 1, `b ≤ 1`: the derivative is not negative, and its zeros lie in `1/2+ℤ`. -/
lemma F_strict (a : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : StrictMono (F a b) := by
  have nn (x : ℝ) : 0 ≤ 1 + b*cos (2*π*x) := by nlinarith [neg_one_le_cos (2*π*x)]
  have zeros {x : ℝ} (h : 1 + b*cos (2*π*x) = 0) : ∃ k : ℤ, x = 1/2+k := by
    have p : 0 < b := h0.lt_of_ne fun q => by rw [← q] at h; norm_num at h
    have e : cos (2*π*x) = -1 := by
      apply le_antisymm _ (neg_one_le_cos _)
      by_contra q
      nlinarith [mul_lt_mul_of_pos_left (not_le.mp q) p]
    obtain ⟨k,hk⟩ := cos_eq_neg_one_iff.mp e
    refine ⟨k,?_⟩
    have := pi_pos
    have : π*(2*x-1-2*k) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left pi_ne_zero]
  have m : Monotone (F a b) := monotone_of_deriv_nonneg
    (fun x => (F_deriv a b x).differentiableAt) (fun x => by rw [(F_deriv a b x).deriv]; exact nn x)
  intro x y xy
  refine (m xy.le).lt_of_ne fun e => ?_
  have flat {t : ℝ} (ht : t ∈ Ioo x y) : ∃ k : ℤ, t = 1/2+k := by
    apply zeros
    apply (F_deriv a b t).unique
    apply (hasDerivAt_const t (F a b x)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact le_antisymm ((m hs.2.le).trans_eq e.symm) (m hs.1.le)
  let d := min (y-x) 1
  have d0 : 0 < d := lt_min (sub_pos.mpr xy) one_pos
  have d1 : d ≤ y-x := min_le_left _ _
  have d2 : d ≤ 1 := min_le_right _ _
  obtain ⟨k,hk⟩ := flat (t := x+d/3) ⟨by linarith,by linarith⟩
  obtain ⟨l,hl⟩ := flat (t := x+2*d/3) ⟨by linarith,by linarith⟩
  have u : (k:ℝ) < l := by linarith
  have v : (l:ℝ) < k+1 := by linarith
  have u' : k < l := by exact_mod_cast u
  have v' : l < k+1 := by exact_mod_cast v
  omega

/-- Step 1: part (a). -/
lemma strict_iff (a : ℝ) (h0 : 0 ≤ b) : StrictMono (F a b) ↔ b ≤ 1 := by
  refine ⟨fun s => ?_,F_strict a h0⟩
  have d := F_deriv a b (1/2)
  rw [show 2*π*(1/2) = π by ring,cos_pi] at d
  have := s.monotone.deriv_nonneg (x := 1/2)
  rw [d.deriv] at this
  linarith

/-- The lift `F a b` for `0 ≤ b ≤ 1`. -/
def L (h0 : 0 ≤ b) (h1 : b ≤ 1) (a : ℝ) : Lift :=
  Lift.of (F a b) (F_cont a b) (F_strict a h0 h1) (F_one a b)
/-- The rotation number of `F a b` as a function of `a`. -/
def rot (h0 : 0 ≤ b) (h1 : b ≤ 1) (a : ℝ) : ℝ := (L h0 h1 a).rho

variable (h0 : 0 ≤ b) (h1 : b ≤ 1)
lemma L_apply (a x : ℝ) : L h0 h1 a x = F a b x := rfl
lemma gap (a a' x : ℝ) : F a' b x - F a b x = a'-a := by unfold F; ring

/-- Step 2: monotone and continuous. -/
lemma rot_mono : Monotone (rot h0 h1) := fun a a' h =>
  (Continuity.continuity (L h0 h1 a) (L h0 h1 a')).2.1 fun x => by
    rw [L_apply,L_apply]; linarith [gap (b := b) a a' x]
lemma rot_cont : Continuous (rot h0 h1) := by
  rw [Metric.continuous_iff]
  intro a e he
  obtain ⟨d,hd,H⟩ := (Continuity.continuity (L h0 h1 a) (L h0 h1 a)).2.2.2.1 e he
  exact ⟨d,hd,fun a' h => H (L h0 h1 a') fun x => by rw [L_apply,L_apply,gap]; exact h⟩
lemma rot_one (a : ℝ) : rot h0 h1 (a+1) = rot h0 h1 a + 1 := by
  have := Lift.rho_add_int (F := L h0 h1 a) (G := L h0 h1 (a+1)) 1
    fun x => by rw [L_apply,L_apply]; push_cast; linarith [gap (b := b) a (a+1) x]
  rwa [Int.cast_one] at this
/-- Every value is taken, by the intermediate value theorem. -/
lemma rot_onto : Surjective (rot h0 h1) := Degree.onto (rot_cont h0 h1) (rot_one h0 h1)

/-- Step 3: an irrational value is taken once. -/
lemma rot_irr {r : ℝ} (irr : Irrational r) : ∃! a, rot h0 h1 a = r := by
  have lt {a a' : ℝ} (h : a < a') (e : rot h0 h1 a = r) : rot h0 h1 a < rot h0 h1 a' :=
    (Continuity.continuity (L h0 h1 a) (L h0 h1 a')).2.2.1
      (fun x => by rw [L_apply,L_apply]; linarith [gap (b := b) a a' x])
      (by change Irrational (rot h0 h1 a); rwa [e])
  obtain ⟨a,ha⟩ := rot_onto h0 h1 r
  refine ⟨a,ha,fun a' ha' => ?_⟩
  change rot h0 h1 a' = r at ha'
  rcases lt_trichotomy a a' with h|h|h
  · have := lt h ha; linarith
  · exact h.symm
  · have := lt h ha'; linarith

/-- The formula for complex numbers. -/
def G (a b : ℝ) (z : ℂ) : ℂ := z + a + b/(2*π)*Complex.sin (2*π*z)
lemma G_real (a b : ℝ) (n : ℕ) (x : ℝ) : (G a b)^[n] x = ((F a b)^[n] x : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; unfold G F; push_cast; rfl
lemma G_deriv (a b : ℝ) (z : ℂ) : HasDerivAt (G a b) (1 + b*Complex.cos (2*π*z)) z := by
  have h := ((hasDerivAt_id z).add_const (a:ℂ)).add
    (((hasDerivAt_id z).const_mul (2*π:ℂ)).csin.const_mul (b/(2*π):ℂ))
  refine h.congr_deriv ?_
  have : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp only [id,mul_one]
  field_simp
/-- The chain rule for the iterates. -/
lemma G_chain (a b : ℝ) (n : ℕ) (z : ℂ) : HasDerivAt (G a b)^[n]
    (∏ k ∈ Finset.range n, (1 + b*Complex.cos (2*π*(G a b)^[k] z))) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    rw [iterate_succ',Finset.prod_range_succ,mul_comm]
    exact (G_deriv a b _).comp z ih

/-- No iterate of `F a b` is a translation if `b > 0`: the identity would hold for all complex
numbers, but `1 + b cos 2πz` has a zero. -/
lemma rigid (a : ℝ) (pos : 0 < b) {q : ℕ} (hq : 0 < q) (p : ℤ) :
    ¬ ∀ x : ℝ, (F a b)^[q] x = x+p := by
  intro h
  have an : AnalyticOnNhd ℂ (G a b)^[q] univ := DifferentiableOn.analyticOnNhd
    (fun z _ => (G_chain a b q z).differentiableAt.differentiableWithinAt) isOpen_univ
  have an' : AnalyticOnNhd ℂ (fun z : ℂ => z+p) univ := fun z _ => by fun_prop
  have eq : (G a b)^[q] = fun z : ℂ => z+p := by
    apply an.eq_of_frequently_eq an' (z₀ := 0)
    have t : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
    refine t.frequently (Frequently.of_forall fun x => ?_)
    rw [G_real,h]
    push_cast
    rfl
  obtain ⟨w,hw⟩ := Complex.cos_surjective (-(1/b:ℂ))
  have pi0 : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have b0 : (b:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have chain := G_chain a b q (w/(2*π))
  rw [eq] at chain
  have one := chain.unique ((hasDerivAt_id _).add_const (p:ℂ))
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hq)] at one
  · exact zero_ne_one one
  · rw [iterate_zero_apply,show 2*(π:ℂ)*(w/(2*π)) = w by field_simp,hw]
    field_simp
    ring

lemma iterate_cont (b : ℝ) (n : ℕ) (x : ℝ) : Continuous fun a => (F a b)^[n] x := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [iterate_succ_apply']
    unfold F at *
    fun_prop

/-- Step 4: a rational value is taken on a compact interval of positive length. -/
lemma rot_rat (pos : 0 < b) (r : ℚ) :
    ∃ lo hi : ℝ, lo < hi ∧ {a | rot h0 h1 a = r} = Icc lo hi := by
  let S := {a | rot h0 h1 a = r}
  have mono := rot_mono h0 h1
  have ne : S.Nonempty := rot_onto h0 h1 r
  have closed : IsClosed S := isClosed_eq (rot_cont h0 h1) continuous_const
  have ord : S.OrdConnected := ⟨fun x hx y hy z hz =>
    le_antisymm ((mono hz.2).trans_eq hy) ((show (r:ℝ) = rot h0 h1 x from hx.symm).trans_le (mono hz.1))⟩
  obtain ⟨s,hs⟩ := ne
  have bdd : S ⊆ Icc (s-1) (s+1) := by
    intro x hx
    change rot h0 h1 x = r at hx
    change rot h0 h1 s = r at hs
    constructor
    · by_contra q
      have := mono (show x+1 ≤ s by linarith)
      rw [rot_one,hx,hs] at this
      linarith
    · by_contra q
      have := mono (show s+1 ≤ x by linarith)
      rw [rot_one,hx,hs] at this
      linarith
  have eq := eq_Icc_of_connected_compact ⟨⟨s,hs⟩,ord.isPreconnected⟩
    (isCompact_Icc.of_isClosed_subset closed bdd)
  generalize sInf S = lo at eq
  generalize sSup S = hi at eq
  have le : lo ≤ hi := nonempty_Icc.mp (eq ▸ ⟨s,hs⟩)
  refine ⟨lo,hi,le.lt_of_ne fun same => ?_,eq⟩
  have q0 : 0 < r.den := r.pos
  have frac : (r:ℝ) = (r.num:ℝ)/(r.den:ℕ) := by exact_mod_cast (Rat.num_div_den r).symm
  have inS : rot h0 h1 lo = r := by
    change lo ∈ S; rw [eq]; exact ⟨le_rfl,le⟩
  have key (a : ℝ) := (Continuity.continuity (L h0 h1 a) (L h0 h1 a)).1 r.den r.num q0
  have left (x : ℝ) : (F lo b)^[r.den] x ≤ x+r.num := by
    apply le_of_tendsto ((iterate_cont b r.den x).continuousWithinAt (s := Iio lo) (x := lo))
    filter_upwards [self_mem_nhdsWithin] with a ha
    have lt : rot h0 h1 a < r := (mono (le_of_lt ha)).trans_eq inS |>.lt_of_ne fun e => by
      have : a ∈ S := e
      rw [eq] at this
      exact absurd this.1 (not_le.mpr ha)
    rw [frac] at lt
    exact ((key a).2.mp lt x).le
  have right (x : ℝ) : x+r.num ≤ (F lo b)^[r.den] x := by
    apply ge_of_tendsto ((iterate_cont b r.den x).continuousWithinAt (s := Ioi lo) (x := lo))
    filter_upwards [self_mem_nhdsWithin] with a ha
    have lt : (r:ℝ) < rot h0 h1 a := (inS.symm.trans_le (mono (le_of_lt ha))).lt_of_ne fun e => by
      have : a ∈ S := e.symm
      rw [eq,← same] at this
      exact absurd this.2 (not_le.mpr ha)
    rw [frac] at lt
    exact ((key a).1.mp lt x).le
  exact rigid lo pos q0 r.num fun x => le_antisymm (left x) (right x)

/-- Step 5: the parameters with rotation number zero. -/
lemma rot_zero (a : ℝ) : rot h0 h1 a = 0 ↔ |a| ≤ b/(2*π) := by
  obtain ⟨u,v⟩ := (Continuity.continuity (L h0 h1 a) (L h0 h1 a)).1 1 0 le_rfl
  simp only [Int.cast_zero,zero_div,add_zero,iterate_one,L_apply] at u v
  have c0 : 0 ≤ b/(2*π) := by positivity
  have hi : sin (2*π*(1/4)) = 1 := by rw [show 2*π*(1/4) = π/2 by ring,sin_pi_div_two]
  have lo : sin (2*π*(-(1/4))) = -1 := by
    rw [show 2*π*(-(1/4)) = -(π/2) by ring,sin_neg,sin_pi_div_two]
  rw [abs_le]
  constructor
  · intro e
    constructor
    · by_contra n
      refine (v.mpr fun x => ?_).ne e
      unfold F
      nlinarith [sin_le_one (2*π*x)]
    · by_contra n
      refine (u.mpr fun x => ?_).ne' e
      unfold F
      nlinarith [neg_one_le_sin (2*π*x)]
  · rintro ⟨l,r⟩
    rcases lt_trichotomy (rot h0 h1 a) 0 with h|h|h
    · have := v.mp h (1/4)
      unfold F at this
      rw [hi] at this
      linarith
    · exact h
    · have := u.mp h (-(1/4))
      unfold F at this
      rw [lo] at this
      linarith

/-- top.circle-maps.arnold.proof. All five parts for `F a b x = x + a + b/(2π) sin 2πx`;
`rot h0 h1 a` is the rotation number of the lift `F a b` for `0 ≤ b ≤ 1`. -/
theorem arnold :
    (∀ a b : ℝ, 0 ≤ b → (StrictMono (F a b) ↔ b ≤ 1)) ∧
    ∀ (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1),
      (∀ a, ∃ L : Lift, (∀ x, L x = F a b x) ∧ L.rho = rot h0 h1 a) ∧
      (Continuous (rot h0 h1) ∧ Monotone (rot h0 h1) ∧
        (∀ a, rot h0 h1 (a+1) = rot h0 h1 a + 1) ∧ ∀ r, ∃ a, rot h0 h1 a = r) ∧
      (∀ r, Irrational r → ∃! a, rot h0 h1 a = r) ∧
      (0 < b → ∀ r : ℚ, ∃ lo hi : ℝ, lo < hi ∧ {a | rot h0 h1 a = r} = Icc lo hi) ∧
      (∀ a, rot h0 h1 a = 0 ↔ |a| ≤ b/(2*π)) :=
  ⟨fun a _ h => strict_iff a h,fun _ h0 h1 => ⟨fun a => ⟨L h0 h1 a,fun _ => rfl,rfl⟩,
    ⟨rot_cont h0 h1,rot_mono h0 h1,rot_one h0 h1,rot_onto h0 h1⟩,
    fun _ i => rot_irr h0 h1 i,rot_rat h0 h1,rot_zero h0 h1⟩⟩
end
end Arche.Lessons.CircleMaps.Arnold
