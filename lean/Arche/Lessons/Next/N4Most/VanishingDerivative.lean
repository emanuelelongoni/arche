import Arche.Lessons.Next.N4Most.Baire
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
If at each point some derivative vanishes, the function is a polynomial
(`top.most.vanishing-derivative.proof`). The derivative of order `n` is `iteratedDeriv n f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.VanishingDerivative

open Set Filter Topology Polynomial

/-- The function has derivatives of every order. -/
def Smooth (f : ℝ → ℝ) : Prop := ∀ n, Differentiable ℝ (iteratedDeriv n f)

/-- The set `O`: around the point there is an open interval on which `f` agrees with a
polynomial. -/
def O (f : ℝ → ℝ) : Set ℝ :=
  {x | ∃ a b, x ∈ Ioo a b ∧ ∃ p : ℝ[X], ∀ y ∈ Ioo a b, f y = p.eval y}

/-- The bad points. -/
def F (f : ℝ → ℝ) : Set ℝ := (O f)ᶜ

variable {f : ℝ → ℝ}

lemma mem_O_iff {x : ℝ} : x ∈ O f ↔ ∃ p : ℝ[X], ∀ᶠ y in 𝓝 x, f y = p.eval y := by
  constructor
  · rintro ⟨a, b, hx, p, hp⟩
    exact ⟨p, eventually_of_mem (isOpen_Ioo.mem_nhds hx) hp⟩
  · rintro ⟨p, hp⟩
    obtain ⟨a, b, hx, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 hp
    exact ⟨a, b, hx, p, fun y hy => h hy⟩

/-! ### Derivatives of polynomials, and functions with a vanishing derivative -/

lemma iteratedDeriv_poly (n : ℕ) (p : ℝ[X]) :
    iteratedDeriv n (fun y => p.eval y) = fun y => (derivative^[n] p).eval y := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have : deriv (fun y => p.eval y) = fun y => (derivative p).eval y := funext fun y => p.deriv
    rw [iteratedDeriv_succ', this, ih, Function.iterate_succ_apply]

/-- If `f` agrees with `p` near `x`, all derivatives agree at `x`. -/
lemma iteratedDeriv_of_agree {p : ℝ[X]} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, f y = p.eval y) (n : ℕ) :
    iteratedDeriv n f x = (derivative^[n] p).eval x := by
  rw [Filter.EventuallyEq.iteratedDeriv_eq n h, iteratedDeriv_poly]

lemma exists_antiderivative (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    exact div_mul_cancel₀ a (by positivity)

/-- If the derivative of order `n` is `0` on an interval, `f` is a polynomial there. -/
lemma poly_of_vanish {a b : ℝ} (hab : a < b) (n : ℕ) : ∀ {f : ℝ → ℝ}, Smooth f →
    (∀ x ∈ Ioo a b, iteratedDeriv n f x = 0) → ∃ p : ℝ[X], ∀ x ∈ Ioo a b, f x = p.eval x := by
  induction n with
  | zero => exact fun _ h => ⟨0, fun x hx => by simpa using h x hx⟩
  | succ n ih =>
    intro f hf h
    have hf' : Smooth (deriv f) := fun k => by rw [← iteratedDeriv_succ']; exact hf (k + 1)
    obtain ⟨q, hq⟩ := ih hf' (by rwa [iteratedDeriv_succ'] at h)
    obtain ⟨Q, hQ⟩ := exists_antiderivative q
    have hf0 : Differentiable ℝ f := by simpa using hf 0
    obtain ⟨c, hc⟩ := nonempty_Ioo.2 hab
    refine ⟨Q + C (f c - Q.eval c), fun x hx => ?_⟩
    have key : f x - Q.eval x = f c - Q.eval c := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun y => f y - Q.eval y)
      isPreconnected_Ioo (hf0.sub Q.differentiable).differentiableOn (fun y hy => by
        rw [deriv_fun_sub hf0.differentiableAt Q.differentiableAt, Q.deriv, hQ, hq y hy]
        simp) hx hc
    rw [eval_add, eval_C]
    linarith

/-! ### Step 1 -/

lemma isOpen_O : IsOpen (O f) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨a, b, hx, hp⟩
  exact mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => ⟨a, b, hy, hp⟩

lemma isClosed_F : IsClosed (F f) := isOpen_O.isClosed_compl

/-- Two polynomials that agree near a point are equal. -/
lemma poly_unique {p q : ℝ[X]} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, p.eval y = q.eval y) : p = q := by
  obtain ⟨a, b, hx, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  exact eq_of_infinite_eval_eq p q ((Ioo_infinite (hx.1.trans hx.2)).mono h)

/-- On an interval (a set in one piece) contained in `O` the function is one polynomial, because
along it the polynomial cannot change. It is this polynomial also near each point. -/
lemma one_poly {S : Set ℝ} (hS : IsPreconnected S) (hSO : S ⊆ O f) (hne : S.Nonempty) :
    ∃ p : ℝ[X], ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = p.eval y := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, hp⟩ := mem_O_iff.1 (hSO hx₀)
  refine ⟨p, ?_⟩
  let A : Set ℝ := {x | ∀ᶠ y in 𝓝 x, f y = p.eval y}
  let B : Set ℝ := {x | ∃ q : ℝ[X], q ≠ p ∧ ∀ᶠ y in 𝓝 x, f y = q.eval y}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := by
    have : B = ⋃ q : ℝ[X], ⋃ _ : q ≠ p, {x | ∀ᶠ y in 𝓝 x, f y = q.eval y} := by
      ext x; simp [B]
    rw [this]
    exact isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x hx ⟨q, hq, hxq⟩
    exact hq (poly_unique (hxq.mp (hx.mono fun y h1 h2 => h2.symm.trans h1)))
  have hcov : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_O_iff.1 (hSO hx)
    by_cases h : q = p
    · subst h
      exact Or.inl hq
    · exact Or.inr ⟨q, h, hq⟩
  exact hS.subset_left_of_subset_union hA hB hdis hcov ⟨x₀, hx₀, hp⟩

/-- A derivative of high order vanishes on an interval in `O`, and by continuity also in its
closure. -/
lemma vanish_closure (hf : Smooth f) {S : Set ℝ} {p : ℝ[X]}
    (hp : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = p.eval y) {n : ℕ} (hn : p.natDegree < n) {c : ℝ}
    (hc : c ∈ closure S) : iteratedDeriv n f c = 0 := by
  have closed : IsClosed {x | iteratedDeriv n f x = 0} :=
    isClosed_eq (hf n).continuous continuous_const
  refine closed.closure_subset_iff.2 (fun x hx => ?_) hc
  change iteratedDeriv n f x = 0
  rw [iteratedDeriv_of_agree (hp x hx), iterate_derivative_eq_zero hn, eval_zero]

/-- The set `F` has no isolated point. -/
lemma no_isolated (hf : Smooth f) {c : ℝ} (hc : c ∈ F f) {a b : ℝ} (hcI : c ∈ Ioo a b) :
    ∃ x ∈ Ioo a b ∩ F f, x ≠ c := by
  by_contra hno
  push Not at hno
  have hO : ∀ x ∈ Ioo a b, x ≠ c → x ∈ O f := fun x hx hne => by
    by_contra h
    exact hne (hno x ⟨hx, h⟩)
  obtain ⟨p, hp⟩ := one_poly (f := f) isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo a c) => hO x ⟨hx.1, hx.2.trans hcI.2⟩ hx.2.ne) (nonempty_Ioo.2 hcI.1)
  obtain ⟨q, hq⟩ := one_poly (f := f) isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo c b) => hO x ⟨hcI.1.trans hx.1, hx.2⟩ hx.1.ne') (nonempty_Ioo.2 hcI.2)
  let n := max p.natDegree q.natDegree + 1
  have hpn : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hqn : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  have zero : ∀ x ∈ Ioo a b, iteratedDeriv n f x = 0 := by
    intro x hx
    rcases lt_trichotomy x c with h | rfl | h
    · exact vanish_closure hf hp hpn (subset_closure ⟨hx.1, h⟩)
    · refine vanish_closure hf hp hpn ?_
      rw [closure_Ioo hcI.1.ne]
      exact ⟨hcI.1.le, le_rfl⟩
    · exact vanish_closure hf hq hqn (subset_closure ⟨h, hx.2⟩)
  obtain ⟨r, hr⟩ := poly_of_vanish (hcI.1.trans hcI.2) n hf zero
  exact hc ⟨a, b, hcI, r, hr⟩

/-! ### Step 2 -/

/-- Baire's theorem for the space `F`: on a piece of `F` one derivative vanishes. -/
lemma piece (hf : Smooth f) (hz : ∀ x, ∃ n, iteratedDeriv n f x = 0) (hne : (F f).Nonempty) :
    ∃ n a b, (Ioo a b ∩ F f).Nonempty ∧ ∀ x ∈ Ioo a b ∩ F f, iteratedDeriv n f x = 0 := by
  have : CompleteSpace (F f) := isClosed_F.completeSpace_coe
  have : Nonempty (F f) := hne.to_subtype
  obtain ⟨n, V, hV, ⟨x, hx⟩, -, hVn⟩ := (Baire.baire (X := F f) isOpen_univ univ_nonempty).2.1
    (fun n => {x | iteratedDeriv n f x = 0})
    (fun n => isClosed_eq ((hf n).continuous.comp continuous_subtypeVal) continuous_const)
    (fun x _ => mem_iUnion.2 (hz x))
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨a, b, hxI, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hW.mem_nhds hx)
  exact ⟨n, a, b, ⟨x, hxI, x.2⟩, fun y hy =>
    hVn (show (⟨y, hy.2⟩ : F f) ∈ Subtype.val ⁻¹' W from hI hy.1)⟩

/-! ### Step 3 -/

/-- On that piece all later derivatives vanish too. -/
lemma later (hf : Smooth f) {n : ℕ} {a b : ℝ}
    (h : ∀ x ∈ Ioo a b ∩ F f, iteratedDeriv n f x = 0) {m : ℕ} (hm : n ≤ m) :
    ∀ x ∈ Ioo a b ∩ F f, iteratedDeriv m f x = 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    intro x hx
    -- points of the piece different from `x` come near to `x`
    have acc : x ∈ closure ((Ioo a b ∩ F f) \ {x}) := by
      refine mem_closure_iff_nhds.2 fun W hW => ?_
      obtain ⟨a', b', hx', hI⟩ := mem_nhds_iff_exists_Ioo_subset.1
        (inter_mem hW (isOpen_Ioo.mem_nhds hx.1))
      obtain ⟨y, hy, hyx⟩ := no_isolated hf hx.2 hx'
      exact ⟨y, (hI hy.1).1, ⟨(hI hy.1).2, hy.2⟩, hyx⟩
    have : (𝓝[(Ioo a b ∩ F f) \ {x}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 acc
    -- the quotients converge to the next derivative, and they are `0`
    have lim : Tendsto (slope (iteratedDeriv m f) x) (𝓝[(Ioo a b ∩ F f) \ {x}] x)
        (𝓝 (iteratedDeriv (m + 1) f x)) := by
      rw [iteratedDeriv_succ]
      exact (hasDerivAt_iff_tendsto_slope.1 (hf m x).hasDerivAt).mono_left
        (nhdsWithin_mono x fun y hy => hy.2)
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ih x hx, ih y hy.1]
    simp

/-! ### Step 4 -/

/-- Let `J` be a set in one piece without bad points, and `c` in its closure. If all derivatives
from the order `n` on vanish at `c`, then the one of order `n` vanishes on `J`: otherwise the
polynomial on `J` has a degree `d ≥ n`, and the derivative of order `d` is a constant different
from `0` on `J`, and by continuity at `c`. -/
lemma vanish_gap (hf : Smooth f) {J : Set ℝ} (hJ : IsPreconnected J) (hJO : J ⊆ O f) {c : ℝ}
    (hc : c ∈ closure J) {n : ℕ} (h : ∀ m, n ≤ m → iteratedDeriv m f c = 0) :
    ∀ y ∈ J, iteratedDeriv n f y = 0 := by
  intro y hy
  obtain ⟨p, hp⟩ := one_poly hJ hJO ⟨y, hy⟩
  by_contra hne
  have hd : n ≤ p.natDegree := by
    by_contra hlt
    exact hne (vanish_closure hf hp (not_le.1 hlt) (subset_closure hy))
  have hp0 : p ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [iteratedDeriv_of_agree (hp y hy), iterate_map_zero, eval_zero]
  have const : ∀ x ∈ J, iteratedDeriv p.natDegree f x = p.natDegree.factorial * p.leadingCoeff := by
    intro x hx
    rw [iteratedDeriv_of_agree (hp x hx)]
    have h0 : (derivative^[p.natDegree] p).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p _).trans (Nat.sub_self _).le)
    rw [eq_C_of_natDegree_eq_zero h0, eval_C, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, leadingCoeff]
  have closed : IsClosed {x | iteratedDeriv p.natDegree f x =
      p.natDegree.factorial * p.leadingCoeff} :=
    isClosed_eq (hf _).continuous continuous_const
  have hcval : iteratedDeriv p.natDegree f c = p.natDegree.factorial * p.leadingCoeff :=
    closed.closure_subset_iff.2 const hc
  rw [h _ hd] at hcval
  exact mul_ne_zero (by exact_mod_cast p.natDegree.factorial_ne_zero)
    (leadingCoeff_ne_zero.2 hp0) hcval.symm

/-- The derivative of order `n` vanishes on the whole interval. From a point `y` outside `F` one
goes to the nearest point `c` of `F` on the side on which `F` has a point in the interval. -/
lemma whole (hf : Smooth f) {n : ℕ} {a b : ℝ} (hne : (Ioo a b ∩ F f).Nonempty)
    (h : ∀ x ∈ Ioo a b ∩ F f, iteratedDeriv n f x = 0) :
    ∀ y ∈ Ioo a b, iteratedDeriv n f y = 0 := by
  intro y hy
  by_cases hyF : y ∈ F f
  · exact h y ⟨hy, hyF⟩
  obtain ⟨z, hz, hzF⟩ := hne
  have hzy : z ≠ y := fun e => hyF (e ▸ hzF)
  rcases hzy.lt_or_gt with hlt | hlt
  · -- the left end
    obtain ⟨c, ⟨hcF, hcI⟩, hmax⟩ := (isCompact_Icc.inter_left (isClosed_F (f := f))).exists_isGreatest
      ⟨z, hzF, le_rfl, hlt.le⟩
    have hcy : c < y := lt_of_le_of_ne hcI.2 fun e => hyF (e ▸ hcF)
    refine vanish_gap hf isPreconnected_Ioc (J := Ioc c y) (c := c) (fun x hx => ?_) ?_
      (fun m hm => later hf h hm c ⟨⟨hz.1.trans_le hcI.1, hcy.trans hy.2⟩, hcF⟩) y ⟨hcy, le_rfl⟩
    · by_contra hxF
      exact absurd (hmax ⟨hxF, hcI.1.trans hx.1.le, hx.2⟩) (not_le.2 hx.1)
    · rw [closure_Ioc hcy.ne]; exact ⟨le_rfl, hcy.le⟩
  · -- the right end
    obtain ⟨c, ⟨hcF, hcI⟩, hmin⟩ := (isCompact_Icc.inter_left (isClosed_F (f := f))).exists_isLeast
      ⟨z, hzF, hlt.le, le_rfl⟩
    have hyc : y < c := lt_of_le_of_ne hcI.1 fun e => hyF (e ▸ hcF)
    refine vanish_gap hf isPreconnected_Ico (J := Ico y c) (c := c) (fun x hx => ?_) ?_
      (fun m hm => later hf h hm c ⟨⟨hy.1.trans hyc, hcI.2.trans_lt hz.2⟩, hcF⟩) y ⟨le_rfl, hyc⟩
    · by_contra hxF
      exact absurd (hmin ⟨hxF, hx.1, hx.2.le.trans hcI.2⟩) (not_le.2 hx.2)
    · rw [closure_Ico hyc.ne]; exact ⟨hyc.le, le_rfl⟩

/-! ### Step 5 -/

lemma F_empty (hf : Smooth f) (hz : ∀ x, ∃ n, iteratedDeriv n f x = 0) : F f = ∅ := by
  by_contra hF
  obtain ⟨n, a, b, ⟨x, hxI, hxF⟩, h⟩ := piece hf hz (ne_empty_iff_nonempty.1 hF)
  obtain ⟨p, hp⟩ := poly_of_vanish (hxI.1.trans hxI.2) n hf (whole hf ⟨x, hxI, hxF⟩ h)
  exact hxF ⟨a, b, hxI, p, hp⟩

/-- `top.most.vanishing-derivative.proof`. Let `f : ℝ → ℝ` have derivatives of every order, and
suppose that for each `x` there is `n ≥ 0` with `f⁽ⁿ⁾(x) = 0`. Then `f` is a polynomial. -/
theorem vanishing_derivative (f : ℝ → ℝ) (hf : ∀ n, Differentiable ℝ (iteratedDeriv n f))
    (hz : ∀ x, ∃ n, iteratedDeriv n f x = 0) : ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  have hO : (univ : Set ℝ) ⊆ O f := (compl_empty_iff.1 (F_empty hf hz)).symm.subset
  obtain ⟨p, hp⟩ := one_poly isPreconnected_univ hO univ_nonempty
  exact ⟨p, fun x => (hp x (mem_univ x)).self_of_nhds⟩

end Arche.Lessons.Next.N4Most.VanishingDerivative
