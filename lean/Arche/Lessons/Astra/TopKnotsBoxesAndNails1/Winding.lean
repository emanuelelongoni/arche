import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power

/-! Step 8. A hypothetical contraction would supply a continuous logarithm
of the complex detector on the first ring. On the two sides of the common
chord the imaginary parts have opposite signs. An intervening argument
between the two chord endpoints therefore cannot occur on both arcs. -/

namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Winding

open Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power
open scoped unitInterval
noncomputable section

private def power (A : Power.Circle) (x : E) := ‖x - A.c‖ ^ 2 - A.r ^ 2
private def height (A : Power.Circle) (x : E) := A.f (x - A.c)
private def detector (A : Power.Circle) (x : E) : ℂ :=
  (power A x : ℂ) + (height A x : ℂ) * Complex.I

private lemma safe (A : Power.Circle) {x : E} (hx : x ∉ A.ring) : detector A x ≠ 0 := by
  intro e
  have p : power A x = 0 := by simpa [detector] using congrArg Complex.re e
  have h : height A x = 0 := by simpa [detector] using congrArg Complex.im e
  apply hx
  refine ⟨h, ?_⟩
  unfold power at p
  nlinarith [A.pos, norm_nonneg (x - A.c)]

/-- Lift the homotopy starting at its constant end. -/
private lemma logarithm (A B : Power.Circle) (H : I × ↥A.ring → E) (q : E)
    (hc : Continuous H) (h0 : ∀ x, H (0,x) = x.val) (h1 : ∀ x, H (1,x) = q)
    (hn : ∀ t, H t ∉ B.ring) :
    ∃ L : C(↥A.ring, ℂ), ∀ x, Complex.exp (L x) = detector B x.val := by
  let R := fun p : I × ↥A.ring => H (unitInterval.symm p.1, p.2)
  have cr : Continuous R := hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
    continuous_snd)
  have cd : Continuous (detector B) := by
    have := B.f.continuous_of_finiteDimensional
    unfold detector power height
    fun_prop
  let F : C(I × ↥A.ring, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨detector B (R p), safe B (hn _)⟩, (cd.comp cr).subtype_mk _⟩
  let l : C(↥A.ring, ℂ) := ⟨fun _ => Complex.log (detector B q), continuous_const⟩
  have start (x : ↥A.ring) : F (0,x) = ⟨_, Complex.exp_ne_zero (l x)⟩ := by
    apply Subtype.ext
    have ne : q ∉ B.ring := h1 x ▸ hn (1,x)
    change detector B (H (unitInterval.symm 0, x)) = Complex.exp (Complex.log (detector B q))
    simp [h1, Complex.exp_log (safe B ne)]
  let cov := Complex.isCoveringMap_exp
  let K := cov.liftHomotopy F l start
  refine ⟨⟨fun x => K (1,x), by fun_prop⟩, fun x => ?_⟩
  have e : Complex.exp (K (1,x)) = detector B (H (unitInterval.symm 1, x)) :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts F l start) (1,x))
  simpa [h0] using e

private lemma expansion (A : Power.Circle) (x u : E) (t : ℝ) :
    power A (x + t • u) =
      power A x + 2 * inner ℝ (x - A.c) u * t + t^2 * ‖u‖^2 := by
  unfold power
  rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma factor (A : Power.Circle) (x u : E) (hu : ‖u‖ = 1) {a b : ℝ} (hab : a < b)
    (ha : x + a • u ∈ A.ring) (hb : x + b • u ∈ A.ring) (t : ℝ) :
    power A (x + t • u) = (t-a)*(t-b) := by
  have ea : power A (x + a • u) = 0 := by rw [power, ha.2, sub_self]
  have eb : power A (x + b • u) = 0 := by rw [power, hb.2, sub_self]
  rw [expansion, hu] at ea eb ⊢
  have h : 2 * inner ℝ (x - A.c) u + a + b = 0 := by
    apply (mul_eq_zero.mp (show (b-a) * (2 * inner ℝ (x - A.c) u + a + b) = 0 by
      nlinarith)).resolve_left (sub_ne_zero.mpr hab.ne')
  linear_combination ea + (t-a) * h

private lemma transverse (A B : Power.Circle) (ne : A.plane ≠ B.plane)
    {x : E} (ha : x ∈ A.plane) (hb : x ∈ B.plane) :
    ∃ v ∈ A.f.ker, B.f v ≠ 0 := by
  by_contra! h
  have le : A.f.ker ≤ B.f.ker := fun v hv => h v hv
  have eq : A.f.ker = B.f.ker := Submodule.eq_of_le_of_finrank_le le (by
    have hA := Module.Dual.finrank_ker_add_one_of_ne_zero A.nonzero
    have hB := Module.Dual.finrank_ker_add_one_of_ne_zero B.nonzero
    omega)
  have e (C : Power.Circle) (hc : x ∈ C.plane) (y : E) : y ∈ C.plane ↔ y - x ∈ C.f.ker := by
    change y - C.c ∈ C.f.ker ↔ _
    constructor
    · intro hy; simpa using C.f.ker.sub_mem hy (show x - C.c ∈ C.f.ker from hc)
    · intro hy; simpa using C.f.ker.add_mem hy (show x - C.c ∈ C.f.ker from hc)
  apply ne
  ext y
  rw [e A ha, e B hb, eq]

/-- Radial projection from an interior point, using the positive root. -/
private def gain (c z h : ℝ) := (Real.sqrt (z ^ 2 - c * h) - z) / h

private lemma gain_spec {c z h : ℝ} (hc : c < 0) (hh : 0 < h) :
    0 < gain c z h ∧
    c + 2 * z * gain c z h + gain c z h ^ 2 * h = 0 ∧
    (c + 2*z + h = 0 → gain c z h = 1) := by
  have hm := mul_neg_of_neg_of_pos hc hh
  have hlt : |z| < Real.sqrt (z^2 - c*h) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  unfold gain
  refine ⟨div_pos (sub_pos.mpr ((le_abs_self _).trans_lt hlt)) hh, ?_, ?_⟩
  · have e := Real.sq_sqrt (show 0 ≤ z^2 - c*h by nlinarith [sq_nonneg z])
    field_simp
    nlinarith
  · intro e
    have hz : z^2 - c*h = (z+h)^2 := by nlinarith
    rw [hz, Real.sqrt_sq (by linarith), add_sub_cancel_left, div_self hh.ne']

/-- A path in the direction plane, avoiding zero, gives a path in the ring. -/
private lemma radial (A : Power.Circle) (m : E) (hm : m ∈ A.plane)
    (hi : power A m < 0) {X : Type} [TopologicalSpace X] (w : X → E)
    (cw : Continuous w) (hw : ∀ t, w t ∈ A.f.ker) (nz : ∀ t, w t ≠ 0) :
    ∃ γ : C(X, ↥A.ring),
      (∀ t, ∃ k : ℝ, 0 < k ∧ (γ t).val = m + k • w t) ∧
      (∀ t, m + w t ∈ A.ring → (γ t).val = m + w t) := by
  let k t := gain (power A m) (inner ℝ (m - A.c) (w t)) (‖w t‖ ^ 2)
  have ck : Continuous k := by
    unfold k gain
    have cz : Continuous fun t => inner ℝ (m - A.c) (w t) := by fun_prop
    have ch := cw.norm.pow 2
    exact (((cz.pow 2).sub (continuous_const.mul ch)).sqrt.sub cz).div ch
      (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (nz t)))
  have gs (t : X) := gain_spec (z := inner ℝ (m - A.c) (w t)) hi
    (sq_pos_of_pos (norm_pos_iff.mpr (nz t)))
  have mem (t : X) : m + k t • w t ∈ A.ring := by
    have e : power A (m + k t • w t) = 0 := by rw [expansion]; exact (gs t).2.1
    constructor
    · change m + k t • w t - A.c ∈ A.f.ker
      rw [add_sub_right_comm]
      exact A.f.ker.add_mem hm (A.f.ker.smul_mem _ (hw t))
    · unfold power at e
      nlinarith [A.pos, norm_nonneg (m + k t • w t - A.c)]
  refine ⟨⟨fun t => ⟨_, mem t⟩, (continuous_const.add (ck.smul cw)).subtype_mk _⟩,
    fun t => ⟨k t, (gs t).1, rfl⟩, ?_⟩
  intro t ht
  have e : power A (m + (1:ℝ) • w t) = 0 := by rw [one_smul, power, ht.2, sub_self]
  rw [expansion] at e
  have ek : k t = 1 := (gs t).2.2 (by simpa using e)
  change m + k t • w t = _
  rw [ek, one_smul]

/-- Bend the chord towards v and project radially from its midpoint.
Every value strictly between the endpoint readings occurs on this side. -/
private lemma side (A B : Power.Circle) (x u : E) (hu : ‖u‖ = 1)
    (line : ∀ t : ℝ, x + t • u ∈ A.plane ∩ B.plane) {a b : ℝ} (hab : a < b)
    (ha : x + a • u ∈ A.ring) (hb : x + b • u ∈ A.ring)
    (v : E) (hv : v ∈ A.f.ker) (hv' : B.f v ≠ 0)
    (f : C(↥A.ring, ℝ)) (z : ℝ)
    (hz : z ∈ Set.uIcc (f ⟨_,ha⟩) (f ⟨_,hb⟩))
    (za : z ≠ f ⟨_,ha⟩) (zb : z ≠ f ⟨_,hb⟩) :
    ∃ y : ↥A.ring, f y = z ∧ 0 < height B y.val * B.f v := by
  let d := (a+b)/2
  let m := x + d • u
  have mi : power A m < 0 := by
    rw [show m = x + d • u from rfl, factor A x u hu hab ha hb]
    unfold d
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  let w := fun t : ℝ => (x + t • u - m) + ((t-a)*(b-t)) • v
  have cw : Continuous w := by unfold w; fun_prop
  have sub (t : ℝ) (C : Power.Circle) (h : ∀ r : ℝ, x + r • u ∈ C.plane) :
      x + t • u - m ∈ C.f.ker := by
    simpa using C.f.ker.sub_mem (show x + t • u - C.c ∈ C.f.ker from h t)
      (show m - C.c ∈ C.f.ker from h d)
  have hw (t : ℝ) : w t ∈ A.f.ker :=
    A.f.ker.add_mem (sub t A (fun r => (line r).1)) (A.f.ker.smul_mem _ hv)
  have fw (t : ℝ) : B.f (w t) = (t-a)*(b-t) * B.f v := by
    have h : B.f (x + t • u - m) = 0 := sub t B (fun r => (line r).2)
    rw [show w t = _ + _ from rfl, map_add, h, zero_add, map_smul, smul_eq_mul]
  have endpt (t : ℝ) (ht : t = a ∨ t = b) : w t = (t-d) • u := by
    rcases ht with rfl | rfl <;> simp [w, m, sub_smul]
  have nz (t : ℝ) : w t ≠ 0 := by
    intro h
    have e := fw t
    rw [h, map_zero] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_right hv'
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := b)] at e'
    rw [endpt t e'] at h
    have hn : u ≠ 0 := by intro he; simp [he] at hu
    have := (smul_eq_zero.mp h).resolve_right hn
    unfold d at this
    rcases e' with rfl | rfl <;> linarith
  obtain ⟨γ, hg, fix⟩ := radial A m (line d).1 mi w cw hw nz
  have atEnd (t : ℝ) (ht : t = a ∨ t = b) (hr : x + t • u ∈ A.ring) :
      γ t = ⟨_,hr⟩ := by
    have e : m + w t = x + t • u := by
      rw [endpt t ht, sub_smul]
      unfold m
      abel
    exact Subtype.ext ((fix t (e.symm ▸ hr)).trans e)
  let g := fun t => f (γ t)
  have cg : Continuous g := f.continuous.comp γ.continuous
  have ea : g a = f ⟨_,ha⟩ := congrArg f (atEnd a (.inl rfl) ha)
  have eb : g b = f ⟨_,hb⟩ := congrArg f (atEnd b (.inr rfl) hb)
  rw [← ea, ← eb] at hz
  obtain ⟨t, ht, eq⟩ := intermediate_value_uIcc cg.continuousOn hz
  rw [Set.uIcc_of_le hab.le] at ht
  have at' : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact za (eq.symm.trans ea))
  have tb : t < b := lt_of_le_of_ne ht.2 (by rintro rfl; exact zb (eq.symm.trans eb))
  refine ⟨γ t, eq, ?_⟩
  obtain ⟨k, hk, he⟩ := hg t
  have hm : B.f (m - B.c) = 0 := (line d).2
  rw [height, he, add_sub_right_comm, map_add, hm, zero_add, map_smul, smul_eq_mul, fw]
  rw [← mul_assoc, mul_assoc _ (B.f v), ← sq]
  exact mul_pos (mul_pos hk (mul_pos (sub_pos.mpr at') (sub_pos.mpr tb))) (sq_pos_of_ne_zero hv')

/-- The real component has opposite signs at the chord endpoints. -/
private lemma across (B : Power.Circle) (x u : E) (hu : ‖u‖ = 1) {a b c d : ℝ}
    (hc : x + c • u ∈ B.ring) (hd : x + d • u ∈ B.ring)
    (alt : (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) :
    power B (x + a • u) * power B (x + b • u) < 0 := by
  have hcd : c < d := by rcases alt with ⟨_, h, h'⟩ | ⟨h, h', _⟩ <;> exact h.trans h'
  rw [factor B x u hu hcd hc hd, factor B x u hu hcd hc hd]
  rcases alt with ⟨e, g, h⟩ | ⟨e, g, h⟩
  · exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr e) (sub_neg.mpr (e.trans hcd)))
      (mul_neg_of_pos_of_neg (sub_pos.mpr g) (sub_neg.mpr h))
  · exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr e) (sub_neg.mpr g))
      (mul_pos (sub_pos.mpr (hcd.trans h)) (sub_pos.mpr h))

/-- A linked round ring cannot be contracted in the complement of its partner. -/
theorem linked (A B : Power.Circle) (h : Linked A B) :
    ¬ ∃ (H : I × ↥A.ring → E) (q : E), Continuous H ∧
      (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) = q) ∧ ∀ t, H t ∉ B.ring := by
  rintro ⟨H, q, hc, h0, h1, hn⟩
  obtain ⟨L, eL⟩ := logarithm A B H q hc h0 h1 hn
  let f : C(↥A.ring, ℝ) := ⟨fun y => (L y).im, by fun_prop⟩
  have re (y : ↥A.ring) : power B y.val = Real.exp (L y).re * Real.cos (f y) := by
    simpa [detector, Complex.exp_re, f] using congrArg Complex.re (eL y).symm
  have im (y : ↥A.ring) : height B y.val = Real.exp (L y).re * Real.sin (f y) := by
    simpa [detector, Complex.exp_im, f] using congrArg Complex.im (eL y).symm
  obtain ⟨_, ne, x, u, hu, hl, a, b, c, d, ha, hb, alt⟩ := h
  have line (t : ℝ) : x + t • u ∈ A.plane ∩ B.plane := hl.symm ▸ Set.mem_range_self t
  have hab : a < b := by rcases alt with ⟨g, k, _⟩ | ⟨_, g, k⟩ <;> exact g.trans k
  let p : ↥A.ring := ⟨_, (ha a).mpr (.inl rfl)⟩
  let r : ↥A.ring := ⟨_, (ha b).mpr (.inr rfl)⟩
  have different : f p ≠ f r := by
    intro eq
    have neg : power B p.val * power B r.val < 0 := across B x u hu
      ((hb c).mpr (.inl rfl)) ((hb d).mpr (.inr rfl)) alt
    rw [re p, re r, eq, mul_mul_mul_comm, ← sq] at neg
    exact (not_lt_of_ge (mul_nonneg
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (sq_nonneg _))) neg
  let z := (f p + f r) / 2
  have hz : z ∈ Set.uIcc (f p) (f r) := by
    rw [Set.mem_uIcc]
    unfold z
    rcases lt_or_gt_of_ne different with he | he
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have za : z ≠ f p := by unfold z; intro e; apply different; linarith
  have zb : z ≠ f r := by unfold z; intro e; apply different; linarith
  have sign (v : E) (hv : v ∈ A.f.ker) (hv' : B.f v ≠ 0) :
      0 < Real.sin z * B.f v := by
    obtain ⟨y, hy, e⟩ := side A B x u hu line hab p.property r.property v hv hv' f z hz za zb
    rw [im y, hy, mul_assoc] at e
    exact pos_of_mul_pos_right e (Real.exp_pos _).le
  obtain ⟨v, hv, hv'⟩ := transverse A B ne (line a).1 (line a).2
  have hpos := sign v hv hv'
  have hneg := sign (-v) (A.f.ker.neg_mem hv) (by rw [map_neg]; exact neg_ne_zero.mpr hv')
  rw [map_neg, mul_neg] at hneg
  linarith

end
end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Winding
