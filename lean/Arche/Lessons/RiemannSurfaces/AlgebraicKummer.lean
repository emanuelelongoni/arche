import Arche.Lessons.RiemannSurfaces.AlgebraicModel
import Arche.Lessons.RiemannSurfaces.Sphere
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-! The Riemann surface of `y ^ n = P(x)`: irreducibility, and the ramification of `x` over the
zeros of `P`, over the other values and over `∞`. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicKummer
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicPoly AlgebraicCover
  AlgebraicModel RiemannHurwitz RiemannHurwitzCount
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- The polynomial `y ^ n - P(x)`. -/
def kum (n : ℕ) (P : ℂ[X]) : ℂ[X][X] := X ^ n - C P

lemma kum_eval (n : ℕ) (P : ℂ[X]) (a b : ℂ) : (kum n P).evalEval a b = b ^ n - P.eval a := by
  rw [kum, evalEval_sub, evalEval_pow, evalEval_X, evalEval_C]

lemma kum_degree {n : ℕ} (P : ℂ[X]) : (kum n P).natDegree = n := natDegree_X_pow_sub_C _

/-- A linear factor divides `P` exactly once, so `y ^ n - P(x)` is irreducible by Eisenstein. -/
lemma kum_irreducible {n : ℕ} (hn : n ≠ 0) {P : ℂ[X]} {a : ℂ} (h : P.eval a = 0)
    (h' : P.derivative.eval a ≠ 0) : Irreducible (kum n P) := by
  have mon : (kum n P).Monic := monic_X_pow_sub_C P hn
  have pr : (Ideal.span {(X - C a : ℂ[X])}).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  have dv : (X - C a) ∣ P := dvd_iff_isRoot.mpr h
  refine irreducible_of_eisenstein_criterion pr ?_ (fun k hk => ?_) ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff]; exact pr.one_notMem
  · have hk : k < n := by
      have k1 := degree_le_natDegree (p := kum n P)
      rw [kum_degree] at k1
      exact_mod_cast hk.trans_le k1
    rw [kum, coeff_sub, coeff_X_pow, ite_eq_right hk.ne, zero_sub, Ideal.neg_mem_iff, coeff_C]
    split
    · exact Ideal.mem_span_singleton.mpr dv
    · exact Ideal.zero_mem _
  · rw [← natDegree_pos_iff_degree_pos, kum_degree]; exact Nat.pos_of_ne_zero hn
  · rw [kum, coeff_sub, coeff_X_pow, ite_eq_right (Ne.symm hn), zero_sub, coeff_C_zero, Ideal.neg_mem_iff,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨Q, rfl⟩
    refine h' ?_
    simp [derivative_mul, derivative_pow]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {n : ℕ} {P : ℂ[X]} {x y : X → OnePoint ℂ}
  (M : Model (kum n P) x y)
include M

lemma equation {p : X} (h1 : x p ≠ OnePoint.infty) (h2 : y p ≠ OnePoint.infty) :
    toC (y p) ^ n = P.eval (toC (x p)) := by
  have := M.eqn p h1 h2
  rw [kum_eval, sub_eq_zero] at this
  exact this

lemma both_finite (p : X) : ∀ᶠ q in 𝓝[≠] p, x q ≠ OnePoint.infty ∧ y q ≠ OnePoint.infty := by
  obtain ⟨A, B, fA, -, fin, -⟩ := M.bij
  exact (off_finite fA p).mono fun q hq => fin q hq

/-- Where `x` is finite, `y` is finite. -/
lemma finite_y (hn : n ≠ 0) {p : X} (h : x p ≠ OnePoint.infty) : y p ≠ OnePoint.infty := by
  intro hy
  have cx := (zeroPart (M.hx p) h).continuousAt
  have ci : ContinuousAt (fun q => infChart (y q)) p :=
    ContinuousAt.comp (f := y) (g := infChart) (infChart.continuousAt (by rw [hy]; simp))
      M.hy.continuous.continuousAt
  have t : Tendsto (fun q => infChart (y q) ^ n * P.eval (toC (x q))) (𝓝[≠] p)
      (𝓝 (infChart (y p) ^ n * P.eval (toC (x p)))) :=
    ((ci.pow n).mul (P.continuous.continuousAt.comp cx)).tendsto.mono_left nhdsWithin_le_nhds
  rw [hy, infChart_infty, zero_pow hn, zero_mul] at t
  have one : ∀ᶠ q in 𝓝[≠] p, infChart (y q) ^ n * P.eval (toC (x q)) = 1 := by
    have nz : ∀ᶠ q in 𝓝 p, y q ≠ ((0 : ℂ) : OnePoint ℂ) :=
      M.hy.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [hy]; simp))
    filter_upwards [both_finite M p, mem_nhdsWithin_of_mem_nhds nz] with q ⟨h1, h2⟩ h0
    have c0 : toC (y q) ≠ 0 := fun e => h0 (by rw [← coe_toC h2, e])
    rw [← equation M h1 h2, infChart_eq h0, inv_pow, inv_mul_cancel₀ (pow_ne_zero n c0)]
  have := punctured p
  exact zero_ne_one (tendsto_nhds_unique (t.congr' one) tendsto_const_nhds)

/-- Outside the zeros of `P` there is no ramification. -/
lemma ram_other (hn : n ≠ 0) (nc : ¬ ∃ q, ∀ p, x p = q) {p : X} (h : x p ≠ OnePoint.infty)
    (h0 : P.eval (toC (x p)) ≠ 0) : ram x p = 1 := by
  have cH : ∀ᶠ w in 𝓝 (x p), ContinuousAt (fun w => P.eval (toC w)) w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
    exact P.continuous.continuousAt.comp (zeroPart (F := id) contMDiffAt_id hw).continuousAt
  obtain ⟨σ, hσ⟩ := branch (x := x) M.hx.continuous hn (v := fun q => toC (y q)) cH h0
    (by filter_upwards [both_finite M p] with q hq
        exact (zeroPart (M.hy q) hq.2).continuousAt)
    (by filter_upwards [both_finite M p] with q hq
        exact equation M hq.1 hq.2)
  refine M.unramified nc (σ := fun w => (σ w : OnePoint ℂ)) ?_
  filter_upwards [hσ, both_finite M p] with q h1 h2
  rw [← h1, coe_toC h2.2]

omit M in
lemma chart_an {h : X → ℂ} {p : X} (hh : HoloAt h p) :
    AnalyticAt ℂ (fun z => h ((chartAt ℂ p).symm z)) (chartAt ℂ p p) :=
  HoloAt.analytic hh (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas _)
    (mem_chart_source ℂ p) (mem_chart_source ℂ _)

omit M in
lemma mero_holo {h : X → ℂ} {p : X} (hh : HoloAt h p) : MeroAt h p := (chart_an hh).meromorphicAt

omit M in
lemma ord_unit {h : X → ℂ} {p : X} (hh : HoloAt h p) (h0 : h p ≠ 0) : ord h p = 0 := by
  have a := chart_an hh
  rw [ord, a.meromorphicOrderAt_eq, a.analyticOrderAt_eq_zero.mpr
    (by rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)])]
  rfl

omit M in
lemma holo_eval (Q : ℂ[X]) {h : X → ℂ} {p : X} (hh : HoloAt h p) :
    HoloAt (fun q => Q.eval (h q)) p :=
  ContMDiffAt.comp p (I' := 𝓘(ℂ)) (g := fun z => Q.eval z)
    (Sphere.poly_an Q (h p)).contDiffAt.contMDiffAt hh

/-- The order of the equation at a point: `n ord(y) = ord(P(x))`. -/
lemma order_eq (hn : n ≠ 0) {p : X} {e : ℤ} (h : ord (fun q => P.eval (toC (x q))) p = e) :
    (n : ℤ) ∣ e := by
  have my : MeroAt (toC ∘ y) p := mero_toC M.hy p
  have : ord (fun q => P.eval (toC (x q))) p = ord ((toC ∘ y) ^ n) p := by
    refine ord_congr ?_
    filter_upwards [both_finite M p] with q hq
    exact (equation M hq.1 hq.2).symm
  have pw : ord ((toC ∘ y) ^ n) p = n * ord (toC ∘ y) p := meromorphicOrderAt_pow my
  rw [h, pw] at this
  cases hh : ord (toC ∘ y) p with
  | top => rw [hh, WithTop.mul_top (by exact_mod_cast hn)] at this; exact absurd this (by simp)
  | coe k => rw [hh] at this; exact ⟨k, by exact_mod_cast this⟩

/-- Over a simple zero of `P` the index is divisible by `n`. -/
lemma ram_zero (hn : n ≠ 0) {p : X} {a : ℂ} (hp : x p = a) (h : P.eval a = 0)
    (h' : P.derivative.eval a ≠ 0) (r0 : ram x p ≠ 0) : n ∣ ram x p := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h
  have Qa : Q.eval a ≠ 0 := by
    intro e; refine h' ?_; rw [hQ]; simp [derivative_mul, e]
  obtain ⟨r, hr, H⟩ := sub_chart (X := OnePoint ℂ) (φ := fun z => z - a) (p := (a : OnePoint ℂ))
    finChart_mem (by simp) (analyticAt_id.sub analyticAt_const) (by simp) univ_mem
  obtain ⟨c, hc, pc, sc, cc, -⟩ := H r hr le_rfl
  have ca : c (x p) = 0 := by rw [hp, cc _ pc]; simp
  have o1 : ord (fun q => c (x q)) p = (ram x p : ℤ) :=
    order_ram (M.hx p) r0 hc (by rwa [hp]) ca
  have hQ' : HoloAt (fun q => Q.eval (toC (x q))) p :=
    holo_eval Q (zeroPart (M.hx p) (by rw [hp]; simp))
  have o2 : ord (fun q => Q.eval (toC (x q))) p = 0 := ord_unit hQ' (by rw [hp]; exact Qa)
  have m1 : MeroAt (fun q => c (x q)) p := mero_holo
    (ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc (by rwa [hp])) (M.hx p))
  have o3 : ord (fun q => P.eval (toC (x q))) p = (ram x p : ℤ) := by
    rw [ord_congr (k := (fun q => c (x q)) * fun q => Q.eval (toC (x q))), ord_mul m1 (mero_holo hQ'), o1, o2, add_zero]
    have : ∀ᶠ q in 𝓝 p, x q ∈ c.source :=
      M.hx.continuous.continuousAt.eventually (c.open_source.mem_nhds (by rwa [hp]))
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, both_finite M p] with q hq h2
    rw [hQ, Pi.mul_apply, cc _ hq, finChart_eq h2.1]; simp
  exact_mod_cast order_eq M hn o3

omit M in
lemma infChart_toC {w : OnePoint ℂ} (h0 : w ≠ ((0 : ℂ) : OnePoint ℂ)) (h : w ≠ OnePoint.infty) :
    infChart w ≠ 0 ∧ toC w = (infChart w)⁻¹ := by
  have c0 : toC w ≠ 0 := fun e => h0 (by rw [← coe_toC h, e])
  rw [infChart_eq h0]; exact ⟨inv_ne_zero c0, (inv_inv _).symm⟩

lemma near_infty {p : X} (hp : x p = OnePoint.infty) : ∀ᶠ q in 𝓝[≠] p, infChart (x q) ≠ 0 ∧
    toC (y q) ^ n = infChart (x q) ^ (-(P.natDegree : ℤ)) * P.reverse.eval (infChart (x q)) := by
  have : ∀ᶠ q in 𝓝 p, x q ≠ ((0 : ℂ) : OnePoint ℂ) :=
    M.hx.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [hp]; simp))
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, both_finite M p] with q h0 h2
  obtain ⟨a, b⟩ := infChart_toC h0 h2.1
  exact ⟨a, by rw [equation M h2.1 h2.2, b, Sphere.evalInv P a]⟩

lemma holo_inf {p : X} (hp : x p = OnePoint.infty) : HoloAt (fun q => infChart (x q)) p :=
  ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas infChart_mem (by rw [hp]; simp)) (M.hx p)

/-- Over `∞` the index times the degree of `P` is divisible by `n`. -/
lemma ram_infty (hn : n ≠ 0) {p : X} (hp : x p = OnePoint.infty) (hP : P ≠ 0)
    (r0 : ram x p ≠ 0) : n ∣ P.natDegree * ram x p := by
  have o1 : ord (fun q => infChart (x q)) p = (ram x p : ℤ) :=
    order_ram (M.hx p) r0 infChart_mem (by rw [hp]; simp) (by rw [hp]; simp)
  have m1 := mero_holo (holo_inf M hp)
  have hQ' : HoloAt (fun q => P.reverse.eval (infChart (x q))) p := holo_eval _ (holo_inf M hp)
  have o2 : ord (fun q => P.reverse.eval (infChart (x q))) p = 0 := ord_unit hQ' (by
    rw [hp, infChart_infty, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hP)
  have pw : ord ((fun q => infChart (x q)) ^ (-(P.natDegree : ℤ))) p =
    (-(P.natDegree : ℤ) : ℤ) * ord (fun q => infChart (x q)) p := meromorphicOrderAt_zpow m1
  have m2 : MeroAt ((fun q => infChart (x q)) ^ (-(P.natDegree : ℤ))) p :=
    MeromorphicAt.zpow m1 _
  have o3 : ord (fun q => P.eval (toC (x q))) p = (-(P.natDegree * ram x p : ℕ) : ℤ) := by
    rw [ord_congr (k := ((fun q => infChart (x q)) ^ (-(P.natDegree : ℤ))) *
      fun q => P.reverse.eval (infChart (x q))), ord_mul m2 (mero_holo hQ'), pw, o1, o2, add_zero]
    · exact (WithTop.coe_mul (-(P.natDegree : ℤ)) (ram x p : ℤ)).symm.trans
        (congrArg _ (by push_cast; ring))
    filter_upwards [near_infty M hp, both_finite M p] with q hq h2
    rw [← equation M h2.1 h2.2, hq.2]; rfl
  have := order_eq M hn o3
  rw [Int.dvd_neg] at this
  exact_mod_cast this

/-- If `n` divides the degree of `P`, there is no ramification over `∞`. -/
lemma ram_infty_one (hn : n ≠ 0) (nc : ¬ ∃ q, ∀ p, x p = q) (hP : P ≠ 0) (h : n ∣ P.natDegree)
    {p : X} (hp : x p = OnePoint.infty) : ram x p = 1 := by
  obtain ⟨k, hk⟩ := h
  have nz : ∀ᶠ w in 𝓝 (x p), w ≠ ((0 : ℂ) : OnePoint ℂ) := isOpen_ne.mem_nhds (by rw [hp]; simp)
  have ci : ∀ w : OnePoint ℂ, w ≠ ((0 : ℂ) : OnePoint ℂ) → ContinuousAt infChart w := fun w hw =>
    infChart.continuousAt (by simpa using hw)
  obtain ⟨σ, hσ⟩ := branch (x := x) M.hx.continuous hn (H := fun w => P.reverse.eval (infChart w))
    (v := fun q => toC (y q) * infChart (x q) ^ k)
    (nz.mono fun w hw => P.reverse.continuous.continuousAt.comp (ci w hw))
    (by rw [hp, infChart_infty, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
        exact leadingCoeff_ne_zero.mpr hP)
    (by filter_upwards [both_finite M p, mem_nhdsWithin_of_mem_nhds
          (M.hx.continuous.continuousAt.eventually nz)] with q hq h0
        exact (zeroPart (M.hy q) hq.2).continuousAt.mul
          ((ContinuousAt.comp (f := x) (g := infChart) (ci _ h0) M.hx.continuous.continuousAt).pow k))
    (by filter_upwards [near_infty M hp] with q hq
        rw [mul_pow, hq.2, ← pow_mul, mul_comm k n, ← hk, zpow_neg, zpow_natCast]
        field_simp [hq.1])
  refine M.unramified nc (σ := fun w => (σ w / infChart w ^ k : ℂ)) ?_
  filter_upwards [hσ, both_finite M p, near_infty M hp] with q h1 h2 h3
  rw [← h1, mul_div_cancel_right₀ _ (pow_ne_zero k h3.1), coe_toC h2.2]

omit M in
/-- If the degree divides every index over `q`, there is one point over `q`. -/
lemma single {f : X → OnePoint ℂ} {d : ℕ} (hd : IsDegree f d) (d0 : d ≠ 0) (q : OnePoint ℂ)
    (h : ∀ p, f p = q → d ∣ ram f p) (h0 : ∀ p, ram f p ≠ 0) :
    ∃ p, f ⁻¹' {q} = {p} ∧ ram f p = d := by
  classical
  obtain ⟨fi, s⟩ := hd q
  have ne : (f ⁻¹' {q}).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    rw [e, finsum_mem_empty] at s
    exact d0 s.symm
  obtain ⟨p, hp⟩ := ne
  rw [finsum_mem_eq_finite_toFinset_sum _ fi, ← Finset.add_sum_erase _ _ (fi.mem_toFinset.mpr hp)] at s
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 p)) (h p hp)
  refine ⟨p, Subset.antisymm (fun p' hp' => ?_) (singleton_subset_iff.mpr hp), by omega⟩
  by_contra hn
  have := Finset.single_le_sum (f := fun p => ram f p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hn, fi.mem_toFinset.mpr hp'⟩)
  have := h0 p'
  omega

omit M in
/-- The sum of the numbers `e_p - 1`, if there is one point with `e = d` over each value of a
finite set and no ramification elsewhere. -/
lemma sum_ram {f : X → OnePoint ℂ} {d : ℕ} {R : Finset (OnePoint ℂ)}
    (h1 : ∀ a ∈ R, ∃ p, f ⁻¹' {a} = {p} ∧ ram f p = d) (h2 : ∀ p, f p ∉ R → ram f p = 1) :
    ∑ᶠ p, ((ram f p : ℤ) - 1) = R.card * ((d : ℤ) - 1) := by
  classical
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  choose! s h3 h4 using h1
  have fs (a) (ha : a ∈ R) : f (s a) = a := by
    have : s a ∈ f ⁻¹' {a} := by rw [h3 a ha]; rfl
    exact this
  rw [finsum_eq_sum_of_support_subset (s := R.image s), Finset.sum_image,
    Finset.sum_congr rfl fun a ha => by rw [h4 a ha], Finset.sum_const, nsmul_eq_mul]
  · intro a ha b hb e
    rw [← fs a ha, e, fs b hb]
  · intro p hp
    by_contra hn
    refine hp ?_
    change (ram f p : ℤ) - 1 = 0
    rw [h2 p fun hR => hn ?_]; · simp
    have : p ∈ f ⁻¹' {f p} := rfl
    rw [h3 _ hR] at this
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f p, hR, this.symm⟩)

end
end Arche.Lessons.RiemannSurfaces.AlgebraicKummer
