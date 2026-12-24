import Arche.Lessons.RiemannSurfaces.EgSphereTorus
import Arche.Lessons.RiemannSurfaces.Iso
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic

/-!
Meromorphic functions, degrees and automorphisms of the sphere.
-/

open Set Filter Metric Function Polynomial
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Sphere
open Shared Functions Degree Iso EgSphereTorus
set_option linter.unusedSectionVars false

abbrev S := OnePoint ℂ
/-- The point at infinity. -/
abbrev inf : S := OnePoint.infty

variable {F G : S → S} {P Q : ℂ[X]}

lemma nearFin {R : S → Prop} {z : ℂ} (h : ∀ᶠ w : ℂ in 𝓝[≠] z, R (w : S)) :
    ∀ᶠ x in 𝓝[≠] (z : S), R x :=
  of_near_chart_ne (e := finChart) (by simp) (by simpa using h)

lemma nearFin' {R : S → Prop} {z : ℂ} (h : ∀ᶠ x in 𝓝[≠] (z : S), R x) :
    ∀ᶠ w : ℂ in 𝓝[≠] z, R (w : S) := by
  simpa using near_chart_ne (e := finChart) (by simp) h

/-- A limit of quotients in the sphere. -/
lemma value {G : ℂ → S} {a : ℂ} (hG : ContinuousAt G a) {u v : ℂ → ℂ} (hu : ContinuousAt u a)
    (hv : ContinuousAt v a) (h : ∀ᶠ z in 𝓝[≠] a, v z ≠ 0 ∧ G z = ((u z / v z : ℂ) : S))
    (ne : ¬ (u a = 0 ∧ v a = 0)) :
    (v a = 0 → G a = inf) ∧ (v a ≠ 0 → G a = ((u a / v a : ℂ) : S)) := by
  constructor
  · intro h0
    have hu0 : u a ≠ 0 := fun e => ne ⟨e, h0⟩
    have l1 : Tendsto (fun z => flip (G z)) (𝓝[≠] a) (𝓝 (flip (G a))) :=
      ((continuous_flip.continuousAt).comp hG).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun z => ((v z / u z : ℂ) : S)) (𝓝[≠] a) (𝓝 ((v a / u a : ℂ) : S)) :=
      ((OnePoint.continuous_coe.tendsto _).comp (hv.div hu hu0)).mono_left nhdsWithin_le_nhds
    have e : (fun z => flip (G z)) =ᶠ[𝓝[≠] a] fun z => ((v z / u z : ℂ) : S) := by
      filter_upwards [h, (hu.eventually_ne hu0).filter_mono nhdsWithin_le_nhds] with z hz hn
      rw [hz.2, flip_coe (div_ne_zero hn hz.1), inv_div]
    have := tendsto_nhds_unique (l1.congr' e) l2
    rw [h0, zero_div] at this
    rw [← flip_flip (G a), this, flip_zero]
  · intro h0
    have l2 : Tendsto (fun z => ((u z / v z : ℂ) : S)) (𝓝[≠] a) (𝓝 ((u a / v a : ℂ) : S)) :=
      ((OnePoint.continuous_coe.tendsto _).comp (hu.div hv h0)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (h.mono fun z hz => hz.2)) l2

/-- The function `P / Q` on the sphere, with an arbitrary value at `∞`. -/
def rat (P Q : ℂ[X]) (x : S) : ℂ := P.eval (toC x) / Q.eval (toC x)

/-- The map `F` of the sphere is the rational function `P / Q`. -/
def IsQuotient (F : S → S) (P Q : ℂ[X]) : Prop :=
  Q ≠ 0 ∧ ∀ z : ℂ, Q.eval z ≠ 0 → F z = ((P.eval z / Q.eval z : ℂ) : S)

lemma evalInv (P : ℂ[X]) {w : ℂ} (hw : w ≠ 0) :
    P.eval w⁻¹ = w ^ (-(P.natDegree : ℤ)) * P.reverse.eval w := by
  have := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  rw [zpow_neg, zpow_natCast, ← inv_pow, mul_comm]
  exact h.symm

lemma poly_an (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => P.eval w) z :=
  P.differentiable.analyticAt z

lemma rat_flip (P Q : ℂ[X]) : ∀ w : ℂ, w ≠ 0 → rat P Q (flip (w : S)) =
    w ^ ((Q.natDegree : ℤ) - P.natDegree) * (P.reverse.eval w / Q.reverse.eval w) := by
  intro w hw
  rw [flip_coe hw, rat, toC_coe, evalInv P hw, evalInv Q hw, sub_eq_add_neg, zpow_add₀ hw]
  have := zpow_ne_zero (Q.natDegree : ℤ) hw
  rw [zpow_neg w Q.natDegree]
  field_simp

/-- Rational functions are meromorphic, also at `∞`. -/
lemma mero_rat (P Q : ℂ[X]) : Mero (rat P Q) := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [meroAt_iff infChart_mem (by simp), infChart_infty]
    refine MeromorphicAt.congr (f := fun w => w ^ ((Q.natDegree : ℤ) - P.natDegree) *
      (P.reverse.eval w / Q.reverse.eval w)) ?_ ?_
    · exact ((MeromorphicAt.id 0).zpow _).mul
        ((poly_an _ 0).meromorphicAt.div (poly_an _ 0).meromorphicAt)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (rat_flip P Q w hw).symm
  | coe z =>
    rw [meroAt_iff finChart_mem (by simp), finChart_coe]
    exact (poly_an P z).meromorphicAt.div (poly_an Q z).meromorphicAt

/-- At `∞` the order is `deg Q - deg P`. -/
lemma ord_rat_infty (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ord (rat P Q) inf = ((Q.natDegree : ℤ) - P.natDegree : ℤ) := by
  have hm := (meroAt_iff infChart_mem (by simp)).mp (mero_rat P Q inf)
  rw [ord_eq infChart_mem (by simp), meromorphicOrderAt_eq_int_iff hm, infChart_infty]
  have h0 (R : ℂ[X]) (hR : R ≠ 0) : R.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hR
  refine ⟨fun w => P.reverse.eval w / Q.reverse.eval w,
    (poly_an _ 0).div (poly_an _ 0) (h0 Q hQ), div_ne_zero (h0 P hP) (h0 Q hQ), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [infChart_symm, rat_flip P Q w hw, sub_zero, smul_eq_mul]

lemma order_poly (hP : P ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w => P.eval w) z = (P.rootMultiplicity z : ℤ) := by
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP z
  rw [meromorphicOrderAt_eq_int_iff (poly_an P z).meromorphicAt]
  refine ⟨fun w => q.eval w, poly_an q z, fun h => hq (dvd_iff_isRoot.mpr h), .of_forall fun w => ?_⟩
  conv_lhs => rw [e]
  simp

lemma nonzero (hQ : Q ≠ 0) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, Q.eval w ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (poly_an Q z).meromorphicAt).mp
    (by rw [order_poly hQ]; exact WithTop.coe_ne_top)

lemma ord_fin (h : S → ℂ) (z : ℂ) : ord h z = meromorphicOrderAt (fun w : ℂ => h w) z := by
  rw [ord_eq finChart_mem (by simp), finChart_coe]; rfl

lemma ord_rat (hP : P ≠ 0) (hQ : Q ≠ 0) (z : ℂ) :
    ord (rat P Q) z = ((P.rootMultiplicity z : ℤ) - Q.rootMultiplicity z : ℤ) := by
  rw [ord_fin]
  have : (fun w : ℂ => rat P Q w) = (fun w => P.eval w) * (fun w => Q.eval w)⁻¹ := by
    ext w; simp [rat, div_eq_mul_inv]
  rw [this, meromorphicOrderAt_mul (poly_an P z).meromorphicAt (poly_an Q z).meromorphicAt.inv,
    meromorphicOrderAt_inv, order_poly hP, order_poly hQ, sub_eq_add_neg]
  rfl

/-- Two maps that are the same quotient are equal. -/
lemma unique (hF : Holo F) (hG : Holo G) (h : IsQuotient F P Q) (h' : IsQuotient G P Q) :
    F = G := by
  refine identity (p := ((0 : ℂ) : S)) hF hG ?_
  have := punctured ((0 : ℂ) : S)
  exact (nearFin (R := fun x => F x = G x)
    ((nonzero h.1 0).mono fun w hw => (h.2 w hw).trans (h'.2 w hw).symm)).frequently

/-- Every quotient of polynomials is a meromorphic function on the sphere. -/
theorem exists_map (P : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ F : S → S, Holo F ∧ (∃ x, F x ≠ inf) ∧ IsQuotient F P Q ∧
      ∀ x, toC ∘ F =ᶠ[𝓝[≠] x] rat P Q := by
  obtain ⟨F, hF, hne, hn, -, hv⟩ := fill (mero_rat P Q)
  refine ⟨F, hF, hne, ⟨hQ, fun z hz => ?_⟩, hn⟩
  refine hv z ?_
  have a : HoloAt (fun w : ℂ => P.eval w / Q.eval w) (finChart (z : S)) := by
    rw [finChart_coe]
    exact ((poly_an P z).div (poly_an Q z) hz).contDiffAt.contMDiffAt
  have b : HoloAt (fun x : S => P.eval (finChart x) / Q.eval (finChart x)) (z : S) :=
    ContMDiffAt.comp (z : S) (g := fun w : ℂ => P.eval w / Q.eval w) a
      (contMDiffAt_of_mem_maximalAtlas finChart_mem (by simp))
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (show (z : S) ∈ ({inf}ᶜ : Set S) by simp)]
    with x hx
  rw [finChart_eq hx, rat]

lemma near_ne_inf (hF : Holo F) (hne : ∃ x, F x ≠ inf) (x : S) : ∀ᶠ y in 𝓝[≠] x, F y ≠ inf := by
  by_contra h
  obtain ⟨y, hy⟩ := hne
  exact hy (congrFun (identity hF (contMDiff_const (c := inf)) h) y)

/-- A map given by a quotient, near each point. -/
lemma near_rat (h : IsQuotient F P Q) (z : ℂ) : toC ∘ F =ᶠ[𝓝[≠] (z : S)] rat P Q :=
  nearFin (R := fun x => (toC ∘ F) x = rat P Q x)
    ((nonzero h.1 z).mono fun w hw => by simp [h.2 w hw, rat])

/-- A function without zeros and poles in the plane, and without a pole at `∞`, is constant. -/
lemma constantUnit {K : S → ℂ} (hK : Mero K) (h0 : ∀ z : ℂ, ord K z = 0) (hi : 0 ≤ ord K inf) :
    ∃ c ≠ 0, ∀ x, K =ᶠ[𝓝[≠] x] fun _ => c := by
  obtain ⟨G, hG, -, hn, hp, -⟩ := fill hK
  have np : ∀ x, G x ≠ inf := by
    intro x hx
    have := (hp x).mp hx
    induction x using OnePoint.rec with
    | infty => exact absurd hi (not_le.mpr this)
    | coe z => rw [h0] at this; exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := constant (h := toC ∘ G) fun x => zeroPart (hG x) (np x)
  have e (x : S) : K =ᶠ[𝓝[≠] x] fun _ => c := (hn x).symm.trans (.of_forall hc)
  refine ⟨c, fun c0 => ?_, e⟩
  have : ord K ((0 : ℂ) : S) = ⊤ := ord_eq_top.mpr ((e _).mono fun x hx => hx.trans c0)
  rw [h0] at this
  exact WithTop.zero_ne_top this

lemma evalProd (T : Finset ℂ) (m : ℂ → ℤ) (z : ℂ) :
    (∏ a ∈ T, (X - C a) ^ (m a).toNat).eval z / (∏ a ∈ T, (X - C a) ^ (-m a).toNat).eval z =
      ∏ a ∈ T, (z - a) ^ m a := by
  rw [Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  rcases le_total 0 (m a) with h | h
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr h), pow_zero, div_one, ← zpow_natCast,
      Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonpos h, pow_zero, one_div, ← zpow_natCast,
      Int.toNat_of_nonneg (neg_nonneg.mpr h), zpow_neg, inv_inv]

/-- The order of the product of the factors `(z - a) ^ m a`. -/
lemma order_prod (T : Finset ℂ) (m : ℂ → ℤ) (hT : ∀ a ∉ T, m a = 0) (z : ℂ) :
    meromorphicOrderAt (fun w => ∏ a ∈ T, (w - a) ^ m a) z = (m z : ℤ) := by
  have lin (a : ℂ) : MeromorphicAt (fun w : ℂ => w - a) z :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have o (a : ℂ) : meromorphicOrderAt (fun w : ℂ => (w - a) ^ m a) z =
      ((if a = z then m a else 0 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (show MeromorphicAt (fun w : ℂ => (w - a) ^ m a) z from
      (lin a).zpow _)]
    split_ifs with h
    · subst h
      exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, .of_forall fun w => by simp⟩
    · refine ⟨fun w => (w - a) ^ m a, ?_, zpow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)),
        .of_forall fun w => by simp⟩
      exact (analyticAt_id.sub analyticAt_const).fun_zpow (sub_ne_zero.mpr (Ne.symm h))
  have := meromorphicOrderAt_prod (s := T) (x := z) (f := fun a w => (w - a) ^ m a)
    fun a _ => (lin a).zpow _
  have e : (fun w => ∏ a ∈ T, (w - a) ^ m a) = ∏ a ∈ T, fun w => (w - a) ^ m a := by
    ext w; simp
  rw [e, this, Finset.sum_congr rfl fun a _ => o a, ← WithTop.coe_sum, Finset.sum_ite_eq']
  by_cases hz : z ∈ T
  · simp [hz]
  · simp [hz, hT z hz]

/-- Part (a): every meromorphic function on the sphere is a quotient of polynomials, which have no
common zero. -/
theorem rational (hF : Holo F) (hne : ∃ x, F x ≠ inf) :
    ∃ P Q : ℂ[X], IsQuotient F P Q ∧ ∀ z, ¬ (P.eval z = 0 ∧ Q.eval z = 0) := by
  classical
  have hh := mero_toC hF
  by_cases ht : ord (toC ∘ F) inf = ⊤
  · refine ⟨0, 1, ⟨one_ne_zero, fun z _ => ?_⟩, by simp⟩
    have : F = fun _ => ((0 : ℂ) : S) := by
      refine identity (p := inf) hF contMDiff_const ?_
      have := punctured inf
      refine Eventually.frequently ?_
      filter_upwards [near_ne_inf hF hne inf, ord_eq_top.mp ht] with x h1 h2
      rw [← coe_toC h1]; exact congrArg _ h2
    simp [this]
  have nt := ord_top hh ht
  let m : ℂ → ℤ := fun z => (ord (toC ∘ F) z).untop₀
  have hm (z : ℂ) : ord (toC ∘ F) z = (m z : ℤ) := (WithTop.coe_untop₀_of_ne_top (nt z)).symm
  have fin : {z : ℂ | m z ≠ 0}.Finite := by
    have := finite_of_near (P := fun x => ord (toC ∘ F) x ≠ 0) fun x =>
      (ord_near (hh x) (nt x)).mono fun y hy h => h hy
    refine (this.preimage (f := ((↑) : ℂ → S)) OnePoint.coe_injective.injOn).subset fun z hz => ?_
    simp only [mem_preimage, mem_ofPred_eq, hm]
    exact_mod_cast hz
  let T := fin.toFinset
  have hT (a) (ha : a ∉ T) : m a = 0 := by simpa [T] using ha
  let P : ℂ[X] := ∏ a ∈ T, (X - C a) ^ (m a).toNat
  let Q : ℂ[X] := ∏ a ∈ T, (X - C a) ^ (-m a).toNat
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)
  have hR := mero_rat P Q
  have oR (z : ℂ) : ord (rat P Q) z = (m z : ℤ) := by
    rw [ord_fin, ← order_prod T m hT z]
    congr 1; ext w; exact evalProd T m w
  let K := (toC ∘ F) * (rat P Q)⁻¹
  have mK : Mero K := fun x => (hh x).mul (hR x).inv
  have oK (z : ℂ) : ord K z = 0 := by
    rw [ord_mul (hh z) (hR z).inv, ord_inv, hm, oR]
    exact_mod_cast add_neg_cancel (m z)
  have unit : ∃ c ≠ 0, ∀ x, K =ᶠ[𝓝[≠] x] fun _ => c := by
    rcases le_total 0 (ord K inf) with h | h
    · exact constantUnit mK oK h
    · obtain ⟨c, hc, e⟩ := constantUnit (K := K⁻¹) (fun x => (mK x).inv)
        (fun z => by rw [ord_inv, oK]; rfl) (by
          rw [ord_inv]
          cases hk : ord K inf with
          | top => simp
          | coe n =>
            rw [hk] at h
            have : n ≤ 0 := by exact_mod_cast h
            exact_mod_cast neg_nonneg.mpr this)
      exact ⟨c⁻¹, inv_ne_zero hc, fun x => (e x).mono fun y hy => by
        have hy : (K y)⁻¹ = c := hy
        show K y = c⁻¹
        rw [← hy, inv_inv]⟩
  obtain ⟨c, hc, e⟩ := unit
  have disj (z : ℂ) : ¬ (P.eval z = 0 ∧ Q.eval z = 0) := by
    rintro ⟨h1, h2⟩
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1 h2
    obtain ⟨a, -, ha⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at ha hb
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨rfl, hb⟩ := hb
    omega
  refine ⟨C c * P, Q, ⟨hQ, fun z hz => ?_⟩, fun z h => disj z ⟨by simpa [hc] using h.1, h.2⟩⟩
  refine (value (G := fun w : ℂ => F w) (u := fun w => (C c * P).eval w) (v := fun w => Q.eval w)
    ((hF.continuous.comp OnePoint.continuous_coe).continuousAt) (poly_an _ z).continuousAt
    (poly_an _ z).continuousAt ?_ fun h => hz h.2).2 hz
  filter_upwards [nonzero hQ z, nonzero hP z, nearFin' (near_ne_inf hF hne z), nearFin' (e z)]
    with w h1 h2 h3 h4
  refine ⟨h1, ?_⟩
  rw [← coe_toC h3]
  have h4 : toC (F w) * (P.eval w / Q.eval w)⁻¹ = c := h4
  congr 1
  rw [eval_mul, eval_C, ← h4]
  field_simp

/-! ### Degree -/

lemma near_all (hF : Holo F) (h : IsQuotient F P Q) (x : S) : toC ∘ F =ᶠ[𝓝[≠] x] rat P Q := by
  obtain ⟨G, hG, -, hq, hn⟩ := exists_map P h.1
  exact unique hF hG h hq ▸ hn x

lemma not_all_inf (h : IsQuotient F P Q) : ∃ x, F x ≠ inf := by
  obtain ⟨w, hw⟩ := (nonzero h.1 0).exists
  exact ⟨w, by rw [h.2 w hw]; simp⟩

lemma num_ne_zero (hF : Holo F) (hn : ¬ ∃ q, ∀ x, F x = q) (h : IsQuotient F P Q) : P ≠ 0 := by
  rintro rfl
  refine hn ⟨((0 : ℂ) : S), fun x => ?_⟩
  exact congrFun (unique hF contMDiff_const h ⟨h.1, fun z _ => by simp⟩) x

/-- Part (b): the zeros are counted in the plane and at `∞`. -/
theorem degree_quotient (hF : Holo F) (hn : ¬ ∃ q, ∀ x, F x = q) (h : IsQuotient F P Q)
    (hz : ∀ z, ¬ (P.eval z = 0 ∧ Q.eval z = 0)) :
    IsDegree F (max P.natDegree Q.natDegree) := by
  classical
  have hP := num_ne_zero hF hn h
  obtain ⟨-, -, d, -, hd⟩ := stepTwo hF hn
  let n : S → ℕ := fun x => (ord (toC ∘ F) x).untop₀.toNat
  have n0 (x : S) (hx : F x = ((0 : ℂ) : S)) : ram F x = n x := by
    simp only [n]
    rw [ord_zero (hF x) hx (ram_pos hF hn x).ne']; simp
  have n1 (x : S) (hx : F x ≠ ((0 : ℂ) : S)) : n x = 0 := by
    simp only [n]
    by_cases hi : F x = inf
    · rw [ord_infty (hF x) hi (ram_pos hF hn x).ne']
      exact Int.toNat_of_nonpos (by exact_mod_cast neg_nonpos.mpr (Int.natCast_nonneg _))
    · rw [ord_other (hF x) hx hi]; rfl
  have plane (z : ℂ) : n z = P.rootMultiplicity z := by
    simp only [n]
    rw [ord_congr (near_all hF h z), ord_rat hP h.1, WithTop.untop₀_coe]
    by_cases k : P.eval z = 0
    · rw [rootMultiplicity_eq_zero fun k' => hz z ⟨k, k'⟩]; simp
    · rw [rootMultiplicity_eq_zero k]; simp
  have infinite : n inf = Q.natDegree - P.natDegree := by
    simp only [n]
    rw [ord_congr (near_all hF h inf), ord_rat_infty hP h.1, WithTop.untop₀_coe]; omega
  have sum : ∑ᶠ x ∈ F ⁻¹' {((0 : ℂ) : S)}, ram F x = ∑ᶠ x, n x := by
    refine finsum_congr fun x => ?_
    by_cases hx : F x = ((0 : ℂ) : S)
    · rw [finsum_eq_if, ite_eq_left (show x ∈ F ⁻¹' {((0 : ℂ) : S)} from hx), n0 x hx]
    · rw [finsum_eq_if, ite_eq_right (show x ∉ F ⁻¹' {((0 : ℂ) : S)} from hx), n1 x hx]
  let T : Finset S := P.roots.toFinset.image (↑)
  have hT : inf ∉ T := by simp [T]
  have total : ∑ᶠ x, n x = max P.natDegree Q.natDegree := by
    rw [finsum_eq_sum_of_support_subset (s := insert inf T) n ?_, Finset.sum_insert hT,
      Finset.sum_image fun _ _ _ _ e => OnePoint.coe_injective e, infinite,
      Finset.sum_congr rfl fun z _ => plane z]
    · have : ∑ z ∈ P.roots.toFinset, P.rootMultiplicity z = P.natDegree := by
        rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq]
        exact Finset.sum_congr rfl fun z _ => (count_roots P).symm
      rw [this]; omega
    · intro x hx
      induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        have : P.rootMultiplicity z ≠ 0 := by rw [← plane]; exact hx
        have := (rootMultiplicity_pos hP).mp (Nat.pos_of_ne_zero this)
        simpa [T, hP] using this
  have := (hd ((0 : ℂ) : S)).2
  rw [sum, total] at this
  exact this ▸ hd

/-! ### Automorphisms -/

/-- The map `z ↦ (a z + b) / (c z + d)` of the sphere. -/
def mob (a b c d : ℂ) (x : S) : S :=
  x.elim (if c = 0 then inf else ((a / c : ℂ) : S))
    fun z => if c * z + d = 0 then inf else (((a * z + b) / (c * z + d) : ℂ) : S)

variable {a b c d : ℂ}

lemma quot_mob (hF : Holo F) (hdet : a * d - b * c ≠ 0)
    (h : IsQuotient F (C a * X + C b) (C c * X + C d)) : F = mob a b c d := by
  ext1 x
  induction x using OnePoint.rec with
  | infty =>
    have nz : ∀ᶠ w : ℂ in 𝓝[≠] 0, c + d * w ≠ 0 := by
      by_cases hc : c = 0
      · subst hc
        have hd : d ≠ 0 := by rintro rfl; simp at hdet
        filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using ⟨hd, hw⟩
      · have : ContinuousAt (fun w : ℂ => c + d * w) 0 := by fun_prop
        exact (this.eventually_ne (by simpa using hc)).filter_mono nhdsWithin_le_nhds
    have v := value (G := fun w : ℂ => F (flip w)) (a := 0) (u := fun w => a + b * w)
      (v := fun w => c + d * w)
      ((hF.continuous.comp (continuous_flip.comp OnePoint.continuous_coe)).continuousAt)
      (by fun_prop) (by fun_prop) (by
        filter_upwards [nz, self_mem_nhdsWithin] with w h1 h2
        have h2 : w ≠ 0 := h2
        refine ⟨h1, ?_⟩
        have e : c * w⁻¹ + d = (c + d * w) / w := by field_simp
        rw [flip_coe h2, h.2 w⁻¹ (by
          simp only [eval_add, eval_mul, eval_C, eval_X]; rw [e]; exact div_ne_zero h1 h2)]
        congr 1
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [e]; field_simp) (by
        rintro ⟨h1, h2⟩
        simp only [mul_zero, add_zero] at h1 h2
        exact hdet (by rw [h1, h2]; ring))
    simp only [flip_zero, mul_zero, add_zero] at v
    by_cases hc : c = 0
    · rw [v.1 hc]; simp [mob, hc]
    · rw [v.2 hc]; simp [mob, hc]
  | coe z =>
    have nz := nonzero h.1 z
    have v := value (G := fun w : ℂ => F w) (a := z) (u := fun w => (C a * X + C b).eval w)
      (v := fun w => (C c * X + C d).eval w)
      ((hF.continuous.comp OnePoint.continuous_coe).continuousAt)
      (poly_an (C a * X + C b) z).continuousAt (poly_an (C c * X + C d) z).continuousAt
      (by filter_upwards [nz] with w hw; exact ⟨hw, h.2 w hw⟩) (by
        rintro ⟨h1, h2⟩
        simp only [eval_add, eval_mul, eval_C, eval_X] at h1 h2
        exact hdet (by linear_combination a * h2 - c * h1))
    simp only [eval_add, eval_mul, eval_C, eval_X] at v
    by_cases hc : c * z + d = 0
    · rw [v.1 hc]; simp [mob, hc]
    · rw [v.2 hc]; simp [mob, hc]

lemma linear_ne_zero (hdet : a * d - b * c ≠ 0) : (C c * X + C d : ℂ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, mul_zero, mul_one, zero_add] at h0 h1
  rw [h0, add_zero] at h1
  exact hdet (by rw [h0, h1]; ring)

lemma mob_quot (hdet : a * d - b * c ≠ 0) :
    Holo (mob a b c d) ∧ IsQuotient (mob a b c d) (C a * X + C b) (C c * X + C d) := by
  obtain ⟨F, hF, -, hq, -⟩ := exists_map (C a * X + C b) (linear_ne_zero hdet)
  exact quot_mob hF hdet hq ▸ ⟨hF, hq⟩

/-- These maps have the degree `1`, so they are isomorphisms. -/
theorem mob_iso (hdet : a * d - b * c ≠ 0) : IsIso (mob a b c d) := by
  obtain ⟨hF, hq⟩ := mob_quot hdet
  have hn : ¬ ∃ q, ∀ x, mob a b c d x = q := by
    rintro ⟨q, h⟩
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by rintro rfl; simp [hc] at hdet
      have := (h inf).trans (h ((0 : ℂ) : S)).symm
      simp [mob, hc, hd] at this
    · have := (h inf).trans (h ((-d / c : ℂ) : S)).symm
      have e : c * (-d / c) + d = 0 := by field_simp; ring
      simp [mob, hc, e] at this
  have hz : ∀ z, ¬ ((C a * X + C b).eval z = 0 ∧ (C c * X + C d).eval z = 0) := by
    rintro z ⟨h1, h2⟩
    simp only [eval_add, eval_mul, eval_C, eval_X] at h1 h2
    have e1 : (a * d - b * c) * z = 0 := by linear_combination d * h1 - b * h2
    have e2 : (a * d - b * c) = 0 := by linear_combination a * h2 - c * h1
    exact hdet e2
  have deg := degree_quotient hF hn hq hz
  have : max (C a * X + C b).natDegree (C c * X + C d).natDegree = 1 := by
    have l1 : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le
    have l2 : (C c * X + C d).natDegree ≤ 1 := natDegree_linear_le
    by_cases ha : a = 0
    · have hc : c ≠ 0 := by rintro rfl; simp [ha] at hdet
      rw [natDegree_linear (a := c) hc]; omega
    · rw [natDegree_linear ha]; omega
  exact of_degree_one hF hn (this ▸ deg)

/-- Part (c): every isomorphism is of this form. -/
theorem iso_mob (h : IsIso F) : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ F = mob a b c d := by
  have hn := nonconstant h.2.1
  obtain ⟨x, hx⟩ := h.2.2 ((0 : ℂ) : S)
  obtain ⟨P, Q, hq, hz⟩ := rational h.1 ⟨x, by simp [hx]⟩
  have m := degree_unique (degree_quotient h.1 hn hq hz) (degree_one h)
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show P.natDegree ≤ 1 by omega)
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show Q.natDegree ≤ 1 by omega)
  have hdet : a * d - b * c ≠ 0 := by
    intro e
    simp only [eval_add, eval_mul, eval_C, eval_X] at hz
    by_cases ha : a = 0
    · have hc : c ≠ 0 := by
        rintro rfl
        simp [ha] at m
      refine hz (-d / c) ⟨?_, by field_simp; ring⟩
      field_simp; linear_combination -e
    · refine hz (-b / a) ⟨by field_simp; ring, ?_⟩
      field_simp; linear_combination e
  exact ⟨a, b, c, d, hdet, quot_mob h.1 hdet hq⟩

/-- Three different points can be sent to `0`, `1`, `∞`. -/
theorem three_exists {p q r : S} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ mob a b c d p = ((0 : ℂ) : S) ∧
      mob a b c d q = ((1 : ℂ) : S) ∧ mob a b c d r = inf := by
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨q, rfl⟩ := OnePoint.ne_infty_iff_exists.mp h1.symm
    obtain ⟨r, rfl⟩ := OnePoint.ne_infty_iff_exists.mp h3.symm
    have e : q - r ≠ 0 := sub_ne_zero.mpr fun e => h2 (by rw [e])
    refine ⟨0, q - r, 1, -r, fun k => e (by linear_combination -k), by simp [mob], ?_, by simp [mob]⟩
    have e' : 1 * q + -r ≠ 0 := by simpa [sub_eq_add_neg] using e
    simp only [mob, OnePoint.elim_some, ite_eq_right e']
    congr 1; rw [div_eq_one_iff_eq e']; ring
  | coe p =>
    induction q using OnePoint.rec with
    | infty =>
      obtain ⟨r, rfl⟩ := OnePoint.ne_infty_iff_exists.mp h2.symm
      have e : p - r ≠ 0 := sub_ne_zero.mpr fun e => h3 (by rw [e])
      have e' : 1 * p + -r ≠ 0 := by simpa [sub_eq_add_neg] using e
      refine ⟨1, -p, 1, -r, fun k => e (by linear_combination k), ?_, by simp [mob],
        by simp [mob]⟩
      simp only [mob, OnePoint.elim_some, ite_eq_right e']
      congr 1; rw [div_eq_zero_iff]; left; ring
    | coe q =>
      have e1 : q - p ≠ 0 := sub_ne_zero.mpr fun e => h1 (by rw [e])
      induction r using OnePoint.rec with
      | infty =>
        refine ⟨1, -p, 0, q - p, by simpa using e1, by simp [mob, e1], ?_, by simp [mob]⟩
        have e' : 0 * q + (q - p) ≠ 0 := by simpa using e1
        simp only [mob, OnePoint.elim_some, ite_eq_right e']
        congr 1; rw [div_eq_one_iff_eq e']; ring
      | coe r =>
        have e2 : q - r ≠ 0 := sub_ne_zero.mpr fun e => h2 (by rw [e])
        have e3 : p - r ≠ 0 := sub_ne_zero.mpr fun e => h3 (by rw [e])
        refine ⟨q - r, -p * (q - r), q - p, -r * (q - p), ?_, ?_, ?_, ?_⟩
        · have := mul_ne_zero (mul_ne_zero e2 e1) e3
          intro k; exact this (by linear_combination k)
        · have : (q - p) * p + -r * (q - p) ≠ 0 := by
            have := mul_ne_zero e1 e3
            intro k; exact this (by linear_combination k)
          simp only [mob, OnePoint.elim_some, ite_eq_right this]
          congr 1; rw [div_eq_zero_iff]; left; ring
        · have : (q - p) * q + -r * (q - p) ≠ 0 := by
            have := mul_ne_zero e1 e2
            intro k; exact this (by linear_combination k)
          simp only [mob, OnePoint.elim_some, ite_eq_right this]
          congr 1; rw [div_eq_one_iff_eq this]; ring
        · have : (q - p) * r + -r * (q - p) = 0 := by ring
          simp only [mob, OnePoint.elim_some, ite_eq_left this]

/-- An isomorphism that fixes `0`, `1` and `∞` is the identity. -/
lemma fixes (h : IsIso F) (h0 : F ((0 : ℂ) : S) = ((0 : ℂ) : S))
    (h1 : F ((1 : ℂ) : S) = ((1 : ℂ) : S)) (hi : F inf = inf) : F = id := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := iso_mob h
  have hc : c = 0 := by
    by_contra hc; simp [mob, hc] at hi
  subst hc
  have hd : d ≠ 0 := by rintro rfl; simp at hdet
  have hb : b = 0 := by simpa [mob, hd] using h0
  subst hb
  have ha : a = d := by simpa [mob, hd, div_eq_one_iff_eq] using h1
  subst ha
  ext1 x
  induction x using OnePoint.rec with
  | infty => exact hi
  | coe z => simp [mob, hd]

lemma three_unique {p q r : S} (hF : IsIso F) (hG : IsIso G)
    (f0 : F p = ((0 : ℂ) : S)) (f1 : F q = ((1 : ℂ) : S)) (f2 : F r = inf)
    (g0 : G p = ((0 : ℂ) : S)) (g1 : G q = ((1 : ℂ) : S)) (g2 : G r = inf) : F = G := by
  let T := (Equiv.ofBijective G hG.2).symm
  have hT (x : S) : T (G x) = x := (Equiv.ofBijective G hG.2).symm_apply_apply x
  have k : IsIso (F ∘ T) := IsIso.comp hF (inverse hG)
  have := fixes k (by rw [comp_apply, ← g0, hT, f0, g0]) (by rw [comp_apply, ← g1, hT, f1, g1])
    (by rw [comp_apply, ← g2, hT, f2, g2])
  ext1 x
  have := congrFun this (G x)
  rwa [comp_apply, hT] at this

/-- geo.riemann-surfaces.sphere.proof. Part (a): the meromorphic functions on the sphere are the
quotients of polynomials; part (b): the degree; part (c): the isomorphisms, and three points. -/
theorem sphere :
    ((∀ P Q : ℂ[X], Q ≠ 0 → ∃! F : S → S, Holo F ∧ IsQuotient F P Q) ∧
      ∀ F : S → S, Holo F → (∃ x, F x ≠ inf) →
        ∃ P Q : ℂ[X], IsQuotient F P Q ∧ ∀ z, ¬ (P.eval z = 0 ∧ Q.eval z = 0)) ∧
    (∀ (P Q : ℂ[X]) (F : S → S), Holo F → IsQuotient F P Q →
      (∀ z, ¬ (P.eval z = 0 ∧ Q.eval z = 0)) → (¬ ∃ q, ∀ x, F x = q) →
        IsDegree F (max P.natDegree Q.natDegree)) ∧
    (∀ F : S → S, IsIso F ↔ ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ F = mob a b c d) ∧
    ∀ p q r : S, p ≠ q → q ≠ r → p ≠ r →
      ∃! F : S → S, IsIso F ∧ F p = ((0 : ℂ) : S) ∧ F q = ((1 : ℂ) : S) ∧ F r = inf := by
  refine ⟨⟨fun P Q hQ => ?_, fun F => rational⟩, fun P Q F hF h hz hn => degree_quotient hF hn h hz,
    fun F => ⟨iso_mob, ?_⟩, fun p q r h1 h2 h3 => ?_⟩
  · obtain ⟨F, hF, -, h, -⟩ := exists_map P hQ
    exact ⟨F, ⟨hF, h⟩, fun G hG => unique hG.1 hF hG.2 h⟩
  · rintro ⟨a, b, c, d, hdet, rfl⟩; exact mob_iso hdet
  · obtain ⟨a, b, c, d, hdet, k⟩ := three_exists h1 h2 h3
    exact ⟨mob a b c d, ⟨mob_iso hdet, k⟩, fun G hG =>
      three_unique hG.1 (mob_iso hdet) hG.2.1 hG.2.2.1 hG.2.2.2 k.1 k.2.1 k.2.2⟩

end Arche.Lessons.RiemannSurfaces.Sphere
