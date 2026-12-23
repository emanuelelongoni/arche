import Arche.Lessons.Elliptic.Shared
import Arche.Lessons.Conformal.Products
import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor

open PeriodPair Filter Set
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Sigma

open Complex Shared
open Arche.Lessons.Conformal

/-! ### Step 1. The product -/

/-- The summable cubic majorant (zero term set to zero). -/
lemma majorant (L : PeriodPair) (r : ℝ) :
    Summable (fun l : L.lattice => r^3 / ‖(l : ℂ)‖^3) := by
  simpa [div_eq_mul_inv, norm_pow] using
    ((L.hasSum_sumInvPow 0 (r := 3) (by decide)).summable.norm.mul_left (r^3))

def factor (w z : ℂ) := (1-z/w)*exp (z/w+z^2/(2*w^2))

lemma df (w z : ℂ) : HasDerivAt (factor w)
    ((0-1/w)*exp (z/w+z^2/(2*w^2)) +
    (1-z/w)*(exp (z/w+z^2/(2*w^2))*(1/w+2*z/(2*w^2)))) z := by
  have h := hasDerivAt_id' z
  simpa [factor] using! (((hasDerivAt_const z (1 : ℂ)).sub (h.div_const w)).mul
    (((h.div_const w).add ((h.pow 2).div_const (2*w^2))).cexp))

/-- Each nonzero lattice factor has just one
zero and this zero is simple. -/
lemma simple (w : ℂ) (hw : w ≠ 0) :
    (∀ z, factor w z = 0 ↔ z = w) ∧ deriv (factor w) w ≠ 0 := by
  constructor
  · intro z
    simp [factor, sub_eq_zero, eq_comm (a := (1:ℂ)), div_eq_iff hw]
  · rw [(df w w).deriv]
    simp [hw]

lemma logFactor (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    deriv (factor w) z / factor w z = 1/(z-w)+1/w+z/w^2 := by
  rw [(df w z).deriv, factor]
  have hn : 1-z/w ≠ 0 := sub_ne_zero.mpr (fun h => hz (by
    simpa using (div_eq_iff hw).mp h.symm))
  have hs := sub_ne_zero.mpr hz
  have he := exp_ne_zero (z/w+z^2/(2*w^2))
  field_simp
  ring

/-- The differentiated logarithmic derivative
of one factor is the negative of its Weierstrass summand. -/
lemma summand (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    HasDerivAt (fun t => deriv (factor w) t / factor w t)
      (-(1/(z-w)^2 - 1/w^2)) z := by
  have h := hasDerivAt_id' z
  have hd := ((((h.sub_const w).inv (sub_ne_zero.mpr hz)).add_const (1/w)).add
    (h.div_const (w^2)))
  have ht : HasDerivAt (fun t => 1/(t-w)+1/w+t/w^2) (-(1/(z-w)^2 - 1/w^2)) z := by
    convert hd using 1
    · ext t; simp
    · ring
  apply ht.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with t ht'
  exact logFactor w t hw ht'

lemma factorDiff (w : ℂ) : Differentiable ℂ (factor w) := fun z => (df w z).differentiableAt

/-- For `|x| ≤ 1` the factor differs from one by at most `|x|³`, with `x = z/w`: the first step
in the proof of the product theorem of Weierstrass. -/
lemma factorBound {w z : ℂ} (h : ‖z/w‖ ≤ 1) : ‖factor w z - 1‖ ≤ ‖z/w‖^3 := by
  have := norm_weierstrassFactor_sub_one_le 2 h
  rw [weierstrassFactor_eq_mul_exp_sum] at this
  convert this using 4
  simp only [factor, Finset.sum_range_succ, Finset.sum_range_zero]
  congr 2
  push_cast
  ring

variable (L : PeriodPair)

/-- The lattice points different from zero. -/
abbrev Nonzero := {l : L.lattice // l ≠ 0}

instance : Infinite (Nonzero L) := by
  have : Infinite L.lattice := L.latticeEquivProd.toEquiv.infinite_iff.2 inferInstance
  exact (Set.finite_singleton (0 : L.lattice)).infinite_compl.to_subtype

/-- An enumeration of the lattice points different from zero. -/
def index : ℕ ≃ Nonzero L := (Classical.choice (nonempty_denumerable (Nonzero L))).eqv.symm

def w (n : ℕ) : ℂ := (index L n).1

lemma w_ne (n : ℕ) : w L n ≠ 0 := fun h => (index L n).2 (Subtype.ext h)
lemma w_mem (n : ℕ) : w L n ∈ L.lattice := (index L n).1.2
lemma w_surj {z : ℂ} (hz : z ∈ L.lattice) (h0 : z ≠ 0) : ∃ n, w L n = z := by
  refine ⟨(index L).symm ⟨⟨z, hz⟩, fun h => h0 (congrArg Subtype.val h)⟩, ?_⟩
  simp [w]
lemma w_inj : Function.Injective (w L) := fun _ _ h =>
  (index L).injective (Subtype.ext (Subtype.ext h))

/-- The deviations of the factors from one. -/
def f (n : ℕ) (z : ℂ) : ℂ := factor (w L n) z - 1

lemma one_add_f (n : ℕ) (z : ℂ) : 1 + f L n z = factor (w L n) z := by simp [f]

lemma fDiff (n : ℕ) : Differentiable ℂ (f L n) := (factorDiff _).sub_const 1

/-- On a disc all but finitely many factors have the cubic bound, whose sum is finite. -/
lemma major : Products.Major (f L) univ := by
  intro c r _ _
  have hs : Summable fun n => (‖c‖+r)^3 / ‖w L n‖^3 :=
    (majorant L (‖c‖+r)).comp_injective (Subtype.val_injective.comp (index L).injective)
  choose C hC using fun n => (isCompact_closedBall c r).exists_bound_of_continuousOn
    (fDiff L n).continuous.continuousOn
  classical
  refine ⟨fun n => if (‖c‖+r)^3 / ‖w L n‖^3 < 1 then (‖c‖+r)^3 / ‖w L n‖^3 else C n, ?_, ?_⟩
  · refine hs.congr_cofinite ?_
    filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const one_pos] with n hn
    rw [ite_eq_left hn]
  · intro n z hz
    dsimp only
    split_ifs with h
    · have hz' : ‖z‖ ≤ ‖c‖+r := norm_le_norm_add_const_of_dist_le hz
      have hw := norm_pos_iff.2 (w_ne L n)
      have hle : ‖z/w L n‖^3 ≤ (‖c‖+r)^3 / ‖w L n‖^3 := by
        rw [norm_div, div_pow]; gcongr
      refine (factorBound ?_).trans hle
      by_contra! h1
      exact absurd (one_lt_pow₀ h1 (by norm_num : 3 ≠ 0)) (not_lt.2 (hle.trans h.le))
    · exact hC n z hz

/-- The product over the lattice points different from zero. -/
def prod (z : ℂ) : ℂ := ∏' l : Nonzero L, factor (l : L.lattice) z

/-- The sigma function. -/
def sigma (z : ℂ) : ℂ := z * prod L z

/-- The product converges, unconditionally. -/
lemma converges (z : ℂ) : HasProd (fun l : Nonzero L => factor (l : L.lattice) z) (prod L z) := by
  apply Multipliable.hasProd
  rw [← (index L).multipliable_iff]
  obtain ⟨M, hM, h⟩ := major L z 1 one_pos (subset_univ _)
  have := multipliable_one_add_of_summable (f := fun n => f L n z)
    (hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => h n z (Metric.mem_closedBall_self zero_le_one))
  simpa only [one_add_f] using! this

/-- The cited theorem on products applied to the enumeration. -/
lemma fromProducts : DifferentiableOn ℂ (prod L) univ ∧
    (∀ c r, TendstoUniformlyOn (Products.P (f L)) (prod L) atTop (Metric.closedBall c r)) ∧
    (∀ a, prod L a = 0 ↔ ∃ n, factor (w L n) a = 0) ∧
    ∀ a, prod L a = 0 → HasSum (fun n => analyticOrderAt (factor (w L n)) a)
      (analyticOrderAt (prod L) a) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := Products.products isOpen_univ
    (fun n => (fDiff L n).differentiableOn) (major L)
  have e : F = prod L := by
    ext z
    have t1 := (h2 z 1 (subset_univ _)).tendsto_at (Metric.mem_closedBall_self zero_le_one)
    have t2 := ((index L).hasProd_iff.2 (converges L z)).tendsto_prod_nat
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    exact Finset.prod_congr rfl fun i _ => (one_add_f L i z).symm
  subst e
  simp only [one_add_f] at h3 h4
  refine ⟨h1, fun c r => h2 c r (subset_univ _), fun a => h3 a trivial, fun a => ?_⟩
  exact h4 isConnected_univ (fun n => ⟨0, trivial, by simp [factor]⟩) a trivial

lemma prodDiff : Differentiable ℂ (prod L) := differentiableOn_univ.1 (fromProducts L).1

lemma prod_zero_iff (z : ℂ) : prod L z = 0 ↔ z ∈ L.lattice ∧ z ≠ 0 := by
  rw [(fromProducts L).2.2.1]
  constructor
  · rintro ⟨n, hn⟩
    rw [(simple _ (w_ne L n)).1] at hn
    exact hn ▸ ⟨w_mem L n, w_ne L n⟩
  · rintro ⟨hz, h0⟩
    obtain ⟨n, rfl⟩ := w_surj L hz h0
    exact ⟨n, ((simple _ h0).1 _).2 rfl⟩

/-- ana.elliptic.sigma.proof, step 1. The product converges to an entire function whose zeros
are exactly the points of the lattice, and they are simple. -/
theorem entire : (∀ z, HasProd (fun l : Nonzero L => factor (l : L.lattice) z) (prod L z)) ∧
    Differentiable ℂ (sigma L) ∧ (∀ z, sigma L z = 0 ↔ z ∈ L.lattice) ∧
    ∀ z ∈ L.lattice, analyticOrderAt (sigma L) z = 1 := by
  have hd : Differentiable ℂ (sigma L) := differentiable_id.mul (prodDiff L)
  refine ⟨converges L, hd, fun z => ?_, fun z hz => ?_⟩
  · rw [sigma, mul_eq_zero, prod_zero_iff]
    constructor
    · rintro (rfl | h)
      exacts [zero_mem _, h.1]
    · intro h
      by_cases h0 : z = 0
      exacts [.inl h0, .inr ⟨h, h0⟩]
  · have ap := (prodDiff L).analyticAt z
    have e : sigma L = id * prod L := rfl
    rw [e, analyticOrderAt_mul analyticAt_id ap]
    by_cases h0 : z = 0
    · subst h0
      rw [ap.analyticOrderAt_eq_zero.2 (by simp [prod_zero_iff]),
        analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp), add_zero]
    · rw [analyticAt_id.analyticOrderAt_eq_zero.2 h0, zero_add]
      have hs := (fromProducts L).2.2.2 z ((prod_zero_iff L z).2 ⟨hz, h0⟩)
      obtain ⟨n, rfl⟩ := w_surj L hz h0
      refine hs.unique ?_
      have h1 : analyticOrderAt (factor (w L n)) (w L n) = 1 :=
        ((factorDiff _).analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          (((simple _ h0).1 _).2 rfl) (simple _ h0).2
      rw [← h1]
      refine _root_.hasSum_single n fun m hm => ?_
      refine ((factorDiff _).analyticAt _).analyticOrderAt_eq_zero.2 fun h => hm ?_
      exact (w_inj L (((simple _ (w_ne L m)).1 _).1 h)).symm

/-! ### Step 2. The periods -/

lemma factor_ne {z : ℂ} (hz : z ∉ L.lattice) (n : ℕ) : factor (w L n) z ≠ 0 := fun h =>
  hz (((simple _ (w_ne L n)).1 z).1 h ▸ w_mem L n)

/-- The series of `℘` without the term of zero, along the enumeration. -/
lemma seriesP (z : ℂ) :
    HasSum (fun n => 1/(z - w L n)^2 - 1/(w L n)^2) (℘[L] z - 1/z^2) := by
  have h := L.hasSum_weierstrassPExcept 0 z
  have e : ℘[L - (0 : ℂ)] z = ℘[L] z - 1/z^2 := by
    have := L.weierstrassPExcept_add 0 z
    simp only [Submodule.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero] at this
    linear_combination this
  rw [e] at h
  have hs : HasSum ((fun l : L.lattice => if (l : ℂ) = 0 then 0 else
      (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)) ∘ (Subtype.val : Nonzero L → L.lattice))
      (℘[L] z - 1/z^2) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {l : L.lattice | l ≠ 0}) ?_).2 h
    intro l hl h0
    exact hl (by simp [h0])
  refine ((index L).hasSum_iff.2 hs).congr_fun ?_
  intro n
  exact (ite_eq_right (w_ne L n)).symm

lemma finiteDiff (n : ℕ) : Differentiable ℂ (Products.P (f L) n) := by
  rw [← differentiableOn_univ]
  exact Products.finiteHol (fun i => (fDiff L i).differentiableOn) n

lemma finite_ne {z : ℂ} (hz : z ∉ L.lattice) (n : ℕ) : Products.P (f L) n z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by rw [one_add_f]; exact factor_ne L hz i

/-- The derivative of the logarithmic derivative of a finite product is computed factor by
factor. -/
lemma finiteDeriv {z : ℂ} (hz : z ∉ L.lattice) (n : ℕ) :
    HasDerivAt (logDeriv (Products.P (f L) n))
      (-∑ i ∈ Finset.range n, (1/(z - w L i)^2 - 1/(w L i)^2)) z := by
  rw [← Finset.sum_neg_distrib]
  have h := HasDerivAt.fun_sum (u := Finset.range n) fun i _ =>
    summand (w L i) z (w_ne L i) (fun h => hz (h ▸ w_mem L i))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [stayOut L hz] with t ht
  have e : Products.P (f L) n = ∏ i ∈ Finset.range n, factor (w L i) := by
    ext x; simp [Products.P, one_add_f]
  rw [e, logDeriv_prod (fun i _ => factor_ne L ht i) fun i _ => factorDiff _ _]
  rfl

/-- The derivative of a logarithmic derivative in terms of three derivatives. -/
lemma derivLog {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z : ℂ} (hz : g z ≠ 0) :
    HasDerivAt (logDeriv g) ((deriv (deriv g) z * g z - deriv g z * deriv g z) / g z ^ 2) z :=
  (hg.deriv z).hasDerivAt.div (hg z).hasDerivAt hz

/-- Locally uniform convergence passes to three derivatives, so to the derivative of the
logarithmic derivative. -/
lemma limitLog {S : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (t0 : TendstoLocallyUniformlyOn S G atTop univ)
    (hS : ∀ n, Differentiable ℂ (S n)) (hG : Differentiable ℂ G) {z : ℂ} (hz : G z ≠ 0)
    (hn : ∀ n, S n z ≠ 0) {v : ℕ → ℂ} {c : ℂ} (hv : ∀ n, HasDerivAt (logDeriv (S n)) (v n) z)
    (hc : Tendsto v atTop (𝓝 c)) : HasDerivAt (logDeriv G) c z := by
  have t1 := t0.deriv (.of_forall fun n => (hS n).differentiableOn) isOpen_univ
  have t2 := t1.deriv (.of_forall fun n => (hS n).deriv.differentiableOn) isOpen_univ
  have a0 : Tendsto (fun n => S n z) atTop (𝓝 (G z)) := t0.tendsto_at (mem_univ z)
  have a1 : Tendsto (fun n => deriv (S n) z) atTop (𝓝 (deriv G z)) := t1.tendsto_at (mem_univ z)
  have a2 : Tendsto (fun n => deriv (deriv (S n)) z) atTop (𝓝 (deriv (deriv G) z)) :=
    t2.tendsto_at (mem_univ z)
  have lim := ((a2.mul a0).sub (a1.mul a1)).div (a0.pow 2) (pow_ne_zero 2 hz)
  have e (n : ℕ) := (derivLog (hS n) (hn n)).unique (hv n)
  have hp := derivLog hG hz
  rwa [tendsto_nhds_unique lim (hc.congr fun n => (e n).symm)] at hp

lemma prod_ne {z : ℂ} (hz : z ∉ L.lattice) : prod L z ≠ 0 :=
  fun h => hz ((prod_zero_iff L z).1 h).1

lemma locallyUniform : TendstoLocallyUniformlyOn (Products.P (f L)) (prod L) atTop univ := by
  intro u hu a _
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds a one_pos),
    (fromProducts L).2.1 a 1 u hu⟩

lemma logProd {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (logDeriv (prod L)) (-(℘[L] z - 1/z^2)) z :=
  limitLog (locallyUniform L) (finiteDiff L) (prodDiff L) (prod_ne L hz) (finite_ne L hz)
    (finiteDeriv L hz) (seriesP L z).tendsto_sum_nat.neg

lemma logSplit {t : ℂ} (ht : t ∉ L.lattice) :
    logDeriv (sigma L) t = t⁻¹ + logDeriv (prod L) t := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ zero_mem _)
  have := logDeriv_mul (f := fun x : ℂ => x) (g := prod L) t ht0 (prod_ne L ht)
    differentiableAt_id (prodDiff L t)
  have e : sigma L = (fun x : ℂ => x) * prod L := rfl
  rw [e, this, logDeriv_apply (fun x : ℂ => x), deriv_id'', one_div]

/-- The derivative of `σ'/σ` is `-℘`, computed factor by factor. -/
lemma logSigma {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (logDeriv (sigma L)) (-℘[L] z) z := by
  have h0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hs : HasDerivAt (fun t => t⁻¹ + logDeriv (prod L) t) (-℘[L] z) z := by
    refine ((hasDerivAt_inv h0).add (logProd L hz)).congr_deriv ?_
    rw [one_div]
    ring
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [stayOut L hz] with t ht
  exact logSplit L ht

lemma complConnected : IsPreconnected ((L.lattice : Set ℂ)ᶜ) :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).isPreconnected

/-- ana.elliptic.sigma.proof, step 2. Translation by a point of the lattice multiplies `σ` by
an exponential factor. -/
theorem quasi {l : ℂ} (hl : l ∈ L.lattice) :
    ∃ η ζ : ℂ, ∀ z, sigma L (z + l) = exp (η*z + ζ) * sigma L z := by
  obtain ⟨-, hd, h0, -⟩ := entire L
  have ho : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have ds : Differentiable ℂ fun z => sigma L (z + l) := hd.comp (differentiable_id.add_const l)
  -- the logarithmic derivatives differ by a constant
  have hD (z : ℂ) (hz : z ∈ (L.lattice : Set ℂ)ᶜ) :
      HasDerivAt (fun t => logDeriv (sigma L) (t + l) - logDeriv (sigma L) t) 0 z := by
    have h1 := (logSigma L (z := z + l) (mt (shift_iff hl).1 hz)).comp_add_const z l
    have h2 := h1.sub (logSigma L hz)
    rwa [L.weierstrassP_add_coe z ⟨l, hl⟩, sub_self] at h2
  obtain ⟨η, hη⟩ := ho.exists_is_const_of_deriv_eq_zero (complConnected L)
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt) fun z hz => (hD z hz).deriv
  -- so `σ(z+l)` and `e^{ηz} σ(z)` have the same logarithmic derivative
  have dE : Differentiable ℂ fun z : ℂ => exp (η*z) := by fun_prop
  have dg : Differentiable ℂ fun z => exp (η*z) * sigma L z := dE.mul hd
  have hlog : EqOn (logDeriv fun z => sigma L (z + l)) (logDeriv fun z => exp (η*z) * sigma L z)
      (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    have e1 : logDeriv (fun z => sigma L (z + l)) z = logDeriv (sigma L) (z + l) := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
    have e2 : logDeriv (fun z => exp (η*z) * sigma L z) z = η + logDeriv (sigma L) z := by
      have := logDeriv_mul (f := fun z => exp (η*z)) (g := sigma L) z (exp_ne_zero _)
        (mt (h0 z).1 hz) (dE z) (hd z)
      change logDeriv ((fun z => exp (η*z)) * sigma L) z = _
      rw [this]
      congr 1
      have hx := ((hasDerivAt_id z).const_mul η).cexp.deriv
      simp only [id_eq, mul_one] at hx
      rw [logDeriv_apply, hx, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    rw [e1, e2]
    linear_combination hη z hz
  obtain ⟨c, hc, he⟩ := (logDeriv_eqOn_iff ds.differentiableOn dg.differentiableOn ho
    (complConnected L) (fun z hz => mul_ne_zero (exp_ne_zero _) (mt (h0 z).1 hz))
    fun z hz => mt (h0 _).1 (mt (shift_iff hl).1 hz)).1 hlog
  refine ⟨η, log c, ?_⟩
  have hdense : Dense ((L.lattice : Set ℂ)ᶜ) :=
    Set.Countable.dense_compl ℂ (countable_of_Lindelof_of_discrete (X := L.lattice))
  have := Continuous.ext_on hdense ds.continuous (dg.continuous.const_smul c) he
  intro z
  rw [exp_add, exp_log hc, congrFun this z]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Step 3. The quotient -/

variable {L} {ι : Type} [Fintype ι]

/-- Balancing the representatives, including
the empty family. -/
lemma balance (L : PeriodPair) (a b : ι → ℂ)
    (h : (∑ i, a i) - ∑ i, b i ∈ L.lattice) :
    ∃ c : ι → ℂ, (∀ i, a i - c i ∈ L.lattice) ∧ ∑ i, c i = ∑ i, b i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨a, by simp, by simp⟩
  | inr he =>
    obtain ⟨j⟩ := he
    let l := (∑ i, a i) - ∑ i, b i
    refine ⟨fun i => a i - if i = j then l else 0, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · simpa [hi,l] using h
      · simp [hi]
    · rw [Finset.sum_sub_distrib]
      simp [l]

/-- Cancellation for arbitrary exponential
multipliers and arbitrary factor values, including repeated arguments. -/
lemma cancel (a b x y : ι → ℂ) (η ζ z : ℂ) (h : ∑ i, a i = ∑ i, b i) :
    ∏ i, (exp (η*(z-a i)+ζ)*x i)/(exp (η*(z-b i)+ζ)*y i) = ∏ i, x i/y i := by
  have he : (∑ i, (η*(z-a i)+ζ)) = ∑ i, (η*(z-b i)+ζ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, he,
    mul_div_mul_left _ _ (exp_ne_zero _)]


variable (L)

open Classical in
/-- The number of members of a family that are equivalent to `z`. -/
def mult (L : PeriodPair) {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℕ :=
  (Finset.univ.filter fun i => z - a i ∈ L.lattice).card

/-- `f` is elliptic, and its zeros and poles are, up to equivalence and with orders, exactly the
`a i` and the `b i`. As no `a i` is equivalent to a `b j`, at most one of the two numbers in
the difference is not zero at a given point. Away from the `b i` it is holomorphic. -/
def HasDivisor {n : ℕ} (a b : Fin n → ℂ) (f : ℂ → ℂ) : Prop :=
  L.IsEllipticFunction f ∧
  (∀ z, (∀ i, z - b i ∉ L.lattice) → AnalyticAt ℂ f z) ∧
  ∀ z, meromorphicOrderAt f z = (((mult L a z : ℤ) - (mult L b z : ℤ) : ℤ) : WithTop ℤ)

open Classical in
lemma orderShift (c z : ℂ) : meromorphicOrderAt (fun t => sigma L (t - c)) z =
    ((if z - c ∈ L.lattice then 1 else 0 : ℤ) : WithTop ℤ) := by
  obtain ⟨-, hd, h0, h1⟩ := entire L
  have := meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt (f := sigma L) (c := c) (x := z)
  change meromorphicOrderAt (fun t => sigma L (t - c)) z = _ at this
  rw [this, (hd.analyticAt _).meromorphicOrderAt_eq]
  split_ifs with h
  · rw [h1 _ h]; rfl
  · rw [(hd.analyticAt _).analyticOrderAt_eq_zero.2 (mt (h0 _).1 h)]; rfl

/-- The condition is sufficient. -/
lemma sufficient {n : ℕ} (a b : Fin n → ℂ) (h : (∑ i, a i) - ∑ i, b i ∈ L.lattice) :
    ∃ g, HasDivisor L a b g := by
  classical
  obtain ⟨c, hc, hs⟩ := balance L a b h
  obtain ⟨-, hd, h0, -⟩ := entire L
  have an (e z : ℂ) : AnalyticAt ℂ (fun t => sigma L (t - e)) z :=
    (hd.comp (differentiable_id.sub_const e)).analyticAt z
  have mer (i : Fin n) (z : ℂ) :
      MeromorphicAt (fun t => sigma L (t - c i) / sigma L (t - b i)) z :=
    (an (c i) z).meromorphicAt.div (an (b i) z).meromorphicAt
  refine ⟨fun z => ∏ i, sigma L (z - c i) / sigma L (z - b i), ⟨fun z => ?_, fun l hl z => ?_⟩,
    fun z hz => ?_, fun z => ?_⟩
  · exact MeromorphicAt.fun_prod fun i _ => mer i z
  · obtain ⟨η, ζ, hq⟩ := quasi L hl
    rw [← cancel c b (fun i => sigma L (z - c i)) (fun i => sigma L (z - b i)) η ζ z hs]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hq, ← hq]
    congr 2 <;> ring
  · exact Finset.analyticAt_fun_prod _ fun i _ => (an _ z).div (an _ z) (mt (h0 _).1 (hz i))
  · rw [meromorphicOrderAt_fun_prod fun i _ => mer i z]
    have e (i : Fin n) : meromorphicOrderAt (fun t => sigma L (t - c i) / sigma L (t - b i)) z =
        (((if z - a i ∈ L.lattice then 1 else 0) - (if z - b i ∈ L.lattice then 1 else 0) : ℤ) :
          WithTop ℤ) := by
      have hi : z - c i ∈ L.lattice ↔ z - a i ∈ L.lattice := by
        rw [← shift_iff (z := z - a i) (hc i), sub_add_sub_cancel]
      have := meromorphicOrderAt_div (an (c i) z).meromorphicAt (an (b i) z).meromorphicAt
      change meromorphicOrderAt (fun t => sigma L (t - c i) / sigma L (t - b i)) z = _ at this
      rw [this, orderShift, orderShift]
      simp only [hi]
      rfl
    simp only [e]
    rw [← WithTop.coe_sum, Finset.sum_sub_distrib]
    simp [mult]

/-- The condition is necessary, by the cited theorem on the sum of the zeros minus the sum of
the poles. -/
lemma necessary {n : ℕ} (a b : Fin n → ℂ) (g : ℂ → ℂ) (h : HasDivisor L a b g) :
    (∑ i, a i) - ∑ i, b i ∈ L.lattice := by
  classical
  obtain ⟨he, -, ho⟩ := h
  have key := he.finsum_divisor_mul_mem_lattice 0
  let T : Finset ℂ := Finset.univ.image (fun i => rep L (a i)) ∪
    Finset.univ.image (fun i => rep L (b i))
  have hD {z : ℂ} (hz : z ∈ L.periodParallelogram 0) : MeromorphicOn.divisor g univ z =
      (∑ i, if rep L (a i) = z then 1 else 0) - ∑ i, if rep L (b i) = z then (1 : ℤ) else 0 := by
    have hr : rep L z = z :=
      L.eq_of_mem_periodParallelogram_of_sub_mem_lattice (rep_mem z) hz (rep_sub z)
    have hi (x : ℂ) : z - x ∈ L.lattice ↔ rep L x = z := by
      rw [← rep_eq_iff, hr, eq_comm]
    rw [MeromorphicOn.divisor_apply (meromorphicOn_univ.2 he.meromorphic) (mem_univ z), ho z,
      WithTop.untop₀_coe]
    simp [mult, hi]
  have hT : (T : Set ℂ) ⊆ L.periodParallelogram 0 := by
    intro z hz
    simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ,
      Set.mem_union, Set.mem_range] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact rep_mem _
  rw [finsum_mem_eq_sum_of_subset (t := T) _ ?_ hT] at key
  · have sum (x : Fin n → ℂ) (hx : ∀ i, rep L (x i) ∈ T) :
        ∑ z ∈ T, ((∑ i, if rep L (x i) = z then (1 : ℂ) else 0) * z) = ∑ i, rep L (x i) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ite_mul, hx i]
    have e : ∑ z ∈ T, (MeromorphicOn.divisor g univ z : ℂ) * z =
        ∑ i, rep L (a i) - ∑ i, rep L (b i) := by
      rw [← sum a fun i => by simp [T], ← sum b fun i => by simp [T], ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hD (hT hz)]
      push_cast
      ring
    rw [e] at key
    have ha : ∑ i, (rep L (a i) - a i) ∈ L.lattice := sum_mem fun i _ => rep_sub _
    have hb : ∑ i, (rep L (b i) - b i) ∈ L.lattice := sum_mem fun i _ => rep_sub _
    rw [Finset.sum_sub_distrib] at ha hb
    convert add_mem (sub_mem key ha) hb using 1
    ring
  · rintro z ⟨hz, h0⟩
    by_contra hn
    simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ,
      Set.mem_union, Set.mem_range, not_or, not_exists] at hn
    exact h0 (by simp [hD hz, hn.1, hn.2])

/-- ana.elliptic.sigma.proof. Zeros `a i` and poles `b i`, with repetitions and with no `a i`
equivalent to a `b j`, belong to an elliptic function exactly if the sum of the `a i` minus the
sum of the `b i` is in the lattice. -/
theorem prescribed (n : ℕ) (a b : Fin n → ℂ) (_hab : ∀ i j, a i - b j ∉ L.lattice) :
    (∃ g, HasDivisor L a b g) ↔ (∑ i, a i) - ∑ i, b i ∈ L.lattice :=
  ⟨fun ⟨g, hg⟩ => necessary L a b g hg, sufficient L a b⟩

end Arche.Lessons.Elliptic.Sigma
