import Arche.Lessons.Conformal.Products
import Arche.Lessons.Conformal.Star
import Arche.Lessons.ComplexAnalysis.Zeros
import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor

open Set Filter Metric Complex MeromorphicOn
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.EntirePaths.Canonical

/-- `f` has at most the order `ρ` with the constants `C` and `c`. -/
def Growth (f : ℂ → ℂ) (C c ρ : ℝ) : Prop := ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖^ρ)

/-- The family `a` lists the zeros of `g`, each as often as its order says. -/
def Lists {ι : Type*} (a : ι → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ w, {i | a i = w}.encard = analyticOrderAt g w

variable {ι : Type*} {a : ι → ℂ} {g : ℂ → ℂ} {C c ρ : ℝ}

/-- `ana.conformal.jensen` (b), from Jensen's inequality in Mathlib. -/
lemma jensenCount (dg : Differentiable ℂ g) (g0 : g 0 ≠ 0) (hC : 0 < C) (hc : 0 < c)
    (gr : Growth g C c ρ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 0 < r →
      ((∑ᶠ u, divisor g (closedBall 0 r) u : ℤ) : ℝ) ≤ B * (1 + r^ρ) := by
  let D := max C 1
  have D1 : 1 ≤ D := le_max_right _ _
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K := |Real.log D| + |Real.log ‖g 0‖| + c * 2^ρ
  have K0 : 0 ≤ K := by positivity
  refine ⟨1 + K / Real.log 2, by linarith [div_nonneg K0 l2.le], fun r hr => ?_⟩
  have rp : 0 ≤ r^ρ := by positivity
  have n0 : 0 < ‖g 0‖ := norm_pos_iff.2 g0
  have J := AnalyticOnNhd.sum_divisor_le (c := 0) (r := r) (R := 2*r)
    (M := D * Real.exp (c * (2*r)^ρ)) (f := g) (abs_pos.2 hr.ne')
    (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith)
    (one_le_mul_of_one_le_of_one_le D1 (Real.one_le_exp (by positivity)))
    (fun z _ => dg.analyticAt z) g0 fun z hz => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)] at hz
      refine (gr z).trans ?_
      rw [hz]; gcongr; exact le_max_left _ _
  rw [abs_of_pos hr] at J
  refine J.trans ?_
  rw [show 2*r/r = 2 by field_simp, div_le_iff₀ l2, Real.log_div (by positivity) n0.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.mul_rpow zero_le_two hr.le]
  have e : (1 + K / Real.log 2) * (1 + r^ρ) * Real.log 2 =
      (Real.log 2 + K) * (1 + r^ρ) := by field_simp
  rw [e]
  have h1 := le_abs_self (Real.log D)
  have h2 := neg_abs_le (Real.log ‖g 0‖)
  have h3 : 0 ≤ (|Real.log D| + |Real.log ‖g 0‖| + Real.log 2) * r^ρ := by positivity
  have h4 : 0 < c * 2^ρ := by positivity
  simp only [K]; nlinarith

/-- A finite set of indices with `|a i| ≤ r` has at most as many elements as the divisor counts. -/
lemma cardLe (dg : Differentiable ℂ g) (g0 : g 0 ≠ 0) (la : Lists a g) {r : ℝ}
    (T : Finset ι) (hT : ∀ i ∈ T, ‖a i‖ ≤ r) :
    (T.card : ℤ) ≤ ∑ᶠ u, divisor g (closedBall 0 r) u := by
  classical
  have ag : AnalyticOnNhd ℂ g univ := fun z _ => dg.analyticAt z
  have fin w : analyticOrderAt g w ≠ ⊤ := by
    intro h
    have := ag.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ w)
      (analyticOrderAt_eq_top.1 h)
    exact g0 (this (mem_univ 0))
  let δ := divisor g (closedBall 0 r)
  have pos : 0 ≤ δ := (ag.mono (subset_univ _)).divisor_nonneg
  have fs : (Function.support δ).Finite := δ.finiteSupport (isCompact_closedBall _ _)
  rw [finsum_eq_sum_of_support_subset (s := fs.toFinset ∪ T.image a) _
    (fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ (fs.mem_toFinset.2 hx))),
    Finset.card_eq_sum_card_image a T]
  push_cast
  refine (Finset.sum_le_sum fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => pos w)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  have mem : a i ∈ closedBall (0:ℂ) r := by simpa using hT i hi
  rw [(ag.mono (subset_univ _)).divisor_apply mem]
  have le : ((T.filter fun j => a j = a i).card : ℕ∞) ≤ analyticOrderAt g (a i) := by
    rw [← la, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun j hj => (Finset.mem_filter.1 hj).2
  lift analyticOrderAt g (a i) to ℕ using fin _ with k
  have le : (T.filter fun j => a j = a i).card ≤ k := by exact_mod_cast le
  simpa using le

/-- Step 1: the sum of the `|a_n|^{-p-1}` is finite. -/
lemma sparse (dg : Differentiable ℂ g) (g0 : g 0 ≠ 0) (hC : 0 < C) (hc : 0 < c)
    (hρ : 0 < ρ) (gr : Growth g C c ρ) (la : Lists a g) {s : ℝ} (hs : ρ < s) :
    (∀ r, {i | ‖a i‖ ≤ r}.Finite) ∧ Summable fun i => ‖a i‖ ^ (-s) := by
  obtain ⟨B, B1, hB⟩ := jensenCount dg g0 hC hc gr
  have B0 : 0 < B := by linarith
  have a0 i : a i ≠ 0 := fun h => by
    have := la 0
    rw [(dg.analyticAt 0).analyticOrderAt_eq_zero.2 g0, Set.encard_eq_zero] at this
    exact (this ▸ (show i ∈ {i | a i = 0} from h) : i ∈ (∅ : Set ι))
  -- at most `B (1 + r^ρ)` of the `a i` have `|a i| ≤ r`
  have count (T : Finset ι) {r : ℝ} (hr : 0 < r) (hT : ∀ i ∈ T, ‖a i‖ ≤ r) :
      (T.card : ℝ) ≤ B * (1 + r^ρ) :=
    le_trans (by exact_mod_cast cardLe dg g0 la T hT) (hB r hr)
  have fin r : {i | ‖a i‖ ≤ r}.Finite := by
    by_contra inf
    obtain ⟨N, hN⟩ := exists_nat_gt (B * (1 + (max r 1)^ρ))
    obtain ⟨T, sub, cT⟩ := Set.Infinite.exists_subset_card_eq inf N
    have := count T (r := max r 1) (by positivity) fun i hi => (sub hi).trans (le_max_left _ _)
    rw [cT] at this; linarith
  refine ⟨fin, ?_⟩
  -- order the `a i` so that the absolute values increase; `n i` is the number of the place
  have : Countable ι := by
    rw [← Set.countable_univ_iff]
    refine (Set.countable_iUnion fun n : ℕ => (fin n).countable).mono fun i _ => ?_
    exact mem_iUnion.2 (exists_nat_ge ‖a i‖)
  have := Encodable.ofCountable ι
  let key : ι → ℝ ×ₗ ℕ := fun i => toLex (‖a i‖, Encodable.encode i)
  have inj : Function.Injective key := fun i j h => Encodable.encode_injective
    (congrArg (fun x => (ofLex x).2) h)
  have le {i j} (h : key i ≤ key j) : ‖a i‖ ≤ ‖a j‖ := by
    rcases Prod.Lex.le_iff.1 h with h | h
    · exact h.le
    · exact h.1.le
  have fk j : {i | key i ≤ key j}.Finite := (fin ‖a j‖).subset fun i h => le h
  let n : ι → ℕ := fun j => (fk j).toFinset.card
  have mono {i j} (h : key i < key j) : n i < n j := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun e => ?_⟩)
    · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hk ⊢; exact hk.trans h.le
    · have : j ∈ (fk i).toFinset := e ▸ by simp
      simp only [Finite.mem_toFinset, mem_ofPred_eq] at this; exact h.not_ge this
  have ninj : Function.Injective n := fun i j h => by
    rcases lt_trichotomy (key i) (key j) with k | k | k
    · exact absurd h (mono k).ne
    · exact inj k
    · exact absurd h (mono k).ne'
  -- `n ≤ B (1 + |a_n|^ρ)`, and so `|a_n|^{-s} ≤ (2B/n)^{s/ρ}` for `n ≥ 2B`
  have rank i : (n i : ℝ) ≤ B * (1 + ‖a i‖^ρ) :=
    count _ (norm_pos_iff.2 (a0 i)) fun j hj => le (by simpa using hj)
  have S : Summable fun k : ℕ => (2*B)^(s/ρ) * (k:ℝ)^(-(s/ρ)) :=
    (Real.summable_nat_rpow.2 (by rw [neg_lt_neg_iff, one_lt_div hρ]; exact hs)).mul_left _
  refine (S.comp_injective ninj).of_norm_bounded_eventually ?_
  have large : ∀ᶠ i in cofinite, 2*B ≤ n i := by
    have h : ∀ᶠ k : ℕ in cofinite, 2*B ≤ k := by
      rw [Nat.cofinite_eq_atTop]
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*B)
    exact ninj.tendsto_cofinite.eventually h
  filter_upwards [large] with i hi
  have p0 : 0 < ‖a i‖ := norm_pos_iff.2 (a0 i)
  have nn : (0:ℝ) < n i := by linarith
  have key1 : n i / (2*B) ≤ ‖a i‖^ρ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [rank i]
  rw [Real.norm_of_nonneg (by positivity), Function.comp_apply,
    show ‖a i‖^(-s) = (‖a i‖^ρ)^(-(s/ρ)) by rw [← Real.rpow_mul p0.le]; congr 1; field_simp]
  have q : 0 < s/ρ := by have := hρ.trans hs; positivity
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) key1 (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow nn.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2*B)]
  field_simp

/-- The elementary factor `E_p(w) = (1 - w) e^{w + w^2/2 + ⋯ + w^p/p}`. -/
def E (p : ℕ) (w : ℂ) : ℂ := (1 - w) * exp (∑ k ∈ Finset.range p, w^(k+1) / (k+1))

lemma E_eq (p : ℕ) : E p = weierstrassFactor p :=
  funext fun w => (weierstrassFactor_eq_mul_exp_sum p w).symm

lemma dE (p : ℕ) (a : ℂ) : Differentiable ℂ fun z => E p (z/a) := by rw [E_eq]; fun_prop

/-- The bound of `ana.conformal.weierstrass.proof`, step 1. -/
lemma nearOne (p : ℕ) {w : ℂ} (h : ‖w‖ ≤ 1) : ‖E p w - 1‖ ≤ ‖w‖^(p+1) := by
  rw [E_eq]; exact norm_weierstrassFactor_sub_one_le p h

section Product
variable {p : ℕ} (a0 : ∀ i, a i ≠ 0) (fin : ∀ r, {i | ‖a i‖ ≤ r}.Finite)
  (sum : Summable fun i => ‖a i‖⁻¹^(p+1))
include fin sum

/-- On the disc `|z| ≤ r` the factors with `|a_n| ≥ r` differ from `1` by at most
`r^{p+1} |a_n|^{-p-1}`. The other factors, finitely many, have some bound. -/
lemma major (r : ℝ) (hr : 0 ≤ r) : ∃ M : ι → ℝ, Summable M ∧
    ∀ i, ∀ z ∈ closedBall (0:ℂ) r, ‖E p (z / a i) - 1‖ ≤ M i := by
  classical
  have ex i : ∃ m, ∀ z ∈ closedBall (0:ℂ) r, ‖E p (z / a i) - 1‖ ≤ m :=
    (isCompact_closedBall 0 r).exists_bound_of_continuousOn
      ((dE p (a i)).continuous.sub continuous_const).continuousOn
  choose m hm using ex
  refine ⟨fun i => if ‖a i‖ ≤ r then m i else r^(p+1) * ‖a i‖⁻¹^(p+1), ?_, fun i z hz => ?_⟩
  · refine (summable_congr_cofinite ?_).2 (sum.mul_left (r^(p+1)))
    filter_upwards [(fin r).compl_mem_cofinite] with i hi
    exact ite_eq_right hi
  · dsimp only
    by_cases h : ‖a i‖ ≤ r
    · rw [ite_eq_left h]; exact hm i z hz
    · rw [ite_eq_right h, ← mul_pow, ← div_eq_mul_inv]
      have h := not_le.1 h
      have hz := mem_closedBall_zero_iff.1 hz
      have q : ‖z / a i‖ ≤ r / ‖a i‖ := by rw [norm_div]; gcongr
      exact (nearOne p (q.trans ((div_le_one (hr.trans_lt h)).2 h.le))).trans (by gcongr)

/-- The product converges uniformly on each disc, for every order of the factors. -/
lemma converges (r : ℝ) : HasProdUniformlyOn (fun i z => E p (z / a i))
    (fun z => ∏' i, E p (z / a i)) (closedBall 0 r) := by
  rcases lt_or_ge r 0 with neg | hr
  · rw [closedBall_eq_empty.2 neg]
    exact tendstoUniformlyOn_empty |> hasProdUniformlyOn_iff_tendstoUniformlyOn.2
  obtain ⟨M, sM, hM⟩ := major fin sum r hr
  have := Summable.hasProdUniformlyOn_one_add (f := fun i z => E p (z / a i) - 1)
    (isCompact_closedBall (0:ℂ) r) sM (.of_forall fun i z hz => hM i z hz)
    fun i => ((dE p (a i)).continuous.sub continuous_const).continuousOn
  simpa only [add_sub_cancel] using this

lemma pointwise (z : ℂ) : HasProd (fun i => E p (z / a i)) (∏' i, E p (z / a i)) :=
  (converges fin sum ‖z‖).hasProd (by simp)

include a0 in
/-- By `ana.conformal.products` the product is holomorphic, and its zeros are the `a_n` with the
right orders. -/
lemma zeros : Differentiable ℂ (fun z => ∏' i, E p (z / a i)) ∧
    ∀ w, analyticOrderAt (fun z => ∏' i, E p (z / a i)) w = {i | a i = w}.encard := by
  classical
  have : Countable ι := by
    rw [← Set.countable_univ_iff]
    refine (Set.countable_iUnion fun n : ℕ => (fin n).countable).mono fun i _ => ?_
    exact mem_iUnion.2 (exists_nat_ge ‖a i‖)
  have := Encodable.ofCountable ι
  let en : ι → ℕ := Encodable.encode
  have inj : Function.Injective en := Encodable.encode_injective
  -- the factors as a sequence; a place without a zero has the factor `1`
  let u : ℕ → ℂ → ℂ := fun n z => Function.extend en (fun i => E p (z / a i) - 1) 0 n
  have at' i z : u (en i) z = E p (z / a i) - 1 := inj.extend_apply _ _ _
  have off {n} (h : ¬ ∃ i, en i = n) z : u n z = 0 := Function.extend_apply' _ _ _ h
  have du n : DifferentiableOn ℂ (u n) univ := by
    by_cases h : ∃ i, en i = n
    · obtain ⟨i, rfl⟩ := h
      exact ((dE p (a i)).sub_const 1).differentiableOn.congr fun z _ => at' i z
    · exact (differentiableOn_const (0:ℂ)).congr fun z _ => off h z
  have mu : Conformal.Products.Major u univ := by
    intro c r hr _
    obtain ⟨M, sM, hM⟩ := major fin sum (‖c‖ + r) (by positivity)
    refine ⟨Function.extend en M 0, (summable_extend_zero inj).2 sM, fun n z hz => ?_⟩
    have hz : z ∈ closedBall (0:ℂ) (‖c‖ + r) := by
      rw [mem_closedBall_iff_norm] at hz
      have := norm_add_le c (z - c)
      rw [add_sub_cancel] at this
      simp; linarith
    by_cases h : ∃ i, en i = n
    · obtain ⟨i, rfl⟩ := h; rw [at', inj.extend_apply]; exact hM i z hz
    · rw [off h, norm_zero, Function.extend_apply' _ _ _ h]; exact le_rfl
  obtain ⟨F, dF, lim, zF, oF⟩ := Conformal.Products.products isOpen_univ du mu
  have eF : F = fun z => ∏' i, E p (z / a i) := by
    funext z
    have A := (lim 0 ‖z‖ (subset_univ _)).tendsto_at (x := z) (by simp)
    have B := ((hasProd_extend_one inj).2 (pointwise fin sum z)).tendsto_prod_nat
    refine tendsto_nhds_unique A (B.congr fun n => Finset.prod_congr rfl fun k _ => ?_)
    by_cases h : ∃ i, en i = k
    · obtain ⟨i, rfl⟩ := h; rw [at', inj.extend_apply]; ring
    · rw [off h, Function.extend_apply' _ _ _ h, add_zero]; rfl
  rw [← eF]
  refine ⟨differentiableOn_univ.1 dF, fun w => ?_⟩
  have fw : {i | a i = w}.Finite := (fin ‖w‖).subset fun i h => by
    rw [mem_ofPred_eq] at h ⊢; rw [h]
  have ord n : analyticOrderAt (fun z => 1 + u n z) w =
      Function.extend en (fun i => if a i = w then (1:ℕ∞) else 0) 0 n := by
    by_cases h : ∃ i, en i = n
    · obtain ⟨i, rfl⟩ := h
      simp only [at', add_sub_cancel, inj.extend_apply, E_eq,
        analyticOrderAt_weierstrassFactor_div p (a0 i), eq_comm]
    · rw [Function.extend_apply' _ _ _ h]
      simp only [off h, add_zero]
      exact analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero
  by_cases hw : F w = 0
  · have H := oF ⟨⟨0, mem_univ _⟩, isPreconnected_univ⟩ (fun n => ⟨0, mem_univ _, by
      by_cases h : ∃ i, en i = n
      · obtain ⟨i, rfl⟩ := h; rw [at']; simp [E]
      · rw [off h]; simp⟩) w (mem_univ _) hw
    simp only [ord] at H
    have H := (hasSum_extend_zero inj).1 H
    refine H.unique ?_
    have : HasSum (fun i => if a i = w then (1:ℕ∞) else 0)
        (∑ i ∈ fw.toFinset, if a i = w then (1:ℕ∞) else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (by simpa using hi)
    convert this using 1
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left (by simpa using hi)]
    simp [fw.encard_eq_coe_toFinset_card]
  · rw [(dF.analyticAt univ_mem).analyticOrderAt_eq_zero.2 hw, eq_comm, Set.encard_eq_zero,
      eq_empty_iff_forall_notMem]
    intro i hi
    refine hw ((zF w (mem_univ _)).2 ⟨en i, ?_⟩)
    rw [at', ← show a i = w from hi, div_self (a0 i)]; simp [E]
end Product

/-- If two entire functions have the same zeros with the same orders, then their quotient is
holomorphic without zeros. -/
lemma quotient {P : ℂ → ℂ} (dg : Differentiable ℂ g) (dP : Differentiable ℂ P)
    (e : ∀ w, analyticOrderAt g w = analyticOrderAt P w) (f : ∀ w, analyticOrderAt P w ≠ ⊤) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, q z ≠ 0) ∧ ∀ z, g z = q z * P z := by
  have loc w : ∃ h : ℂ → ℂ, AnalyticAt ℂ h w ∧ h w ≠ 0 ∧ ∀ᶠ z in 𝓝 w, g z = h z * P z := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (f w)
    obtain ⟨g1, a1, n1, e1⟩ := (dg.analyticAt w).analyticOrderAt_eq_natCast.1 ((e w).trans hk.symm)
    obtain ⟨p1, b1, m1, f1⟩ := (dP.analyticAt w).analyticOrderAt_eq_natCast.1 hk.symm
    refine ⟨fun z => g1 z / p1 z, a1.div b1 m1, div_ne_zero n1 m1, ?_⟩
    filter_upwards [e1, f1, b1.continuousAt.eventually_ne m1] with z h1 h2 h3
    rw [h1, h2, smul_eq_mul, smul_eq_mul]; field_simp
  choose h ah nh eh using loc
  have near w : (fun z => h z z) =ᶠ[𝓝 w] h w := by
    have iso : ∀ᶠ z in 𝓝[≠] w, P z ≠ 0 :=
      (dP.analyticAt w).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        fun k => f w (analyticOrderAt_eq_top.2 k)
    filter_upwards [eventually_nhdsWithin_iff.1 iso, eh w] with z h1 h2
    by_cases hz : z = w
    · rw [hz]
    · exact mul_right_cancel₀ (h1 hz) ((eh z).self_of_nhds.symm.trans h2)
  exact ⟨fun z => h z z, fun w => ((ah w).congr (near w).symm).differentiableAt, nh,
    fun z => (eh z).self_of_nhds⟩

end Arche.Lessons.EntirePaths.Canonical
