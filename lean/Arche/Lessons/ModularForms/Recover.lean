import Arche.Lessons.Elliptic.Equation

open PeriodPair Filter
open scoped Topology Nat
noncomputable section
namespace Arche.Lessons.ModularForms.Recover
open Arche.Lessons.Elliptic.Equation
variable (L : PeriodPair)

/-- The regular part ℘(z) - z⁻² at the origin. -/
local notation "f[" L "]" => weierstrassPExcept L 0

private lemma coefficients (n : ℕ) :
    iteratedDeriv n f[L] 0 = if n = 0 then 0 else (n+1)! * L.G (n+2) := by
  rw [L.iteratedDeriv_weierstrassPExcept_self, L.sumInvPow_zero]
  simp [weierstrassPExcept]

private lemma split (z : ℂ) : ℘[L] z = f[L] z + 1 / z ^ 2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

private lemma splitDeriv (z : ℂ) : ℘'[L] z = ℘'[L - (0 : ℂ)] z - 2 / z ^ 3 := by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm

private lemma near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz h hl
  exact h ⟨hl, hz⟩

private lemma nearDeriv : deriv f[L] =ᶠ[𝓝 0] ℘'[L - (0 : ℂ)] := by
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  exact L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz

/-- nt.modforms.j.proof, step 2. Differentiation of the cubic equation gives
℘'' = 6℘² - g₂/2 off the lattice, where ℘' does not vanish. -/
lemma secondOrder (z : ℂ) (hz : z ∉ L.lattice) (hn : ℘'[L] z ≠ 0) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have ho := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 : HasDerivAt ℘[L] (℘'[L] z) z := by
    rw [← congrFun L.deriv_weierstrassP z]
    exact ((L.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
  have h2 : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
    ((L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt
  have e : (fun w => ℘'[L] w ^ 2) =ᶠ[𝓝 z]
      fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃ := by
    filter_upwards [ho] with w hw using cubic L hw
  have a := h2.fun_pow 2
  have b := (((h1.fun_pow 3).const_mul 4).sub (h1.const_mul L.g₂)).sub_const L.g₃
  have h := a.unique (b.congr_of_eventuallyEq e)
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  linear_combination h

/-- nt.modforms.j.proof, step 2. The differential equation for the regular part. -/
lemma regularEquation : (fun z => z ^ 2 * iteratedDeriv 2 f[L] z - 12 * f[L] z) =ᶠ[𝓝 0]
    fun z => z ^ 2 * (6 * f[L] z ^ 2 - L.g₂ / 2) := by
  have af : AnalyticAt ℂ f[L] 0 := L.analyticAt_weierstrassPExcept 0
  have ad : AnalyticAt ℂ ℘'[L - (0 : ℂ)] 0 := L.analyticAt_derivWeierstrassPExcept 0
  have ai : AnalyticAt ℂ (iteratedDeriv 2 f[L]) 0 := by
    rw [show iteratedDeriv 2 f[L] = deriv (deriv f[L]) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact af.deriv.deriv
  have c1 : ContinuousAt (fun z => z ^ 2 * iteratedDeriv 2 f[L] z - 12 * f[L] z) 0 := by
    have := ai.continuousAt; have := af.continuousAt; fun_prop
  have c2 : ContinuousAt (fun z => z ^ 2 * (6 * f[L] z ^ 2 - L.g₂ / 2)) 0 := by
    have := af.continuousAt; fun_prop
  refine (c1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE c2).mp ?_
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ 3 * ℘'[L - (0 : ℂ)] z - 2 ≠ 0 := by
    have : ContinuousAt (fun z : ℂ => z ^ 3 * ℘'[L - (0 : ℂ)] z - 2) 0 := by
      have := ad.continuousAt; fun_prop
    exact (this.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [near L, hne, self_mem_nhdsWithin,
    (nearDeriv L).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    (ad.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with z hz hn h0 hd ha
  replace h0 : z ≠ 0 := h0
  have hp : ℘'[L] z ≠ 0 := by
    rw [splitDeriv]
    intro h
    apply hn
    field_simp at h
    linear_combination h
  have i2 : iteratedDeriv 2 f[L] z = deriv ℘'[L - (0 : ℂ)] z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq hd
  have dd : deriv ℘'[L] z = deriv ℘'[L - (0 : ℂ)] z + 6 / z ^ 4 := by
    have h : HasDerivAt (fun w : ℂ => 2 / w ^ 3) (-6 / z ^ 4) z := by
      convert (hasDerivAt_const z (2 : ℂ)).fun_div (hasDerivAt_pow 3 z) (pow_ne_zero 3 h0) using 1
      field_simp
      ring
    rw [funext (splitDeriv L)]
    rw [(ha.differentiableAt.hasDerivAt.fun_sub h).deriv]
    ring
  have e := secondOrder L z hz hp
  rw [dd, split] at e
  rw [i2]
  field_simp at e
  apply mul_left_cancel₀ (pow_ne_zero 2 h0)
  linear_combination e / 2

private lemma shiftTwo (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (fun z => z ^ 2 * g z) 0 = n * (n - 1) * iteratedDeriv (n - 2) g 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  rcases lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · rw [Finset.sum_eq_single 2]
    · have : ((n.choose 2 : ℕ) : ℂ) * 2 = n * (n - 1) := by
        rw [Nat.cast_choose_two]; ring
      simp [← this]
    · intro i _ hi
      simp [hi]
    · intro h'
      simp at h'
      omega

/-- nt.modforms.j.proof, step 2. The recursion for the coefficients. In terms of
derivatives, the factor on the left is (2r(2r-1) - 12) for n = 2r. -/
lemma recursion (n : ℕ) : ((n : ℂ) * (n - 1) - 12) * iteratedDeriv n f[L] 0 =
    n * (n - 1) * iteratedDeriv (n - 2) (fun z => 6 * f[L] z ^ 2 - L.g₂ / 2) 0 := by
  have af : AnalyticAt ℂ f[L] 0 := L.analyticAt_weierstrassPExcept 0
  have i2 : iteratedDeriv 2 f[L] = deriv (deriv f[L]) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have ai : AnalyticAt ℂ (iteratedDeriv 2 f[L]) 0 := by rw [i2]; exact af.deriv.deriv
  have h := (regularEquation L).iteratedDeriv_eq n
  rw [shiftTwo _ (by fun_prop), iteratedDeriv_fun_sub (by have := ai.contDiffAt (n := n); fun_prop)
    (by have := af.contDiffAt (n := n); fun_prop), shiftTwo _ ai,
    iteratedDeriv_const_mul_field] at h
  rw [← h, sub_mul]
  congr 1
  rcases lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel, iteratedDeriv_succ', iteratedDeriv_succ', i2]

/-- nt.modforms.j.proof, step 2. The numbers g₂ and g₃ determine all coefficients,
one after the other. -/
lemma determined (L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) (n : ℕ) :
    iteratedDeriv n f[L] 0 = iteratedDeriv n f[L'] 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have af (L : PeriodPair) : AnalyticAt ℂ f[L] 0 := L.analyticAt_weierstrassPExcept 0
    by_cases h4 : n = 4
    · -- This is the coefficient g₃/28 of z⁴.
      subst h4
      have h : L.G 6 = L'.G 6 := by
        have := h3
        simp only [PeriodPair.g₃] at this
        exact mul_left_cancel₀ (by norm_num) this
      rw [coefficients, coefficients, h]
    have hn : (n : ℂ) * (n - 1) - 12 ≠ 0 := by
      have : (n : ℂ) * (n - 1) - 12 = ((n : ℤ) - 4 : ℤ) * ((n : ℤ) + 3 : ℤ) := by push_cast; ring
      rw [this, ← Int.cast_mul, Int.cast_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    apply mul_left_cancel₀ hn
    rw [recursion, recursion]
    rcases lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    congr 1
    have ex (L : PeriodPair) : iteratedDeriv (n - 2) (fun z => 6 * f[L] z ^ 2 - L.g₂ / 2) 0 =
        6 * (∑ i ∈ Finset.range (n - 2 + 1), (n - 2).choose i * iteratedDeriv i f[L] 0 *
          iteratedDeriv (n - 2 - i) f[L] 0) - iteratedDeriv (n - 2) (fun _ : ℂ => L.g₂ / 2) 0 := by
      have c := (af L).contDiffAt (n := (n - 2 : ℕ))
      rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field]
      simp_rw [pow_two]
      rw [iteratedDeriv_fun_mul c c]
    rw [ex, ex, h2]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [ih i (by omega), ih (n - 2 - i) (by omega)]

/-- nt.modforms.j.proof, step 2. Both lattices have the same ℘ near 0. -/
lemma sameGerm (L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    ℘[L] =ᶠ[𝓝 0] ℘[L'] := by
  have af (L : PeriodPair) : AnalyticAt ℂ f[L] 0 := L.analyticAt_weierstrassPExcept 0
  have ht : analyticOrderAt (fun z => f[L] z - f[L'] z) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((af L).fun_sub (af L'))]
    intro i _
    rw [iteratedDeriv_fun_sub (af L).contDiffAt (af L').contDiffAt,
      determined L L' h2 h3 i, sub_self]
  filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
  rw [split, split, sub_eq_zero.mp hz]

/-- nt.modforms.j.proof, step 2. Both lattices have the same ℘ everywhere. The lattice
is the set of its poles. -/
theorem lattice_le (L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.lattice ≤ L'.lattice := by
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪ L'.lattice)ᶜ
  have hU : IsOpen U := (L.isClosed_lattice.union L'.isClosed_lattice).isOpen_compl
  have hc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (Set.Countable.union (countable_of_Lindelof_of_discrete (X := L.lattice))
      (countable_of_Lindelof_of_discrete (X := L'.lattice)))).2
  obtain ⟨a, haU, ha⟩ : ∃ a ∈ U, ℘[L] =ᶠ[𝓝 a] ℘[L'] := by
    have := (near L).and ((near L').and
      ((sameGerm L L' h2 h3).eventually_nhds.filter_mono nhdsWithin_le_nhds))
    obtain ⟨a, h1, h2, h3⟩ := this.exists
    exact ⟨a, by simp [U, h1, h2], h3⟩
  have he : Set.EqOn ℘[L] ℘[L'] U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (L.analyticOnNhd_weierstrassP.mono (by intro x hx h; exact hx (Or.inl h)))
      (L'.analyticOnNhd_weierstrassP.mono (by intro x hx h; exact hx (Or.inr h))) hc haU ha
  intro l hl
  by_contra hl'
  have hp : ℘[L] =ᶠ[𝓝[≠] l] ℘[L'] := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l),
      mem_nhdsWithin_of_mem_nhds (L'.isClosed_lattice.isOpen_compl.mem_nhds hl')] with z hz h h'
    refine he fun hh => hh.elim (fun a => h ⟨a, hz⟩) h'
  have o := L.order_weierstrassP l hl
  rw [meromorphicOrderAt_congr hp] at o
  have := (L'.analyticOnNhd_weierstrassP l hl').meromorphicOrderAt_nonneg
  rw [o] at this
  exact absurd this (by decide)

theorem lattice_eq (L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (lattice_le L L' h2 h3) (lattice_le L' L h2.symm h3.symm)

end Arche.Lessons.ModularForms.Recover
