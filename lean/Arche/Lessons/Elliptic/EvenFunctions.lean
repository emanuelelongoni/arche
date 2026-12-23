import Mathlib
import Arche.Lessons.Elliptic.OrderTwo

/-!
`ana.elliptic.field.proof`, Step 1: an even elliptic function is a rational function of `℘`.
Equations between functions with poles are stated on the filter `codiscrete ℂ`, that is, for all
points outside a set without limit points.
-/

open Filter Set Topology PeriodPair Polynomial
noncomputable section
namespace Arche.Lessons.Elliptic.EvenFunctions
open GoodCorner ResidueSum CountValues OrderTwo

variable {L : PeriodPair} {f g : ℂ → ℂ} {u v w z : ℂ}

lemma cod {P : ℂ → Prop} : (∀ᶠ y in codiscrete ℂ, P y) ↔ ∀ z, ∀ᶠ y in 𝓝[≠] z, P y :=
  mem_codiscrete_iff_forall_mem_nhdsNE

/-! ### Rational functions of `℘` -/

/-- The function `R(℘)`. -/
def E (L : PeriodPair) (R : RatFunc ℂ) (z : ℂ) : ℂ := R.eval (RingHom.id ℂ) (℘[L] z)

/-- `℘` takes a value, and a polynomial of `℘` the value `0`, only on a set without limit
points. -/
lemma value_ne (L : PeriodPair) (v : ℂ) : ∀ᶠ y in codiscrete ℂ, ℘[L] y ≠ v := cod.mpr fun z => by
  have m := (sub_const (ellP L) v).mer z
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero m).mp
    (order_ne_top (ellP L) (not_const L) v z)] with y hy
  exact sub_ne_zero.mp hy

lemma poly_ne (L : PeriodPair) {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᶠ y in codiscrete ℂ, q.eval₂ (RingHom.id ℂ) (℘[L] y) ≠ 0 := by
  have := (eventually_all_finset q.roots.toFinset).mpr fun v _ => value_ne L v
  filter_upwards [this] with y hy k
  rw [eval₂_id] at k
  exact hy (℘[L] y) (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr k)) rfl

lemma E_mul (R S : RatFunc ℂ) : E L (R * S) =ᶠ[codiscrete ℂ] fun z => E L R z * E L S z := by
  filter_upwards [poly_ne L R.denom_ne_zero, poly_ne L S.denom_ne_zero] with y h1 h2
  exact RatFunc.eval_mul _ _ h1 h2

lemma E_add (R S : RatFunc ℂ) : E L (R + S) =ᶠ[codiscrete ℂ] fun z => E L R z + E L S z := by
  filter_upwards [poly_ne L R.denom_ne_zero, poly_ne L S.denom_ne_zero] with y h1 h2
  exact RatFunc.eval_add _ _ h1 h2

lemma E_ne {R : RatFunc ℂ} (h : R ≠ 0) : ∀ᶠ y in codiscrete ℂ, E L R y ≠ 0 := by
  filter_upwards [poly_ne L R.denom_ne_zero, poly_ne L (RatFunc.num_ne_zero h)] with y h1 h2
  exact div_ne_zero h2 h1

lemma E_inv (R : RatFunc ℂ) : E L R⁻¹ =ᶠ[codiscrete ℂ] fun z => (E L R z)⁻¹ := by
  by_cases h : R = 0
  · refine .of_forall fun z => ?_
    simp [E, h]
  filter_upwards [E_mul (L := L) R R⁻¹, E_ne (L := L) h] with y h1 h2
  rw [mul_inv_cancel₀ h, E, RatFunc.eval_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

lemma E_pow (R : RatFunc ℂ) (n : ℕ) : E L (R^n) =ᶠ[codiscrete ℂ] fun z => E L R z ^ n := by
  induction n with
  | zero => exact .of_forall fun z => by simp [E]
  | succ n ih =>
    rw [pow_succ]
    filter_upwards [ih, E_mul (L := L) (R^n) R] with y h1 h2
    rw [h2, h1, pow_succ]

lemma E_zpow (R : RatFunc ℂ) (n : ℤ) : E L (R^n) =ᶠ[codiscrete ℂ] fun z => E L R z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using E_pow R m
  · rw [zpow_neg, zpow_natCast]
    filter_upwards [E_inv (L := L) (R^m), E_pow (L := L) R m] with y h1 h2
    rw [h1, h2, zpow_neg, zpow_natCast]

lemma E_prod (V : Finset ℂ) (F : ℂ → RatFunc ℂ) :
    E L (∏ v ∈ V, F v) =ᶠ[codiscrete ℂ] fun z => ∏ v ∈ V, E L (F v) z := by
  classical
  induction V using Finset.induction_on with
  | empty => exact .of_forall fun z => by simp [E]
  | insert v V hv ih =>
    rw [Finset.prod_insert hv]
    filter_upwards [ih, E_mul (L := L) (F v) (∏ v ∈ V, F v)] with y h1 h2
    rw [h2, h1, Finset.prod_insert hv]

lemma E_linear (v z : ℂ) : E L (RatFunc.X - RatFunc.C v) z = ℘[L] z - v := by
  have : (RatFunc.X - RatFunc.C v : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C v) := by
    simp
  rw [E, this, RatFunc.eval_algebraMap]
  simp

/-! ### The orders of an even function -/

/-- `f(-z) = f(z)` near every point. -/
def Even' (f : ℂ → ℂ) : Prop := ∀ z, ∀ᶠ y in 𝓝[≠] z, f (-y) = f y

lemma neg_tendsto (u : ℂ) : Tendsto (fun y : ℂ => -y) (𝓝[≠] u) (𝓝[≠] (-u)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_neg.continuousAt (x := u)).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ u)
    exact fun k => hy (neg_injective k)

/-- An even function has the same order at `u` and at `-u`. -/
lemma paired (he : Even' f) (u : ℂ) : meromorphicOrderAt f (-u) = meromorphicOrderAt f u := by
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f)
    (g := fun z : ℂ => -z) (x := u) (by fun_prop) (by simp)
  rw [← h]
  exact meromorphicOrderAt_congr (he u)

/-- If `2u ∈ Λ`, then `h ↦ f(u+h)` is even, so the order of `f` at `u` is even. -/
lemma even_order (hf : Germ L f) (he : Even' f) (hu : u + u ∈ L.lattice)
    (n : ℤ) (hn : meromorphicOrderAt f u = n) : Even n := by
  have reflect : ∀ᶠ z in 𝓝[≠] u, f (u + u - z) = f z := by
    filter_upwards [he u, (neg_tendsto u).eventually (hf.per _ hu (-u))] with z h1 h2
    rw [sub_eq_neg_add, h2, h1]
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_eq_int_iff (hf.mer u)).mp hn
  by_contra h
  have ho : Odd n := Int.not_even_iff_odd.mp h
  have ht : Tendsto (fun z => u + u - z) (𝓝[≠] u) (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun z : ℂ => u + u - z) u := by fun_prop
      simpa using hcont.continuousWithinAt (s := ({u} : Set ℂ)ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ u)
      change u + u - z ≠ u
      exact fun e => hz (by linear_combination -e)
  have heq : g =ᶠ[𝓝[≠] u] fun z => -g (u + u - z) := by
    filter_upwards [hfac, ht.eventually hfac, reflect, self_mem_nhdsWithin]
      with z hz hr rf (hne' : z ≠ u)
    rw [rf, hz, show u + u - z - u = -(z-u) by ring, ho.neg_zpow,
      smul_eq_mul, smul_eq_mul, neg_mul, ← mul_neg] at hr
    exact mul_left_cancel₀ (zpow_ne_zero n (sub_ne_zero.mpr hne')) hr
  have hg' := hg.continuousAt.continuousWithinAt (s := ({u} : Set ℂ)ᶜ) |>.tendsto
  exact hne (CharZero.eq_neg_self_iff.mp
    (tendsto_nhds_unique hg' (((hg'.comp ht).neg).congr' heq.symm)))

/-- The order as an integer. -/
def N (f : ℂ → ℂ) (z : ℂ) : ℤ := (meromorphicOrderAt f z).untop₀

lemma N_shift (hf : Germ L f) (h : z - u ∈ L.lattice) : N f z = N f u := by
  have := hf.order h u
  rw [add_sub_cancel] at this
  rw [N, N, this]

/-- The exponent for the value `v = ℘(u)`: at all points with this value the order of `f` is the
same multiple of the order of `℘ - v`. -/
lemma exponent (hf : Germ L f) (he : Even' f) (nt : ∀ z, meromorphicOrderAt f z ≠ ⊤) (v : ℂ) :
    ∃ n : ℤ, ∀ z ∉ L.lattice, ℘[L] z = v → N f z = n * M L v z := by
  by_cases ex : ∃ u ∉ L.lattice, ℘[L] u = v
  swap
  · exact ⟨0, fun z hz e => absurd ⟨z, hz, e⟩ ex⟩
  obtain ⟨u, hu, rfl⟩ := ex
  have M_shift {z u : ℂ} (h : z - u ∈ L.lattice) (c : ℂ) : M L c z = M L c u := by
    have := M_periodic (c := c) (z := u) h
    rwa [add_sub_cancel] at this
  by_cases h : u + u ∈ L.lattice
  · obtain ⟨m, only⟩ := double hu h
    obtain ⟨n, hn⟩ := even_order hf he h (N f u) (WithTop.coe_untop₀_of_ne_top (nt u)).symm
    refine ⟨n, fun z hz e => ?_⟩
    have k := only z hz e
    rw [N_shift hf k, M_shift k, m, hn]
    push_cast
    ring
  · obtain ⟨m1, m2, only⟩ := simple hu h
    refine ⟨N f u, fun z hz e => ?_⟩
    rcases only z hz e with k | k
    · rw [N_shift hf k, M_shift k, m1]
      simp
    · have k' : z - -u ∈ L.lattice := by simpa using k
      rw [N_shift hf k', M_shift k', m2, N, paired he, N]
      simp

lemma order_M (hz : z ∉ L.lattice) (v : ℂ) :
    meromorphicOrderAt (fun y => ℘[L] y - v) z = ((M L v z : ℤ) : WithTop ℤ) := by
  have s := order_split (fun y => ℘[L] y - v) z
  rw [pole_sub (ellP L), no_pole L hz, Nat.cast_zero, sub_zero] at s
  rw [M, ← s, WithTop.coe_untop₀_of_ne_top (order_ne_top (ellP L) (not_const L) v z)]

/-- A meromorphic function with the periods of the lattice and without poles is constant, outside a
set without limit points. -/
lemma constant (h : Germ L g) (np : ∀ z, 0 ≤ meromorphicOrderAt g z) :
    ∃ k, ∀ᶠ y in codiscrete ℂ, g y = k := by
  have mg := meromorphicOn_univ.mpr h.mer
  let G := toMeromorphicNFOn g univ
  have eG (z : ℂ) : g =ᶠ[𝓝[≠] z] G := (mg.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).symm
  have aG (z : ℂ) : AnalyticAt ℂ G z := by
    rw [← (meromorphicNFOn_toMeromorphicNFOn g univ (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      ← meromorphicOrderAt_congr (eG z)]
    exact np z
  have gG : Germ L G := ⟨fun z => (aG z).meromorphicAt, fun w hw z => by
    filter_upwards [h.per w hw z, eG z, (shift_tendsto w z).eventually (eG (z+w))] with y h1 h2 h3
    rw [← h2, ← h3, h1]⟩
  obtain ⟨k, hk⟩ := noPoles (L := L) (f := G) ⟨fun z => .inl (aG z), fun z hz w hw =>
    gG.value hw hz (aG _)⟩ fun z => not_lt.mpr (aG z).meromorphicOrderAt_nonneg
  exact ⟨k, cod.mpr fun z => (eG z).mono fun y hy => hy.trans (hk y)⟩

/-- `ana.elliptic.field.proof`, Step 1. If `f` is even, then `f = R(℘)`. The function is multiplied
by powers of finitely many functions `℘ - v`, such that the product has neither zeros nor poles
outside the lattice. The numbers of zeros and poles are equal, so it has neither at `0` too. -/
theorem even (hf : Germ L f) (he : Even' f) :
    ∃ R : RatFunc ℂ, f =ᶠ[codiscrete ℂ] E L R := by
  classical
  by_cases nt : ∀ z, meromorphicOrderAt f z ≠ ⊤
  swap
  · -- `f = 0`
    push Not at nt
    obtain ⟨z, hz⟩ := nt
    refine ⟨0, cod.mpr fun y => ?_⟩
    have : meromorphicOrderAt f y = ⊤ := by
      by_contra k
      exact hf.mer.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := univ)
        isPreconnected_univ (mem_univ y) (mem_univ z) k hz
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp this] with x hx
    rw [hx, E, RatFunc.eval_zero]
  choose n hn using exponent hf he nt
  -- the finitely many values of `℘` at the zeros and poles of `f`
  have fin := cell_finite (order_sparse hf.mer nt) L 0
  let V : Finset ℂ := fin.toFinset.image ℘[L]
  have hV (z : ℂ) (hz : N f z ≠ 0) : ℘[L] z ∈ V := by
    refine Finset.mem_image.mpr ⟨rep L 0 z, fin.mem_toFinset.mpr ⟨order_support ?_, rep_mem z⟩, ?_⟩
    · have := N_shift hf (rep_sub (L := L) (a := 0) z)
      exact fun k => hz (this ▸ k)
    · have := L.weierstrassP_add_coe z ⟨_, rep_sub (a := 0) z⟩
      dsimp only at this
      rwa [add_sub_cancel] at this
  let F (v : ℂ) : ℂ → ℂ := (fun y => ℘[L] y - v) ^ (-n v)
  have mF (v z : ℂ) : MeromorphicAt (F v) z := ((sub_const (ellP L) v).mer z).zpow _
  let g := f * ∏ v ∈ V, F v
  have mP (z : ℂ) : MeromorphicAt (∏ v ∈ V, F v) z := MeromorphicAt.prod fun v _ => mF v z
  have mg : Meromorphic g := fun z => (hf.mer z).mul (mP z)
  have gv (y : ℂ) : g y = f y * ∏ v ∈ V, (℘[L] y - v) ^ (-n v) := by
    simp [g, F, Finset.prod_apply]
  have Gg : Germ L g := ⟨mg, fun w hw z => by
    filter_upwards [hf.per w hw z] with y hy
    have := L.weierstrassP_add_coe y ⟨w, hw⟩
    dsimp only at this
    rw [gv, gv, hy, this]⟩
  -- outside the lattice `g` has the order `0`
  have off (z : ℂ) (hz : z ∉ L.lattice) : meromorphicOrderAt g z = 0 := by
    have e1 : meromorphicOrderAt (∏ v ∈ V, F v) z =
        ((∑ v ∈ V, -n v * (M L v z : ℤ) : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_prod fun v _ => mF v z, WithTop.coe_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [meromorphicOrderAt_zpow ((sub_const (ellP L) v).mer z), order_M hz, WithTop.coe_mul]
    have zero (v : ℂ) (hv : ℘[L] z ≠ v) : M L v z = 0 := by
      by_contra k
      exact hv ((M_pos hz).mp (Nat.one_le_iff_ne_zero.mpr k))
    have e2 : ∑ v ∈ V, -n v * (M L v z : ℤ) = -N f z := by
      by_cases h0 : ℘[L] z ∈ V
      · rw [Finset.sum_eq_single_of_mem _ h0 fun v _ hv => by rw [zero v hv.symm]; simp,
          hn _ z hz rfl]
        ring
      · have : N f z = 0 := not_not.mp fun k => h0 (hV z k)
        rw [this, neg_zero]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [zero v fun k => h0 (k ▸ hv)]
        simp
    rw [meromorphicOrderAt_mul (hf.mer z) (mP z), e1, e2,
      ← WithTop.coe_untop₀_of_ne_top (nt z), ← WithTop.coe_add]
    simp [N]
  -- at the lattice points too, as there are as many zeros as poles
  have ntg (z : ℂ) : meromorphicOrderAt g z ≠ ⊤ := by
    refine mg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := univ)
      isPreconnected_univ (mem_univ (L.ω₁/2)) (mem_univ z) ?_
    rw [off _ L.ω₁_div_two_notMem_lattice]
    exact WithTop.zero_ne_top
  have at0 : N g 0 = 0 := by
    have s := sum_orders Gg ntg 0
    have one (φ : ℂ → ℕ) (hφ : ∀ z ∉ L.lattice, φ z = 0) : ∑ᶠ z ∈ cell L 0, φ z = φ 0 := by
      have h0 : (0:ℂ) ∈ cell L 0 := ⟨0, by simp, 0, by simp, by simp⟩
      rw [finsum_mem_eq_sum_of_inter_support_eq (t := {0}), Finset.sum_singleton]
      ext z
      simp only [mem_inter_iff, Function.mem_support, Finset.coe_singleton, mem_singleton_iff]
      refine and_congr_left fun k => ⟨fun hz => cell_unique hz h0 ?_, fun hz => hz ▸ h0⟩
      rw [sub_zero]
      by_contra nl
      exact k (hφ z nl)
    rw [one _ fun z hz => by simp [zeroOrder, off z hz],
      one _ fun z hz => by simp [poleOrder, off z hz]] at s
    rw [N, order_split, s, sub_self]
  have all (z : ℂ) : 0 ≤ meromorphicOrderAt g z := by
    by_cases hz : z ∈ L.lattice
    · have k : N g z = 0 := by rw [N_shift Gg (u := 0) (by simpa using hz), at0]
      rw [← WithTop.coe_untop₀_of_ne_top (ntg z)]
      exact_mod_cast k.ge
    · exact (off z hz).ge
  obtain ⟨k, hk⟩ := constant Gg all
  -- solve for `f`
  refine ⟨RatFunc.C k * ∏ v ∈ V, (RatFunc.X - RatFunc.C v) ^ n v, ?_⟩
  have pw := (eventually_all_finset V).mpr fun v _ =>
    E_zpow (L := L) (RatFunc.X - RatFunc.C v) (n v)
  have ne := (eventually_all_finset V).mpr fun v _ => value_ne L v
  filter_upwards [hk, pw, ne, E_prod (L := L) V fun v => (RatFunc.X - RatFunc.C v) ^ n v,
    E_mul (L := L) (RatFunc.C k) (∏ v ∈ V, (RatFunc.X - RatFunc.C v) ^ n v)] with y h1 h2 h3 h4 h5
  rw [h5, h4, Finset.prod_congr rfl h2, E, RatFunc.eval_C, RingHom.id_apply, ← h1, gv]
  simp only [E_linear]
  rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
  intro v hv
  rw [← zpow_add₀ (sub_ne_zero.mpr (h3 v hv)), neg_add_cancel, zpow_zero]

end Arche.Lessons.Elliptic.EvenFunctions
