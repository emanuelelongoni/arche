import Mathlib
import Arche.Lessons.Elliptic.ResidueSum

/-!
Parts (a) and (c) of `ana.elliptic.liouville`: an elliptic function without poles is constant, and
one that is not constant takes every value as often as its order says. For (c) the residues of
`f'/(f-c)` are added.
-/

open Filter Set Topology Complex
noncomputable section
namespace Arche.Lessons.Elliptic.CountValues
open GoodCorner LocalResidue ResidueSum

variable {L : PeriodPair} {f g : ℂ → ℂ} {a c z w : ℂ}

/-- `ana.elliptic.liouville` (a), Step 1. The values are those on the closure of one parallelogram,
so the function is bounded, and `ana.complex.liouville` applies. -/
theorem noPoles (h : IsElliptic L f) (np : ∀ z, ¬ meromorphicOrderAt f z < 0) :
    ∃ k, ∀ z, f z = k := by
  have an (z : ℂ) : AnalyticAt ℂ f z := (h.holo z).resolve_right fun k => np z k.2
  have ct : Continuous f := continuous_iff_continuousAt.mpr fun z => (an z).continuousAt
  obtain ⟨M, hM⟩ := (closed_compact 0 L.ω₁ L.ω₂).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨f 0, fun z => Differentiable.apply_eq_apply_of_bounded
    (fun z => (an z).differentiableAt) ?_ z 0⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := h.periodic z (an z) _ (rep_sub (a := 0) z)
  rw [add_sub_cancel] at this
  rw [← this]
  exact hM _ (cell_closed (rep_mem z))

/-- `f - c` is elliptic too. -/
lemma sub_const (h : IsElliptic L f) (c : ℂ) : IsElliptic L (fun z => f z - c) := by
  have back (z : ℂ) (k : AnalyticAt ℂ (fun z => f z - c) z) : AnalyticAt ℂ f z :=
    (k.add (analyticAt_const (v := c))).congr (.of_forall fun y => by simp)
  refine ⟨fun z => ?_, fun z hz w hw => by rw [h.periodic z (back z hz) w hw]⟩
  rcases h.holo z with k | ⟨m, k⟩
  · exact .inl (k.sub analyticAt_const)
  · refine .inr ⟨m.sub (.const c z), ?_⟩
    have := meromorphicOrderAt_add_eq_left_of_lt (f₁ := f) (f₂ := fun _ => -c) (.const (-c) z)
      (k.trans_le (analyticAt_const (v := -c)).meromorphicOrderAt_nonneg)
    simpa [sub_eq_add_neg] using! this.symm ▸ k

/-- The poles of `f - c` are those of `f`, with the same orders. -/
lemma pole_sub (h : IsElliptic L f) (c z : ℂ) :
    poleOrder (fun z => f z - c) z = poleOrder f z := by
  rcases h.holo z with k | ⟨m, k⟩
  · have z1 : poleOrder f z = 0 := Nat.eq_zero_of_not_pos fun p =>
      absurd k.meromorphicOrderAt_nonneg (not_le.mpr (poleOrder_pos.mp p))
    have z2 : poleOrder (fun z => f z - c) z = 0 := Nat.eq_zero_of_not_pos fun p =>
      absurd (k.sub analyticAt_const).meromorphicOrderAt_nonneg (not_le.mpr (poleOrder_pos.mp p))
    rw [z1, z2]
  · have := meromorphicOrderAt_add_eq_left_of_lt (f₁ := f) (f₂ := fun _ => -c) (.const (-c) z)
      (k.trans_le (analyticAt_const (v := -c)).meromorphicOrderAt_nonneg)
    rw [poleOrder, poleOrder, ← this]
    simp only [sub_eq_add_neg]
    rfl

/-- If `f` is not constant, then `f - c` vanishes near no point. -/
lemma order_ne_top (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (c z : ℂ) :
    meromorphicOrderAt (fun z => f z - c) z ≠ ⊤ := by
  intro top
  have hs := sub_const h c
  have all (y : ℂ) : meromorphicOrderAt (fun z => f z - c) y = ⊤ := by
    by_contra k
    exact hs.mer.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := univ)
      isPreconnected_univ (mem_univ y) (mem_univ z) k top
  refine nc (noPoles h fun y k => ?_)
  have p := poleOrder_pos.mpr k
  rw [← pole_sub h c, poleOrder_pos, all y] at p
  exact not_top_lt p

/-- The order of a zero; it is `0` if there is no zero. -/
def zeroOrder (f : ℂ → ℂ) (z : ℂ) : ℕ := (meromorphicOrderAt f z).untop₀.toNat

/-- Every integer `n` is its positive part minus its negative part. -/
lemma order_split (f : ℂ → ℂ) (z : ℂ) :
    (meromorphicOrderAt f z).untop₀ = zeroOrder f z - poleOrder f z := by
  unfold zeroOrder poleOrder
  omega

/-- `g'/g` is meromorphic and has the periods of `g`. -/
lemma logGerm (h : Germ L g) : Germ L (fun z => deriv g z / g z) := by
  refine ⟨fun z => (h.mer z).deriv.div (h.mer z), fun w hw z => ?_⟩
  have e := (eventually_nhdsWithin_iff.mp (h.per w hw z)).eventually_nhds.filter_mono
    (nhdsWithin_le_nhds (s := {z}ᶜ))
  filter_upwards [e, self_mem_nhdsWithin] with y hy (hn : y ≠ z)
  have loc : (fun x => g (x+w)) =ᶠ[𝓝 y] g := by
    filter_upwards [hy, isOpen_ne.mem_nhds hn] with x hx hxn
    exact hx hxn
  have d := loc.deriv_eq
  rw [deriv_comp_add_const] at d
  rw [d, loc.eq_of_nhds]

lemma order_sparse (h : Meromorphic g) (nt : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    Sparse {z | ¬ (AnalyticAt ℂ g z ∧ g z ≠ 0)} := fun z => by
  filter_upwards [(h z).eventually_analyticAt,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h z)).mp (nt z)] with w h1 h2 k
  exact k ⟨h1, h2⟩

lemma order_support : Function.support (fun z => (meromorphicOrderAt g z).untop₀) ⊆
    {z | ¬ (AnalyticAt ℂ g z ∧ g z ≠ 0)} := by
  rintro z hz ⟨an, ne⟩
  apply hz
  have : meromorphicOrderAt g z = 0 := by
    rw [an.meromorphicOrderAt_eq, an.analyticOrderAt_eq_zero.mpr ne]
    rfl
  simp [this]

/-- Step 3: the residues of `g'/g` are the orders, so their sum over `P_a` is `0`. -/
lemma sum_orders (h : Germ L g) (nt : ∀ z, meromorphicOrderAt g z ≠ ⊤) (a : ℂ) :
    ∑ᶠ z ∈ cell L a, zeroOrder g z = ∑ᶠ z ∈ cell L a, poleOrder g z := by
  have R (z : ℂ) : res (fun z => deriv g z / g z) z = ((meromorphicOrderAt g z).untop₀ : ℤ) :=
    res_log (h.mer z) (WithTop.coe_untop₀_of_ne_top (nt z)).symm
  have fin : ({z | ¬ (AnalyticAt ℂ g z ∧ g z ≠ 0)} ∩ cell L a).Finite :=
    cell_finite (order_sparse h.mer nt) L a
  have off (z : ℂ) (hz : zeroOrder g z ≠ 0 ∨ poleOrder g z ≠ 0) :
      z ∈ {z | ¬ (AnalyticAt ℂ g z ∧ g z ≠ 0)} := by
    refine order_support fun k => ?_
    simp only [zeroOrder, poleOrder] at hz k
    rw [k] at hz
    simp at hz
  have T {M : Type} [AddCommMonoid M] (φ : ℂ → M)
      (hφ : ∀ z, φ z ≠ 0 → zeroOrder g z ≠ 0 ∨ poleOrder g z ≠ 0) :
      ∑ᶠ z ∈ cell L a, φ z = ∑ z ∈ fin.toFinset, φ z := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext z
    simp only [mem_inter_iff, fin.coe_toFinset, Function.mem_support]
    exact ⟨fun k => ⟨⟨off z (hφ z k.2), k.1⟩, k.2⟩, fun k => ⟨k.1.2, k.2⟩⟩
  have S := (logGerm h).sum_zero a
  simp only [R] at S
  rw [T _ fun z hz => ?_] at S
  · rw [T _ fun z hz => .inl hz, T _ fun z hz => .inr hz]
    have S' : ∑ z ∈ fin.toFinset, ((zeroOrder g z : ℤ) - poleOrder g z) = 0 := by
      simp only [← order_split]
      exact_mod_cast S
    rw [Finset.sum_sub_distrib, sub_eq_zero] at S'
    exact_mod_cast S'
  · by_contra k
    push Not at k
    apply hz
    rw [order_split, k.1, k.2]
    simp

/-- The points of `P_a` at which `f` takes the value `c`. -/
def values (L : PeriodPair) (f : ℂ → ℂ) (c a : ℂ) : Set ℂ :=
  {z | z ∈ cell L a ∧ AnalyticAt ℂ f z ∧ f z = c}

/-- At a point with the value `c` the function `f - c` has a zero, and elsewhere it has none. -/
lemma zeroOrder_value (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (c z : ℂ) :
    (zeroOrder (fun y => f y - c) z ≠ 0 ↔ AnalyticAt ℂ f z ∧ f z = c) ∧
    (AnalyticAt ℂ f z → zeroOrder (fun y => f y - c) z = analyticOrderNatAt (fun y => f y - c) z ∧
      analyticOrderAt (fun y => f y - c) z ≠ ⊤) := by
  have two (an : AnalyticAt ℂ f z) :
      zeroOrder (fun y => f y - c) z = analyticOrderNatAt (fun y => f y - c) z ∧
      analyticOrderAt (fun y => f y - c) z ≠ ⊤ := by
    have as : AnalyticAt ℂ (fun y => f y - c) z := an.sub analyticAt_const
    have nt := order_ne_top h nc c z
    rw [as.meromorphicOrderAt_eq] at nt
    have nt' : analyticOrderAt (fun y => f y - c) z ≠ ⊤ := by
      intro k
      simp [k] at nt
    refine ⟨?_, nt'⟩
    rw [zeroOrder, as.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt nt']
    simp
  refine ⟨?_, two⟩
  rcases h.holo z with an | ⟨m, k⟩
  · have as : AnalyticAt ℂ (fun y => f y - c) z := an.sub analyticAt_const
    rw [(two an).1, analyticOrderNatAt, Ne, ENat.toNat_eq_zero, or_iff_left (two an).2,
      as.analyticOrderAt_eq_zero]
    simp [an, sub_eq_zero]
  · have p := poleOrder_pos.mpr k
    rw [← pole_sub h c] at p
    have z0 : zeroOrder (fun y => f y - c) z = 0 := by
      unfold poleOrder at p
      unfold zeroOrder
      omega
    refine iff_of_false (fun k => k z0) fun q => ?_
    exact absurd q.1.meromorphicOrderAt_nonneg (not_le.mpr k)

lemma values_finite (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (c a : ℂ) :
    (values L f c a).Finite :=
  (cell_finite (order_sparse (sub_const h c).mer (order_ne_top h nc c)) L a).subset
    fun _ hz => ⟨fun k => k.2 (sub_eq_zero.mpr hz.2.2), hz.1⟩

/-- `ana.elliptic.liouville` (c). A function that is not constant takes every value `c` in `P_a` at
finitely many points, with finite orders `≥ 1`, and the sum of these orders is the order of `f`. -/
theorem count (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (c a : ℂ) :
    (values L f c a).Finite ∧
    (∀ z ∈ values L f c a, analyticOrderAt (fun y => f y - c) z ≠ ⊤ ∧
      1 ≤ analyticOrderNatAt (fun y => f y - c) z) ∧
    ∑ᶠ z ∈ values L f c a, analyticOrderNatAt (fun y => f y - c) z = order L f a := by
  refine ⟨values_finite h nc c a, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := zeroOrder_value h nc c z
    refine ⟨(h2 hz.2.1).2, ?_⟩
    rw [← (h2 hz.2.1).1]
    exact Nat.one_le_iff_ne_zero.mpr (h1.mpr hz.2)
  rw [order_cell]
  simp only [← pole_sub h c]
  rw [← sum_orders (sub_const h c).germ (order_ne_top h nc c) a]
  rw [finsum_mem_congr rfl fun z (hz : z ∈ values L f c a) =>
    ((zeroOrder_value h nc c z).2 hz.2.1).1.symm]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext z
  simp only [values, mem_inter_iff, mem_ofPred_eq, Function.mem_support, and_assoc]
  refine and_congr_right fun _ => ⟨fun k => k.2.2, fun k => ?_⟩
  obtain ⟨h1, h2⟩ := (zeroOrder_value h nc c z).1.mp k
  exact ⟨h1, h2, k⟩

end Arche.Lessons.Elliptic.CountValues
