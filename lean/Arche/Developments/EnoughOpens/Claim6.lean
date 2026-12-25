import Arche.Developments.EnoughOpens.Claim2
import Arche.Developments.EnoughOpens.Claim3
import Arche.Developments.EnoughOpens.Claim5
import Arche.Lessons.First.W4Topology.CountableComplements
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

open Set Topology Polynomial

namespace Arche.Developments.EnoughOpens.Claim6

/-!
Certificate for the claim `m6` of `dev.top.separation.compact.enough-opens`: the three problems. The
topology of the sets with a countable complement is `cocountable`, from the lessons.
-/

open Arche.Lessons.First.W4Topology.CountableComplements (cocountable converges_cocountable
  countable_compl real_uncountable)

/-! ### Is one limit enough? -/

/-- With a list of open sets around each point, unique limits imply Hausdorff. -/
theorem hausdorff_of_lists {X : Type*} [TopologicalSpace X]
    (h : ∀ (a : ℕ → X) (p q : X), ConvergesTo a p → ConvergesTo a q → p = q)
    (V : X → ℕ → Set X) (hV : ∀ p n, IsOpen (V p n) ∧ p ∈ V p n)
    (hsmall : ∀ p U, IsOpen U → p ∈ U → ∃ n, V p n ⊆ U) : IsHausdorff X := by
  intro x y ne
  by_contra k
  -- the smaller and smaller sets
  let W (p : X) (n : ℕ) : Set X := ⋂ i ∈ Finset.range (n + 1), V p i
  have hW (p : X) (n : ℕ) : IsOpen (W p n) ∧ p ∈ W p n :=
    ⟨(Finset.range (n + 1)).finite_toSet.isOpen_biInter fun i _ => (hV p i).1,
      mem_iInter₂.2 fun i _ => (hV p i).2⟩
  have hz (n : ℕ) : ∃ z, z ∈ W x n ∩ W y n := by
    by_contra hn
    exact k ⟨W x n, W y n, (hW x n).1, (hW y n).1, (hW x n).2, (hW y n).2,
      not_nonempty_iff_eq_empty.1 hn⟩
  choose z hz using hz
  have conv (p : X) (hp : ∀ n, z n ∈ W p n) : ConvergesTo z p := fun U hU hpU => by
    obtain ⟨m, hm⟩ := hsmall p U hU hpU
    exact ⟨m, fun n hn => hm (mem_iInter₂.1 (hp n) m (Finset.mem_range.2 (by omega)))⟩
  exact ne (h z x y (conv x fun n => (hz n).1) (conv y fun n => (hz n).2))

/-- Two sets with countable complements have a common point. -/
theorem cocountable_meet {U V : Set ℝ} (hU : IsOpen[cocountable] U) (hV : IsOpen[cocountable] V)
    (hu : U.Nonempty) (hv : V.Nonempty) : (U ∩ V).Nonempty := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  by_contra k
  have := (countable_compl hU hx).union (countable_compl hV hy)
  rw [← compl_inter, not_nonempty_iff_eq_empty.1 k, compl_empty] at this
  exact real_uncountable this

/-! ### What polynomials can see -/

/-- The set of all real zeros of `f`. -/
def zeros (f : ℝ[X]) : Set ℝ := {x | f.eval x = 0}

/-- The sets of zeros are the finite sets and the whole line. -/
theorem zeros_iff (S : Set ℝ) : (∃ f : ℝ[X], S = zeros f) ↔ S.Finite ∨ S = univ := by
  constructor
  · rintro ⟨f, rfl⟩
    by_cases h : f = 0
    · exact .inr (eq_univ_of_forall fun x => by simp [zeros, h])
    · exact .inl (f.finite_setOfPred_isRoot h)
  · rintro (h | rfl)
    · refine ⟨∏ a ∈ h.toFinset, (X - C a), ext fun x => ?_⟩
      simp [zeros, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    · exact ⟨0, by simp [zeros]⟩

/-- The open sets are the complements of the sets of zeros. -/
@[instance_reducible]
def polyTop : TopologicalSpace ℝ where
  IsOpen U := ∃ f : ℝ[X], Uᶜ = zeros f
  isOpen_univ := ⟨1, by simp [zeros]⟩
  isOpen_inter U V := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f * g, by rw [compl_inter, hf, hg]; ext x; simp [zeros]⟩
  isOpen_sUnion F hF := by
    rw [zeros_iff]
    by_cases h : ∃ U ∈ F, Uᶜ.Finite
    · obtain ⟨U, hU, hf⟩ := h
      exact .inl (hf.subset (compl_subset_compl.2 (subset_sUnion_of_mem hU)))
    · refine .inr (compl_univ_iff.2 (sUnion_eq_empty.2 fun U hU => ?_))
      exact compl_univ_iff.1 (((zeros_iff _).1 (hF U hU)).resolve_left fun k => h ⟨U, hU, k⟩)

theorem poly_open (U : Set ℝ) : IsOpen[polyTop] U ↔ Uᶜ.Finite ∨ U = ∅ := by
  rw [← compl_univ_iff]
  exact zeros_iff Uᶜ

theorem poly_isT1 : @IsT1 ℝ polyTop := fun x y ne =>
  ⟨⟨{y}ᶜ, (poly_open _).2 (.inl (by simp)), ne, fun k => k rfl⟩,
    ⟨{x}ᶜ, (poly_open _).2 (.inl (by simp)), ne.symm, fun k => k rfl⟩⟩

theorem poly_meet {U V : Set ℝ} (hU : IsOpen[polyTop] U) (hV : IsOpen[polyTop] V)
    (hu : U.Nonempty) (hv : V.Nonempty) : (U ∩ V).Nonempty := by
  by_contra k
  have := (((poly_open U).1 hU).resolve_right hu.ne_empty).union
    (((poly_open V).1 hV).resolve_right hv.ne_empty)
  rw [← compl_inter, not_nonempty_iff_eq_empty.1 k, compl_empty] at this
  exact infinite_univ this

/-- The points that a polynomial sends to `c` are the zeros of `f - c`; in general, the points that
`f` sends into the zeros of `g` are the zeros of `g ∘ f`. -/
theorem poly_continuous (f : ℝ[X]) : Continuous[polyTop, polyTop] fun x => f.eval x := by
  refine (@continuous_def _ _ polyTop polyTop _).2 fun U ⟨g, hg⟩ => ⟨g.comp f, ?_⟩
  rw [← preimage_compl, hg]
  ext x
  simp [zeros]

/-! ### A gift of compactness -/

/-- The inverse of a continuous bijection from a compact space to a Hausdorff space is
continuous. -/
theorem inverse_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCompactSet (univ : Set X)) (hY : IsHausdorff Y) {f : X → Y} (hf : Continuous f)
    {g : Y → X} (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : Continuous g := by
  refine continuous_iff_isClosed.2 fun F hF => ?_
  have : g ⁻¹' F = f '' F := ext fun y =>
    ⟨fun h => ⟨g y, h, hfg y⟩, by
      rintro ⟨x, hx, rfl⟩
      change g (f x) ∈ F
      rwa [hgf]⟩
  rw [this]
  exact Claim4.compact_closed hY (isCompactSet_iff.2
    ((isCompactSet_iff.1 (Claim5.closed_compact hX hF)).image hf))

/-- The unit circle in the plane. -/
abbrev UnitCircle : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- Once round the circle. -/
noncomputable def wind (t : Ico (0 : ℝ) 1) : UnitCircle :=
  ⟨(Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)), Real.cos_sq_add_sin_sq _⟩

theorem wind_continuous : Continuous wind := by
  unfold wind
  fun_prop

theorem wind_injective : Function.Injective wind := by
  intro s t h
  have h1 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) :=
    congrArg (fun p : UnitCircle => p.1.1) h
  have h2 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) :=
    congrArg (fun p : UnitCircle => p.1.2) h
  have h3 : Real.cos (2 * Real.pi * s - 2 * Real.pi * t) = 1 := by
    rw [Real.cos_sub, h1, h2, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h3
  have h4 : (n : ℝ) = s - t := by
    have := Real.two_pi_pos.ne'
    apply mul_right_cancel₀ this
    linarith
  have hs := s.2
  have ht := t.2
  have h5 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h6 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have h7 : n = 0 := by
    have a : n < 1 := by exact_mod_cast h5
    have b : -1 < n := by exact_mod_cast h6
    omega
  rw [h7, Int.cast_zero] at h4
  exact Subtype.ext (by linarith)

theorem wind_surjective : Function.Surjective wind := by
  rintro ⟨⟨a, b⟩, h⟩
  change a ^ 2 + b ^ 2 = 1 at h
  let z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(a ^ 2 + b ^ 2) = 1
    rw [h, Real.sqrt_one]
  have hz : z ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact zero_ne_one hn
  have hc : Real.cos z.arg = a := by rw [Complex.cos_arg hz, hn, div_one]
  have hs : Real.sin z.arg = b := by rw [Complex.sin_arg, hn, div_one]
  have e : 2 * Real.pi * Int.fract (z.arg / (2 * Real.pi)) =
      z.arg - ⌊z.arg / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm (2 * Real.pi)]
  refine ⟨⟨Int.fract (z.arg / (2 * Real.pi)), Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · change Real.cos (2 * Real.pi * Int.fract (z.arg / (2 * Real.pi))) = a
    rw [e, Real.cos_sub_int_mul_two_pi, hc]
  · change Real.sin (2 * Real.pi * Int.fract (z.arg / (2 * Real.pi))) = b
    rw [e, Real.sin_sub_int_mul_two_pi, hs]

/-- The numbers `1 - 1/n`. Lean counts from 0, so the term with the index `n` is `1 - 1/(n+1)`. -/
noncomputable def late (n : ℕ) : Ico (0 : ℝ) 1 :=
  ⟨1 - 1 / ((n : ℝ) + 1), by
    have h : (0 : ℝ) < n + 1 := by positivity
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one h).2 (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨by linarith, by linarith [one_div_pos.2 h]⟩⟩

/-- The start of the interval. -/
def start : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

theorem wind_late : ConvergesTo (fun n => wind (late n)) (wind start) := by
  rw [convergesTo_iff, tendsto_subtype_rng]
  have h : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * (1 - 1 / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (2 * Real.pi * (1 - 0))) :=
    (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).const_mul _
  have e : ((wind start : UnitCircle) : ℝ × ℝ) =
      (Real.cos (2 * Real.pi * (1 - 0)), Real.sin (2 * Real.pi * (1 - 0))) := by
    simp [wind, start]
  rw [e]
  exact ((Real.continuous_cos.tendsto _).comp h).prodMk_nhds
    ((Real.continuous_sin.tendsto _).comp h)

theorem late_not : ¬ ConvergesTo late start := by
  intro h
  obtain ⟨N, hN⟩ := h {t | (t : ℝ) < 1 / 2} (isOpen_lt continuous_subtypeVal continuous_const)
    (by change (0 : ℝ) < 1 / 2; norm_num)
  have h1 : (1 : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1) < 1 / 2 := hN (N + 1) (Nat.le_succ N)
  have h2 : 1 / (((N + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by push_cast; linarith [N.cast_nonneg (α := ℝ)])
  linarith

theorem inverse_not_continuous {g : UnitCircle → Ico (0 : ℝ) 1} (hg : ∀ t, g (wind t) = t) :
    ¬ Continuous g := fun h => late_not <| by
  have := (h.tendsto (wind start)).comp (convergesTo_iff.1 wind_late)
  rw [hg] at this
  refine convergesTo_iff.2 (this.congr fun n => hg _)

/-- The claim `m6`. -/
theorem certificate :
    -- (1) one limit, and a list of open sets around each point
    ((∀ (X : Type*) [TopologicalSpace X],
        (∀ (a : ℕ → X) (p q : X), ConvergesTo a p → ConvergesTo a q → p = q) →
        (∀ p : X, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ p ∈ V n) ∧
          ∀ U, IsOpen U → p ∈ U → ∃ n, V n ⊆ U) → IsHausdorff X) ∧
      -- without the lists this fails: the sets with a countable complement
      (∃ t : TopologicalSpace ℝ, (∀ U, IsOpen[t] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
        (∀ (a : ℕ → ℝ) (p : ℝ), @ConvergesTo ℝ t a p → ∃ N, ∀ n ≥ N, a n = p) ∧
        (∀ (a : ℕ → ℝ) (p q : ℝ), @ConvergesTo ℝ t a p → @ConvergesTo ℝ t a q → p = q) ∧
        (∀ U V, IsOpen[t] U → IsOpen[t] V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty) ∧
        ¬ @IsHausdorff ℝ t)) ∧
    -- (2) the sets of zeros of polynomials
    ((∀ S : Set ℝ, (∃ f : ℝ[X], S = {x | f.eval x = 0}) ↔ S.Finite ∨ S = univ) ∧
      ∃ t : TopologicalSpace ℝ, (∀ U, IsOpen[t] U ↔ ∃ f : ℝ[X], Uᶜ = {x | f.eval x = 0}) ∧
        @IsT1 ℝ t ∧ ¬ @IsHausdorff ℝ t ∧
        (∀ U V, IsOpen[t] U → IsOpen[t] V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty) ∧
        ∀ f : ℝ[X], Continuous[t, t] fun x => f.eval x) ∧
    -- (3) a continuous bijection from a compact space to a Hausdorff space
    ((∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y], IsCompactSet (univ : Set X) →
        IsHausdorff Y → ∀ f : X → Y, Continuous f → Function.Bijective f →
        ∃ g : Y → X, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ Continuous g) ∧
      -- once round the circle
      (∀ t, (wind t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      Continuous wind ∧ Function.Bijective wind ∧
      (∀ g : UnitCircle → Ico (0 : ℝ) 1, (∀ t, g (wind t) = t) → ¬ Continuous g) ∧
      (∀ n : ℕ, (late n : ℝ) = 1 - 1 / ((n : ℝ) + 1)) ∧ (start : ℝ) = 0 ∧
      (wind start : ℝ × ℝ) = (1, 0) ∧
      ConvergesTo (fun n => wind (late n)) (wind start) ∧ ¬ ConvergesTo late start ∧
      IsHausdorff UnitCircle ∧ ¬ IsCompactSet {t : ℝ | 0 ≤ t ∧ t < 1} ∧
      ¬ IsCompactSet (univ : Set (Ico (0 : ℝ) 1))) := by
  refine ⟨⟨fun X _ h hl => ?_, cocountable, fun U => Iff.rfl,
      fun a p h => (converges_cocountable a p).1 h, fun a p q hp hq => ?_,
      fun U V => cocountable_meet, fun h => ?_⟩,
    ⟨zeros_iff, polyTop, fun U => Iff.rfl, poly_isT1, fun h => ?_, fun U V => poly_meet,
      poly_continuous⟩,
    ⟨fun X Y _ _ hX hY f hf hb => ?_, fun t => rfl, wind_continuous,
      ⟨wind_injective, wind_surjective⟩, fun g => inverse_not_continuous, fun n => rfl, rfl,
      by simp [wind, start], wind_late, late_not, Claim2.metric_isHausdorff _, fun h => ?_,
      fun h => ?_⟩⟩
  · choose V hV hs using hl
    exact hausdorff_of_lists h V hV hs
  · obtain ⟨N, hN⟩ := (converges_cocountable a p).1 hp
    obtain ⟨M, hM⟩ := (converges_cocountable a q).1 hq
    exact (hN _ (le_max_left N M)).symm.trans (hM _ (le_max_right N M))
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := h 0 1 zero_ne_one
    exact (cocountable_meet hU hV ⟨0, hx⟩ ⟨1, hy⟩).ne_empty hd
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := h 0 1 zero_ne_one
    exact (poly_meet hU hV ⟨0, hx⟩ ⟨1, hy⟩).ne_empty hd
  · obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 hb
    exact ⟨g, hg, hg', inverse_continuous hX hY hf hg hg'⟩
  · have hc := (isCompactSet_iff.1 h).isClosed.closure_eq
    change closure (Ico (0 : ℝ) 1) = Ico 0 1 at hc
    rw [closure_Ico zero_ne_one] at hc
    exact lt_irrefl _ (hc ▸ right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Ico (0 : ℝ) 1).2
  · obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 ⟨wind_injective, wind_surjective⟩
    exact inverse_not_continuous hg
      (inverse_continuous h (Claim2.metric_isHausdorff _) wind_continuous hg hg')

end Arche.Developments.EnoughOpens.Claim6
