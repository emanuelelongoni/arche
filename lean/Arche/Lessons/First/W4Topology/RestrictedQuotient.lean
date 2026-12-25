import Arche.Lessons.First.W4Topology.RecogniseQuotients
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A quotient map on a smaller set

Certifies `top.built.false-restricted-quotient.witness`. The circle is the subspace of the plane
given by `x² + y² = 1`, and the interval `[0,1]` is a subspace of the line. That the map of the
interval onto the circle is a quotient map is proved as in `top.built.eg-circle`.
-/

namespace Arche.Lessons.First.W4Topology.RestrictedQuotient

open Function Set Filter
open scoped _root_.Topology
open Quotients (IsQuot isQuot_of_open)

/-- The circle with radius `1` around the origin of the plane. -/
abbrev S1 : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-- `e(t) = (cos 2πt, sin 2πt)` on `[0,1]`. -/
noncomputable def e (t : I) : S1 :=
  ⟨(Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)), Real.cos_sq_add_sin_sq _⟩

lemma e_continuous : Continuous e := by
  unfold e
  fun_prop

/-- Every point of the circle is `e(t)` with `0 ≤ t < 1`. -/
lemma e_surjective_on (p : S1) : ∃ t : I, (t : ℝ) < 1 ∧ e t = p := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  change a ^ 2 + b ^ 2 = 1 at h
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, h, Real.sqrt_one]
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  have hc : Real.cos (Complex.arg ⟨a, b⟩) = a := by rw [Complex.cos_arg h0, hn, div_one]
  have hs : Real.sin (Complex.arg ⟨a, b⟩) = b := by rw [Complex.sin_arg, hn, div_one]
  set θ := Complex.arg ⟨a, b⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have ht : 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) =
      θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [Int.fract]
    field_simp
  refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Int.fract_lt_one _, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change Real.cos (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) = a
    rw [ht, Real.cos_sub_int_mul_two_pi, hc]
  · change Real.sin (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) = b
    rw [ht, Real.sin_sub_int_mul_two_pi, hs]

/-- Two different points of `[0,1]` with one value are the two ends. -/
lemma e_eq {s t : I} (h : e s = e t) :
    s = t ∨ ((s : ℝ) = 0 ∧ (t : ℝ) = 1) ∨ ((s : ℝ) = 1 ∧ (t : ℝ) = 0) := by
  have h' := congrArg Subtype.val h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (congrArg Prod.fst h') (congrArg Prod.snd h'))
  have hk' : (s : ℝ) - t = k := by
    have : 2 * Real.pi * ((s : ℝ) - t) = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  obtain ⟨s, hs0, hs1⟩ := s
  obtain ⟨t, ht0, ht1⟩ := t
  change s - t = k at hk'
  have h1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ k)
  have h2 : k ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · right; left
    push_cast at hk'
    exact ⟨by change s = 0; linarith, by change t = 1; linarith⟩
  · left
    push_cast at hk'
    exact Subtype.ext (by change s = t; linarith)
  · right; right
    push_cast at hk'
    exact ⟨by change s = 1; linarith, by change t = 0; linarith⟩

/-- `e` is a quotient map, by `top.built.recognise` (b) as in `top.built.eg-circle`. -/
lemma e_isQuot : IsQuot e :=
  ((RecogniseQuotients.recognise I S1 e e_continuous fun p =>
    let ⟨t, _, h⟩ := e_surjective_on p; ⟨t, h⟩).2 inferInstance inferInstance).1

/-- `A = [0,1)`. -/
def A : Set I := {t | (t : ℝ) < 1}

/-- `[0,1/2)`. -/
def H : Set I := {t | (t : ℝ) < 1 / 2}

/-- `V = e([0,1/2))`. -/
noncomputable def V : Set S1 := e '' H

lemma image_A : e '' A = univ :=
  eq_univ_of_forall fun p => let ⟨t, ht, h⟩ := e_surjective_on p; ⟨t, ht, h⟩

lemma injOn_A : InjOn e A := by
  intro s hs t ht h
  change (s : ℝ) < 1 at hs
  change (t : ℝ) < 1 at ht
  rcases e_eq h with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ht.ne
  · exact absurd h hs.ne

/-- The points `1 - 1/n`; the value for `n = 0` plays no role. -/
noncomputable def pt (n : ℕ) : I :=
  ⟨1 - (n : ℝ)⁻¹, sub_nonneg.2 (Nat.cast_inv_le_one n), sub_le_self _ (by positivity)⟩

lemma e_ends : e ⟨1, by norm_num, le_rfl⟩ = e ⟨0, le_rfl, by norm_num⟩ := by
  apply Subtype.ext
  simp [e]

/-- The points `e(1 - 1/n)` tend to `e(0)`. -/
lemma tendsto_pt : Tendsto (fun n => e (pt n)) atTop (𝓝 (e ⟨0, le_rfl, by norm_num⟩)) := by
  rw [← e_ends]
  refine (e_continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
  have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rwa [sub_zero] at this

/-- For `n ≥ 3` the point `e(1 - 1/n)` does not lie in `V`. -/
lemma pt_notMem {n : ℕ} (hn : 3 ≤ n) : e (pt n) ∉ V := by
  rintro ⟨s, hs, h⟩
  change (s : ℝ) < 1 / 2 at hs
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hn'
  have h0 : 0 < (n : ℝ)⁻¹ := by positivity
  rcases e_eq h with h | ⟨-, h⟩ | ⟨h, -⟩
  · have : (s : ℝ) = 1 - (n : ℝ)⁻¹ := congrArg Subtype.val h
    norm_num at h3 hs
    linarith
  · change 1 - (n : ℝ)⁻¹ = 1 at h
    linarith
  · linarith

lemma V_not_open : ¬ IsOpen V := by
  intro h
  have h0 : e ⟨0, le_rfl, by norm_num⟩ ∈ V := ⟨_, by change (0 : ℝ) < 1 / 2; norm_num, rfl⟩
  obtain ⟨n, hn, h3⟩ := ((tendsto_pt.eventually (h.mem_nhds h0)).and (eventually_ge_atTop 3)).exists
  exact pt_notMem h3 hn

/-- The inverse image of `V` in `A` is `[0,1/2)`. -/
lemma preimage_restrict : A.domRestrict e ⁻¹' V = {a : A | ((a : I) : ℝ) < 1 / 2} := by
  ext ⟨t, ht⟩
  constructor
  · rintro ⟨s, hs, h⟩
    change (s : ℝ) < 1 / 2 at hs
    have : s = t := injOn_A (show (s : ℝ) < 1 by linarith) ht h
    exact this ▸ hs
  · intro h
    exact ⟨t, h, rfl⟩

lemma preimage_restrict_open : IsOpen (A.domRestrict e ⁻¹' V) := by
  rw [preimage_restrict]
  exact isOpen_lt (by fun_prop) continuous_const

lemma restrict_not_isQuot : ¬ IsQuot (A.domRestrict e) := fun h =>
  V_not_open ((h.2 V).2 preimage_restrict_open)

/-- "Where the argument breaks": the inverse image of `V` in `[0,1]`. -/
lemma preimage_V : e ⁻¹' V = H ∪ {⟨1, by norm_num, le_rfl⟩} := by
  ext t
  constructor
  · rintro ⟨s, hs, h⟩
    rcases e_eq h with rfl | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl hs
    · exact Or.inr (Subtype.ext h)
    · change (s : ℝ) < 1 / 2 at hs
      linarith
  · rintro (h | rfl)
    · exact ⟨t, h, rfl⟩
    · exact ⟨_, by change (0 : ℝ) < 1 / 2; norm_num, e_ends.symm⟩

lemma preimage_V_not_open : ¬ IsOpen (e ⁻¹' V) := fun h => V_not_open ((e_isQuot.2 V).2 h)

/-- The inverse image is a neighbourhood of each of its points except `1`. -/
lemma preimage_V_nhds (t : I) (ht : t ∈ e ⁻¹' V) : e ⁻¹' V ∈ 𝓝 t ↔ (t : ℝ) ≠ 1 := by
  have good : ∀ s ∈ e ⁻¹' V, (s : ℝ) ≠ 1 → e ⁻¹' V ∈ 𝓝 s := by
    intro s hs h1
    rw [preimage_V] at hs ⊢
    have hH : IsOpen H := isOpen_lt continuous_subtypeVal continuous_const
    rcases hs with hs | rfl
    · exact mem_of_superset (hH.mem_nhds hs) subset_union_left
    · exact absurd rfl h1
  refine ⟨fun h h1 => preimage_V_not_open (isOpen_iff_mem_nhds.2 fun s hs => ?_), good t ht⟩
  by_cases hs1 : (s : ℝ) = 1
  · rwa [show s = t from Subtype.ext (hs1.trans h1.symm)]
  · exact good s hs hs1

/-- "What is true": an open quotient map restricted to an open set, onto its image. -/
lemma restrict_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : IsQuot q) (ho : IsOpenMap q) {B : Set X} (hB : IsOpen B) :
    IsOpenMap (B.imageFactorization q) ∧ IsQuot (B.imageFactorization q) := by
  have h : IsOpenMap (B.imageFactorization q) := by
    intro U hU
    have h1 : IsOpen (q '' (Subtype.val '' U)) := ho _ (hB.isOpenMap_subtypeVal U hU)
    have h2 : B.imageFactorization q '' U = Subtype.val ⁻¹' (q '' (Subtype.val '' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
        exact ⟨x, hx, Subtype.ext h⟩
    rw [h2]
    exact h1.preimage continuous_subtypeVal
  have hc : Continuous (B.imageFactorization q) :=
    (hq.continuous.comp continuous_subtypeVal).subtype_mk _
  exact ⟨h, isQuot_of_open hc imageFactorization_surjective h⟩

/-- Certifies `top.built.false-restricted-quotient.witness`: the claim is false, the facts about
`e`, `A` and `V`, the place where the argument breaks, and the remark under "What is true". -/
theorem false_restricted_quotient :
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y), IsQuot q →
      ∀ B : Set X, q '' B = univ → IsQuot (B.domRestrict q)) ∧
    (IsQuot e ∧ e '' A = univ ∧ InjOn e A ∧
      A.domRestrict e ⁻¹' V = {a : A | ((a : I) : ℝ) < 1 / 2} ∧ IsOpen (A.domRestrict e ⁻¹' V) ∧
      ¬ IsOpen V ∧ ¬ IsQuot (A.domRestrict e)) ∧
    (e ⁻¹' V = H ∪ {⟨1, by norm_num, le_rfl⟩} ∧ ¬ IsOpen (e ⁻¹' V) ∧
      ∀ t ∈ e ⁻¹' V, (e ⁻¹' V ∈ 𝓝 t ↔ (t : ℝ) ≠ 1)) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y), IsQuot q →
      IsOpenMap q → ∀ B : Set X, IsOpen B →
        IsOpenMap (B.imageFactorization q) ∧ IsQuot (B.imageFactorization q)) :=
  ⟨fun h => restrict_not_isQuot (h I S1 e e_isQuot A image_A),
    ⟨e_isQuot, image_A, injOn_A, preimage_restrict, preimage_restrict_open, V_not_open,
      restrict_not_isQuot⟩,
    ⟨preimage_V, preimage_V_not_open, preimage_V_nhds⟩,
    fun _ _ _ _ _ hq ho _ hB => restrict_open hq ho hB⟩

end Arche.Lessons.First.W4Topology.RestrictedQuotient
