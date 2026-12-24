import Arche.Lessons.RealClosed.Orders
import Arche.Lessons.RealClosed.Closed
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The orders of the field `ℝ(X)` that belong to the places

Step 1 of x.logic.real.orders-of-functions.solution. -/

open Polynomial Filter Topology
namespace Arche.Lessons.RealClosed.PlacesOfFunctions
open Shared

/-- The places `∞`, `-∞`, `a⁺` and `a⁻`. -/
inductive Place
  | top | bot
  | right (a : ℝ) | left (a : ℝ)

namespace Place

/-- "For all large `x`", "for all `x` near `-∞`", "for all `x > a` near `a`", "for all `x < a` near
`a`". -/
def filter : Place → Filter ℝ
  | top => atTop
  | bot => atBot
  | right a => 𝓝[>] a
  | left a => 𝓝[<] a

/-- The set `{c : c < X}` for the order that belongs to the place. -/
def set : Place → Set ℝ
  | top => Set.univ
  | bot => ∅
  | right a => Set.Iic a
  | left a => Set.Iio a

instance (s : Place) : s.filter.NeBot := by
  cases s <;> · simp only [filter]; infer_instance

lemma set_injective : Function.Injective set := by
  rintro (_ | _ | a | a) (_ | _ | b | b) h <;> simp only [set] at h
  · rfl
  · exact absurd h Set.empty_ne_univ.symm
  · exact absurd (h ▸ Set.mem_univ (b + 1)) (by simp)
  · exact absurd (h ▸ Set.mem_univ b) (by simp)
  · exact absurd h Set.empty_ne_univ
  · rfl
  · exact absurd (h ▸ Set.self_mem_Iic) (Set.notMem_empty b)
  · exact absurd h.symm (Set.nonempty_Iio (a := b)).ne_empty
  · exact absurd (h ▸ Set.mem_univ (a + 1)) (by simp)
  · exact absurd (h ▸ Set.self_mem_Iic) (Set.notMem_empty a)
  · rw [Set.Iic_injective h]
  · exact absurd (h ▸ (Set.self_mem_Iic : a ∈ Set.Iic a)) (fun h' => by
      have h1 : (a + b) / 2 ∈ Set.Iio b := by simp only [Set.mem_Iio] at h' ⊢; linarith
      rw [← h] at h1; simp only [Set.mem_Iic, Set.mem_Iio] at h1 h'; linarith)
  · exact absurd (h ▸ Set.mem_univ a) (by simp)
  · exact absurd h (Set.nonempty_Iio (a := a)).ne_empty
  · exact absurd (h.symm ▸ (Set.self_mem_Iic : b ∈ Set.Iic b)) (fun h' => by
      have h1 : (a + b) / 2 ∈ Set.Iio a := by simp only [Set.mem_Iio] at h' ⊢; linarith
      rw [h] at h1; simp only [Set.mem_Iic, Set.mem_Iio] at h1 h'; linarith)
  · rw [Set.Iio_injective h]

/-- `x - c` is positive near the place exactly for `c` in the set. -/
lemma eventually_lt_iff (s : Place) (c : ℝ) : (∀ᶠ x in s.filter, c < x) ↔ c ∈ s.set := by
  rcases s with _ | _ | a | a <;> simp only [filter, set]
  · simpa using eventually_gt_atTop c
  · refine iff_of_false (fun h => ?_) (Set.notMem_empty c)
    obtain ⟨x, h1, h2⟩ := (h.and (eventually_le_atBot c)).exists
    exact absurd h1 (not_lt.2 h2)
  · refine ⟨fun h => ?_, fun h => eventually_nhdsWithin_of_forall fun x hx => lt_of_le_of_lt h hx⟩
    by_contra hc
    simp only [Set.mem_Iic, not_le] at hc
    obtain ⟨x, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT hc)).exists
    exact lt_asymm h1 h2.2
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
      exact lt_trans h1 h2
    · filter_upwards [Ioo_mem_nhdsLT h] with x hx using hx.1

/-- There are arbitrarily small intervals that belong to the place. -/
lemma exists_interval (s : Place) {S : Set ℝ} (hS : S ∈ s.filter) :
    ∃ U ∈ s.filter, U ⊆ S ∧ U.OrdConnected := by
  rcases s with _ | _ | a | a <;> simp only [filter] at hS ⊢
  · obtain ⟨b, hb⟩ := mem_atTop_sets.1 hS
    exact ⟨Set.Ici b, Ici_mem_atTop b, hb, Set.ordConnected_Ici⟩
  · obtain ⟨b, hb⟩ := mem_atBot_sets.1 hS
    exact ⟨Set.Iic b, Iic_mem_atBot b, hb, Set.ordConnected_Iic⟩
  · obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
    exact ⟨_, Ioo_mem_nhdsGT hu, h, Set.ordConnected_Ioo⟩
  · obtain ⟨u, hu, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hS
    exact ⟨_, Ioo_mem_nhdsLT hu, h, Set.ordConnected_Ioo⟩

lemma filter_le_cofinite (s : Place) : s.filter ≤ cofinite := by
  rcases s with _ | _ | a | a <;> simp only [filter]
  · exact atTop_le_cofinite
  · exact atBot_le_cofinite
  · exact (nhdsWithin_mono a fun x hx => ne_of_gt hx).trans (nhdsNE_le_cofinite a)
  · exact (nhdsWithin_mono a fun x hx => ne_of_lt hx).trans (nhdsNE_le_cofinite a)

end Place

/-- The value of a rational function at `x`. -/
noncomputable def val (x : ℝ) (f : RatFunc ℝ) : ℝ := f.eval (RingHom.id ℝ) x

/-- The rule of the place `s`: `f(x) > 0` for all `x` near `s`. -/
def Positive (s : Place) (f : RatFunc ℝ) : Prop := ∀ᶠ x in s.filter, 0 < val x f

/-! ### Step 1: each rule defines an order -/

section StepOne
variable (s : Place)

/-- A polynomial has finitely many zeros. -/
lemma eventually_ne {p : ℝ[X]} (hp : p ≠ 0) : ∀ᶠ x in s.filter, p.eval x ≠ 0 :=
  s.filter_le_cofinite ((p.finite_setOfPred_isRoot hp).compl_mem_cofinite)

/-- So it is positive near the place, or negative near the place. -/
lemma eventually_pos_or_neg {p : ℝ[X]} (hp : p ≠ 0) :
    (∀ᶠ x in s.filter, 0 < p.eval x) ∨ ∀ᶠ x in s.filter, p.eval x < 0 := by
  obtain ⟨U, hU, h0, hc⟩ := s.exists_interval (eventually_ne s hp)
  obtain ⟨y, hy⟩ := s.filter.nonempty_of_mem hU
  have key : ∀ x ∈ U, SignType.sign (p.eval x) = SignType.sign (p.eval y) := fun x hx => by
    rcases le_total x y with h | h
    · exact Closed.sign_eq_of_no_root h fun c h1 h2 => h0 (hc.out hx hy ⟨h1, h2⟩)
    · exact (Closed.sign_eq_of_no_root h fun c h1 h2 => h0 (hc.out hy hx ⟨h1, h2⟩)).symm
  rcases (h0 hy).lt_or_gt with h | h
  · right
    filter_upwards [hU] with x hx
    exact sign_eq_neg_one_iff.1 ((key x hx).trans (sign_neg h))
  · left
    filter_upwards [hU] with x hx
    exact sign_eq_one_iff.1 ((key x hx).trans (sign_pos h))

lemma eventually_denom (f : RatFunc ℝ) :
    ∀ᶠ x in s.filter, f.denom.eval₂ (RingHom.id ℝ) x ≠ 0 := eventually_ne s f.denom_ne_zero

lemma val_add (f g : RatFunc ℝ) : ∀ᶠ x in s.filter, val x (f + g) = val x f + val x g := by
  filter_upwards [eventually_denom s f, eventually_denom s g] with x h1 h2
  exact RatFunc.eval_add _ _ h1 h2

lemma val_mul (f g : RatFunc ℝ) : ∀ᶠ x in s.filter, val x (f * g) = val x f * val x g := by
  filter_upwards [eventually_denom s f, eventually_denom s g] with x h1 h2
  exact RatFunc.eval_mul _ _ h1 h2

lemma val_C (x c : ℝ) : val x (RatFunc.C c) = c := by simp [val]

lemma val_neg (f : RatFunc ℝ) : ∀ᶠ x in s.filter, val x (-f) = -val x f := by
  filter_upwards [val_mul s (RatFunc.C (-1)) f] with x hx
  rwa [val_C, map_neg, map_one, neg_one_mul, neg_one_mul] at hx

lemma positive_or (f : RatFunc ℝ) (hf : f ≠ 0) : Positive s f ∨ Positive s (-f) := by
  have h : ∀ x, val x f = f.num.eval x / f.denom.eval x := fun x => rfl
  rcases eventually_pos_or_neg s (mul_ne_zero (RatFunc.num_ne_zero hf) f.denom_ne_zero) with h1 | h1
  · left
    filter_upwards [h1] with x hx
    rw [eval_mul] at hx
    rwa [h, div_pos_iff, ← mul_pos_iff]
  · right
    filter_upwards [h1, val_neg s f] with x hx hn
    rw [eval_mul] at hx
    rwa [hn, neg_pos, h, div_neg_iff, ← mul_neg_iff]

lemma not_positive_zero : ¬ Positive s 0 := fun h => by
  obtain ⟨x, hx⟩ := h.exists
  simp [val] at hx

lemma positive_add {f g : RatFunc ℝ} (hf : Positive s f) (hg : Positive s g) :
    Positive s (f + g) := by
  filter_upwards [hf, hg, val_add s f g] with x h1 h2 h3 using h3 ▸ add_pos h1 h2

lemma positive_mul {f g : RatFunc ℝ} (hf : Positive s f) (hg : Positive s g) :
    Positive s (f * g) := by
  filter_upwards [hf, hg, val_mul s f g] with x h1 h2 h3 using h3 ▸ mul_pos h1 h2

lemma not_positive_neg {f : RatFunc ℝ} (hf : Positive s f) : ¬ Positive s (-f) := fun h =>
  not_positive_zero s (by simpa using positive_add s hf h)

lemma isCone : IsCone {f : RatFunc ℝ | f = 0 ∨ Positive s f} where
  add := by
    rintro f g (rfl | hf) (rfl | hg)
    · simp
    · simpa using Or.inr hg
    · simpa using Or.inr hf
    · exact .inr (positive_add s hf hg)
  mul := by
    rintro f g (rfl | hf) (rfl | hg)
    · simp
    · simp
    · simp
    · exact .inr (positive_mul s hf hg)
  sq f := by
    by_cases h0 : f = 0
    · exact .inl (by simp [h0])
    · right
      rcases positive_or s f h0 with h | h
      · simpa [sq] using positive_mul s h h
      · simpa [sq] using positive_mul s h h
  neg_one := by
    have h1 : Positive s 1 := by
      have : ∀ᶠ x in s.filter, val x (RatFunc.C 1) = 1 := .of_forall fun x => val_C x 1
      rw [map_one] at this
      filter_upwards [this] with x hx using hx ▸ one_pos
    rintro (h | h)
    · simp at h
    · exact not_positive_neg s h1 h

/-- The order `o` is the one of the place `s`: `f < g` if `g - f` is positive near `s`. -/
def Belongs (o : LinearOrder (RatFunc ℝ)) (s : Place) : Prop :=
  ∀ f g : RatFunc ℝ, o.lt f g ↔ Positive s (g - f)

lemma exists_order :
    ∃ o : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o.toPartialOrder ∧ Belongs o s := by
  obtain ⟨o, ho, hle⟩ := Orders.exists_order (isCone s) (fun f => by
    by_cases h0 : f = 0
    · exact .inl (.inl h0)
    · exact (positive_or s f h0).imp .inr .inr)
  refine ⟨o, ho, fun f g => ?_⟩
  refine Iff.trans (b := f ≤ g ∧ f ≠ g) lt_iff_le_and_ne ?_
  rw [hle]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h
  · refine fun h => ⟨.inr h, ?_⟩
    rintro rfl
    exact not_positive_zero s (by simpa using h)

end StepOne

end Arche.Lessons.RealClosed.PlacesOfFunctions
