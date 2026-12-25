import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Arche.Lessons.First.W2Sequences.Sections

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.sequences.sections.two-small-clocks`, the problem "A way
back from the derivative".
-/

open Function
open scoped ContDiff
open Arche.Lessons.First.W2Sequences.Sections (ShortExact IsSection sections)

/-- The real vector space of the functions `ℝ → ℝ` that can be differentiated as often as one
likes. -/
def S : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u}
  add_mem' hu hv := Set.mem_ofPred.2 ((Set.mem_ofPred.1 hu).add (Set.mem_ofPred.1 hv))
  zero_mem' := Set.mem_ofPred.2 contDiff_const
  smul_mem' c _ hu := Set.mem_ofPred.2 ((Set.mem_ofPred.1 hu).const_smul c)

theorem mem_S {u : ℝ → ℝ} : u ∈ S ↔ ContDiff ℝ ∞ u := by
  rw [← Submodule.mem_carrier', S, Set.mem_ofPred]

theorem diff (u : S) : Differentiable ℝ u.1 := (contDiff_infty_iff_deriv.1 (mem_S.1 u.2)).1

theorem cont (u : S) : Continuous u.1 := (diff u).continuous

theorem integrable (u : S) (a b : ℝ) : IntervalIntegrable u.1 MeasureTheory.volume a b :=
  (cont u).intervalIntegrable a b

/-- The derivative. -/
noncomputable def D : S →ₗ[ℝ] S where
  toFun u := ⟨deriv u.1, mem_S.2 (contDiff_infty_iff_deriv.1 (mem_S.1 u.2)).2⟩
  map_add' u v := Subtype.ext <| funext fun x => deriv_add (diff u x) (diff v x)
  map_smul' c u := Subtype.ext <| funext fun x => deriv_const_smul c (diff u x)

/-- The number `k` as a constant function. -/
def const : ℝ →ₗ[ℝ] S where
  toFun k := ⟨fun _ => k, mem_S.2 contDiff_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The function `x ↦ u(x + a)`. -/
def T (a : ℝ) : S →ₗ[ℝ] S where
  toFun u := ⟨fun x => u.1 (x + a), mem_S.2 ((mem_S.1 u.2).comp (contDiff_id.add contDiff_const))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem deriv_integral (u : S) (c : ℝ) : deriv (fun x => ∫ t in c..x, u.1 t) = u.1 :=
  funext fun x => (cont u).deriv_integral u.1 c x

/-- The integral from `c` to `x`, as a function of `x`. -/
noncomputable def J (c : ℝ) : S →ₗ[ℝ] S where
  toFun u := ⟨fun x => ∫ t in c..x, u.1 t, mem_S.2 <| contDiff_infty_iff_deriv.2
    ⟨fun x => ((cont u).integral_hasStrictDerivAt c x).hasDerivAt.differentiableAt, by
      rw [deriv_integral]; exact mem_S.1 u.2⟩⟩
  map_add' u v := Subtype.ext <| funext fun x =>
    intervalIntegral.integral_add (integrable u c x) (integrable v c x)
  map_smul' k u := Subtype.ext <| funext fun x =>
    intervalIntegral.integral_smul k u.1

theorem D_J (c : ℝ) (u : S) : D (J c u) = u := Subtype.ext (deriv_integral u c)

/-- A function whose derivative is `0` is constant. -/
theorem of_D_zero (u : S) (h : D u = 0) : u = const (u.1 0) :=
  Subtype.ext <| funext fun x =>
    is_const_of_deriv_eq_zero (diff u) (fun y => congrFun (congrArg Subtype.val h) y) x 0

theorem D_const (k : ℝ) : D (const k) = 0 := Subtype.ext <| funext fun x => deriv_const x k

/-- The sequence of the problem is exact. -/
theorem exact_sequence : ShortExact const D := by
  refine ⟨fun a b h => congrFun (congrArg Subtype.val h) 0,
    fun u => ⟨fun h => ⟨_, (of_D_zero u h).symm⟩, ?_⟩, fun u => ⟨J 0 u, D_J 0 u⟩⟩
  rintro ⟨k, rfl⟩
  exact D_const k

/-- The value of the derivative at `0`. -/
noncomputable def slope : S →ₗ[ℝ] ℝ where
  toFun u := deriv u.1 0
  map_add' u v := deriv_add (diff u 0) (diff v 0)
  map_smul' c u := deriv_const_smul c (diff u 0)

/-- The function `u(x) = x`. -/
def line : S := ⟨fun x => x, mem_S.2 contDiff_id⟩

theorem J_line (c x : ℝ) : (J c line).1 x = (x ^ 2 - c ^ 2) / 2 := integral_id

theorem J_sub (u : S) (x : ℝ) : (u - J 0 (D u)).1 x = u.1 0 := by
  have h : ∫ t in (0 : ℝ)..x, deriv u.1 t = u.1 x - u.1 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun y _ => diff u y) (integrable (D u) 0 x)
  change u.1 x - ∫ t in (0 : ℝ)..x, deriv u.1 t = u.1 0
  rw [h, sub_sub_cancel]

/-- No section respects the shifts: `s(1)` would have the derivative `1` and be the same after every
shift. -/
theorem no_invariant : ¬ ∃ s : S →ₗ[ℝ] S, (∀ u, D (s u) = u) ∧ ∀ a u, s (T a u) = T a (s u) := by
  rintro ⟨s, hs, ht⟩
  have flat : (s (const 1)).1 = fun _ => (s (const 1)).1 0 := funext fun x => by
    have h : s (const 1) = T x (s (const 1)) := ht x (const 1)
    have h0 := congrFun (congrArg Subtype.val h) 0
    change (s (const 1)).1 0 = (s (const 1)).1 (0 + x) at h0
    rw [h0, zero_add]
  have h1 : deriv (s (const 1)).1 0 = 1 := congrFun (congrArg Subtype.val (hs (const 1))) 0
  rw [flat, deriv_const] at h1
  exact zero_ne_one h1

/-- The claim `m5`. -/
theorem certificate :
    -- the maps are the derivative, the constant functions and the shifts; the sequence is exact, and
    -- the derivative respects the shifts
    ((∀ u : ℝ → ℝ, u ∈ S ↔ ContDiff ℝ ∞ u) ∧ (∀ u, (D u).1 = deriv u.1) ∧
      (∀ k x, (const k).1 x = k) ∧ (∀ a u x, (T a u).1 x = u.1 (x + a)) ∧ ShortExact const D ∧
      ∀ a u, D (T a u) = T a (D u)) ∧
    ∃ s : S →ₗ[ℝ] S,
      -- the integral from `0` is a section, and `u - s(Du)` is the constant `u(0)`
      (∀ u x, (s u).1 x = ∫ t in (0 : ℝ)..x, u.1 t) ∧ (∀ u, D (s u) = u) ∧
      (∀ u, u - s (D u) = const (u.1 0)) ∧
      -- all sections are `u ↦ s(u) + h(u)` with a linear `h`; the integral from `c` is one of them
      (∀ s' : S →ₗ[ℝ] S, (∀ u, D (s' u) = u) ↔ ∃! h : S →ₗ[ℝ] ℝ, ∀ u, s' u = s u + const (h u)) ∧
      (∀ c u x, ∫ t in c..x, u.1 t = (s u).1 x + -∫ t in (0 : ℝ)..c, u.1 t) ∧
      -- `u ↦ s(u) + u'(0)` is a section, and it is not the integral from a fixed `c`
      (∃ s' : S →ₗ[ℝ] S, (∀ u x, (s' u).1 x = (s u).1 x + deriv u.1 0) ∧ (∀ u, D (s' u) = u) ∧
        (∀ u : S, (∀ x, u.1 x = x) → ∀ x, (s' u).1 x = x ^ 2 / 2 + 1 ∧ (s' u).1 x ≠ 0) ∧
        ¬ ∃ c : ℝ, ∀ u x, (s' u).1 x = ∫ t in c..x, u.1 t) ∧
      -- no linear section commutes with all shifts
      ¬ ∃ s' : S →ₗ[ℝ] S, (∀ u, D (s' u) = u) ∧ ∀ a u, s' (T a u) = T a (s' u) := by
  have sec (h : S →ₗ[ℝ] ℝ) (u : S) : D ((J 0 + const ∘ₗ h) u) = u := by
    rw [LinearMap.add_apply, map_add, D_J, LinearMap.comp_apply, D_const, add_zero]
  have val (x : ℝ) : ((J 0 + const ∘ₗ slope) line).1 x = x ^ 2 / 2 + 1 := by
    change (J 0 line).1 x + deriv (fun x : ℝ => x) 0 = _
    rw [J_line, deriv_id'']
    ring
  have pos (x : ℝ) : x ^ 2 / 2 + 1 ≠ 0 := by positivity
  refine ⟨⟨fun _ => mem_S, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, exact_sequence,
    fun a u => Subtype.ext <| funext fun x => deriv_comp_add_const u.1 a x⟩,
    J 0, fun _ _ => rfl, D_J 0, fun u => Subtype.ext <| funext <| J_sub u, fun s' => ⟨fun hs => ?_, ?_⟩,
    fun c u x => ?_, ⟨J 0 + const ∘ₗ slope, fun _ _ => rfl, sec slope, fun u hu x => ?_, ?_⟩,
    no_invariant⟩
  · obtain ⟨-, inj, sur⟩ := (sections.{0, 0, 0, 0, 0} exact_sequence).1 (J 0) (LinearMap.ext (D_J 0))
    obtain ⟨h, -, hh⟩ := sur (show IsSection D s' from LinearMap.ext hs)
    refine ⟨h, fun u => (LinearMap.congr_fun hh u).symm, fun k hk => inj trivial trivial ?_⟩
    exact (LinearMap.ext fun u => (hk u).symm).trans hh.symm
  · rintro ⟨h, hh, -⟩ u
    rw [hh u]
    exact sec h u
  · have e := intervalIntegral.integral_add_adjacent_intervals (integrable u 0 c) (integrable u c x)
    change _ = (∫ t in (0 : ℝ)..x, u.1 t) + _
    rw [← e]
    ring
  · obtain rfl : u = line := Subtype.ext (funext hu)
    rw [val]
    exact ⟨rfl, pos x⟩
  · rintro ⟨c, h⟩
    refine pos c ?_
    rw [← val, h, intervalIntegral.integral_same]

end Arche.Developments.TwoSmallClocks.Claim5
