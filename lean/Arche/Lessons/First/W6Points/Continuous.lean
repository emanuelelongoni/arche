import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

/-!
`ring.points.continuous`: the maximal ideals of the ring of continuous functions on `[a,b]` are
the points of `[a,b]`. The compactness of the interval and the maximality of the kernel of a
surjective ring homomorphism to a field are taken from Mathlib, as the prose cites both. Mathlib's results on the ideals of `C(X, ℝ)` are not used.
-/

set_option autoImplicit false

open Set

namespace Arche.Lessons.First.W6Points.Continuous

variable {a b : ℝ}

/-- `M_x`, the continuous functions on `[a,b]` that are `0` at `x`. -/
def M (x : Icc a b) : Ideal C(Icc a b, ℝ) where
  carrier := {f | f x = 0}
  zero_mem' := rfl
  add_mem' := fun {f g} (hf : f x = 0) (hg : g x = 0) => by
    change f x + g x = 0
    rw [hf, hg, add_zero]
  smul_mem' := fun c f (hf : f x = 0) => by
    change c x * f x = 0
    rw [hf, mul_zero]

theorem mem_M {x : Icc a b} {f : C(Icc a b, ℝ)} : f ∈ M x ↔ f x = 0 := Iff.rfl

/-- Step 1. Functions without a common zero: finitely many of them have none, and `1` is a
combination `∑ (f/h) f` with `h` the sum of the squares. -/
theorem step1 (F : Set C(Icc a b, ℝ)) (no : ∀ x, ∃ f ∈ F, f x ≠ 0) :
    ∃ s : Finset C(Icc a b, ℝ), ↑s ⊆ F ∧ (∀ x, ∃ f ∈ s, f x ≠ 0) ∧
      ∃ g : C(Icc a b, ℝ) → C(Icc a b, ℝ), ∑ f ∈ s, g f * f = 1 := by
  classical
  choose f hf ne using no
  -- an open set `U_x` of real numbers around `x`, on which `f_x` has no zero in `[a,b]`
  have nbhd (x : Icc a b) : ∃ U : Set ℝ, IsOpen U ∧ (x : ℝ) ∈ U ∧
      ∀ y : Icc a b, (y : ℝ) ∈ U → f x y ≠ 0 := by
    have op : IsOpen {y | f x y ≠ 0} := isOpen_ne_fun (f x).continuous continuous_const
    obtain ⟨U, hU, eq⟩ := isOpen_induced_iff.1 op
    have mem (y : Icc a b) : (y : ℝ) ∈ U ↔ f x y ≠ 0 := Set.ext_iff.1 eq y
    exact ⟨U, hU, (mem x).2 (ne x), fun y => (mem y).1⟩
  choose U opn self good using nbhd
  -- finitely many of them cover the interval
  obtain ⟨t, ht⟩ := (isCompact_Icc : IsCompact (Icc a b)).elim_finite_subcover U opn
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, self ⟨x, hx⟩⟩
  have some_ne (y : Icc a b) : ∃ k ∈ t.image f, k y ≠ 0 := by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht y.2)
    exact ⟨f x, Finset.mem_image_of_mem f hx, good x y hy⟩
  -- the sum of the squares is positive everywhere
  let h : C(Icc a b, ℝ) := ∑ k ∈ t.image f, k ^ 2
  have value (y : Icc a b) : h y = ∑ k ∈ t.image f, k y ^ 2 := by simp [h]
  have pos (y : Icc a b) : 0 < h y := by
    rw [value]
    obtain ⟨k, hk, nz⟩ := some_ne y
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, hk, by positivity⟩
  -- so its inverse is continuous
  let r : C(Icc a b, ℝ) := ⟨fun y => (h y)⁻¹, h.continuous.inv₀ fun y => (pos y).ne'⟩
  refine ⟨t.image f, ?_, some_ne, fun k => k * r, ?_⟩
  · intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
    exact hf x
  · have sum : ∑ k ∈ t.image f, k * r * k = r * h := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sum]
    ext y
    exact inv_mul_cancel₀ (pos y).ne'

/-- Step 3, first part. `M_x` is the kernel of the surjective map `f ↦ f(x)`, so it is maximal. -/
theorem point_maximal (x : Icc a b) : (M x).IsMaximal := by
  let ev : C(Icc a b, ℝ) →+* ℝ :=
    { toFun := fun f => f x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have ker : M x = RingHom.ker ev := by
    ext f
    exact Iff.rfl
  rw [ker]
  exact RingHom.ker_isMaximal_of_surjective ev fun c => ⟨ContinuousMap.const _ c, rfl⟩

/-- Step 2. Every maximal ideal is `M_x` for some point `x`. -/
theorem step2 (J : Ideal C(Icc a b, ℝ)) (hJ : J.IsMaximal) : ∃ x, M x = J := by
  have zero : ∃ x, ∀ f ∈ J, f x = 0 := by
    by_contra no
    push Not at no
    obtain ⟨s, sub, -, g, one⟩ := step1 (J : Set C(Icc a b, ℝ)) no
    refine hJ.ne_top ((Ideal.eq_top_iff_one J).2 ?_)
    rw [← one]
    exact J.sum_mem fun f hf => J.mul_mem_left _ (sub hf)
  obtain ⟨x, hx⟩ := zero
  have proper : M x ≠ ⊤ := (Ideal.ne_top_iff_one _).2 fun h => one_ne_zero (mem_M.1 h)
  exact ⟨x, (hJ.eq_of_le proper hx).symm⟩

/-- Step 3, second part. The function `t ↦ t - x` separates `M_x` from `M_y`. -/
theorem separate (x y : Icc a b) (ne : x ≠ y) : M x ≠ M y := by
  intro eq
  let d : C(Icc a b, ℝ) := ⟨fun t => (t : ℝ) - x, by fun_prop⟩
  have dx : d ∈ M x := sub_self (x : ℝ)
  have dy : (y : ℝ) - x = 0 := mem_M.1 (eq ▸ dx)
  exact ne (Subtype.ext (sub_eq_zero.1 dy).symm)

/-- `ring.points.continuous.proof`. Part (a), with the family as a set `F` of functions, and
part (b): `x ↦ M_x` is a bijection from `[a,b]` to the set of maximal ideals. -/
theorem continuous_functions (a b : ℝ) (_ : a ≤ b) :
    (∀ F : Set C(Icc a b, ℝ), (¬ ∃ x, ∀ f ∈ F, f x = 0) →
      ∃ (n : ℕ) (f g : Fin n → C(Icc a b, ℝ)), (∀ i, f i ∈ F) ∧
        (¬ ∃ x, ∀ i, f i x = 0) ∧ ∑ i, g i * f i = 1) ∧
    BijOn (M : Icc a b → Ideal C(Icc a b, ℝ)) univ {J | J.IsMaximal} := by
  refine ⟨fun F no => ?_, fun x _ => point_maximal x, fun x _ y _ eq => ?_, fun J hJ => ?_⟩
  · push Not at no
    obtain ⟨s, sub, none, g, one⟩ := step1 F no
    let num := s.equivFin.symm
    refine ⟨s.card, fun i => num i, fun i => g (num i), fun i => sub (num i).2, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨f, hf, ne⟩ := none x
      exact ne (by simpa [num] using hx (s.equivFin ⟨f, hf⟩))
    · rw [← one, ← Finset.sum_coe_sort s]
      exact Equiv.sum_comp num fun f : s => g f * (f : C(Icc a b, ℝ))
  · by_contra ne
    exact separate x y ne eq
  · obtain ⟨x, hx⟩ := step2 J hJ
    exact ⟨x, mem_univ x, hx⟩

end Arche.Lessons.First.W6Points.Continuous
