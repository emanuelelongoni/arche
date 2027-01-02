import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOddPrimesKnow.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.spec.touching.what-odd-primes-know`, the problem "The old
touching". `C(ℝ, ℝ)` is the ring of all continuous functions from the real line to itself, added and
multiplied point by point.
-/

/-- The set `P_x` of all continuous `f` with `f x = 0`, as an ideal. -/
def P (x : ℝ) : Ideal C(ℝ, ℝ) where
  carrier := {f | f x = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by
    change f x + g x = 0
    rw [show f x = 0 from hf, show g x = 0 from hg, add_zero]
  smul_mem' r f hf := by
    change r x * f x = 0
    rw [show f x = 0 from hf, mul_zero]

theorem mem_P {x : ℝ} {f : C(ℝ, ℝ)} : f ∈ P x ↔ f x = 0 := Iff.rfl

/-- `P_x` is a prime ideal. -/
theorem prime (x : ℝ) : (P x).IsPrime := by
  refine ⟨fun h => ?_, fun {f g} h => mul_eq_zero.1 (show f x * g x = 0 from h)⟩
  have h1 : (1 : C(ℝ, ℝ)) ∈ P x := h ▸ Submodule.mem_top
  exact one_ne_zero (show (1 : ℝ) = 0 from h1)

/-- The witness: the larger one of `0` and `d - |t - x|`. -/
def tent (x d : ℝ) : C(ℝ, ℝ) := ⟨fun t => max 0 (d - |t - x|), by fun_prop⟩

/-- The claim `m4`. -/
theorem certificate :
    -- `P_x` consists of the functions with `f x = 0`, and it is a prime ideal
    (∀ (x : ℝ) (f : C(ℝ, ℝ)), f ∈ P x ↔ f x = 0) ∧
    (∀ x : ℝ, (P x).IsPrime) ∧
    -- the intersection of the `P_s` lies in `P_x` exactly if every open interval around `x` contains a
    -- number of `S`
    (∀ (S : Set ℝ) (x : ℝ), (⨅ s ∈ S, P s) ≤ P x ↔
      ∀ a b : ℝ, a < x → x < b → ∃ s ∈ S, a < s ∧ s < b) ∧
    -- that is, if `x` lies in the closure of `S`
    (∀ (S : Set ℝ) (x : ℝ), (⨅ s ∈ S, P s) ≤ P x ↔ x ∈ closure S) ∧
    -- the intersection over the empty set is the whole ring
    (⨅ s ∈ (∅ : Set ℝ), P s) = ⊤ := by
  have key : ∀ (S : Set ℝ) (x : ℝ), (⨅ s ∈ S, P s) ≤ P x ↔
      ∀ a b : ℝ, a < x → x < b → ∃ s ∈ S, a < s ∧ s < b := by
    intro S x
    constructor
    · intro h a b ha hb
      by_contra hn
      push Not at hn
      have hd : 0 < min (x - a) (b - x) := lt_min (by linarith) (by linarith)
      have hf : tent x (min (x - a) (b - x)) ∈ ⨅ s ∈ S, P s := by
        simp only [Submodule.mem_iInf]
        intro s hs
        refine max_eq_left (sub_nonpos.2 (not_lt.1 fun hlt => ?_))
        replace hlt : |s - x| < min (x - a) (b - x) := hlt
        obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
        have h3 := abs_lt.1 h1
        have h4 := abs_lt.1 h2
        exact absurd (hn s hs (by linarith)) (by linarith)
      have h0 : max 0 (min (x - a) (b - x) - |x - x|) = 0 := h hf
      rw [sub_self, abs_zero, sub_zero, max_eq_right hd.le] at h0
      exact hd.ne' h0
    · intro h f hf
      by_contra hne
      have ho : IsOpen {t | f t ≠ 0} := isOpen_ne_fun f.continuous continuous_const
      obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds hne)
      obtain ⟨s, hs, h1, h2⟩ := h a b hx.1 hx.2
      simp only [Submodule.mem_iInf] at hf
      exact hab ⟨h1, h2⟩ (hf s hs)
  refine ⟨fun _ _ => Iff.rfl, prime, key, fun S x => (key S x).trans ?_, by simp⟩
  rw [mem_closure_iff_nhds]
  constructor
  · intro h t ht
    obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 ht
    obtain ⟨s, hs, h1, h2⟩ := h a b hx.1 hx.2
    exact ⟨s, hab ⟨h1, h2⟩, hs⟩
  · intro h a b ha hb
    obtain ⟨s, h1, hs⟩ := h _ (Ioo_mem_nhds ha hb)
    exact ⟨s, hs, h1.1, h1.2⟩

end Arche.Developments.WhatOddPrimesKnow.Claim4
