import Arche.Developments.SequencesSee.Claim2
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.SequencesSee.Claim3

/-!
Certificate for the claim `m3` of `dev.top.filters.first-countable.a-lamp-for-every-number`, stated
in the section "A function that deceives every sequence". The pictures, the set `A` and the picture
`one` (all lamps on, `u` in the text) are those of `Claim1`.
-/

open Set Topology
open Arche.Lessons.First.W4Topology.Products (ConvergesTo)
open Arche.Lessons.First.W4Topology.SequencesSuffice (HasCountableLocalBase)
open Arche.Lessons.First.W4Topology.ManyCoordinates (A one one_mem_closure one_notMem)
open Arche.Lessons.First.W4Topology.CountableComplements (converges_of_eq real_uncountable)
open Claim1 Claim2

/-- Countably many open sets around a picture `x` leave out a lamp `t`: the pictures that agree with
`x` at `t` form an open set around `x` that contains none of the given sets. -/
theorem free_lamp (x : ℝ → Bool) {𝓑 : Set (Set (ℝ → Bool))} (hc : 𝓑.Countable)
    (h : ∀ B ∈ 𝓑, IsOpen B ∧ x ∈ B) :
    ∃ t, IsOpen {y : ℝ → Bool | y t = x t} ∧ ∀ B ∈ 𝓑, ¬ B ⊆ {y | y t = x t} := by
  classical
  choose! s hs using fun B (hB : B ∈ 𝓑) => (isOpen_iff B).1 (h B hB).1 x (h B hB).2
  have hall : (⋃ B ∈ 𝓑, (s B : Set ℝ)).Countable := hc.biUnion fun B _ => (s B).countable_toSet
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ B ∈ 𝓑, (s B : Set ℝ) := by
    by_contra! hno
    exact real_uncountable (hall.mono fun t _ => hno t)
  refine ⟨t, by simpa using isOpen_agree x {t}, fun B hB hsub => ?_⟩
  have hne : ∀ r ∈ s B, r ≠ t := fun r hr e => ht (mem_iUnion₂.2 ⟨B, hB, e ▸ hr⟩)
  have hy : Function.update x t (!x t) ∈ B :=
    hs B hB _ fun r hr => Function.update_of_ne (hne r hr) _ _
  have := hsub hy
  simp at this

/-- No picture has a countable local base. -/
theorem no_local_base (x : ℝ → Bool) : ¬ HasCountableLocalBase inferInstance x := by
  rintro ⟨𝓑, hc, hB, hU⟩
  obtain ⟨t, ho, ht⟩ := free_lamp x hc hB
  obtain ⟨B, hB', hsub⟩ := hU _ ho rfl
  exact ht B hB' hsub

/-- The part of the space of pictures that consists of `A` and the one picture `u`. -/
abbrev Y : Type := ↥(A ∪ {one})

/-- The picture `u` as a point of `Y`. -/
def u : Y := ⟨one, .inr rfl⟩

open Classical in
/-- The function that is 0 on `A` and 1 at `u`. -/
noncomputable def f (y : Y) : ℝ := if y.1 ∈ A then 0 else 1

theorem f_mem {y : Y} (h : y.1 ∈ A) : f y = 0 := by simp [f, h]

theorem f_u : f u = 1 := by
  have : u.1 ∉ A := one_notMem
  simp [f, this]

/-- If a sequence converges in `Y`, each lamp finally stays as it is in the limit. -/
theorem lamps {a : ℕ → Y} {x : Y} (h : ConvergesTo a x) (t : ℝ) :
    ∃ N, ∀ n ≥ N, (a n).1 t = x.1 t := by
  refine (converges_iff (fun n => (a n).1) x.1).1 (fun U hU hx => ?_) t
  exact h (Subtype.val ⁻¹' U) (hU.preimage continuous_subtypeVal) hx

/-- Along a convergent sequence `f` finally has the value at the limit. -/
theorem eventually_f {a : ℕ → Y} {x : Y} (h : ConvergesTo a x) : ∃ N, ∀ n ≥ N, f (a n) = f x := by
  rcases x with ⟨x, hx | rfl⟩
  · -- some lamp is off in `x`
    obtain ⟨t, ht⟩ : ∃ t, x t = false := by
      by_contra! hno
      have : x = one := funext fun t => (Bool.not_eq_false _).mp (hno t)
      exact one_notMem (this ▸ hx)
    obtain ⟨N, hN⟩ := lamps h t
    refine ⟨N, fun n hn => ?_⟩
    have hA : (a n).1 ∈ A := (a n).2.resolve_right fun e => by
      have h1 := hN n hn
      rw [mem_singleton_iff.1 e] at h1
      exact Bool.false_ne_true (ht.symm.trans h1.symm)
    rw [f_mem hA, f_mem (y := ⟨x, .inl hx⟩) hx]
  · -- some lamp is off in all those members of the sequence that lie in `A`
    obtain ⟨t, ht⟩ := exists_off fun n => (a n).1
    obtain ⟨N, hN⟩ := lamps h t
    refine ⟨N, fun n hn => ?_⟩
    have hA : (a n).1 ∉ A := fun hA => Bool.false_ne_true ((ht n hA).symm.trans (hN n hn))
    have : a n = u := Subtype.ext ((a n).2.resolve_left hA)
    rw [this]
    rfl

/-- Every open set around `u` in `Y` contains a point of `A`. -/
theorem u_touches (U : Set Y) (hU : IsOpen U) (hu : u ∈ U) : ∃ y ∈ U, y.1 ∈ A := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨y, hyV, hyA⟩ := (mem_closure_iff_open A one).1 one_mem_closure V hV hu
  exact ⟨⟨y, .inl hyA⟩, hyV, hyA⟩

/-- `f` is not continuous at `u`. -/
theorem f_not_continuous : ¬ ContinuousAtPoint f u := by
  intro h
  obtain ⟨U, hU, hu, hW⟩ := h (Ioi (1 / 2)) isOpen_Ioi (by rw [f_u]; norm_num [mem_Ioi])
  obtain ⟨y, hy, hA⟩ := u_touches U hU hu
  have h1 := hW y hy
  rw [f_mem hA] at h1
  norm_num [mem_Ioi] at h1

/-- The claim `m3`. -/
theorem certificate :
    -- `u` has no countable local base, by the argument of the text
    ¬ HasCountableLocalBase inferInstance one ∧
    (∀ 𝓑 : Set (Set (ℝ → Bool)), 𝓑.Countable → (∀ B ∈ 𝓑, IsOpen B ∧ one ∈ B) →
      ∃ t : ℝ, IsOpen {y : ℝ → Bool | y t = true} ∧ one ∈ {y : ℝ → Bool | y t = true} ∧
        ∀ B ∈ 𝓑, ¬ B ⊆ {y | y t = true}) ∧
    -- the function `f` on `Y`
    ((∀ y : Y, y.1 ∈ A → f y = 0) ∧ f u = 1) ∧
    -- it respects all limits of sequences, and the values are even finally constant
    (∀ (a : ℕ → Y) (x : Y), ConvergesTo a x →
      ConvergesTo (fun n => f (a n)) (f x) ∧ ∃ N, ∀ n ≥ N, f (a n) = f x) ∧
    -- it is not continuous at `u`, since every open set around `u` contains a point of `A`
    (∀ U : Set Y, IsOpen U → u ∈ U → ∃ y ∈ U, y.1 ∈ A ∧ f y = 0) ∧
    ¬ ContinuousAtPoint f u ∧ ¬ Continuous f := by
  refine ⟨no_local_base one, fun 𝓑 hc h => ?_, ⟨fun y => f_mem, f_u⟩,
    fun a x h => ⟨converges_of_eq _ (eventually_f h), eventually_f h⟩, fun U hU hu => ?_,
    f_not_continuous, fun h => f_not_continuous ((continuous_iff_point f).1 h u)⟩
  · obtain ⟨t, ho, ht⟩ := free_lamp one hc h
    exact ⟨t, ho, rfl, ht⟩
  · obtain ⟨y, hy, hA⟩ := u_touches U hU hu
    exact ⟨y, hy, hA, f_mem hA⟩

end Arche.Developments.SequencesSee.Claim3
