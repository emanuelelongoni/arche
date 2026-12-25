import Arche.Developments.DeservedTopology.Claim3

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
three problems at the end.
-/

namespace Arche.Developments.DeservedTopology.Claim6

open Set Topology
open Arche.Lessons.First.W4Topology.InitialFinal
open Arche.Developments.DeservedTopology.Claim3

universe u v

/-! ### The plane of the ants -/

/-- The sequence `a` converges to `p` for the topology `T`: each open set that contains `p`
contains all its members from some number on. -/
def Conv {X : Type u} (T : TopologicalSpace X) (a : ℕ → X) (p : X) : Prop :=
  ∀ U, IsOpen[T] U → p ∈ U → ∃ N, ∀ n ≥ N, a n ∈ U

/-- For usual convergence the two coordinates become smaller than each positive number. -/
theorem small {a : ℕ → ℝ × ℝ} (h : Conv inferInstance a (0, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, |(a n).1| < r ∧ |(a n).2| < r :=
  h {p | |p.1| < r ∧ |p.2| < r}
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const))
    ⟨by simpa using hr, by simpa using hr⟩

/-- The members of the sequence that do not lie on the axes. -/
def off (a : ℕ → ℝ × ℝ) : Set (ℝ × ℝ) := {p | (∃ n, a n = p) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- If the sequence converges in the usual sense, only finitely many of these members lie on each
road. So the plane without them is open for the ants. -/
theorem isOpen_off {a : ℕ → ℝ × ℝ} (h : Conv inferInstance a (0, 0)) : IsOpen[ants] (off a)ᶜ := by
  refine (isOpen_ants _).2 ⟨fun c => ?_, fun c => ?_⟩
  · have hf : {x : ℝ | (x, c) ∈ off a}.Finite := by
      by_cases hc : c = 0
      · exact finite_empty.subset fun x hx => hx.2.2 hc
      · obtain ⟨N, hN⟩ := small h (abs_pos.2 hc)
        refine ((finite_Iio N).image fun n => (a n).1).subset ?_
        rintro x ⟨⟨n, hn⟩, _⟩
        refine ⟨n, mem_Iio.2 (not_le.1 fun hle => ?_), by simp only [hn]⟩
        have := (hN n hle).2
        rw [hn] at this
        exact lt_irrefl _ this
    exact hf.isClosed.isOpen_compl
  · have hf : {y : ℝ | (c, y) ∈ off a}.Finite := by
      by_cases hc : c = 0
      · exact finite_empty.subset fun x hx => hx.2.1 hc
      · obtain ⟨N, hN⟩ := small h (abs_pos.2 hc)
        refine ((finite_Iio N).image fun n => (a n).2).subset ?_
        rintro x ⟨⟨n, hn⟩, _⟩
        refine ⟨n, mem_Iio.2 (not_le.1 fun hle => ?_), by simp only [hn]⟩
        have := (hN n hle).1
        rw [hn] at this
        exact lt_irrefl _ this
    exact hf.isClosed.isOpen_compl

theorem conv_ants_iff (a : ℕ → ℝ × ℝ) : Conv ants a (0, 0) ↔
    Conv inferInstance a (0, 0) ∧ ∃ N, ∀ n ≥ N, (a n).1 = 0 ∨ (a n).2 = 0 := by
  constructor
  · intro h
    have hu : Conv inferInstance a (0, 0) := fun U hU => h U (ants_of_usual hU)
    obtain ⟨N, hN⟩ := h _ (isOpen_off hu) fun h0 => h0.2.1 rfl
    refine ⟨hu, N, fun n hn => ?_⟩
    by_contra hc
    exact hN n hn ⟨⟨n, rfl⟩, not_or.1 hc⟩
  · rintro ⟨hu, N, hN⟩ U hU h0
    obtain ⟨r, hr, hx⟩ := Metric.isOpen_iff.1 (((isOpen_ants U).1 hU).1 0) 0 h0
    obtain ⟨s, hs, hy⟩ := Metric.isOpen_iff.1 (((isOpen_ants U).1 hU).2 0) 0 h0
    obtain ⟨M, hM⟩ := small hu (lt_min hr hs)
    refine ⟨max N M, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hM n ((le_max_right N M).trans hn)
    rcases hN n ((le_max_left N M).trans hn) with e | e
    · have : (0, (a n).2) ∈ U := hy (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact h2.trans_le (min_le_right r s))
      rwa [← e] at this
    · have : ((a n).1, 0) ∈ U := hx (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact h1.trans_le (min_le_left r s))
      rwa [← e] at this

/-! ### Forth and back -/

section
variable {X : Type u} {Y : Type v}

/-- The topology `f_* τ`: the final topology on `Y` for the one function `f`. -/
@[instance_reducible]
def push (f : X → Y) (τ : TopologicalSpace X) : TopologicalSpace Y :=
  @finalTop Y Unit (fun _ => X) (fun _ => τ) fun _ => f

/-- The topology `f^* σ`: its open sets are the sets `f⁻¹(U)` with `U` open for `σ`. By
`pull_initial` it is the initial topology on `X` for the one function `f`. -/
@[instance_reducible]
def pull (f : X → Y) (σ : TopologicalSpace Y) : TopologicalSpace X := σ.induced f

theorem pull_initial (f : X → Y) (σ : TopologicalSpace Y) :
    Generates (pull f σ) {S | ∃ U, IsOpen[σ] U ∧ S = f ⁻¹' U} := by
  apply generates_of_coarsest
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨U, hU, rfl⟩
  · rintro T' h _ ⟨U, hU, rfl⟩
    exact h _ ⟨U, hU, rfl⟩

theorem continuous_iff_push (f : X → Y) (τ : TopologicalSpace X) (σ : TopologicalSpace Y) :
    Continuous[τ, σ] f ↔ Coarser σ (push f τ) :=
  (@continuous_def X Y τ σ f).trans ⟨fun h U hU _ => h U hU, fun h U hU => h U hU ()⟩

theorem continuous_iff_pull (f : X → Y) (τ : TopologicalSpace X) (σ : TopologicalSpace Y) :
    Continuous[τ, σ] f ↔ Coarser (pull f σ) τ := by
  refine (@continuous_def X Y τ σ f).trans ⟨?_, fun h U hU => h _ ⟨U, hU, rfl⟩⟩
  rintro h _ ⟨U, hU, rfl⟩
  exact h U hU

theorem push_pull_push (f : X → Y) (τ : TopologicalSpace X) :
    push f (pull f (push f τ)) = push f τ := by
  have h : Coarser (pull f (push f τ)) τ :=
    (continuous_iff_pull f _ _).1 ((continuous_iff_push f _ _).2 fun _ hU => hU)
  exact Coarser.antisymm (fun U hU j => h _ (hU j))
    ((continuous_iff_push f _ _).1 ((continuous_iff_pull f _ _).2 fun _ hU => hU))

end

/-- Certifies the claim. (1) A set of pairs is open for the product of the spaces `A` and `B` if and
only if it is the part in `A × B` of an open set of `Y × Z`, and the map `(a, b) ↦ (a, b)` from the
product of the spaces `A` and `B` to the part `A × B` of `Y × Z` is a homeomorphism. (2) The ants.
(3) The three statements are equivalent, `f^* σ` is the topology generated by the sets `f⁻¹(U)`, and
`f_* f^* f_* τ = f_* τ`. -/
theorem certificate :
    (∀ (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] (A : Set Y) (B : Set Z),
      (∀ S : Set (A × B), IsOpen S ↔
        ∃ O : Set (Y × Z), IsOpen O ∧ S = {p | ((p.1 : Y), (p.2 : Z)) ∈ O}) ∧
      ∃ e : A × B ≃ₜ (A ×ˢ B : Set (Y × Z)), ∀ p, (e p : Y × Z) = ((p.1 : Y), (p.2 : Z))) ∧
    ((∀ U : Set (ℝ × ℝ), IsOpen U → IsOpen[ants] U) ∧
      ∀ a : ℕ → ℝ × ℝ, Conv ants a (0, 0) ↔
        Conv inferInstance a (0, 0) ∧ ∃ N, ∀ n ≥ N, (a n).1 = 0 ∨ (a n).2 = 0) ∧
    ∀ (X : Type u) (Y : Type v) (f : X → Y),
      (∀ (τ : TopologicalSpace X) (U : Set Y), IsOpen[push f τ] U ↔ IsOpen[τ] (f ⁻¹' U)) ∧
      (∀ σ : TopologicalSpace Y,
        Generates (pull f σ) {S | ∃ U, IsOpen[σ] U ∧ S = f ⁻¹' U}) ∧
      (∀ (τ : TopologicalSpace X) (σ : TopologicalSpace Y),
        (Continuous[τ, σ] f ↔ Coarser σ (push f τ)) ∧
        (Continuous[τ, σ] f ↔ Coarser (pull f σ) τ)) ∧
      ∀ τ : TopologicalSpace X, push f (pull f (push f τ)) = push f τ := by
  refine ⟨fun Y Z _ _ A B => ⟨fun S => ?_, Homeomorph.Set.prod A B |>.symm, fun _ => rfl⟩,
    ⟨fun _ => ants_of_usual, conv_ants_iff⟩,
    fun X Y f => ⟨fun τ U => ⟨fun h => h (), fun h _ => h⟩, pull_initial f,
      fun τ σ => ⟨continuous_iff_push f τ σ, continuous_iff_pull f τ σ⟩, push_pull_push f⟩⟩
  have h : IsInducing (Prod.map (Subtype.val : A → Y) (Subtype.val : B → Z)) :=
    IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  rw [h.isOpen_iff]
  exact exists_congr fun O => and_congr_right fun _ => eq_comm

end Arche.Developments.DeservedTopology.Claim6
