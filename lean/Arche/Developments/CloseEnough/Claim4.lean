import Arche.Developments.CloseEnough.Claim1

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim4

/-!
Certificate for the claim `m4` of `dev.top.filters.filters-suffice.close-enough`, stated in
the proof "Touching and filters" (second part) and in the problem "One proof for all limits".

The notions for filters are explained in `Claim1`; `HasLimit f 𝓕 y` says that the image of `𝓕` under
`f` converges to `y`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases Arche.Lessons.First.W4Topology.FiltersSuffice
open Arche.Lessons.First.W4Topology.AtAPoint
open Arche.Developments.CloseEnough.Claim1

/-- The image contains `f(A)`, because `f⁻¹(f(A))` contains `A`. -/
theorem image_mem {X Y : Type*} {𝓕 : Set (Set X)} (h : Laws 𝓕) (f : X → Y) {A : Set X}
    (hA : A ∈ 𝓕) : f '' A ∈ image f 𝓕 :=
  h.enlarge hA (subset_preimage_image f A)

/-- A real function has the limit `a` along a filter iff `|f t - a| < ε` holds on a set of the
filter, for every `ε > 0`. -/
theorem hasLimit_real {X : Type*} {𝓕 : Set (Set X)} (h : Laws 𝓕) (f : X → ℝ) (a : ℝ) :
    HasLimit f 𝓕 a ↔ ∀ ε > 0, {t | |f t - a| < ε} ∈ 𝓕 :=
  open_iff_eps (P := fun V => f ⁻¹' V ∈ 𝓕) (fun _ _ hVW hV => h.enlarge hV (preimage_mono hVW)) a

theorem hasLimit_add {X : Type*} {𝓕 : Set (Set X)} (h : Laws 𝓕) {f g : X → ℝ} {a b : ℝ}
    (hf : HasLimit f 𝓕 a) (hg : HasLimit g 𝓕 b) : HasLimit (fun t => f t + g t) 𝓕 (a + b) := by
  refine (hasLimit_real h _ _).2 fun ε hε => ?_
  refine h.enlarge (h.meet ((hasLimit_real h f a).1 hf (ε / 2) (half_pos hε))
    ((hasLimit_real h g b).1 hg (ε / 2) (half_pos hε))) ?_
  rintro t ⟨h1, h2⟩
  change |f t - a| < ε / 2 at h1
  change |g t - b| < ε / 2 at h2
  change |f t + g t - (a + b)| < ε
  rw [abs_lt] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The claim `m4`. -/
theorem certificate :
    -- if `𝓕` is a proper filter that contains `A` and converges to `x`, and `f` is continuous at `x`,
    -- then the image is a proper filter that contains `f(A)` and converges to `f x`
    (∀ (X Y : Type*) [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y) (A : Set X)
      (x : X) (𝓕 : Set (Set X)), Proper 𝓕 → A ∈ 𝓕 → reaches 𝓕 x → ContAt TX TY f x →
        Proper (image f 𝓕) ∧ f '' A ∈ image f 𝓕 ∧ reaches (image f 𝓕) (f x)) ∧
    -- a continuous function sends the closure of `A` into the closure of `f(A)`
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), Continuous f →
      ∀ (A : Set X), ∀ x ∈ closure A, f x ∈ closure (f '' A)) ∧
    -- the limit of a sum along any filter
    (∀ (X : Type*) (𝓕 : Set (Set X)) (f g : X → ℝ) (a b : ℝ), Laws 𝓕 →
      HasLimit f 𝓕 a → HasLimit g 𝓕 b → HasLimit (fun t => f t + g t) 𝓕 (a + b)) := by
  refine ⟨fun X Y _ _ f A x 𝓕 hp hA hx hf =>
      ⟨proper_image hp f, image_mem hp.1 f hA, reaches_image hf hp.1 hx⟩,
    fun X Y _ _ f hf A x hx => ?_, fun X 𝓕 f g a b h hf hg => hasLimit_add h hf hg⟩
  obtain ⟨𝓕, hp, hA, hr⟩ := (mem_closure_iff A x).1 hx
  exact (mem_closure_iff _ _).2 ⟨_, proper_image hp f, image_mem hp.1 f hA,
    reaches_image ((continuous_iff _ _ f).1 hf x) hp.1 hr⟩

end Arche.Developments.CloseEnough.Claim4
