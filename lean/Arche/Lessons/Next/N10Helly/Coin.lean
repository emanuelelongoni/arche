import Arche.Lessons.Convex.Helly

/-! Certificate for `geo.helly.coin.proof`. The space is any real inner product space `E` of finite
dimension `n = finrank ℝ E`. Helly's theorem is the certified `geo.convex.helly` (b). -/

open Finset Module
open scoped Pointwise
namespace Arche.Lessons.Next.N10Helly.Coin

variable {E : Type*} [NormedAddCommGroup E]

/-- The shifted copy `x + K`. -/
def shift (x : E) (K : Set E) : Set E := (fun k => x + k) '' K

/-- Step 1. The places `x` for which `s` lies in `x + K`. -/
def places (K : Set E) (s : E) : Set E := {x | s ∈ shift x K}

lemma places_eq (K : Set E) (s : E) : places K s = (fun k => s - k) '' K := by
  ext x
  constructor
  · rintro ⟨k, hk, e⟩; exact ⟨k, hk, by simp [← e]⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp⟩

lemma places_compact {K : Set E} (hK : IsCompact K) (s : E) : IsCompact (places K s) := by
  rw [places_eq]; exact hK.image (by fun_prop)

/-- A bounded set that is not empty is not equal to a copy of itself shifted by `v ≠ 0`. -/
lemma no_period [NormedSpace ℝ E] {A : Set E} (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    {v : E} (h : ∀ a ∈ A, a + v ∈ A) : v = 0 := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr⟩ := hb.exists_norm_le
  have run : ∀ k : ℕ, a + (k : ℝ) • v ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := h _ ih
      rwa [show a + (k : ℝ) • v + v = a + ((k + 1 : ℕ) : ℝ) • v by push_cast; module] at this
  by_contra hv
  have pos := norm_pos_iff.2 hv
  obtain ⟨k, hk⟩ := exists_nat_gt ((r + ‖a‖) / ‖v‖)
  have h1 := hr _ (run k)
  have h2 : ‖(k : ℝ) • v‖ ≤ ‖a + (k : ℝ) • v‖ + ‖a‖ := by
    simpa using norm_sub_le (a + (k : ℝ) • v) a
  rw [norm_smul, Real.norm_natCast] at h2
  linarith [(div_lt_iff₀ pos).1 hk]

variable [InnerProductSpace ℝ E]

lemma places_convex {K : Set E} (hK : Convex ℝ K) (s : E) : Convex ℝ (places K s) := by
  rw [places_eq]
  rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ a b ha hb hab
  refine ⟨a • k + b • l, hK hk hl ha hb hab, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  module

/-- Different points have different sets of places. -/
lemma places_injective {K : Set E} (hK : IsCompact K) (hn : K.Nonempty) :
    Function.Injective (places K) := by
  intro s s' h
  have : s' - s = 0 := by
    apply no_period (places_compact hK s).isBounded (by rw [places_eq]; exact hn.image _)
    intro a ha
    rw [places_eq] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [h, places_eq]
    exact ⟨k, hk, by simp⟩
  exact (sub_eq_zero.1 this).symm

variable [FiniteDimensional ℝ E]

/-- Step 2. The theorem. -/
lemma cover {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) {S : Set E}
    (h : ∀ F : Finset E, (F : Set E) ⊆ S → F.card ≤ finrank ℝ E + 1 → ∃ x, (F : Set E) ⊆ shift x K) :
    ∃ x, S ⊆ shift x K := by
  classical
  by_cases few : ∃ F : Finset E, (F : Set E) = S ∧ F.card ≤ finrank ℝ E + 1
  · obtain ⟨F, rfl, hF⟩ := few
    exact h F subset_rfl hF
  -- `S` has at least `n + 1` points
  have many : ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card = finrank ℝ E + 1 := by
    by_cases fin : S.Finite
    · have : finrank ℝ E + 1 ≤ fin.toFinset.card := by
        by_contra hh
        exact few ⟨fin.toFinset, by simp, by omega⟩
      obtain ⟨F, hF, e⟩ := exists_subset_card_eq this
      exact ⟨F, fun x hx => by simpa using hF hx, e⟩
    · exact Set.Infinite.exists_subset_card_eq fin _
  -- the family of all sets of places
  let 𝓕 : Set (Set E) := places K '' S
  have test : ∀ t : Finset 𝓕, t.card = finrank ℝ E + 1 →
      Convex.Helly.Meet (fun D : 𝓕 => (D : Set E)) t := by
    intro t ht
    choose g hg eg using fun D : 𝓕 => D.2
    obtain ⟨x, hx⟩ := h (t.image g) (by intro y hy; obtain ⟨D, -, rfl⟩ := mem_image.1 hy; exact hg D)
      (card_image_le.trans ht.le)
    refine ⟨x, fun D hD => ?_⟩
    have : x ∈ places K (g D) := hx (mem_image_of_mem g hD)
    rwa [eg D] at this
  obtain ⟨x, hx⟩ := (Convex.Helly.hellyRadon (fun D : 𝓕 => (D : Set E))).2
    (by
      obtain ⟨F, hF, e⟩ := many
      refine ⟨F.attach.image fun s : F => (⟨places K s, s, hF s.2, rfl⟩ : 𝓕), ?_⟩
      rw [card_image_of_injective, card_attach, e]
      intro s s' h'
      exact Subtype.ext (places_injective hK hn (congrArg Subtype.val h')))
    (by rintro ⟨_, s, -, rfl⟩; exact places_compact hK s)
    (by rintro ⟨_, s, -, rfl⟩; exact places_convex hc s) test
  exact ⟨x, fun s hs => hx ⟨places K s, s, hs, rfl⟩⟩

/-- **geo.helly.coin.proof.** If every subset of `S` with at most `n + 1` points lies in a shifted
copy of the compact, convex, non-empty set `K`, then so does `S`. The last part is the example:
closed balls around `0`, whose shifted copies are the closed balls of the same radius. -/
theorem coin (S : Set E) :
    (∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ F : Finset E, (F : Set E) ⊆ S → F.card ≤ finrank ℝ E + 1 →
        ∃ x, (F : Set E) ⊆ (fun k => x + k) '' K) →
      ∃ x, S ⊆ (fun k => x + k) '' K) ∧
    ∀ r : ℝ, 0 ≤ r →
      (∀ F : Finset E, (F : Set E) ⊆ S → F.card ≤ finrank ℝ E + 1 →
        ∃ x, (F : Set E) ⊆ Metric.closedBall x r) →
      ∃ x, S ⊆ Metric.closedBall x r := by
  refine ⟨fun K hK hc hn h => cover hK hc hn h, fun r hr h => ?_⟩
  have e : ∀ x : E, shift x (Metric.closedBall 0 r) = Metric.closedBall x r := by
    intro x
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩; simpa using hk
    · intro hy; exact ⟨y - x, by simpa [dist_eq_norm] using hy, by simp⟩
  obtain ⟨x, hx⟩ := cover (isCompact_closedBall _ _) (convex_closedBall _ _) ⟨0, by simpa using hr⟩
    (fun F hF hc => let ⟨x, hx⟩ := h F hF hc; ⟨x, (e x).symm ▸ hx⟩)
  exact ⟨x, e x ▸ hx⟩

end Arche.Lessons.Next.N10Helly.Coin
