import Arche.Lessons.First.G1Infinity.AffineMaps
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.infinity.frames.boat-in-the-painting`: the theorem on
frames, with the proof of the exercise "Why a frame is enough".

The projective space `ℙ(W)` is Mathlib's `ℙ K W`. `IsPt P w` says that the vector `w` is not `0` and
belongs to the point `P`. A projective map is a map `pmap T` with a linear bijection `T`. The points of
a list `p : Fin (n + 2) → ℙ K W` are `p 0, ..., p n` and the last point `p (n + 1)`; in Lean the first
`n + 1` points are `p i.castSucc` with `i : Fin (n + 1)`.
-/

namespace Arche.Developments.BoatInThePainting.Claim4

open Module
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.AffineMaps (pmap IsProjective pmap_eq_of_smul)
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt)

section
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
  {n : ℕ}

/-- A frame: a list of `n + 2` points such that any `n + 1` of them are given by linearly independent
vectors. Here `j` is the place that is left out. -/
def IsFrame (p : Fin (n + 2) → ℙ K W) : Prop :=
  ∀ j : Fin (n + 2), ∃ v : Fin (n + 1) → W,
    (∀ i, IsPt (p (j.succAbove i)) (v i)) ∧ LinearIndependent K v

/-- Linear independence does not depend on the vectors that are chosen for the points. -/
theorem independent_of_isPt {m : ℕ} {q : Fin m → ℙ K W} {v w : Fin m → W}
    (hv : ∀ i, IsPt (q i) (v i)) (hw : ∀ i, IsPt (q i) (w i)) (h : LinearIndependent K v) :
    LinearIndependent K w := by
  choose c hc hcw using fun i => (hv i).exists_smul (hw i)
  have h1 := h.units_smul fun i => Units.mk0 (c i) (hc i)
  convert h1 using 1
  funext i
  exact hcw i

/-- For any vectors of the points: the list is a frame if and only if any `n + 1` of the vectors are
linearly independent. -/
theorem isFrame_iff {p : Fin (n + 2) → ℙ K W} {v : Fin (n + 2) → W} (hv : ∀ i, IsPt (p i) (v i)) :
    IsFrame p ↔ ∀ j : Fin (n + 2), LinearIndependent K fun i => v (j.succAbove i) := by
  refine forall_congr' fun j => ⟨?_, fun h => ⟨_, fun i => hv _, h⟩⟩
  rintro ⟨u, hu, h⟩
  exact independent_of_isPt hu (fun i => hv _) h

/-- The vectors of the first `n + 1` points of a frame are linearly independent. -/
theorem IsFrame.first {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p) {w : Fin (n + 1) → W}
    (hw : ∀ i, IsPt (p i.castSucc) (w i)) : LinearIndependent K w := by
  obtain ⟨v, hv, h⟩ := hp (Fin.last _)
  simp only [Fin.succAbove_last] at hv
  exact independent_of_isPt hv hw h

/-- The vectors of the first `n + 1` points of a frame, as a basis of `W`. -/
noncomputable def frameBasis (hW : finrank K W = n + 1) {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p)
    {w : Fin (n + 1) → W} (hw : ∀ i, IsPt (p i.castSucc) (w i)) : Basis (Fin (n + 1)) K W :=
  basisOfLinearIndependentOfCardEqFinrank (hp.first hw) (by simp [hW])

theorem frameBasis_coe (hW : finrank K W = n + 1) {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p)
    {w : Fin (n + 1) → W} (hw : ∀ i, IsPt (p i.castSucc) (w i)) : ⇑(frameBasis hW hp hw) = w :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- No coefficient is `0`: otherwise `w` and the `w_j` with `j ≠ i` would be dependent. -/
theorem coeff_ne_zero {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p)
    {w : Fin (n + 1) → W} (hw : ∀ i, IsPt (p i.castSucc) (w i)) {x : W}
    (hx : IsPt (p (Fin.last _)) x) {α : Fin (n + 1) → K} (h : x = ∑ i, α i • w i)
    (i : Fin (n + 1)) : α i ≠ 0 := by
  intro h0
  -- the vectors of all points: `w_0, ..., w_n, x`
  have hv : ∀ j, IsPt (p j) (Fin.snoc (α := fun _ => W) w x j) := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hx
    · simpa using hw j
  have h1 := (isFrame_iff hv).1 hp i.castSucc
  -- the relation `∑ α_j w_j - x = 0` between them, in which `w_i` does not occur
  have h2 : ∑ j, Fin.snoc (α := fun _ => K) α (-1) j • Fin.snoc (α := fun _ => W) w x j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [← h]
  rw [Fin.sum_univ_succAbove _ i.castSucc] at h2
  simp only [Fin.snoc_castSucc, h0, zero_smul, zero_add] at h2
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Fin.castSucc_lt_last i).ne'
  have h3 := Fintype.linearIndependent_iff.1 h1 _ h2 k
  simp [hk] at h3

/-- *Good vectors.* The first `n + 1` points of a frame have vectors `w_0, ..., w_n`, a basis, such that
the last point has the vector `w_0 + ... + w_n`. -/
theorem exists_good (hW : finrank K W = n + 1) {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p) :
    ∃ b : Basis (Fin (n + 1)) K W, (∀ i, IsPt (p i.castSucc) (b i)) ∧
      IsPt (p (Fin.last _)) (∑ i, b i) := by
  choose w hw using fun i : Fin (n + 1) => IsPt.exists (p i.castSucc)
  obtain ⟨x, hx⟩ := IsPt.exists (p (Fin.last _))
  have h : x = ∑ i, (frameBasis hW hp hw).repr x i • w i := by
    conv_lhs => rw [← (frameBasis hW hp hw).sum_repr x, frameBasis_coe]
  have hw' := fun i => (hw i).smul (coeff_ne_zero hp hw hx h i)
  refine ⟨frameBasis hW hp hw', fun i => ?_, ?_⟩
  · rw [frameBasis_coe]; exact hw' i
  · rw [frameBasis_coe, ← h]; exact hx

/-- Good vectors always give a frame. -/
theorem isFrame_of_good (b : Basis (Fin (n + 1)) K W) {p : Fin (n + 2) → ℙ K W}
    (hb : ∀ i, IsPt (p i.castSucc) (b i)) (hs : IsPt (p (Fin.last _)) (∑ i, b i)) : IsFrame p := by
  have hv : ∀ j, IsPt (p j) (Fin.snoc (α := fun _ => W) (⇑b) (∑ i, b i) j) := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hs
    · simpa using hb j
  refine (isFrame_iff hv).2 fun j => Fintype.linearIndependent_iff.2 fun g hg => ?_
  -- put the coefficient `0` at the place `j`
  let c : Fin (n + 2) → K := j.insertNth 0 g
  have hc : ∑ i, c i • Fin.snoc (α := fun _ => W) (⇑b) (∑ i, b i) i = 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simpa [c] using hg
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← add_smul] at hc
  have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent _ hc
  -- all coefficients agree up to the sign, and one of them is `0`
  have h2 : c (Fin.last _) = 0 := by
    have hj : c j = 0 := by simp [c]
    revert hj
    refine Fin.lastCases (fun h => h) (fun i h => ?_) j
    simpa [h] using h1 i
  intro i
  have h3 : ∀ k, c k = 0 := fun k => by
    refine Fin.lastCases h2 (fun i => ?_) k
    simpa [h2] using h1 i
  simpa [c] using h3 (j.succAbove i)

/-- Every projective space of dimension `n` has a frame. -/
theorem exists_frame (hW : finrank K W = n + 1) : ∃ p : Fin (n + 2) → ℙ K W, IsFrame p := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq K W hW
  have hs : ∑ i, b i ≠ 0 := fun h => by
    have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun _ => 1) (by simpa using h) 0
    exact one_ne_zero this
  refine ⟨Fin.snoc (α := fun _ => ℙ K W) (fun i => .mk K (b i) (b.ne_zero i)) (.mk K _ hs),
    isFrame_of_good b (fun i => ?_) ?_⟩
  · rw [Fin.snoc_castSucc]; exact ⟨_, rfl⟩
  · rw [Fin.snoc_last]; exact ⟨_, rfl⟩

theorem isPt_pmap {P : ℙ K W} {w : W} (h : IsPt P w) (T : W ≃ₗ[K] W') : IsPt (pmap T P) (T w) :=
  h.pmap T

/-- A projective map sends a frame to a frame. -/
theorem IsFrame.map {p : Fin (n + 2) → ℙ K W} (hp : IsFrame p) {g : ℙ K W → ℙ K W'}
    (hg : IsProjective g) : IsFrame fun i => g (p i) := by
  obtain ⟨T, rfl⟩ := hg
  intro j
  obtain ⟨v, hv, h⟩ := hp j
  exact ⟨fun i => T (v i), fun i => isPt_pmap (hv i) T, h.map' T.toLinearMap T.ker⟩

/-- *There is a map.* A linear bijection that sends good vectors to good vectors sends the first
frame to the second. -/
theorem maps_of_good {p : Fin (n + 2) → ℙ K W} {p' : Fin (n + 2) → ℙ K W'} {w : Fin (n + 1) → W}
    {w' : Fin (n + 1) → W'} (hw : ∀ i, IsPt (p i.castSucc) (w i))
    (hs : IsPt (p (Fin.last _)) (∑ i, w i)) (hw' : ∀ i, IsPt (p' i.castSucc) (w' i))
    (hs' : IsPt (p' (Fin.last _)) (∑ i, w' i)) {T : W ≃ₗ[K] W'} (hT : ∀ i, T (w i) = w' i)
    (i : Fin (n + 2)) : pmap T (p i) = p' i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h := isPt_pmap hs T
    simp only [map_sum, hT] at h
    exact h.eq hs'
  · exact (hT i ▸ isPt_pmap (hw i) T).eq (hw' i)

/-- *There is only one.* If `T` sends good vectors to good vectors and `S` sends the first frame to the
second, then `S = μ T`. -/
theorem proportional {p : Fin (n + 2) → ℙ K W} {p' : Fin (n + 2) → ℙ K W'}
    (b : Basis (Fin (n + 1)) K W) (b' : Basis (Fin (n + 1)) K W')
    (hb : ∀ i, IsPt (p i.castSucc) (b i)) (hs : IsPt (p (Fin.last _)) (∑ i, b i))
    (hb' : ∀ i, IsPt (p' i.castSucc) (b' i)) (hs' : IsPt (p' (Fin.last _)) (∑ i, b' i))
    {T S : W ≃ₗ[K] W'} (hT : ∀ i, T (b i) = b' i) (hS : ∀ i, pmap S (p i) = p' i) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ x, S x = μ • T x := by
  -- `S(w_i) = l_i w'_i` and `S(w) = μ w'`
  choose l _ hl using fun i => (hb' i).exists_smul (hS i.castSucc ▸ isPt_pmap (hb i) S)
  obtain ⟨μ, hμ, h⟩ := hs'.exists_smul (hS (Fin.last _) ▸ isPt_pmap hs S)
  -- compare the coefficients
  have h1 : ∑ i, (l i - μ) • b' i = 0 := by
    simp only [map_sum, hl, Finset.smul_sum] at h
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have h2 : ∀ i, l i = μ := fun i =>
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b'.linearIndependent _ h1 i)
  refine ⟨μ, hμ, fun x => ?_⟩
  have h3 : S.toLinearMap = μ • T.toLinearMap := b.ext fun i => by simp [hl, hT, h2]
  exact LinearMap.congr_fun h3 x

/-- Two linear bijections that send one frame to the same list differ by a factor. -/
theorem unique_up_to_factor (hW : finrank K W = n + 1) (hW' : finrank K W' = n + 1)
    {p : Fin (n + 2) → ℙ K W} {p' : Fin (n + 2) → ℙ K W'} (hp : IsFrame p) (hp' : IsFrame p')
    {S T : W ≃ₗ[K] W'} (hS : ∀ i, pmap S (p i) = p' i) (hT : ∀ i, pmap T (p i) = p' i) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ x, S x = μ • T x := by
  obtain ⟨b, hb, hs⟩ := exists_good hW hp
  obtain ⟨b', hb', hs'⟩ := exists_good hW' hp'
  have h0 : ∀ i, b.equiv b' (Equiv.refl _) (b i) = b' i := fun i => by simp
  obtain ⟨μ, hμ, h⟩ := proportional b b' hb hs hb' hs' h0 hS
  obtain ⟨ν, hν, h'⟩ := proportional b b' hb hs hb' hs' h0 hT
  exact ⟨μ * ν⁻¹, mul_ne_zero hμ (inv_ne_zero hν), fun x => by
    rw [h, h', smul_smul, mul_assoc, inv_mul_cancel₀ hν, mul_one]⟩

/-- **The theorem on frames.** -/
theorem frames (hW : finrank K W = n + 1) (hW' : finrank K W' = n + 1)
    {p : Fin (n + 2) → ℙ K W} {p' : Fin (n + 2) → ℙ K W'} (hp : IsFrame p) (hp' : IsFrame p') :
    ∃! g : ℙ K W → ℙ K W', IsProjective g ∧ ∀ i, g (p i) = p' i := by
  obtain ⟨b, hb, hs⟩ := exists_good hW hp
  obtain ⟨b', hb', hs'⟩ := exists_good hW' hp'
  have h0 : ∀ i, b.equiv b' (Equiv.refl _) (b i) = b' i := fun i => by simp
  have h1 := maps_of_good hb hs hb' hs' h0
  refine ⟨_, ⟨⟨_, rfl⟩, h1⟩, ?_⟩
  rintro _ ⟨⟨S, rfl⟩, hS⟩
  obtain ⟨μ, -, h⟩ := proportional b b' hb hs hb' hs' h0 hS
  exact pmap_eq_of_smul _ _ μ h

end

/-- The claim `m4`, for every field and every `n`; the case `n = 0`, which the page leaves out, is also
true. -/
theorem certificate (K W W' : Type*) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (n : ℕ) (hW : finrank K W = n + 1) (hW' : finrank K W' = n + 1) :
    -- good vectors: let `w_0, ..., w_n` and `x` be any vectors of the points of a frame. The `w_i`
    -- are a basis, `x = α_0 w_0 + ... + α_n w_n` in exactly one way, no `α_i` is `0`, and
    -- `α_i w_i` is a vector of the same point as `w_i`
    (∀ p : Fin (n + 2) → ℙ K W, IsFrame p → ∀ (w : Fin (n + 1) → W) (x : W),
      (∀ i, IsPt (p i.castSucc) (w i)) → IsPt (p (Fin.last _)) x →
      (∃ b : Basis (Fin (n + 1)) K W, ⇑b = w) ∧ (∃! α : Fin (n + 1) → K, x = ∑ i, α i • w i) ∧
      ∀ α : Fin (n + 1) → K, x = ∑ i, α i • w i →
        ∀ i, α i ≠ 0 ∧ IsPt (p i.castSucc) (α i • w i)) ∧
    -- let two frames be given
    ∀ (p : Fin (n + 2) → ℙ K W) (p' : Fin (n + 2) → ℙ K W'), IsFrame p → IsFrame p' →
      -- there is a map: if `x = w_0 + ... + w_n` and `x' = w'_0 + ... + w'_n`, there is exactly one
      -- linear bijection `T` with `T(w_i) = w'_i` for all `i`; it sends `x` to `x'` and the first
      -- frame to the second
      (∀ (w : Fin (n + 1) → W) (w' : Fin (n + 1) → W'),
        (∀ i, IsPt (p i.castSucc) (w i)) → IsPt (p (Fin.last _)) (∑ i, w i) →
        (∀ i, IsPt (p' i.castSucc) (w' i)) → IsPt (p' (Fin.last _)) (∑ i, w' i) →
        ∃! T : W ≃ₗ[K] W', (∀ i, T (w i) = w' i) ∧ T (∑ i, w i) = ∑ i, w' i ∧
          ∀ i, pmap T (p i) = p' i) ∧
      -- there is only one: two linear bijections that send the first frame to the second differ by a
      -- factor that is not `0`
      (∀ S T : W ≃ₗ[K] W', (∀ i, pmap S (p i) = p' i) → (∀ i, pmap T (p i) = p' i) →
        ∃ μ : K, μ ≠ 0 ∧ ∀ x, S x = μ • T x) ∧
      -- the theorem: exactly one projective map sends the first frame to the second
      ∃! g : ℙ K W → ℙ K W', IsProjective g ∧ ∀ i, g (p i) = p' i := by
  refine ⟨fun p hp w x hw hx => ⟨⟨_, frameBasis_coe hW hp hw⟩, ?_, fun α h i =>
    ⟨coeff_ne_zero hp hw hx h i, (hw i).smul (coeff_ne_zero hp hw hx h i)⟩⟩,
    fun p p' hp hp' => ⟨fun w w' hw hs hw' hs' => ?_, fun S T => unique_up_to_factor hW hW' hp hp',
      frames hW hW' hp hp'⟩⟩
  · have h : x = ∑ i, (frameBasis hW hp hw).repr x i • w i := by
      conv_lhs => rw [← (frameBasis hW hp hw).sum_repr x, frameBasis_coe]
    refine ⟨_, h, fun α hα => funext fun i => ?_⟩
    have h1 : ∑ i, (α i - (frameBasis hW hp hw).repr x i) • w i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← h, ← hα, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hp.first hw) _ h1 i)
  · let b := frameBasis hW hp hw
    let b' := frameBasis hW' hp' hw'
    have h0 : ∀ i, b.equiv b' (Equiv.refl _) (w i) = w' i := fun i => by
      have h := b.equiv_apply (b' := b') (i := i) (e := Equiv.refl _)
      simpa only [b, b', frameBasis_coe, Equiv.refl_apply] using h
    refine ⟨b.equiv b' (Equiv.refl _), ⟨h0, by simp only [map_sum, h0],
      maps_of_good hw hs hw' hs' h0⟩, ?_⟩
    rintro S ⟨hS, -, -⟩
    refine b.ext' fun i => ?_
    simp only [b, frameBasis_coe]
    exact (hS i).trans (h0 i).symm

end Arche.Developments.BoatInThePainting.Claim4
