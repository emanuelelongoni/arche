import Arche.Lessons.ManifoldForms.Pieces
import Arche.Lessons.ManifoldForms.Edge

/-! Stokes' theorem on manifolds: Steps 3 and 4 of `geo.manifolds.stokes.proof` and the whole
statement. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Stokes
universe v
open Wedge Charts Space Forms Integral HalfSpace Orient Boundary Induced Pieces

/-- There are no forms of a degree above the dimension. -/
lemma top_zero {m k : ℕ} (h : m < k) (a : Λ (E m) k) : a = 0 := by
  ext v
  refine a.toAlternatingMap.map_linearDependent v fun hv => ?_
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at this
  omega

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (J n) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- Step 3, which is (c). -/
theorem not_exact [CompactSpace M] [Nonempty M] (hM : (J n).boundary M = ∅) (O : Orientation (J n) M) :
    ∃ w : M → Λ (E (n + 1)) (n + 1), Smooth (J n) w ∧ (∀ C : Cut O, C.int w = 1) ∧ d (J n) w = 0 ∧
      ¬∃ η, Smooth (J n) η ∧ d (J n) η = w := by
  obtain ⟨C⟩ := exists_cut O
  obtain ⟨w, h1, h2, h3⟩ := unit_form C
  refine ⟨w, h1, fun C' => (cuts_agree C' C h1 h2).trans h3, funext fun p => top_zero (by omega) _, ?_⟩
  rintro ⟨η, h4, rfl⟩
  rw [no_boundary C hM h4 (HasCompactSupport.of_compactSpace η)] at h3
  exact zero_ne_one h3

section
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N] {f : N → M}
  (hf : IsBoundary (n := n) f)
include hf

/-- Step 4: the pullback of `r^* w` to the boundary is `w`. -/
lemma pull_retract {r : M → N} (hr : ContMDiff (J n) (𝓡 n) ∞ r) (h : ∀ q, r (f q) = q) {k : ℕ}
    (w : N → Λ (E n) k) : pull (𝓡 n) (J n) f (pull (J n) (𝓡 n) r w) = w := by
  funext q
  have e : D (J n) (𝓡 n) r (f q) ∘L D (𝓡 n) (J n) f q = .id ℝ (E n) := by
    have h1 := mfderiv_comp q ((hr (f q)).mdifferentiableAt (by simp)) ((hf.smooth q).mdifferentiableAt (by simp))
    rw [show r ∘ f = id from funext h, mfderiv_id] at h1
    exact h1.symm
  change ((w (r (f q))).compContinuousLinearMap _).compContinuousLinearMap _ = w q
  rw [comp_comp', e, comp_id', h]

lemma d_retract {r : M → N} (hr : ContMDiff (J n) (𝓡 n) ∞ r) {w : N → Λ (E n) n} (hw : Smooth (𝓡 n) w) :
    d (J n) (pull (J n) (𝓡 n) r w) = 0 := by
  have h := congrArg Subtype.val (d_pb r hr ⟨w, mem_Ω.2 hw⟩)
  refine Eq.trans h (funext fun p => ?_)
  change ((dL n (⟨w, mem_Ω.2 hw⟩ : Ω (𝓡 n) N n)).1 (r p)).compContinuousLinearMap _ = 0
  rw [top_zero (by omega) ((dL n (⟨w, mem_Ω.2 hw⟩ : Ω (𝓡 n) N n)).1 (r p))]; rfl
end

lemma cut_zero (C : Cut (O : Orientation (J n) M)) : C.int 0 = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun i => by
    rw [show (fun p => C.ρ i p • (0 : M → Λ (E (n + 1)) (n + 1)) p) = 0 from funext fun p => smul_zero _, int_zero]

/-- Step 4, which is (d). -/
theorem no_retraction [CompactSpace M] {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N]
    [IsManifold (𝓡 n) ∞ N] {f : N → M} (hf : IsBoundary (n := n) f) (O : Orientation (J n) M)
    (hM : ((J n).boundary M).Nonempty) :
    ¬∃ r : M → N, ContMDiff (J n) (𝓡 n) ∞ r ∧ ∀ q, r (f q) = q := by
  rintro ⟨r, hr, h⟩
  obtain ⟨q0⟩ : Nonempty N := by
    obtain ⟨p, hp⟩ := hM
    rw [← hf.range] at hp
    exact ⟨hp.choose⟩
  have : T2Space N := hf.emb.t2Space
  have : SecondCountableTopology N := hf.emb.secondCountableTopology
  obtain ⟨C⟩ := exists_cut O
  by_cases hn : n = 0
  · subst hn
    classical
    let w : N → Λ (E 0) 0 := fun q => if q = q0 then num (E 0) 1 else 0
    have hw : Smooth (𝓡 0) w := fun φ _ x _ => by
      rw [show Charts.read (𝓡 0) φ w = fun _ => Charts.read (𝓡 0) φ w x from
        funext fun y => congrArg _ (Subsingleton.elim (α := E 0) y x)]
      exact contDiffWithinAt_const
    have h1 := stokes_one hf C (pull_smooth hr hw) (HasCompactSupport.of_compactSpace _)
    rw [d_retract hf hr hw, cut_zero, finsum_eq_single _ q0 fun q hq => ?_] at h1
    · have e : pull (J 0) (𝓡 0) r w (f q0) (fun _ => 0) = 1 := by
        change w (r (f q0)) _ = 1
        rw [h]; simp only [w, ite_true]; rfl
      rw [e, mul_one] at h1
      unfold sgn at h1
      split_ifs at h1 <;> norm_num at h1
    · have e : pull (J 0) (𝓡 0) r w (f q) (fun _ => 0) = 0 := by
        change w (r (f q)) _ = 0
        rw [h]; simp only [w, hq, ite_false]; rfl
      rw [e, mul_zero]
  · have : Nonempty N := ⟨q0⟩
    obtain ⟨C'⟩ := exists_cut (bd hf hn O)
    obtain ⟨w, h1, h2, h3⟩ := unit_form C'
    have h4 := stokes hf hn C C' (pull_smooth hr h1) (HasCompactSupport.of_compactSpace _)
    rw [d_retract hf hr h1, cut_zero, pull_retract hf hr h, h3] at h4
    exact zero_ne_one h4

/-- `geo.manifolds.stokes.proof`. Let `M` be an oriented manifold of dimension `m = n + 1` with
boundary, modelled on `{0 ≤ x_1}`. The boundary is a manifold of dimension `n`, and `f : N → M`
denotes any manifold of dimension `n` with a smooth embedding onto the boundary. (a) The integral does
not depend on the charts and on the partition of unity. (b) Stokes' theorem, where for `m ≥ 2` the
boundary has the orientation with an outward vector first, and for `m = 1` the integral over the
boundary is the sum with signs. (c) On a compact manifold without boundary there is a closed form
with the integral `1` that is not exact. (d) There is no smooth retraction onto the boundary. -/
theorem certificate (O : Orientation (J n) M) :
    IsBoundary (n := n) (Subtype.val : (J n).boundary M → M) ∧
    -- (a)
    (Nonempty (Cut O) ∧ ∀ w : M → Λ (E (n + 1)) (n + 1), Smooth (J n) w → HasCompactSupport w →
      (∀ C : Cut O, ∀ κ ∈ O.Pos, tsupport w ⊆ κ.φ.source → C.int w = κ.int w) ∧
      ∀ C C' : Cut O, C.int w = C'.int w) ∧
    -- (b)
    (∀ (N : Type v) [TopologicalSpace N] [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N] (f : N → M)
      (hf : IsBoundary (n := n) f),
      (n ≠ 0 → ∃ O' : Orientation (𝓡 n) N, O'.Pos = {ψ | Positive hf O ψ} ∧ Nonempty (Cut O') ∧
        ∀ (C : Cut O) (C' : Cut O') (w : M → Λ (E (n + 1)) n), Smooth (J n) w → HasCompactSupport w →
          C.int (d (J n) w) = C'.int (pull (𝓡 n) (J n) f w)) ∧
      (n = 0 → ∀ (C : Cut O) (w : M → Λ (E (n + 1)) n), Smooth (J n) w → HasCompactSupport w →
        C.int (d (J n) w) = ∑ᶠ q : N, sgn O (f q) * w (f q) (fun _ => 0))) ∧
    ((J n).boundary M = ∅ → ∀ (C : Cut O) (w : M → Λ (E (n + 1)) n), Smooth (J n) w →
      HasCompactSupport w → C.int (d (J n) w) = 0) ∧
    -- (c)
    (CompactSpace M → Nonempty M → (J n).boundary M = ∅ →
      ∃ w : M → Λ (E (n + 1)) (n + 1), Smooth (J n) w ∧ (∀ C : Cut O, C.int w = 1) ∧ d (J n) w = 0 ∧
        ¬∃ η, Smooth (J n) η ∧ d (J n) η = w) ∧
    -- (d)
    (CompactSpace M → ((J n).boundary M).Nonempty → ∀ (N : Type v) [TopologicalSpace N]
      [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N] (f : N → M), IsBoundary (n := n) f →
      ¬∃ r : M → N, ContMDiff (J n) (𝓡 n) ∞ r ∧ ∀ q, r (f q) = q) := by
  refine ⟨Edge.isBoundary, ⟨exists_cut O, fun w h1 h2 => ⟨fun C κ hκ hs => (one_chart C hκ h1 h2 hs).symm,
    fun C C' => cuts_agree C C' h1 h2⟩⟩, fun N _ _ _ f hf => ⟨fun hn => ?_, fun hn => ?_⟩,
    fun hM C w h1 h2 => no_boundary C hM h1 h2, fun _ _ hM => not_exact hM O,
    fun _ hM N _ _ _ f hf => no_retraction hf O hM⟩
  · have : T2Space N := hf.emb.t2Space
    have : SecondCountableTopology N := hf.emb.secondCountableTopology
    exact ⟨bd hf hn O, rfl, exists_cut _, fun C C' w h1 h2 => stokes hf hn C C' h1 h2⟩
  · subst hn
    exact fun C w h1 h2 => stokes_one hf C h1 h2

end Arche.Lessons.ManifoldForms.Stokes
