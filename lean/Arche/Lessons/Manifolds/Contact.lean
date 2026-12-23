import Arche.Lessons.Manifolds.Frobenius
import Arche.Lessons.Manifolds.ReachEverything

/-! The planes `c = y a` in space are not tangent to surfaces. -/

noncomputable section
open Set Filter Function VectorField
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.Frobenius
open Arche.Lessons.Manifolds.ReachEverything (Space plane mem_plane)
namespace Arche.Lessons.Manifolds.Contact

/-- `X = ∂₁ + y ∂₃`. -/
def X (p : Space) : Space := (1, 0, p.2.1)

/-- `Y = ∂₂`. -/
def Y (_ : Space) : Space := (0, 1, 0)

/-- The planes as subspaces of the tangent spaces. -/
abbrev E (p : Space) : Submodule ℝ (TangentSpace 𝓘(ℝ, Space) p) := plane p

lemma X_mem (p : Space) : X p ∈ plane p := by simp [mem_plane, X]
lemma Y_mem (p : Space) : Y p ∈ plane p := by simp [mem_plane, Y]

/-- The planes are spanned by the values of `X` and `Y`. -/
lemma span_eq (p : Space) : Submodule.span ℝ (range ![X p, Y p]) = plane p := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact X_mem p
    · exact Y_mem p
  · intro v hv
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![v.1, v.2.1], ?_⟩
    rw [mem_plane] at hv
    ext <;> simp [X, Y, hv, mul_comm]

lemma independent (p : Space) : LinearIndependent ℝ ![X p, Y p] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : Space => v.2.1) h
  simp [X, Y] at h1 h2
  exact ⟨h1, h2⟩

lemma X_smooth : ContDiff ℝ ∞ X := by unfold X; fun_prop
lemma Y_smooth : ContDiff ℝ ∞ Y := contDiff_const

/-- `E` is a smooth field of planes. -/
lemma planeField : PlaneField 𝓘(ℝ, Space) 2 E where
  dim p := by
    change Module.finrank ℝ (plane p) = 2
    rw [← span_eq p, finrank_span_eq_card (independent p), Fintype.card_fin]
  smooth p := by
    refine ⟨univ, isOpen_univ, mem_univ _, ![X, Y], fun i q _ => ?_, fun q _ => ?_⟩
    · fin_cases i
      · exact contMDiffAt_vectorSpace_iff_contDiffAt.2 X_smooth.contDiffAt
      · exact contMDiffAt_vectorSpace_iff_contDiffAt.2 Y_smooth.contDiffAt
    · refine Eq.trans ?_ (span_eq q)
      congr 2
      ext i; fin_cases i <;> rfl

/-- `[X, Y] = DY X - DX Y = -∂₃`. -/
lemma bracket (p : Space) : lieBracket ℝ X Y p = (0, 0, -1) := by
  have hX : HasFDerivAt X ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have hY : HasFDerivAt Y (0 : Space →L[ℝ] Space) p := hasFDerivAt_const _ _
  rw [lieBracket_eq]
  change fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) = _
  rw [hX.fderiv, hY.fderiv]
  simp [Y]

/-- The bracket is not in the plane at any point. -/
lemma bracket_notMem (p : Space) : lieBracket ℝ X Y p ∉ plane p := by
  rw [bracket, mem_plane]; norm_num

lemma mbracket (p : Space) : mlieBracket 𝓘(ℝ, Space) X Y p = lieBracket ℝ X Y p := by
  have h := congrFun (mlieBracketWithin_univ (I := 𝓘(ℝ, Space)) (V := X) (W := Y)) p
  exact h.symm.trans ((congrFun (mlieBracketWithin_eq_lieBracketWithin (V := X) (W := Y)
    (s := univ)) p).trans (congrFun lieBracketWithin_univ p))

lemma not_involutive : ¬ Involutive (I := 𝓘(ℝ, Space)) E := fun h => by
  have := h univ isOpen_univ X Y
    (fun q _ => contMDiffAt_vectorSpace_iff_contDiffAt.2 X_smooth.contDiffAt)
    (fun q _ => contMDiffAt_vectorSpace_iff_contDiffAt.2 Y_smooth.contDiffAt)
    (fun q _ => X_mem q) (fun q _ => Y_mem q) 0 (mem_univ _)
  rw [mbracket] at this
  exact bracket_notMem 0 this

/-- No surface, however small, has the planes as its tangent planes. -/
lemma no_surface (L : Set Space) (hL : IsSubmanifold 𝓘(ℝ, Space) 2 1 L) (hne : L.Nonempty) :
    ¬ ∀ q ∈ L, TangentVectors 𝓘(ℝ, Space) L q = E q := fun hT => by
  obtain ⟨p, hp⟩ := hne
  have := bracket_tangent (X := X) (Y := Y) hL isOpen_univ
    (fun q _ => contMDiffAt_vectorSpace_iff_contDiffAt.2 X_smooth.contDiffAt)
    (fun q _ => contMDiffAt_vectorSpace_iff_contDiffAt.2 Y_smooth.contDiffAt)
    (fun q hq => by rw [hT q hq.1]; exact X_mem q)
    (fun q hq => by rw [hT q hq.1]; exact Y_mem q) ⟨hp, mem_univ p⟩
  rw [hT p hp, mbracket] at this
  exact bracket_notMem p this

/-- One moves from `p` to `q` in the time `t` along the field `V`. -/
def Along (V : Space → Space) (t : ℝ) (p q : Space) : Prop :=
  ∃ c : ℝ → Space, (∀ s, HasDerivAt c (V (c s)) s) ∧ c 0 = p ∧ c t = q

lemma along_X (x y z t : ℝ) : Along X t (x, y, z) (x + t, y, z + t * y) := by
  refine ⟨fun s => (x + s, y, z + s * y), fun s => ?_, by simp, rfl⟩
  have := ((hasDerivAt_id s).const_add x).prodMk
    ((hasDerivAt_const s y).prodMk (((hasDerivAt_id s).mul_const y).const_add z))
  simpa [X] using this

lemma along_Y (x y z t : ℝ) : Along Y t (x, y, z) (x, y + t, z) := by
  refine ⟨fun s => (x, y + s, z), fun s => ?_, by simp, rfl⟩
  exact (hasDerivAt_const s x).prodMk (((hasDerivAt_id s).const_add y).prodMk
    (hasDerivAt_const s z))

/-- geo.manifolds.eg-contact. (1) The planes are spanned by `X` and `Y` and form a smooth field;
all contain the direction of the `y`-axis, and for `y = 0` they are horizontal. (2) The bracket is
`-∂₃`, which is in none of the planes. (3) So the field is not involutive and by the theorem of
Frobenius not integrable, in both senses. (4) It is not tangent to any surface. (5) The four moves
along `Y`, `X`, `-Y`, `-X` end one unit higher. -/
theorem contact :
    (PlaneField 𝓘(ℝ, Space) 2 E ∧ (∀ p, Submodule.span ℝ (range ![X p, Y p]) = plane p) ∧
      ∀ p v : Space, p.2.1 = 0 → (v ∈ plane p ↔ v.2.2 = 0)) ∧
    (∀ p, lieBracket ℝ X Y p = (0, 0, -1) ∧ lieBracket ℝ X Y p ∉ plane p) ∧
    (¬ Involutive (I := 𝓘(ℝ, Space)) E ∧ ¬ HasFlatCharts (I := 𝓘(ℝ, Space)) 2 1 E ∧
      ¬ HasLeaves (I := 𝓘(ℝ, Space)) 2 1 E) ∧
    (∀ L : Set Space, IsSubmanifold 𝓘(ℝ, Space) 2 1 L → L.Nonempty →
      ¬ ∀ q ∈ L, TangentVectors 𝓘(ℝ, Space) L q = E q) ∧
    ((∀ p, X p ∈ plane p ∧ Y p ∈ plane p) ∧ Along Y 1 (0, 0, 0) (0, 1, 0) ∧
      Along X 1 (0, 1, 0) (1, 1, 1) ∧ Along Y (-1) (1, 1, 1) (1, 0, 1) ∧
      Along X (-1) (1, 0, 1) (0, 0, 1)) := by
  have F := (frobenius (l := 1) planeField (by simp [Module.finrank_prod])).1
  refine ⟨⟨planeField, span_eq, fun p v h => by rw [mem_plane, h, zero_mul]⟩,
    fun p => ⟨bracket p, bracket_notMem p⟩, ⟨not_involutive,
      fun h => not_involutive ((F.out 1 2).2 h), fun h => not_involutive ((F.out 1 3).2 h)⟩,
    no_surface, fun p => ⟨X_mem p, Y_mem p⟩, ?_, ?_, ?_, ?_⟩
  · simpa using along_Y 0 0 0 1
  · simpa using along_X 0 1 0 1
  · simpa using along_Y 1 1 1 (-1)
  · simpa using along_X 1 0 1 (-1)

end Arche.Lessons.Manifolds.Contact
