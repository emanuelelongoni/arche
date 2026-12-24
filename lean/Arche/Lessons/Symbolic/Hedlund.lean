import Arche.Lessons.Symbolic.Subshift

/-! Block codes are the continuous maps that commute with the shift. -/

open Set Filter Topology Uniformity
open Arche.Lessons.Symbolic.Subshift
namespace Arche.Lessons.Symbolic.Hedlund

variable {A B : Type}

/-- The map `φ` is given by `Φ : L_{2r+1}(X) → B` on the windows `[i-r, i+r]`. -/
def GivenBy {X : Set (Seq A)} {Y : Set (Seq B)} (φ : X → Y) (r : ℕ)
    (Φ : Ln X (2 * r + 1) → B) : Prop :=
  ∀ (x : X) (i : ℤ), (φ x).1 i = Φ ⟨word x.1 (i - r) (2 * r + 1), word_mem x.2 _ _⟩

/-- A block code. -/
def IsBlockCode {X : Set (Seq A)} {Y : Set (Seq B)} (φ : X → Y) : Prop :=
  ∃ (r : ℕ) (Φ : Ln X (2 * r + 1) → B), GivenBy φ r Φ

/-- Step 1: a block code is continuous and commutes with the shift. -/
theorem blockCode_continuous {X : Set (Seq A)} {Y : Set (Seq B)} {φ : X → Y}
    (h : IsBlockCode φ) : Continuous φ ∧ Commutes φ := by
  obtain ⟨r, Φ, h⟩ := h
  constructor
  · -- agreement on `[-n-r, n+r]` gives agreement of the images on `[-n, n]`
    refine continuous_iff.mpr fun x n => ⟨n + r, fun y e i a b => ?_⟩
    rw [h, h]
    refine congrArg Φ (Subtype.ext (word_eq_iff.mpr fun k hk => e _ ?_ ?_)) <;>
      push_cast <;> omega
  · intro x hx
    funext i
    change _ = (φ x).1 (i + 1)
    rw [h, h]
    exact congrArg Φ (Subtype.ext (word_eq_iff.mpr fun k _ => congrArg x.1 (by ring)))

/-- Step 2: a continuous map that commutes with the shift is a block code. -/
theorem blockCode_of_continuous [Finite A] {X : Set (Seq A)} {Y : Set (Seq B)}
    (hX : IsSubshift X) {φ : X → Y} (hc : Continuous φ)
    (hs : Commutes φ) : IsBlockCode φ := by
  -- `X` is compact, so `φ` is uniformly continuous
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX.1.isCompact
  have uc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ x y : X, Agree r x.1 y.1 → (φ x).1 0 = (φ y).1 0 := by
    have b : (𝓤 X).HasBasis (fun _ : ℕ => True) (fun n => {p : X × X | Agree n p.1.1 p.2.1}) :=
      uniformity_basis.comap _
    have u := (b.tendsto_iff uniformity_basis).mp (uniformContinuous_subtypeVal.comp uc) 0 trivial
    obtain ⟨r, -, hr⟩ := u
    exact ⟨r, fun x y e => hr (x, y) e 0 (by simp) (by simp)⟩
  -- the member at the place `0` is a function of the central word
  have ex (w : Ln X (2 * r + 1)) : ∃ x : X, word x.1 (-r) (2 * r + 1) = w.1 := by
    obtain ⟨x, hx, e⟩ := exists_word_at hX w.2 (-r)
    exact ⟨⟨x, hx⟩, e⟩
  choose s hw using ex
  refine ⟨r, fun w => (φ (s w)).1 0, fun x i => ?_⟩
  -- the shift carries this to the place `i`
  have tr (a : ℤ) : (φ ⟨translate a x.1, translate_mem hX x.2 a⟩).1 = translate a (φ x).1 := by
    have step (a : ℤ) : (φ ⟨translate (a + 1) x.1, translate_mem hX x.2 _⟩).1 =
        shift (φ ⟨translate a x.1, translate_mem hX x.2 a⟩).1 := by
      rw [← hs _ (shift_mem hX (translate_mem hX x.2 a))]
      refine congrArg (fun z => (φ z).1) (Subtype.ext (funext fun j => congrArg x.1 ?_))
      ring
    induction a with
    | zero =>
      have (C : Type) (z : Seq C) : translate 0 z = z := funext fun j => congrArg z (add_zero j)
      simp only [this]
    | succ n ih =>
      rw [step, ih]
      exact funext fun j => congrArg (φ x).1 (by ring)
    | pred n ih =>
      refine shiftHomeo.injective ((step _).symm.trans ?_)
      simp only [sub_add_cancel, ih]
      exact funext fun j => congrArg (φ x).1 (by ring)
  have e := congrFun (tr i) 0
  rw [show translate i (φ x).1 0 = (φ x).1 i from congrArg (φ x).1 (zero_add i)] at e
  rw [← e]
  refine hr _ _ (agree_iff_word.mpr ?_)
  rw [hw]
  exact (word_translate _ _ _ _).trans (congrArg (word x.1 · _) (by ring))

/-- Step 3: the inverse of a bijective block code is a block code, and bijective block codes are
homeomorphisms. -/
theorem inverse [Finite A] [Finite B] {X : Set (Seq A)} {Y : Set (Seq B)}
    (hX : IsSubshift X) (hY : IsSubshift Y) (φ : X ≃ Y) (h : IsBlockCode φ) :
    IsConjugacy φ ∧ IsBlockCode φ.symm := by
  obtain ⟨hc, hs⟩ := blockCode_continuous h
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX.1.isCompact
  have hh : IsHomeomorph φ := isHomeomorph_iff_continuous_bijective.mpr ⟨hc, φ.bijective⟩
  refine ⟨⟨hh, hs⟩, blockCode_of_continuous hY ?_ fun y m => ?_⟩
  · exact (Homeomorph.symm (hh.homeomorph φ)).continuous.congr fun y =>
      φ.injective ((hh.homeomorph φ).apply_symm_apply y |>.trans (φ.apply_symm_apply y).symm)
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have e : (⟨shift (φ x).1, m⟩ : Y) = φ ⟨shift x.1, shift_mem hX x.2⟩ :=
      Subtype.ext (hs x _).symm
    rw [e, φ.symm_apply_apply, φ.symm_apply_apply]

/-- top.symbolic.hedlund.proof, both parts. -/
theorem hedlund [Finite A] [Finite B] {X : Set (Seq A)} {Y : Set (Seq B)}
    (hX : IsSubshift X) (hY : IsSubshift Y) :
    (∀ φ : X → Y, IsBlockCode φ ↔ Continuous φ ∧ Commutes φ) ∧
    (∀ φ : X ≃ Y, IsBlockCode φ → IsBlockCode φ.symm) ∧
    (∀ φ : X → Y, IsConjugacy φ ↔ Function.Bijective φ ∧ IsBlockCode φ) := by
  refine ⟨fun φ => ⟨blockCode_continuous, fun h => blockCode_of_continuous hX h.1 h.2⟩,
    fun φ h => (inverse hX hY φ h).2, fun φ => ⟨fun h => ⟨h.1.bijective, ?_⟩, fun h => ?_⟩⟩
  · exact blockCode_of_continuous hX h.1.continuous h.2
  · exact (inverse hX hY (Equiv.ofBijective φ h.1) h.2).1

end Arche.Lessons.Symbolic.Hedlund
