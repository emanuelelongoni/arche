import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim03

open Matrix Module

variable {p : ℕ} [Fact p.Prime]

/-- The space of dimension three over the field with `p` elements. -/
abbrev V (p : ℕ) := Fin 3 → ZMod p

/-- The image `g E` of a subspace. -/
abbrev image (g : GL (Fin 3) (ZMod p)) (E : Submodule (ZMod p) (V p)) :
    Submodule (ZMod p) (V p) := E.map (mulVecLin g.1)

lemma image_one (E : Submodule (ZMod p) (V p)) : image 1 E = E := by
  simp [image, mulVecLin_one]

lemma image_mul (g h : GL (Fin 3) (ZMod p)) (E : Submodule (ZMod p) (V p)) :
    image (g * h) E = image g (image h E) := by
  rw [image, Units.val_mul, mulVecLin_mul, Submodule.map_comp]

lemma injective (g : GL (Fin 3) (ZMod p)) : Function.Injective (mulVecLin g.1) := by
  intro v w h
  have := congrArg ((g⁻¹).1 *ᵥ ·) h
  simpa [mulVec_mulVec] using this

lemma finrank_image (g : GL (Fin 3) (ZMod p)) (E : Submodule (ZMod p) (V p)) :
    finrank (ZMod p) (image g E) = finrank (ZMod p) E :=
  (Submodule.equivMapOfInjective _ (injective g) E).finrank_eq.symm

/-- The planes that contain `L`. -/
abbrev Planes (L : Submodule (ZMod p) (V p)) :=
  {E : Submodule (ZMod p) (V p) // L ≤ E ∧ finrank (ZMod p) E = 2}

/-- A plane through the line `L` is a line in the two-dimensional quotient by `L`, so there are
`p + 1` of them. -/
lemma card_planes (L : Submodule (ZMod p) (V p)) (hL : finrank (ZMod p) L = 1) :
    Nat.card (Planes L) = p + 1 := by
  have hq : finrank (ZMod p) (V p ⧸ L) = 2 := by
    have := L.finrank_quotient_add_finrank
    rw [hL, finrank_fin_fun] at this
    omega
  have hdim (W : Submodule (ZMod p) (V p ⧸ L)) :
      finrank (ZMod p) (W.comap L.mkQ) = finrank (ZMod p) W + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ.comp (W.comap L.mkQ).subtype)
    have h1 : LinearMap.range (L.mkQ.comp (W.comap L.mkQ).subtype) = W := by
      rw [LinearMap.range_comp, Submodule.range_subtype,
        Submodule.map_comap_eq_of_surjective L.mkQ_surjective]
    have h2 : LinearMap.ker (L.mkQ.comp (W.comap L.mkQ).subtype) =
        L.comap (W.comap L.mkQ).subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [h1, h2, (Submodule.comapSubtypeEquivOfLe (L.le_comap_mkQ W)).finrank_eq, hL] at h
    exact h.symm
  have hl := Projectivization.card_of_finrank_two (ZMod p) (V p ⧸ L) hq
  rw [Nat.card_congr (Projectivization.equivSubmodule (ZMod p) (V p ⧸ L)), Nat.card_zmod] at hl
  rw [← hl]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun W => ⟨W.1.comap L.mkQ, L.le_comap_mkQ _, by rw [hdim, W.2]⟩) ⟨fun W W' h => ?_,
      fun E => ?_⟩)).symm
  · exact Subtype.ext (Submodule.comap_injective_of_surjective L.mkQ_surjective
      (congrArg Subtype.val h))
  · have h1 : (E.1.map L.mkQ).comap L.mkQ = E.1 := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr E.2.1]
    refine ⟨⟨E.1.map L.mkQ, ?_⟩, Subtype.ext h1⟩
    have h2 := hdim (E.1.map L.mkQ)
    rw [h1, E.2.2] at h2
    omega

/-- Let `P` be a group of invertible `3 × 3` matrices over the field with `p` elements whose order
is a power of `p`. Then `P` keeps some line `L` through `0`; and whenever `P` keeps a line `L`,
there are `p + 1` planes that contain `L`, and `P` keeps one of them. -/
theorem certificate (P : Subgroup (GL (Fin 3) (ZMod p))) {k : ℕ} (hP : Nat.card P = p ^ k) :
    (∃ L : Submodule (ZMod p) (V p), finrank (ZMod p) L = 1 ∧
      ∀ g ∈ P, L.map (mulVecLin g.1) = L) ∧
    ∀ L : Submodule (ZMod p) (V p), finrank (ZMod p) L = 1 →
      (∀ g ∈ P, L.map (mulVecLin g.1) = L) →
      Nat.card {E : Submodule (ZMod p) (V p) // L ≤ E ∧ finrank (ZMod p) E = 2} = p + 1 ∧
      ∃ E : Submodule (ZMod p) (V p), (L ≤ E ∧ finrank (ZMod p) E = 2) ∧
        ∀ g ∈ P, E.map (mulVecLin g.1) = E := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p P := IsPGroup.of_card hP
  constructor
  · -- the number of fixed vectors is a multiple of `p`, and `0` is fixed
    let act : MulAction P (V p) :=
      { smul := fun g v => g.1.1 *ᵥ v
        one_smul := fun v => one_mulVec v
        mul_smul := fun g h v => (mulVec_mulVec v g.1.1 h.1.1).symm }
    have hd : p ∣ Nat.card (V p) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      exact dvd_pow_self p three_ne_zero
    obtain ⟨v, hv, h0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V p) hd
      (a := 0) (fun g => mulVec_zero g.1.1)
    refine ⟨Submodule.span (ZMod p) {v}, finrank_span_singleton h0.symm, fun g hg => ?_⟩
    have hgv : g.1 *ᵥ v = v := hv ⟨g, hg⟩
    rw [Submodule.map_span, Set.image_singleton, mulVecLin_apply, hgv]
  · intro L hL hK
    have hc := card_planes L hL
    refine ⟨hc, ?_⟩
    -- `P` moves the `p + 1` planes, and `p` does not divide their number
    let act : MulAction P (Planes L) :=
      { smul := fun g E => ⟨image g.1 E.1,
          (hK g.1 g.2).ge.trans (Submodule.map_mono E.2.1),
          (finrank_image g.1 E.1).trans E.2.2⟩
        one_smul := fun E => Subtype.ext (image_one E.1)
        mul_smul := fun g h E => Subtype.ext (image_mul g.1 h.1 E.1) }
    obtain ⟨E, hE⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card (Planes L) (by
      rw [hc]
      intro h
      exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right dvd_rfl).mp h)))
    exact ⟨E.1, E.2, fun g hg => congrArg Subtype.val (hE ⟨g, hg⟩)⟩

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim03
