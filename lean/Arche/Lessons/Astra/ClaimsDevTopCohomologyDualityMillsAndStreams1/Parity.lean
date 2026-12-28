import Arche.Lessons.SimplicialCohomology.Even
import Arche.Lessons.Singular.Duality

/-! Alternating forms and the parity of the Euler characteristic in dimensions two and six. -/
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Parity
open Module Arche.Lessons.Simplicial.Chains
open Arche.Lessons.Morse.HeightsSurface (IsSurface)
open Arche.Lessons.Morse.Paths (Connected)
open Arche.Lessons.SimplicialCohomology.Orientations (Orientation)

universe u v

theorem m5 :
    (∀ (k : Type u) [Field k] (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (b : LinearMap.BilinForm k W), (∀ x, b x x = 0) → (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) →
        Even (finrank k W)) ∧
    (∀ (V : Type) [Finite V] [LinearOrder V] (K : Complex V), IsSurface K → Connected K →
      ∀ o : Orientation K, o.Cancels →
        let χ := (Nat.card (Face K 1) : ℤ) - Nat.card (Face K 2) + Nat.card (Face K 3)
        Even χ ∧ χ ≤ 2) := by
  constructor
  · intro k _ W _ _ _ b alt nd
    refine (Arche.Lessons.Forms.Alternating.alternating b alt fun x _ hx => ?_).2
    by_contra h
    obtain ⟨y, hy⟩ := nd x h
    exact hy (hx y trivial)
  · intro V _ _ K hK conn o ho
    have h := (Arche.Lessons.SimplicialCohomology.Even.even.1 V K hK conn o ho).2.2.2.2
    rw [Arche.Lessons.Morse.SurfaceMatching.chiThree
      (Arche.Lessons.Morse.TorusHeights.dim hK)] at h
    exact h

open Arche.Lessons.SimplicialCohomology
open Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.SimplicialCohomology.CupFormula
open Arche.Lessons.Singular.Duality
open Arche.Lessons.Singular.Space (sp)
open Arche.Lessons.Singular.Local (Manifold)
open Arche.Lessons.Simplicial.Euler (alt)

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}

/-- Restrict a cocycle written on all formal simplices to the chain group of K. -/
private def restrict3 (K : Complex V) : coc ℚ K 3 →ₗ[ℚ] (chains ℚ K).ZC 3 where
  toFun a := ⟨a.val.comp (C ℚ K 4).subtype, Cx.mem_ZC.mpr fun x => by
    change a.val ((chains ℚ K).bd 3 x).val = 0
    rw [bd_val]
    exact a.property x.val x.property⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- Both presentations use the front and back tetrahedra in the increasing vertex order. -/
private lemma sameCup (a b : coc ℚ K 3) :
    cup (ofOrder K) (show 3 + 3 = 6 from rfl) (restrict3 K a).val (restrict3 K b).val =
      (Arche.Lessons.Singular.Cup.cup 3 a.val b.val).comp (C ℚ K 7).subtype := by
  apply (faceBasis ℚ K 7).ext
  intro t
  have hl : (ordered t.val).length = 6 + 1 := by simp [ordered, t.property.2]
  have hK : (ordered t.val).toFinset ∈ K.faces := by rw [ordered_set]; exact t.property.1
  have hs := ReducedChains.ordered_sorted t.val
  have e := Duality.bs_sx (R := ℚ) (s := t) _ hl hK hs (ordered_set t.val).symm
  change cup _ _ _ _ (DualEdges.bs ℚ t) = Arche.Lessons.Singular.Cup.cup 3 a.val b.val
    (DualEdges.bs ℚ t).val
  rw [DualEdges.bs_val, e, cup_apply _ _ _ _ _ hl hK hs,
    Arche.Lessons.Singular.Cup.cup, Basis.constr_basis]
  rfl

private def toClass (K : Complex V) : coc ℚ K 3 →ₗ[ℚ] (chains ℚ K).HC 3 :=
  (((chains ℚ K).BC 3).comap ((chains ℚ K).ZC 3).subtype).mkQ.comp (restrict3 K)

local instance : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis (basis ℚ)

/-- Pull the alternating degree-three pairing back along a linear choice of representatives.
Poincaré duality supplies a nonzero pairing for every nonzero class, for any such choice. -/
private lemma middle [Nonempty V] (M : Manifold (sp K) 6) {c : E ℚ V} (hK : c ∈ C ℚ K 7)
    (hc : d ℚ c = 0) (u : ∀ t ∈ K.faces, t.card = 7 → IsUnit ((basis ℚ).repr c t)) :
    Even (finrank ℚ (H ℚ K false 4)) := by
  let e : 3 + 3 = 6 := rfl
  have dim := ((partA M hK hc u e).choose.trans (last_iso K 3).choose).finrank_eq
  change Even (finrank ℚ (H ℚ K false (3+1)))
  rw [← dim]
  let π : coc ℚ K 3 →ₗ[ℚ] Coh ℚ K 3 := ((cob ℚ K 3).comap (coc ℚ K 3).subtype).mkQ
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have hs' (x : Coh ℚ K 3) : ccl (s x).property = x := LinearMap.congr_fun hs x
  let z : (chains ℚ K).Z 6 := ⟨⟨c,hK⟩, LinearMap.mem_ker.mpr (Subtype.ext (by
    rw [bd_val]; exact hc))⟩
  let f := (toClass K).comp s
  let B := ((CupFormula.prod (ofOrder K) e).compr₂
    ((Universal.pairing (chains ℚ K) 6).flip (Cx.hcl z))).compl₁₂ f f
  have altB (x) : B x x = 0 := by
    have h := Cup.exchange (ofOrder K) e e (f x) (f x)
    rw [show (-1 : ℚ)^(3*3) = -1 by norm_num, neg_one_smul] at h
    have he : B x x = -B x x := by
      change Universal.pairing _ 6 (CupFormula.prod _ e (f x) (f x)) _ =
        -Universal.pairing _ 6 (CupFormula.prod _ e (f x) (f x)) _
      nth_rewrite 1 [h]
      rw [map_neg, LinearMap.neg_apply]
    linarith
  refine m5.1 ℚ (Coh ℚ K 3) B altB fun x hx => ?_
  obtain ⟨y,hy⟩ := pairing M hK hc u e x hx
  refine ⟨y, ?_⟩
  change cup (ofOrder K) e (restrict3 K (s x)).val (restrict3 K (s y)).val z.val ≠ 0
  rw [sameCup]
  exact hy _ _ (s x).property (s y).property (hs' x) (hs' y)

/-- A rational orientation on a closed six-manifold makes its Euler characteristic even. -/
theorem m7 (K : Complex V)
    (M : ∀ x : sp K, ∃ O : Set (sp K), IsOpen O ∧ x ∈ O ∧
      Nonempty (O ≃ₜ EuclideanSpace ℝ (Fin 6)))
    (c : E ℚ V) (hK : c ∈ C ℚ K 7) (hc : d ℚ c = 0)
    (signs : ∀ t ∈ K.faces, t.card = 7 → (basis ℚ).repr c t = 1 ∨ (basis ℚ).repr c t = -1) :
    Even (alt (Nat.card V) (fun p => (Nat.card (Face K (p+1)) : ℤ))) := by
  rcases isEmpty_or_nonempty V with he|hne
  · rw [Nat.card_of_isEmpty]
    simp [alt]
  have u (t) (ht : t ∈ K.faces) (g : t.card = 7) : IsUnit ((basis ℚ).repr c t) := by
    rcases signs t ht g with h|h <;> simp [h]
  have hM : Manifold (sp K) 6 := M
  rw [(Arche.Lessons.Simplicial.Euler.certificate ℚ K).1]
  let f : ℕ → ℤ := fun p => finrank ℚ (H ℚ K false (p+1))
  have vanish (p : ℕ) (hp : 7 ≤ p ∨ Nat.card V ≤ p) : f p = 0 := by
    have empty (t) (ht : t ∈ K.faces) : t.card ≠ p+1 := by
      have hm := Arche.Lessons.Singular.Fundamental.cards hM t ht
      have hv := Finset.card_le_univ t
      rw [← Nat.card_eq_fintype_card] at hv
      omega
    have hz (z : Z ℚ K false (p+1)) : z = 0 :=
      Subtype.ext (Arche.Lessons.Singular.Fundamental.sc_none empty z.val z.property.1)
    have : Subsingleton (H ℚ K false (p+1)) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hz a, hz b]
    exact congrArg Nat.cast (finrank_zero_of_subsingleton (R := ℚ))
  have cut : alt (Nat.card V) f = alt 7 f := by
    unfold alt
    rcases le_total (Nat.card V) 7 with h|h
    · refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
      rw [vanish i (.inr (by simpa using hi)),mul_zero]
    · refine (Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_).symm
      rw [vanish i (.inl (by simpa using hi)),mul_zero]
  change Even (alt (Nat.card V) f)
  have symm (p q : ℕ) (h : p+q = 6) : f p = f q := congrArg Nat.cast (dims hM hK hc u h)
  have mid : Even (f 3) := (Int.even_natCast _).mpr (middle hM hK hc u)
  obtain ⟨r,hr⟩ := mid
  refine ⟨f 0 - f 1 + f 2 - r, ?_⟩
  rw [cut]
  simp only [alt, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [symm 6 0 rfl, symm 5 1 rfl, symm 4 2 rfl, hr]
  ring

end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Parity

