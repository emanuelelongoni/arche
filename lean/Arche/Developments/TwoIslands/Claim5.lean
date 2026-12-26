import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoIslands.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.spec.pieces.two-islands`, stated in the problem "The old
pieces". `C(X, ℝ)` is the ring of the continuous real functions on `X`.
-/

variable {X : Type*} [TopologicalSpace X]

/-- `X` is the union of the two closed sets `A` and `B`, which are not empty and have no common point. -/
def Splits (A B : Set X) : Prop :=
  IsClosed A ∧ IsClosed B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = Set.univ

/-- Restriction of a function to `A` and to `B`. -/
def restrict (A B : Set X) : C(X, ℝ) →+* C(A, ℝ) × C(B, ℝ) where
  toFun f := (f.restrict A, f.restrict B)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Two continuous functions on the pieces are the restrictions of exactly one on the whole space. -/
theorem restrict_bijective {A B : Set X} (h : Splits A B) : Function.Bijective (restrict A B) := by
  classical
  obtain ⟨hA, hB, -, -, hd, hu⟩ := h
  have hc : B = Aᶜ := (IsCompl.of_eq hd hu).compl_eq.symm
  constructor
  · intro f g hfg
    ext x
    rcases (hu ▸ Set.mem_univ x : x ∈ A ∪ B) with hx | hx
    · exact DFunLike.congr_fun (congrArg Prod.fst hfg) ⟨x, hx⟩
    · exact DFunLike.congr_fun (congrArg Prod.snd hfg) ⟨x, hx⟩
  · rintro ⟨f, g⟩
    have hx : ∀ x, x ∉ A → x ∈ B := fun x h => hc ▸ h
    let F : X → ℝ := fun x => if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, hx x h⟩
    have eA : ∀ x : A, F x = f x := by
      rintro ⟨x, h⟩
      simp [F, h]
    have eB : ∀ x : B, F x = g x := by
      rintro ⟨x, h⟩
      have : x ∉ A := by rw [hc] at h; exact h
      simp [F, this]
    have hF : Continuous F := by
      rw [← continuousOn_univ, ← hu]
      exact ContinuousOn.union_of_isClosed
        (continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => (eA x).symm))
        (continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun x => (eB x).symm)) hA hB
    exact ⟨⟨F, hF⟩, Prod.ext (ContinuousMap.ext fun x => eA x)
      (ContinuousMap.ext fun x => eB x)⟩

/-- The claim `m5`. -/
theorem certificate (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ((∃ A B : Set X, Splits A B) ↔ ∃ e : C(X, ℝ), e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    (∀ A B : Set X, Splits A B → ∃ φ : C(X, ℝ) ≃+* C(A, ℝ) × C(B, ℝ),
      ∀ f : C(X, ℝ), φ f = (f.restrict A, f.restrict B)) := by
  refine ⟨⟨?_, ?_⟩, fun A B h => ⟨RingEquiv.ofBijective _ (restrict_bijective h), fun f => rfl⟩⟩
  · rintro ⟨A, B, h⟩
    -- the function that is `0` on `A` and `1` on `B`
    obtain ⟨e, he⟩ := (restrict_bijective h).2 (0, 1)
    refine ⟨e, (restrict_bijective h).1 ?_, ?_, ?_⟩
    · rw [map_pow, he]
      ext <;> simp
    · rintro rfl
      obtain ⟨b, hb⟩ := h.2.2.2.1
      have := DFunLike.congr_fun (congrArg Prod.snd he) ⟨b, hb⟩
      exact zero_ne_one this
    · rintro rfl
      obtain ⟨a, ha⟩ := h.2.2.1
      have := DFunLike.congr_fun (congrArg Prod.fst he) ⟨a, ha⟩
      exact one_ne_zero this
  · rintro ⟨e, he, h0, h1⟩
    have hv : ∀ x, e x = 0 ∨ e x = 1 := fun x => by
      have : e x ^ 2 = e x := DFunLike.congr_fun he x
      have : e x * (e x - 1) = 0 := by linear_combination this
      exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
    refine ⟨e ⁻¹' {0}, e ⁻¹' {1}, isClosed_singleton.preimage e.continuous,
      isClosed_singleton.preimage e.continuous, ?_, ?_, ?_, Set.eq_univ_of_forall hv⟩
    · by_contra hn
      exact h1 (ContinuousMap.ext fun x => (hv x).resolve_left fun h => hn ⟨x, h⟩)
    · by_contra hn
      exact h0 (ContinuousMap.ext fun x => (hv x).resolve_right fun h => hn ⟨x, h⟩)
    · refine Set.eq_empty_of_forall_notMem fun x hx => zero_ne_one (α := ℝ) ?_
      exact (hx.1 : e x = 0).symm.trans hx.2

end Arche.Developments.TwoIslands.Claim5
