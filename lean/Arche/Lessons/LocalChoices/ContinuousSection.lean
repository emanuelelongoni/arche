import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! # top.choices.continuous-section.proof: a continuous choice of representatives respects products -/

namespace Arche.Lessons.LocalChoices.ContinuousSection

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- `Q` is not the union of two disjoint nonempty open sets. -/
def Connected (Q : Type*) [TopologicalSpace Q] : Prop :=
  ¬ ∃ A B : Set Q, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = Set.univ

/-- The error `c(x) = s(x) s(y) s(xy)⁻¹` of a section, for a fixed second factor `y`. -/
def error (s : Q → G) (y x : Q) : G := s x * s y * (s (x * y))⁻¹

/-- Step 1. The error is continuous. -/
lemma error_continuous {s : Q → G} (hs : Continuous s) (y : Q) : Continuous (error s y) :=
  (hs.mul continuous_const).mul (hs.comp (continuous_id.mul continuous_const)).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Q] [IsTopologicalGroup Q] in
/-- Step 1. The error has its values in the kernel. -/
lemma error_mem (p : G →* Q) {s : Q → G} (sec : ∀ x, p (s x) = x) (y x : Q) :
    error s y x ∈ p.ker := by
  rw [MonoidHom.mem_ker, error, map_mul, map_mul, map_inv, sec, sec, sec, mul_inv_cancel]

/-- Step 2. The error is constant with the value `1`. -/
lemma error_eq_one (p : G →* Q) (hN : DiscreteTopology p.ker) (hQ : Connected Q) {s : Q → G}
    (hs : Continuous s) (sec : ∀ x, p (s x) = x) (one : s 1 = 1) (y x : Q) : error s y x = 1 := by
  let c : Q → p.ker := fun x => ⟨error s y x, error_mem p sec y x⟩
  have hc : Continuous c := (error_continuous hs y).subtype_mk _
  by_contra hx
  refine hQ ⟨c ⁻¹' {1}, c ⁻¹' {1}ᶜ, (isOpen_discrete _).preimage hc, (isOpen_discrete _).preimage hc,
    ⟨1, ?_⟩, ⟨x, fun h => hx (congrArg Subtype.val h)⟩, ?_, ?_⟩
  · exact Subtype.ext (by simp [c, error, one])
  · rw [← Set.preimage_inter, Set.inter_compl_self, Set.preimage_empty]
  · rw [← Set.preimage_union, Set.union_compl_self, Set.preimage_univ]

/-- The first paragraph of the statement: `s` is a homomorphism. -/
theorem homomorphism (p : G →* Q) (hN : DiscreteTopology p.ker) (hQ : Connected Q) {s : Q → G}
    (hs : Continuous s) (sec : ∀ x, p (s x) = x) (one : s 1 = 1) (x y : Q) :
    s (x * y) = s x * s y :=
  (mul_inv_eq_one.1 (error_eq_one p hN hQ hs sec one y x)).symm

/-- Certifies `top.choices.continuous-section.proof`: a continuous section `s` with `s(1) = 1` is a
homomorphism; and if no homomorphism is a section, there is no continuous section, since from a
continuous section `r` one gets the continuous section `r(1)⁻¹ r(x)`. -/
theorem continuous_section (p : G →* Q) (_ : Continuous p) (hN : DiscreteTopology p.ker)
    (hQ : Connected Q) :
    (∀ s : Q → G, Continuous s → (∀ x, p (s x) = x) → s 1 = 1 → ∃ σ : Q →* G, ⇑σ = s) ∧
    (∀ r : Q → G, Continuous r → (∀ x, p (r x) = x) →
      Continuous (fun x => (r 1)⁻¹ * r x) ∧ (∀ x, p ((r 1)⁻¹ * r x) = x) ∧ (r 1)⁻¹ * r 1 = 1) ∧
    ((¬ ∃ σ : Q →* G, p.comp σ = MonoidHom.id Q) →
      ¬ ∃ r : Q → G, Continuous r ∧ ∀ x, p (r x) = x) := by
  have A (s : Q → G) (hs : Continuous s) (sec : ∀ x, p (s x) = x) (one : s 1 = 1) :
      ∃ σ : Q →* G, ⇑σ = s := ⟨MonoidHom.mk' s (homomorphism p hN hQ hs sec one), rfl⟩
  have B (r : Q → G) (hr : Continuous r) (sec : ∀ x, p (r x) = x) :
      Continuous (fun x => (r 1)⁻¹ * r x) ∧ (∀ x, p ((r 1)⁻¹ * r x) = x) ∧ (r 1)⁻¹ * r 1 = 1 :=
    ⟨continuous_const.mul hr, fun x => by rw [map_mul, map_inv, sec, sec, inv_one, one_mul],
      inv_mul_cancel _⟩
  refine ⟨A, B, fun no ⟨r, hr, sec⟩ => ?_⟩
  obtain ⟨c, s, o⟩ := B r hr sec
  obtain ⟨σ, hσ⟩ := A _ c s o
  exact no ⟨σ, MonoidHom.ext fun x => (congrArg p (congrFun hσ x)).trans (s x)⟩

end Arche.Lessons.LocalChoices.ContinuousSection
