import Arche.Lessons.Fibrations.HopfHomotopy
import Arche.Lessons.Fibrations.SphereHomology

/-! top.fibrations.hopf.proof: the Hopf map is a bundle and cannot be contracted. -/

namespace Arche.Lessons.Fibrations.HopfEssential
open Set Topology Shared HopfSections Spheres Quaternion CategoryTheory Limits AlgebraicTopology
open Arche.Lessons.Quaternions.Hopf (I J)
noncomputable section

universe v u

lemma second (x : ℍ) : formula (Quaternions.Hopf.act (star J) x) =
    ‖1 - (star J * x * J) * I‖⁻¹ • (1 - (star J * x * J) * I) := by
  have e : Quaternions.Hopf.act (star J) x = star J * x * J := by
    rw [Quaternions.Hopf.act, star_star]
  rw [e, formula]

lemma zeroHomology {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)
    (k : ℕ) (hk : 1 ≤ k) :
    ((singularHomologyFunctor C k).obj R).map (TopCat.ofHom hopf) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_cases h : k + 1 = 3
  · exact (SphereHomology.vanish' R (n := 2) (by omega) (by simp) std2).eq_of_tgt _ _
  · exact (SphereHomology.vanish' R (n := 3) h (by simp) std3).eq_of_src _ _

/-- top.fibrations.hopf.proof. (a) The Hopf map `h(q) = q i q̄` from the unit quaternions to the
pure unit quaternions is locally trivial with the fibre `S¹`: over the complement of `-i` the map
`(x, z) ↦ s(x) z` with `s(x) = (1 - x i)/|1 - x i|` is a homeomorphism, and over the complement
of `i` the same holds for `s'(x) = j s(j̄ x j)`. (b) It is not homotopic to a constant map, but it
induces the zero map on the singular homology in all positive degrees, with any coefficients. -/
theorem hopfMap :
    (LocallyTrivial S1 hopf ∧
      (∃ e : ↥(hopf ⁻¹' {x | x ≠ south}) ≃ₜ {x : S2 | x ≠ south} × S1,
        (∀ q, ((e q).1 : S2) = hopf q) ∧
        ∀ x z, ((e.symm (x, z) : S3) : ℍ) =
          ‖1 - ((x : S2) : ℍ) * I‖⁻¹ • (1 - ((x : S2) : ℍ) * I) * z) ∧
      ∃ e : ↥(hopf ⁻¹' {x | x ≠ north}) ≃ₜ {x : S2 | x ≠ north} × S1,
        (∀ q, ((e q).1 : S2) = hopf q) ∧
        ∀ x z, ((e.symm (x, z) : S3) : ℍ) =
          J * (‖1 - (star J * ((x : S2) : ℍ) * J) * I‖⁻¹ •
            (1 - (star J * ((x : S2) : ℍ) * J) * I)) * z) ∧
    ¬ hopf.Nullhomotopic ∧
    ∀ (C : Type u) [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : ℕ), 1 ≤ k →
      ((singularHomologyFunctor C k).obj R).map (TopCat.ofHom hopf) = 0 := by
  refine ⟨⟨locallyTrivial, ⟨product _ s s_continuous s_section, fun _ => rfl, fun x z => ?_⟩,
    ⟨product _ s' s'_continuous s'_section, fun _ => rfl, fun x z => ?_⟩⟩,
    HopfHomotopy.essential, fun C _ _ _ R k hk => zeroHomology R k hk⟩
  · rfl
  · exact congrArg (fun y : ℍ => J * y * (z : ℍ)) (second x)

end
end Arche.Lessons.Fibrations.HopfEssential
