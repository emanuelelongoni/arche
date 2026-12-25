import Arche.Lessons.First.W6Points.Continuous
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.points.functions.a-space-from-its-ring`, stated in "Not only the points" and
in the problem "Homomorphisms are maps". A ring homomorphism sends `1` to `1`. The interval `I` is `Set.Icc a b` and `L`
is `Set.Icc c d`. That each maximal ideal of `C(L)` belongs to a point is taken from the certificate of the atom
`ring.points.continuous`.
-/

open Set
open Arche.Lessons.First.W6Points.Continuous

variable {a b c d : ℝ}

/-- Part (b) of the problem: a ring homomorphism from `C(L)` to `ℝ` is the value at a point of `L`. -/
theorem value (ψ : C(Icc c d, ℝ) →+* ℝ) : ∃ y : Icc c d, ∀ g, ψ g = g y := by
  let const : ℝ →+* C(Icc c d, ℝ) :=
    { toFun := fun r => ContinuousMap.const _ r
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have id (r : ℝ) : ψ (const r) = r :=
    congrArg (fun θ : ℝ →+* ℝ => θ r) (Subsingleton.elim (ψ.comp const) (RingHom.id ℝ))
  obtain ⟨y, hy⟩ := step2 (RingHom.ker ψ) (RingHom.ker_isMaximal_of_surjective ψ fun r => ⟨_, id r⟩)
  refine ⟨y, fun g => ?_⟩
  have mem : g - const (g y) ∈ RingHom.ker ψ := by
    rw [← hy, mem_M]
    exact sub_self (g y)
  rw [RingHom.mem_ker, map_sub, id] at mem
  exact sub_eq_zero.1 mem

/-- The function `s ↦ s` on `L`. -/
def coordinate (c d : ℝ) : C(Icc c d, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- Part (c) of the problem. -/
theorem from_map (φ : C(Icc c d, ℝ) →+* C(Icc a b, ℝ)) :
    ∃! u : C(Icc a b, Icc c d), ∀ g t, φ g t = g (u t) := by
  let ev (x : Icc a b) : C(Icc a b, ℝ) →+* ℝ :=
    { toFun := fun f => f x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  choose u hu using fun x => value ((ev x).comp φ)
  have cont : Continuous u := by
    refine continuous_induced_rng.2 ?_
    have : Subtype.val ∘ u = φ (coordinate c d) := funext fun x => (hu x (coordinate c d)).symm
    rw [this]
    exact (φ (coordinate c d)).continuous
  refine ⟨⟨u, cont⟩, fun g t => hu t g, fun v hv => ?_⟩
  ext t
  exact (hv (coordinate c d) t).symm.trans (hu t (coordinate c d))

/-- The claim `m4`. The second part is the remark before the claim: each continuous map from `I` to `L` gives a ring
homomorphism from `C(L)` to `C(I)`. -/
theorem certificate :
    (∀ θ : ℝ →+* ℝ, θ = RingHom.id ℝ) ∧
    (∀ (a b c d : ℝ) (u : C(Icc a b, Icc c d)),
      ∃ φ : C(Icc c d, ℝ) →+* C(Icc a b, ℝ), ∀ g t, φ g t = g (u t)) ∧
    (∀ (a b c d : ℝ) (φ : C(Icc c d, ℝ) →+* C(Icc a b, ℝ)),
      ∃! u : C(Icc a b, Icc c d), ∀ g t, φ g t = g (u t)) ∧
    ∀ a b c d : ℝ, Nonempty (C(Icc a b, ℝ) ≃+* C(Icc c d, ℝ)) → Nonempty (Icc a b ≃ₜ Icc c d) := by
  refine ⟨fun θ => Subsingleton.elim _ _, fun a b c d u => ⟨
    { toFun := fun g => g.comp u
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }, fun _ _ => rfl⟩, fun a b c d φ => from_map φ, ?_⟩
  rintro a b c d ⟨e⟩
  obtain ⟨u, hu, -⟩ := from_map (e.symm : C(Icc c d, ℝ) →+* C(Icc a b, ℝ))
  obtain ⟨v, hv, -⟩ := from_map (e : C(Icc a b, ℝ) →+* C(Icc c d, ℝ))
  have hu' (g : C(Icc c d, ℝ)) (t : Icc a b) : e.symm g t = g (u t) := hu g t
  have hv' (g : C(Icc a b, ℝ)) (s : Icc c d) : e g s = g (v s) := hv g s
  refine ⟨⟨⟨u, v, fun t => Subtype.ext ?_, fun s => Subtype.ext ?_⟩, u.continuous, v.continuous⟩⟩
  · change coordinate a b (v (u t)) = coordinate a b t
    rw [← hv', ← hu', e.symm_apply_apply]
  · change coordinate c d (u (v s)) = coordinate c d s
    rw [← hu', ← hv', e.apply_symm_apply]

end Arche.Developments.ASpaceFromItsRing.Claim4
