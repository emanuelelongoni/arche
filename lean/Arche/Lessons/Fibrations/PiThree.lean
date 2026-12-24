import Arche.Lessons.Fibrations.PiN
import Arche.Lessons.Fibrations.HopfSections
import Arche.Lessons.Fibrations.Spheres

/-! top.fibrations.pi-three.proof: the homotopy groups of `S²` from the sequence of the Hopf map. -/

namespace Arche.Lessons.Fibrations.PiThree
open Set Topology Shared Boundary Sequence Consequences HopfSections Spheres PiN Iota
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- The number `1` in the circle. -/
def one : S1 := ⟨1, 0, by simp [Quaternions.Hopf.turn]⟩

lemma turned_one (q : S3) : turned q one = q := Subtype.ext (mul_one _)

/-- The fibre through `q` is the circle: `z` corresponds to `q z`. -/
def fibre (q : S3) : S1 ≃ₜ Fibre hopf q where
  toFun z := ⟨turned q z, hopf_eq.2 ⟨z, rfl⟩⟩
  invFun y := quot q y y.2
  left_inv z := Subtype.ext (by
    change star (q : Quaternion ℝ) * (q * z) = z
    rw [← mul_assoc, (Quaternions.Hopf.sides (norm_S3 q)).1, one_mul])
  right_inv y := Subtype.ext (turned_quot q y y.2)
  continuous_toFun := (turned_continuous.comp ((continuous_const (y := q)).prodMk
    continuous_id)).subtype_mk _
  continuous_invFun := quot_continuous continuous_subtypeVal fun y => y.2

lemma fibre_one (q : S3) : fibre q one = pt hopf q := Subtype.ext (turned_one q)

/-- The fibre has no homotopy groups above dimension one. -/
lemma fibre_trivial (q : S3) (n : ℕ) : Subsingleton (π_ (n + 2) (Fibre hopf q) (pt hopf q)) := by
  let h := (fibre q).symm.trans circleHomeo.symm
  have := circleHigher (h (pt hopf q)) n
  exact homeo_subsingleton h (n + 2) _

lemma sphere_trivial (q : S3) {k : ℕ} (hk : 1 ≤ k) (h : k < 3) : Subsingleton (π_ k S3 q) :=
  have := LowSpheres.lowSpheres hk h (std3 q)
  homeo_subsingleton std3 k q

/-- top.fibrations.pi-three.proof, for the Hopf map `h` and each point `q` of `S³`.
(a) For `n ≥ 3` the map that `h` induces from `π_n(S³)` to `π_n(S²)` is an isomorphism. If `ι` is a
map of the cube to `S³` as in top.fibrations.pi-n, then an isomorphism of `π₃(S²)` with `ℤ` sends
the class of `h ∘ ι` to `1`; such maps `ι` exist.
(b) The map `∂` from `π₂(S²)` to `π₁` of the fibre is an isomorphism of groups. The fibre is
identified with the circle by `z ↦ q z`. -/
theorem piThree (q : S3) :
    ((∀ n, 3 ≤ n → Function.Bijective (HomotopyGroup.map (N := Fin n) (x := q) hopf rfl)) ∧
      (∀ n, ∃ φ : π_ (n + 3) S3 q ≃* π_ (n + 3) S2 (hopf q),
        ∀ x, φ x = HomotopyGroup.map hopf rfl x) ∧
      (∃ f, IsIota (std3 q) f) ∧ ∀ f, IsIota (std3 q) f →
        ∃ hb : ∀ x ∈ Cube.boundary (Fin 3), hopf (std3.symm (f x)) = hopf q,
          ∃ φ : π_ 3 S2 (hopf q) ≃* Multiplicative ℤ,
            φ (cl ⟨hopf.comp (ContinuousMap.comp ⟨std3.symm, std3.symm.continuous⟩ f), hb⟩) =
              Multiplicative.ofAdd 1) ∧
    ∃ φ : π_ 2 S2 (hopf q) ≃* π_ 1 S1 one, ∀ x,
      HomotopyGroup.map ⟨fibre q, (fibre q).continuous⟩ (fibre_one q) (φ x) =
        boundary (LiftsCubes.of locallyTrivial) q 1 x := by
  have hp : LiftsCubes hopf := LiftsCubes.of locallyTrivial
  -- Step 1
  have bij (n : ℕ) : Function.Bijective (HomotopyGroup.map (N := Fin (n + 3)) (x := q) hopf rfl) := by
    have h1 := fibre_trivial q n
    have h2 := fibre_trivial q (n + 1)
    exact ⟨proj_injective hp (n + 2), proj_surjective hp (n + 2)⟩
  let ψ (n : ℕ) : π_ (n + 3) S3 q ≃* π_ (n + 3) S2 (hopf q) :=
    MulEquiv.ofBijective (HomotopyGroup.mapHom hopf rfl) (bij n)
  obtain ⟨ex, all⟩ := piN 2 (std3 q)
  refine ⟨⟨fun n hn => ?_, fun n => ⟨ψ n, fun _ => rfl⟩, ex, fun f hf => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact bij m
  · obtain ⟨hb, φ, hφ⟩ := all f hf
    refine ⟨fun x hx => by rw [hb x hx, std3.symm_apply_apply], ?_⟩
    let θ : π_ 3 S3 q ≃* π_ 3 (Std 3) (std3 q) := homeo std3 2 rfl
    refine ⟨((ψ 0).symm.trans θ).trans φ, ?_⟩
    rw [← hφ]
    refine congrArg φ ?_
    -- the class of `h ∘ ι` is the image of the class of `ι`
    let k : Ω^ (Fin 3) S3 q := ⟨ContinuousMap.comp ⟨std3.symm, std3.symm.continuous⟩ f,
      fun x hx => (congrArg std3.symm (hb x hx)).trans (std3.symm_apply_apply q)⟩
    have h1 : (ψ 0).symm (cl _) = cl k := (ψ 0).symm_apply_eq.2 rfl
    refine (congrArg θ h1).trans (congrArg cl (GenLoop.ext _ _ fun x => ?_))
    exact std3.apply_symm_apply (f x)
  -- Step 2
  · have h1 := sphere_trivial q (k := 1) le_rfl (by norm_num)
    have h2 := sphere_trivial q (k := 2) (by norm_num) (by norm_num)
    let θ : π_ 1 S1 one ≃* π_ 1 (Fibre hopf q) (pt hopf q) := homeo (fibre q) 0 (fibre_one q)
    let δ : π_ 2 S2 (hopf q) ≃* π_ 1 (Fibre hopf q) (pt hopf q) :=
      MulEquiv.ofBijective (boundaryHom hp q 0)
        ⟨boundary_injective hp 0, boundary_surjective hp 1⟩
    exact ⟨δ.trans θ.symm, fun x => θ.apply_symm_apply (δ x)⟩

end
end Arche.Lessons.Fibrations.PiThree
