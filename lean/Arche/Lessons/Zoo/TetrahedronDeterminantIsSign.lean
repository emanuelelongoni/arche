import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Linear.SymmetryGroupsOfSolids
import Arche.Lessons.Zoo.TetrahedronRotations

namespace Arche.Lessons.Zoo.TetrahedronDeterminantIsSign

open Matrix Arche.Lessons.Linear RotationGroupsOfSolids SymmetryGroupsOfSolids
open Arche.Lessons.Homomorphisms.MapsFromCyclic
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1000000
local notation "P" => Equiv.Perm (Fin 4)
local notation "G" => (Sym tetra)

/-- grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign. The determinant as a real unit,
its own inverse by orthogonality. -/
def determinant : G →* ℝˣ := by
  have sq (g : G) : g.val.val.det * g.val.val.det = 1 := by
    have d := congrArg det ((mem_orthogonalGroup_iff _ _).mp g.val.property)
    rwa [det_mul, det_transpose, det_one] at d
  exact {
    toFun g := ⟨_, _, sq g, sq g⟩
    map_one' := Units.ext (det_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1)
    map_mul' g h := Units.ext (det_mul g.val.val h.val.val) }

/-- grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign, proving grp.zoo.a4-tetrahedron.
The vertex action identifies the determinant kernel with A₄ and exhausts the Case 2 list. -/
theorem determinantIsTheSign :
    tetraAction ∧ Nat.card (Rot tetra) = 12 ∧ Function.Bijective TetrahedronRotations.products := by
  -- full-group
  obtain ⟨ρ, inj, act⟩ := faithful
  have kernel (g : G) : g ∈ H tetra ↔ determinant g = 1 :=
    ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  let rot := identify tetra
  -- reflections
  have reflections (i j : Fin 4) (h : i ≠ j) :
      ∃ s : G, s.val.val = mirror (v i - v j) ∧ determinant s = -1 ∧ ρ s = Equiv.swap i j := by
    obtain ⟨s, m, d, t⟩ := exchange i j h
    refine ⟨s, m, Units.ext d, Equiv.ext fun k => ?_⟩
    exact TetrahedronRotations.distinct ((act s k).symm.trans (t k))
  -- onto: grp.permutations.generators-of-sn via Equiv.Perm.closure_isSwap
  let swaps := {p : P | p.IsSwap}
  have gen : Subgroup.closure swaps = ⊤ := Equiv.Perm.closure_isSwap
  have hits : swaps ⊆ ρ.range := by
    rintro _ ⟨i, j, h, rfl⟩
    obtain ⟨s, _, _, hs⟩ := reflections i j h
    exact ⟨s, hs⟩
  have surj : Function.Surjective ρ := MonoidHom.range_eq_top.mp
    (top_unique (gen ▸ (Subgroup.closure_le ρ.range).mpr hits))
  let f := MulEquiv.ofBijective ρ ⟨inj, surj⟩
  let mirrors := f.symm '' swaps
  have generate : Subgroup.closure mirrors = ⊤ := by
    change Subgroup.closure (f.symm.toMonoidHom '' swaps) = ⊤
    rw [← MonoidHom.map_closure, gen, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ f.symm.surjective]
  -- det-sign: grp.permutations.sign via Equiv.Perm.sign and sign_swap.
  let cast : ℤˣ →* ℝˣ := Units.map (Int.castRingHom ℝ).toMonoidHom
  let parity := cast.comp (Equiv.Perm.sign.comp ρ)
  have agree : Set.EqOn determinant parity mirrors := by
    rintro _ ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    obtain ⟨s, _, d, hs⟩ := reflections i j h
    have back : f.symm (Equiv.swap i j) = s := f.symm_apply_eq.mpr hs.symm
    rw [back, d]
    change -1 = cast (Equiv.Perm.sign (ρ s))
    rw [hs, Equiv.Perm.sign_swap h]
    apply Units.ext
    change (-1 : ℝ) = (↑(↑(-1 : ℤˣ) : ℤ) : ℝ)
    simp
  -- grp.homs.determined-on-generators: equalOnGenerators uses agreementSubgroup,
  -- the equalizer containing the generators and hence their closure.
  have detSign := equalOnGenerators determinant parity mirrors generate agree
  -- rotations: grp.permutations.alternating-group via mem_alternatingGroup
  have even (g : G) : g ∈ H tetra ↔ f g ∈ alternatingGroup (Fin 4) := by
    rw [kernel, detSign, Equiv.Perm.mem_alternatingGroup]
    change cast (Equiv.Perm.sign (f g)) = 1 ↔ _
    constructor
    · intro h
      apply Units.ext
      have c : (↑(↑(Equiv.Perm.sign (f g)) : ℤ) : ℝ) = 1 := congrArg Units.val h
      change (↑(Equiv.Perm.sign (f g)) : ℤ) = 1; exact_mod_cast c
    · intro h
      rw [h, map_one]
  let restricted : H tetra ≃* alternatingGroup (Fin 4) := {
    toEquiv := f.toEquiv.subtypeEquiv even
    map_mul' g h := Subtype.ext (map_mul f g.val h.val) }
  let a := rot.symm.trans restricted
  have actionOn (g : Rot tetra) (i : Fin 4) :
      g.val • TetrahedronRotations.v i = TetrahedronRotations.v ((a g).val i) :=
    act (rot.symm g).val i
  have size : Nat.card (Rot tetra) = 12 := by
    rw [Nat.card_congr a.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    rfl
  refine ⟨⟨a, TetrahedronRotations.labels, actionOn⟩, size, ?_⟩
  -- The twelve permutations differ already on the first two labels.
  open TetrahedronRotations in
    have different : Function.Injective (fun p => (a (products p)).val) := by
      rintro ⟨i,k⟩ ⟨j,l⟩ eq
      have same (r : Fin 4) : (products (i,k)).val • TetrahedronRotations.v r =
          (products (j,l)).val • TetrahedronRotations.v r := by
        rw [actionOn, actionOn]
        exact congrArg TetrahedronRotations.v (Equiv.congr_fun eq r)
      have read (b : Fin 4) (t : Fin 3) (r : Fin 4) :
          (products (b,t)).val • TetrahedronRotations.v r =
          D b • ((C t).val • TetrahedronRotations.v r) := mul_smul _ _ _
      have fixes (t : Fin 3) : (C t).val • TetrahedronRotations.v 0 =
          TetrahedronRotations.v 0 := (C t).property.2
      have zero := same 0
      rw [read, read, fixes, fixes, first, first] at zero
      obtain rfl := distinct zero
      have one := same 1
      rw [read, read, second, second] at one
      obtain rfl := Fin.succ_injective _ (distinct (MulAction.injective (D i) one))
      rfl
  let : Finite (Rot tetra) := Finite.of_injective a a.injective
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => different (congrArg (fun g => (a g).val) h),
      by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, size]⟩

end
end Arche.Lessons.Zoo.TetrahedronDeterminantIsSign
