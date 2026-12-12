import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Linear.EulerRotation

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Use the restricted matrix action on vectors. -/
local instance vectorAction : SMul G V := (inferInstance : MulAction G V).toSMul

-- group-and-orbit
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The diagonal maps, cyclic permutation and turn belong to the subgroup by onI. -/
def A : G := ⟨d₁,onI (by simp [gens])⟩
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Second sign change. -/
def B : G := ⟨d₂,onI (by simp [gens])⟩
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Third sign change. -/
def D : G := ⟨d₃,onI (by simp [gens])⟩
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Coordinate cycle. -/
def C : G := ⟨cyc,onI (by simp [gens])⟩
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Turn at the first vertex. -/
def R : G := ⟨turn,onI (by simp [gens])⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Preservation of vertices. -/
theorem moves (g : G) {x : V} (h : x ∈ ico) : g • x ∈ ico :=
  ((memRot _ _).mp g.property).le ⟨x,h,rfl⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The two lists have six distinct entries each and are disjoint. -/
theorem vertices : ico.ncard = 12 := by
  have p := Real.goldenRatio_pos
  have inj : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [u,funext_iff,Fin.forall_fin_succ,p.ne',Ne.symm p.ne'] <;>
      linarith
  have dis : Disjoint (Set.range u) (Set.range fun i => -u i) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    fin_cases i <;> fin_cases j <;> norm_num [u,funext_iff,Fin.forall_fin_succ] at h <;> linarith
  rw [ico,both,Set.ncard_union_eq dis (Set.finite_range _) (Set.finite_range _),
      Set.ncard_range_of_injective inj, Set.ncard_range_of_injective (show Function.Injective (fun i => -u i) from neg_injective.comp inj)]
  simp

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The four sign choices followed by zero, one or two coordinate cycles. -/
theorem groupAndOrbit : orbit G (u 0) = ico := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    exact moves g (Or.inl ⟨0,rfl⟩)
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · refine ⟨(![1,C*(C*1),C*(C*D),C*B,D,C*1] : Fin 6 → G) i,?_⟩
    fin_cases i <;> norm_num [mul_smul,show ∀ (g : G) (x : V), g • x = g.val.val *ᵥ x from fun _ _ => rfl,
      A,B,C,D,d₁,d₂,d₃,cyc,u,mulVec,dotProduct,Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ]
  · refine ⟨(![A,C*(C*A),C*(C*B),C*D,B,C*A] : Fin 6 → G) i,?_⟩
    fin_cases i <;> norm_num [mul_smul,show ∀ (g : G) (x : V), g • x = g.val.val *ᵥ x from fun _ _ => rfl,
      A,B,C,D,d₁,d₂,d₃,cyc,u,mulVec,dotProduct,Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ]

-- stabiliser
-- quoted result: (G2) of grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes, see grp.linear.euler-rotation-theorem
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Euler's fixed line meets any sphere in at most one antipodal pair. -/
theorem fixedPair {g : G} (hg : g ≠ 1) {x y : V} (hx : g • x = x) (hy : g • y = y)
    (he : x ⬝ᵥ x = y ⬝ᵥ y) : y = x ∨ y = -x := by
  obtain ⟨⟨z,hz,hfix⟩,facts⟩ := EulerRotation.eulerRotation g.val.val g.val.property
  obtain ⟨_,_,_,t,_,_,line,_⟩ := facts z hz hfix
  have axis := (line (fun h => hg (Subtype.ext (Subtype.ext h)))).2.1
  obtain ⟨a,rfl⟩ := (axis x).mp hx
  obtain ⟨b,rfl⟩ := (axis y).mp hy
  simp only [smul_dotProduct,dotProduct_smul,hz,smul_eq_mul,mul_one] at he
  have h : (b-a)*(b+a) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h|h
  · left; rw [sub_eq_zero.mp h]
  · right; rw [eq_neg_of_add_eq_zero_left h,neg_smul]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Every rotation preserves the distance test. -/
theorem edgeMove (g : G) (x y : V) : edge (g • x) (g • y) ↔ edge x y := by
  change edge (g.val.val *ᵥ x) (g.val.val *ᵥ y) ↔ _
  unfold edge
  rw [← mulVec_sub,dot]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. List the five neighbours using the distance computation. -/
theorem neighbours (x : V) : x ∈ ico ∧ edge (u 0) x ↔ ∃ i : Fin 5, x = u i.succ := by
  have p := Real.goldenRatio_pos
  have q := Real.goldenRatio_sq
  constructor
  · rintro ⟨(⟨i,rfl⟩|⟨i,rfl⟩),h⟩
    · cases i using Fin.cases with
      | zero => simp [edge] at h
      | succ i => exact ⟨i,rfl⟩
    · fin_cases i <;> norm_num [edge,u,dotProduct,Fin.sum_univ_three] at h <;> nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  · rintro ⟨i,rfl⟩
    refine ⟨Or.inl ⟨_,rfl⟩,?_⟩
    fin_cases i <;> norm_num [edge,u,dotProduct,Fin.sum_univ_three] <;> linarith

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Two stabiliser elements with the same image of the first neighbour agree. -/
theorem determined {g h : G} (a : g • u 0 = u 0) (b : h • u 0 = u 0)
    (c : g • u 1 = h • u 1) : g = h := by
  by_contra ne
  have m := fixedPair (show h⁻¹*g ≠ 1 by simpa [inv_mul_eq_one] using Ne.symm ne)
    (show (h⁻¹*g) • u 0 = u 0 by rw [mul_smul h⁻¹ g (u 0),a]; exact inv_smul_eq_iff.mpr b.symm)
    (show (h⁻¹*g) • u 1 = u 1 by rw [mul_smul h⁻¹ g (u 1),c,inv_smul_smul])
    (by norm_num [u,dotProduct,Fin.sum_univ_three])
  rcases m with m|m <;> have := congrFun m 0 <;> norm_num [u] at this

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Powers of the turn exhaust the stabiliser by their five images. -/
theorem stabiliser : stabilizer G (u 0) = Subgroup.zpowers R ∧
    Nat.card (stabilizer G (u 0)) = 5 := by
  have t (i : Fin 6) : R • u i = u (nextI i) := turnI i
  have r : R ∈ stabilizer G (u 0) := t 0
  have eq : stabilizer G (u 0) = Subgroup.zpowers R := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr r)
    intro g hg
    have a : g • u 0 = u 0 := hg
    have b := (edgeMove g _ _).mpr ((neighbours (u 1)).mpr ⟨0,rfl⟩).2
    rw [a] at b
    obtain ⟨i,hi⟩ := (neighbours _).mp ⟨moves g (Or.inl ⟨1,rfl⟩),b⟩
    have step : R ^ i.val • u 1 = u i.succ := by
      fin_cases i <;> norm_num [pow_succ,mul_smul (α := G) (β := V),one_smul G,t,nextI]
    rw [determined a (show R ^ i.val • u 0 = u 0 from (stabilizer G (u 0)).pow_mem r _) (hi.trans step.symm)]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  refine ⟨eq,?_⟩
  rw [eq,Nat.card_zpowers,← Subgroup.orderOf_coe]
  exact turnOrder




-- order
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Finiteness by the spanning vertex set. -/
instance finiteG : Finite G := by
  apply finiteRot ((Set.finite_range u).union (Set.finite_range _))
  apply top_unique
  have sp := spans u ![1,0,3] ![2,4,5] ![-1,-1,1] (by
    intro i; funext j; fin_cases i <;> fin_cases j <;> norm_num [e,u,Pi.single_apply])
  exact sp.ge.trans (Submodule.span_mono Set.subset_union_left)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. grp.actions.orbit-stabiliser-finite-count via Mathlib's orbit product equivalence. -/
theorem count {H X : Type} [Group H] [MulAction H X] (x : X) :
    (orbit H x).ncard * Nat.card (stabilizer H x) = Nat.card H := by
  change Nat.card (orbit H x) * _ = _
  rw [← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup H x)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Twelve vertices times five rotations. -/
theorem groupOrder : Nat.card G = 60 := by
  rw [← count (H := G) (u 0),groupAndOrbit,vertices,stabiliser.2]

