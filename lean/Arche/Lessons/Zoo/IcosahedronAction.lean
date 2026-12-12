import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronCubes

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
attribute [local instance] vectorAction
attribute [local instance] cellAction

attribute [local instance] tripleAction

-- action-on-triples
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. A numbering of the five classes. -/
def numbering : Fin 5 ≃ ↥triples := by
  let := (Set.finite_of_ncard_ne_zero (fiveTriples.trans_ne (by decide))).to_subtype
  exact (Finite.equivFinOfCardEq (α := ↥triples) fiveTriples).symm

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Recording images under the numbering defines a homomorphism. -/
theorem recording : ∃ ρ : G →* Equiv.Perm (Fin 5),
    ∀ g i, g • (numbering i).val = (numbering (ρ g i)).val := by
  let f (g : G) (i : Fin 5) := numbering.symm ⟨_,moveTriple g (numbering i).property⟩
  have hf (g : G) (i : Fin 5) : g • (numbering i).val = (numbering (f g i)).val := by
    simp [f]
  have inj (g : G) : Function.Injective (f g) := by
    intro i j h
    apply numbering.injective
    apply Subtype.ext
    apply MulAction.injective g
    exact (hf g i).trans ((congrArg (fun j => (numbering j).val) h).trans (hf g j).symm)
  refine ⟨{ toFun := fun g => Equiv.ofBijective (f g) (Finite.injective_iff_bijective.mp (inj g))
            map_one' := ?_
            map_mul' := ?_ },hf⟩
  · apply Equiv.ext; intro i
    change f 1 i = i
    apply numbering.injective
    apply Subtype.ext
    rw [← hf,one_smul]
  · intro g h
    apply Equiv.ext; intro i
    change f (g*h) i = f g (f h i)
    apply numbering.injective
    apply Subtype.ext
    rw [← hf,← hf,← hf,mul_smul]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The third column sends the vertical midpoint off all coordinate axes. -/
theorem turnMoves : R • T ≠ T := by
  intro fix
  have h : R • line z ∈ T := fix.le ⟨line z,Or.inl rfl,rfl⟩
  have a : (R • z) 0 ≠ 0 := by
    change (turn.val *ᵥ z) 0 ≠ 0
    norm_num [turn,mulVec,dotProduct,Fin.sum_univ_three,z,Real.goldenRatio_pos.ne']
  have b : (R • z) 2 ≠ 0 := by
    change (turn.val *ᵥ z) 2 ≠ 0
    norm_num [turn,mulVec,dotProduct,Fin.sum_univ_three,z,Real.goldenRatio_pos.ne']
  rw [moveLine] at h
  rcases h with h|h|h
  · have m : R • z ∈ line z := h.le (Or.inl rfl)
    rcases m with e|e <;> apply a <;> rw [e] <;> rfl
  · have m : R • z ∈ line xx := h.le (Or.inl rfl)
    rcases m with e|e <;> apply b <;> rw [e] <;> rfl
  · have m : R • z ∈ line yy := h.le (Or.inl rfl)
    rcases m with e|e <;> apply a <;> rw [e] <;> rfl

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. A nontrivial orbit under the five powers fills the five triples. -/
theorem turnOrbit : orbit (Subgroup.zpowers R) T = triples := by
  have size := count (H := ↥(Subgroup.zpowers R)) T
  have card : Nat.card (Subgroup.zpowers R) = 5 := by rw [← stabiliser.1,stabiliser.2]
  rw [card] at size
  have d : (orbit (Subgroup.zpowers R) T).ncard ∣ 5 := by
    exact ⟨_,size.symm⟩
  have ne : (orbit (Subgroup.zpowers R) T).ncard ≠ 1 := by
    intro eq
    obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp eq
    have a : T ∈ ({t} : Set (Set (Set V))) := ht.le (mem_orbit_self _)
    have b : R • T ∈ ({t} : Set (Set (Set V))) :=
      ht.le ⟨⟨R,Subgroup.mem_zpowers R⟩,rfl⟩
    exact turnMoves ((show R • T = t from b).trans (show T = t from a).symm)
  have five := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp d).resolve_left ne
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [five,fiveTriples])
    (Set.finite_of_ncard_ne_zero (fiveTriples.trans_ne (by decide)))
  rintro _ ⟨g,rfl⟩
  exact moveTriple g.val firstTriple

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The full stabiliser has order twelve. -/
theorem twelve : Nat.card (stabilizer G T) = 12 := by
  have eq : orbit G T = triples := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,rfl⟩
      exact moveTriple g firstTriple
    · rw [← turnOrbit]
      rintro _ ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
  have h := count (H := G) T
  rw [eq,fiveTriples,groupOrder] at h
  omega


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The diagonal sign choices. -/
def signs : Fin 4 → G := ![1,A,B,D]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Distinguish the sign choices by their diagonal entries. -/
theorem signInj : Function.Injective signs := by
  intro i j h
  have a := congrArg (fun g : G => g.val.val 0 0) h
  have b := congrArg (fun g : G => g.val.val 1 1) h
  fin_cases i <;> fin_cases j <;> norm_num [signs,A,B,D,d₁,d₂,d₃] at *

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Axis reached after k cycles. -/
def key : Fin 3 → Set V := ![line z,line xx,line yy]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The three coordinate axes are distinct. -/
theorem keyInj : Function.Injective key := by
  obtain ⟨hz,hx,_,p,q,r,_⟩ := vertical
  have a : line z ≠ line xx := fun e => irr hz (e.symm ▸ p)
  have b : line z ≠ line yy := fun e => irr hz (e.symm ▸ q)
  have c : line xx ≠ line yy := fun e => irr hx (e.symm ▸ r)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [key,a,b,c,a.symm,b.symm,c.symm]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Diagonal maps preserve each coordinate axis. -/
theorem signedKey (i : Fin 4) (k : Fin 3) : signs i • key k = key k := by
  have act (g : G) (v : V) : g • v = g.val.val *ᵥ v := rfl
  have aux (g : G) (v : V) (h : g • v = v ∨ g • v = -v) : g • line v = line v := by
    rw [moveLine]; exact lineOf h
  fin_cases k
  · apply aux _ z; fin_cases i <;> norm_num [signs,act,A,B,D,d₁,d₂,d₃,z,mulVec,dotProduct,
      Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ,Matrix.one_apply]
  · apply aux _ xx; fin_cases i <;> norm_num [signs,act,A,B,D,d₁,d₂,d₃,xx,mulVec,dotProduct,
      Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ,Matrix.one_apply]
  · apply aux _ yy; fin_cases i <;> norm_num [signs,act,A,B,D,d₁,d₂,d₃,yy,mulVec,dotProduct,
      Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ,Matrix.one_apply]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Products in the order D C^k. -/
def product (p : Fin 4 × Fin 3) := signs p.1 * C ^ p.2.val

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The image of z determines the exponent. -/
theorem productKey (p : Fin 4 × Fin 3) : product p • line z = key p.2 := by
  have eq : C ^ p.2.val • line z = key p.2 := by
    obtain ⟨i,k⟩ := p
    fin_cases k <;> norm_num [key,pow_two,mul_smul,moveLine,cycleZ,cycleX]
  rw [product,mul_smul,eq,signedKey]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Twelve distinct products exhaust the stabiliser. -/
theorem products : Set.range product = (stabilizer G T : Set G) := by
  have inj : Function.Injective product := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    have eq : k = l := keyInj ((productKey (i,k)).symm.trans
      ((congrArg (fun g : G => g • line z) e).trans (productKey (j,l))))
    subst l
    exact Prod.ext (signInj (mul_right_cancel (show signs i * C ^ k.val = signs j * C ^ k.val from e))) rfl
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨p,rfl⟩
    have h : key p.2 ∈ T := by
      obtain ⟨i,k⟩ := p
      fin_cases k <;> simp [key,T]
    have m : key p.2 ∈ product p • T := ⟨line z,Or.inl rfl,productKey p⟩
    exact (uniqueTriple (moveTriple _ firstTriple) m).trans (uniqueTriple firstTriple h).symm
  · rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin,Nat.card_fin]
    exact twelve.le


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Cycling the coordinates conjugates the first sign change to the next two. -/
theorem generated : Subgroup.closure ({C,A} : Set G) = stabilizer G T := by
  have b : B = C*A*C⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext; apply Subtype.ext
    change d₂.val * cyc.val = cyc.val * d₁.val
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [d₂,d₁,cyc,Matrix.mul_apply,Fin.sum_univ_three]
  have d : D = C*B*C⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext; apply Subtype.ext
    change d₃.val * cyc.val = cyc.val * d₂.val
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [d₃,d₂,cyc,Matrix.mul_apply,Fin.sum_univ_three]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rw [← products]
    rintro _ (rfl|rfl)
    · exact ⟨(0,1),by norm_num [product,signs]⟩
    · exact ⟨(1,0),by norm_num [product,signs]⟩
  · let H := Subgroup.closure ({C,A} : Set G)
    have c : C ∈ H := Subgroup.subset_closure (by simp)
    have a : A ∈ H := Subgroup.subset_closure (by simp)
    have hb : B ∈ H := b.symm ▸ H.mul_mem (H.mul_mem c a) (H.inv_mem c)
    have hd : D ∈ H := d.symm ▸ H.mul_mem (H.mul_mem c hb) (H.inv_mem c)
    intro g hg
    obtain ⟨⟨i,k⟩,rfl⟩ := products.ge hg
    apply H.mul_mem _ (H.pow_mem c k.val)
    fin_cases i
    · exact H.one_mem
    · exact a
    · exact hb
    · exact hd


