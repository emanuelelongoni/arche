import Mathlib
import Arche.Lessons.LinearSystems.Rank

open Matrix Module LinearMap Arche.Pivots Arche.Lessons.LinearSystems.Reduction
open scoped Classical
noncomputable section
namespace Arche.Lessons.Rank.RowColumn

variable {K : Type*} [Field K] {m n k : ℕ}
abbrev Mat (m n : ℕ) (K : Type*) := Matrix (Fin m) (Fin n) K
abbrev dim (A : Mat m n K) := finrank K (range A.mulVecLin)

lemma shortProduct (A : Mat m n K) :
    ∃ (B : Mat m (dim A) K) (C : Mat (dim A) n K), A = B * C := by
  let U := range A.mulVecLin
  let b := Module.finBasis K U
  have hc (j : Fin n) : A.col j ∈ U := by
    exact ⟨Pi.single j 1, mulVec_single_one A j⟩
  let a (j : Fin n) : U := ⟨A.col j, hc j⟩
  refine ⟨of (fun i t => (b t).val i), of (fun t j => b.repr (a j) t), ?_⟩
  ext i j
  have e := congrArg (fun x : U => x.val i) (b.sum_repr (a j))
  simp only [Matrix.mul_apply, of_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at e ⊢
  exact e.symm

lemma rowContain (B : Mat m k K) (C : Mat k n K) :
    range (B * C)ᵀ.mulVecLin ≤ range Cᵀ.mulVecLin := by
  rw [transpose_mul, mulVecLin_mul]
  exact range_comp_le_range _ _

lemma factorBound (A : Mat m n K) : dim Aᵀ ≤ dim A := by
  obtain ⟨B,C,h⟩ := shortProduct A
  have le := Submodule.finrank_mono (rowContain B C)
  rw [← h] at le
  exact le.trans (by simpa [finrank_pi] using Cᵀ.mulVecLin.finrank_range_le)

/-- lin.rank.row-is-column.proof-by-a-factorisation -/
theorem byFactors (A : Mat m n K) : dim Aᵀ = dim A :=
  le_antisymm (factorBound A) (by simpa using factorBound Aᵀ)

lemma annihilate (A : Mat m n K) (y : Fin m → K) :
    y ∈ ker Aᵀ.mulVecLin ↔ ∀ w ∈ range A.mulVecLin, y ⬝ᵥ w = 0 := by
  rw [mulVecLin_transpose]
  change y ᵥ* A = 0 ↔ _
  constructor
  · rintro h _ ⟨x,rfl⟩
    rw [mulVecLin_apply, dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    funext j
    exact h (A.col j) ⟨Pi.single j 1, mulVec_single_one A j⟩

lemma freeEvaluations (A : Mat m n K) :
    dim A + finrank K (ker Aᵀ.mulVecLin) = m := by
  let U := range A.mulVecLin
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let evaluate (S : Submodule K (Fin m → K)) :
      (Fin m → K) →ₗ[K] (Fin (finrank K S) → K) :=
    (of (fun i j => (Module.finBasis K S j).val i)).vecMulLinear
  have van (S : Submodule K (Fin m → K)) (y : Fin m → K) :
      evaluate S y = 0 ↔ ∀ w ∈ S, y ⬝ᵥ w = 0 := by
    constructor
    · intro h w hw
      let d := Module.finBasis K S
      have zero (i) : y ⬝ᵥ (d i).val = 0 := congrFun h i
      have e := congrArg (fun x : S => x.val) (d.sum_repr ⟨w,hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      change y ⬝ᵥ w = 0
      rw [← show ∑ i, d.repr ⟨w,hw⟩ i • (d i).val = w from e]
      simp [dotProduct_sum,dotProduct_smul,zero]
    · intro h
      funext i
      exact h _ (Module.finBasis K S i).property
  let W := (evaluate U).prod (evaluate V)
  have size := Submodule.finrank_add_eq_of_isCompl hV
  rw [finrank_pi, Fintype.card_fin] at size
  have inj : Function.Injective W := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    have e : (evaluate U y, evaluate V y) = (0,0) := hy
    have hu := (van U y).mp (congrArg Prod.fst e)
    have hv := (van V y).mp (congrArg Prod.snd e)
    change y = 0
    funext i
    obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp
      (show Pi.single i (1 : K) ∈ U ⊔ V by rw [hV.sup_eq_top]; trivial)
    simpa [dotProduct_single] using
      (show y ⬝ᵥ Pi.single i 1 = 0 by rw [← he,dotProduct_add,hu _ hu',hv _ hv',add_zero])
  have onto : Function.Surjective W :=
    (injective_iff_surjective_of_finrank_eq_finrank
      (by simp [finrank_prod,size]) (f := W)).mp inj
  let T := (evaluate V).domRestrict (ker Aᵀ.mulVecLin)
  have first (y) : y ∈ ker Aᵀ.mulVecLin ↔ evaluate U y = 0 :=
    (annihilate A y).trans (van U y).symm
  have bij : Function.Bijective T := by
    constructor
    · intro x y e
      exact Subtype.ext (inj (Prod.ext (((first x).mp x.property).trans
        ((first y).mp y.property).symm) e))
    · intro z
      obtain ⟨y,hy⟩ := onto (0,z)
      exact ⟨⟨y,(first y).mpr (congrArg Prod.fst hy)⟩,congrArg Prod.snd hy⟩
  rw [(LinearEquiv.ofBijective T bij).finrank_eq, finrank_pi, Fintype.card_fin]
  exact size

/-- lin.rank.row-is-column.proof-by-functionals -/
theorem byFunctionals (A : Mat m n K) : dim Aᵀ = dim A := by
  have rn := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at rn
  exact Nat.add_right_cancel (rn.trans (freeEvaluations A).symm)

lemma angles (A : Mat m n ℝ) :
    Function.Injective (A.mulVecLin.domRestrict (range Aᵀ.mulVecLin)) := by
  apply ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have z : A *ᵥ x.val = 0 := hx
  obtain ⟨y,hy⟩ := x.property
  conv_lhs at hy => rw [mulVecLin_transpose]
  have sq : x.val ⬝ᵥ x.val = 0 := by
    calc
      _ = (y ᵥ* A) ⬝ᵥ x.val := congrArg (fun v => v ⬝ᵥ x.val) hy.symm
      _ = 0 := by rw [← dotProduct_mulVec,z,dotProduct_zero]
  exact Subtype.ext (dotProduct_self_eq_zero.mp sq)

lemma angleBound (A : Mat m n ℝ) : dim Aᵀ ≤ dim A := by
  have le := Submodule.finrank_mono
    (range_comp_le_range (range Aᵀ.mulVecLin).subtype A.mulVecLin)
  exact (finrank_range_of_inj (angles A)).symm.le.trans le

/-- lin.rank.row-is-column.proof-by-right-angles, including the bijection. -/
theorem byAngles (A : Mat m n ℝ) : dim Aᵀ = dim A ∧
    Function.Bijective (A.mulVecLin.rangeRestrict.domRestrict (range Aᵀ.mulVecLin)) := by
  have e := le_antisymm (angleBound A) (by simpa using angleBound Aᵀ)
  have inj : Function.Injective (A.mulVecLin.rangeRestrict.domRestrict (range Aᵀ.mulVecLin)) :=
    fun _ _ h => angles A (congrArg Subtype.val h)
  exact ⟨e,inj,(injective_iff_surjective_of_finrank_eq_finrank e).mp inj⟩

/-- lin.rank.row-is-column.proof-by-right-angles, characteristic two remark. -/
theorem binary :
    let A : Mat 1 2 (ZMod 2) := !![1,1]
    let x := A.row 0
    x ∈ range Aᵀ.mulVecLin ∧ x ≠ 0 ∧ A *ᵥ x = 0 := by
  intro A x
  exact ⟨⟨Pi.single 0 1,mulVec_single_one Aᵀ 0⟩,by decide,by decide⟩

lemma sameRows (A : Mat m n K) (P : (Mat m m K)ˣ) :
    range (P.val * A)ᵀ.mulVecLin = range Aᵀ.mulVecLin := by
  refine le_antisymm (rowContain _ _) ?_
  have h := rowContain (P⁻¹).val (P.val * A)
  rwa [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at h

lemma sameColumns (A : Mat m n K) (P : (Mat m m K)ˣ) : dim (P.val * A) = dim A := by
  let e := LinearEquiv.ofBijective P.val.mulVecLin
    ⟨mulVec_injective_of_isUnit P.isUnit,mulVec_surjective_iff_isUnit.mpr P.isUnit⟩
  unfold dim
  rw [mulVecLin_mul,range_comp]
  exact e.finrank_map_eq _

lemma detected {ι : Type} [Fintype ι] (v : ι → Fin k → K) (p : ι → Fin k)
    (h : ∀ i j, v i (p j) = if i = j then 1 else 0) :
    finrank K (Submodule.span K (Set.range v)) = Fintype.card ι := by
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have e := congrFun hc (p j)
  simpa [Finset.sum_apply,h] using e

lemma reducedRanks (R : Mat m n K) (h : Reduced R) :
    dim Rᵀ = (rows R).card ∧ dim R = (rows R).card := by
  let I := ↥(rows R)
  let u (i : I) := R.row i.val
  let v (i : I) := R.col (pivot R h i)
  have ru : Submodule.span K (Set.range Rᵀ.col) = Submodule.span K (Set.range u) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ rows R
      · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      · rw [show Rᵀ.col i = 0 from funext (zeroRow R i hi)]
        exact Submodule.zero_mem _
    · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)
  have du := detected u (pivot R h) (by
    intro i j
    change R i.val (pivot R h j) = _
    simp only [(column R h j).1,Subtype.val_inj]
    by_cases e : i = j <;> simp [e])
  have dv := detected v (fun i => i.val) (by
    intro i j
    change R j.val (pivot R h i) = _
    simp only [(column R h i).1,Subtype.val_inj,eq_comm (a := j)]
    by_cases e : i = j <;> simp [e])
  have cv : Submodule.span K (Set.range R.col) = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have e : R.col j = ∑ i : I, R i.val j • v i := by
        funext a
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        by_cases ha : a ∈ rows R
        · rw [Finset.sum_eq_single (⟨a,ha⟩ : I)]
          · simp [v,Matrix.col,(column R h _).1]
          · intro i _ ne
            have hn : a ≠ i.val := fun eq => ne (Subtype.ext eq.symm)
            simp [v,Matrix.col,(column R h _).1,hn]
          · simp
        · have hn (i : I) : a ≠ i.val := fun eq => ha (eq.symm ▸ i.property)
          simp [v,Matrix.col,(column R h _).1,hn,zeroRow R a ha]
      rw [e]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨pivot R h i,rfl⟩)
  unfold dim
  rw [range_mulVecLin,range_mulVecLin,ru,cv,du,dv]
  simp [I]

/-- lin.rank.row-is-column.proof-by-the-reduced-form -/
theorem byReduction (A : Mat m n K) : dim Aᵀ = dim A := by
  obtain ⟨P,h⟩ := Arche.Lessons.LinearSystems.Rank.eliminate A
  obtain ⟨u,v⟩ := reducedRanks _ h
  rw [sameColumns A P] at v
  unfold dim at u
  rw [sameRows] at u
  exact u.trans v.symm

end Arche.Lessons.Rank.RowColumn
