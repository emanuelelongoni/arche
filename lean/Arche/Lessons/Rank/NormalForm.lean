import Mathlib
import Arche.Lessons.LinearSystems.Rank

open Matrix Module LinearMap Arche.Pivots Arche.Lessons.LinearSystems.Reduction
open scoped Classical
noncomputable section
namespace Arche.Lessons.Rank.NormalForm

variable {K : Type*} [Field K] {m n k : ℕ}
abbrev Mat (m n : ℕ) (K : Type*) := Matrix (Fin m) (Fin n) K
abbrev dim (A : Mat m n K) := finrank K (range A.mulVecLin)

open Arche.Lessons.LinearSystems.Rank (rankSteps eliminate)

def J (K : Type*) [Field K] (m n r : ℕ) : Mat m n K :=
  of fun i j => if i.val = j.val ∧ j.val < r then 1 else 0

def Normal (A : Mat m n K) :=
  ∃ (P : (Mat m m K)ˣ) (Q : (Mat n n K)ˣ), P.val * A * Q.val = J K m n (dim A)

lemma initial (R : Mat m n K) (h : Reduced R) (i : Fin m) :
    i ∈ rows R ↔ i.val < (rows R).card := by
  have down (a b : Fin m) (ha : a < b) (hb : b ∈ rows R) : a ∈ rows R := by
    obtain ⟨j,_,hj⟩ := (column R h ⟨b,hb⟩).2.2 a ha
    exact by_contradiction fun e => hj (zeroRow R a e j)
  constructor
  · intro hi
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Fin.card_Iic]
    apply Finset.card_le_card
    intro a ha
    exact (Finset.mem_Iic.mp ha).eq_or_lt.elim (fun e => e.symm ▸ hi) (fun l => down a i l hi)
  · intro lt
    by_contra hn
    apply lt.not_ge
    rw [← Fin.card_Iio]
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun ge =>
      hn (ge.eq_or_lt.elim (fun e => e.symm ▸ ha) (fun l => down i a l ha)))

-- D selects the pivot columns. D times the unwanted entries gives the
-- coefficients of all the simultaneous column subtractions.
def kept (R : Mat m n K) (h : Reduced R) : Mat m n K :=
  of fun i j => if j ∈ piv R h then R i j else 0

lemma clearColumns (R : Mat m n K) (h : Reduced R) :
    ∃ Q : (Mat n n K)ˣ, R * Q.val = kept R h := by
  let D : Mat n m K := of fun j i =>
    if hi : i ∈ rows R then if j = pivot R h ⟨i,hi⟩ then 1 else 0 else 0
  let U := kept R h
  have select (B : Mat m n K) (i a : Fin m) :
      (B * D) i a = if ha : a ∈ rows R then B i (pivot R h ⟨a,ha⟩) else 0 := by
    by_cases ha : a ∈ rows R <;> simp [Matrix.mul_apply,D,ha]
  have same : U * D = R * D := by
    ext i a
    rw [select,select]
    split
    · rename_i ha
      have hp : pivot R h ⟨a,ha⟩ ∈ piv R h := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      simp [U,kept,hp]
    · rfl
  have act (i a : Fin m) :
      (R * D) i a = if i = a ∧ i ∈ rows R then 1 else 0 := by
    rw [select]
    by_cases e : i = a
    · subst a
      split <;> simp_all only [true_and,eq_self,↓reduceIte]
      simp [(column R h _).1]
    · split <;> simp [e,(column R h _).1]
  let E := D * (R - U)
  have sub : R * E = R - U := by
    unfold E
    rw [← Matrix.mul_assoc]
    ext i j
    by_cases hi : i ∈ rows R
    · simp [Matrix.mul_apply,act,hi]
    · simp [Matrix.mul_apply,act,hi,U,kept,zeroRow R i hi]
  have nil : E * E = 0 := by
    unfold E
    rw [← Matrix.mul_assoc,Matrix.mul_assoc D (R - U) D,Matrix.sub_mul,same,
      sub_self,Matrix.mul_zero,Matrix.zero_mul]
  have inv : (1 - E) * (1 + E) = 1 := by rw [sub_mul,one_mul,mul_add,mul_one,nil]; abel
  have rev : (1 + E) * (1 - E) = 1 := by rw [add_mul,one_mul,mul_sub,mul_one,nil]; abel
  refine ⟨⟨1-E,1+E,inv,rev⟩,?_⟩
  change R * (1-E) = U
  rw [Matrix.mul_sub,Matrix.mul_one,sub,sub_sub_cancel]

def perm (σ : Equiv.Perm (Fin n)) : Mat n n K :=
  of fun i j => if i = σ j then 1 else 0

lemma reorder (B : Mat m n K) (σ : Equiv.Perm (Fin n)) (i j) :
    (B * (perm σ : Mat n n K)) i j = B i (σ j) := by simp [Matrix.mul_apply,perm]

lemma arrange (R : Mat m n K) (h : Reduced R) (hn : (rows R).card ≤ n) :
    ∃ Q : (Mat n n K)ˣ, kept R h * Q.val = J K m n (rows R).card := by
  have hm : (rows R).card ≤ m := by simpa using (rows R).card_le_univ
  let t (j : Fin (rows R).card) : ↥(rows R) :=
    ⟨j.castLE hm,(initial R h _).mpr j.isLt⟩
  have inj : Function.Injective t := fun _ _ e => Fin.castLE_injective hm (congrArg Subtype.val e)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn) (pivot R h ∘ t)
    (Fin.castLE_injective hn) ((distinct R h).comp inj)
  have inv (s : Equiv.Perm (Fin n)) : (perm s : Mat n n K) * (perm s.symm : Mat n n K) = 1 := by
    ext i j
    rw [reorder]
    simp [perm,Matrix.one_apply]
  refine ⟨⟨perm σ,perm σ.symm,inv σ,inv σ.symm⟩,?_⟩
  ext i j
  change (kept R h * (perm σ : Mat n n K)) i j = _
  rw [reorder]
  by_cases hj : j.val < (rows R).card
  · let a : Fin (rows R).card := ⟨j.val,hj⟩
    have e : σ j = pivot R h (t a) := hs a
    have hp : σ j ∈ piv R h := by rw [e]; exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    simp only [kept,of_apply,hp,↓reduceIte]
    simp only [e,(column R h (t a)).1,J,of_apply,hj,and_true]
    simp [t,a,Fin.ext_iff]
  · have hp : σ j ∉ piv R h := by
      intro he
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp he
      let a : Fin (rows R).card := ⟨u.val.val,(initial R h _).mp u.property⟩
      have et : t a = u := Subtype.ext (Fin.ext rfl)
      have eq := σ.injective ((hs a).trans (by simpa [et] using hu))
      exact hj (eq ▸ (show (a.castLE hn).val < (rows R).card from a.isLt))
    simp [kept,J,hp,hj]

/-- lin.rank.normal-form.proof-by-row-and-column-operations -/
theorem byOperations (A : Mat m n K) : Normal A := by
  obtain ⟨P,h⟩ := eliminate A
  obtain ⟨count,_,_,hn,_⟩ := rankSteps A P h
  obtain ⟨Q₁,e⟩ := clearColumns _ h
  obtain ⟨Q₂,f⟩ := arrange _ h (count.le.trans hn)
  refine ⟨P,Q₁ * Q₂,?_⟩
  rw [Units.val_mul,← Matrix.mul_assoc,e,f,count]

def join {U V : Submodule K (Fin n → K)} (hc : IsCompl U V)
    (b : Basis (Fin k) K U) {l : ℕ} (c : Basis (Fin l) K V) (size : k+l = n) :=
  ((b.prod c).map (U.prodEquivOfIsCompl V hc)).reindex
    (finSumFinEquiv.trans (finCongr size))

lemma joinLeft {U V : Submodule K (Fin n → K)} (hc : IsCompl U V)
    (b : Basis (Fin k) K U) {l : ℕ} (c : Basis (Fin l) K V) (size : k+l = n)
    (i : Fin n) (hi : i.val < k) : join hc b c size i = (b ⟨i.val,hi⟩).val := by
  let e : Fin k ⊕ Fin l ≃ Fin n := finSumFinEquiv.trans (finCongr size)
  have he : e.symm i = Sum.inl ⟨i.val,hi⟩ := e.symm_apply_eq.mpr (Fin.ext rfl)
  unfold join
  rw [Basis.reindex_apply,he]
  simp [Submodule.coe_prodEquivOfIsCompl']

lemma joinRight {U V : Submodule K (Fin n → K)} (hc : IsCompl U V)
    (b : Basis (Fin k) K U) {l : ℕ} (c : Basis (Fin l) K V) (size : k+l = n)
    (i : Fin n) (hi : ¬ i.val < k) : join hc b c size i ∈ V := by
  let e : Fin k ⊕ Fin l ≃ Fin n := finSumFinEquiv.trans (finCongr size)
  let a : Fin l := ⟨i.val-k,by omega⟩
  have he : e.symm i = Sum.inr a := by
    apply e.symm_apply_eq.mpr
    apply Fin.ext
    change i.val = k + (i.val-k)
    omega
  unfold join
  rw [Basis.reindex_apply,he]
  simp [Submodule.coe_prodEquivOfIsCompl']

lemma adapted (A : Mat m n K) :
    ∃ (v : Basis (Fin n) K (Fin n → K)) (w : Basis (Fin m) K (Fin m → K)),
      ∀ j, A *ᵥ v j = if h : j.val < dim A then
        w ⟨j.val,h.trans_le (by simpa [dim,finrank_pi] using
          (range A.mulVecLin).finrank_le)⟩ else 0 := by
  let f := A.mulVecLin
  obtain ⟨U,hu⟩ := (ker f).exists_isCompl
  let d := Module.finBasis K (ker f)
  let g := f.rangeRestrict.domRestrict U
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact (injective_domRestrict_iff.mpr hu.symm.disjoint : Function.Injective
        (f.domRestrict U)) (congrArg Subtype.val he)
    · rintro ⟨_,x,rfl⟩
      obtain ⟨u,uh,z,zh,rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ U ⊔ ker f by rw [hu.symm.sup_eq_top]; trivial)
      refine ⟨⟨u,uh⟩,Subtype.ext ?_⟩
      change f u = f (u+z)
      rw [map_add,show f z = 0 from zh,add_zero]
  let e := LinearEquiv.ofBijective g bij
  have s : finrank K U = dim A := e.finrank_eq
  let b := (Module.finBasis K U).reindex (finCongr s)
  let c := b.map e
  obtain ⟨V,hv⟩ := (range f).exists_isCompl
  have sn : dim A + finrank K (ker f) = n := by
    simpa [finrank_pi] using f.finrank_range_add_finrank_ker
  have sm : dim A + finrank K V = m := by
    simpa [finrank_pi] using Submodule.finrank_add_eq_of_isCompl hv
  refine ⟨join hu.symm b d sn,join hv c (Module.finBasis K V) sm,?_⟩
  intro j
  split
  · rename_i hj
    rw [joinLeft _ _ _ _ _ hj,joinLeft hv c _ sm ⟨j.val,by omega⟩ hj]
    rfl
  · rename_i hj
    exact joinRight hu.symm b d sn j hj

def columns (b : Basis (Fin n) K (Fin n → K)) : (Mat n n K)ˣ :=
  let p := Pi.basisFun K (Fin n)
  ⟨p.toMatrix b,b.toMatrix p,by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]⟩

lemma entry (b : Basis (Fin n) K (Fin n → K)) (i j) : (columns b).val i j = b j i := by
  simp [columns,Basis.toMatrix_apply]

/-- lin.rank.normal-form.proof-by-adapted-bases -/
theorem byBases (A : Mat m n K) : Normal A := by
  obtain ⟨v,w,h⟩ := adapted A
  have eq : A * (columns v).val = (columns w).val * J K m n (dim A) := by
    ext i j
    have lhs : (A * (columns v).val) i j = (A *ᵥ v j) i := by
      simp [Matrix.mul_apply,entry,mulVec,dotProduct]
    rw [lhs,h]
    split
    · rename_i hj
      have hm : dim A ≤ m := by simpa [dim] using (range A.mulVecLin).finrank_le
      let a : Fin m := ⟨j.val,hj.trans_le hm⟩
      have test (x : Fin m) : x.val = j.val ↔ x = a := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      simp [Matrix.mul_apply,entry,J,hj,test]
      rfl
    · rename_i hj
      simp [Matrix.mul_apply,J,hj]
  refine ⟨(columns w)⁻¹,columns v,?_⟩
  rw [Matrix.mul_assoc,eq,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

def Related (B C : Mat m n K) :=
  ∃ (P : (Mat m m K)ˣ) (Q : (Mat n n K)ˣ), C = P.val * B * Q.val

lemma invariant {B C : Mat m n K} (h : Related B C) : dim B = dim C := by
  obtain ⟨P,Q,rfl⟩ := h
  have full : range Q.val.mulVecLin = ⊤ :=
    range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr Q.isUnit)
  let e := LinearEquiv.ofBijective P.val.mulVecLin
    ⟨mulVec_injective_of_isUnit P.isUnit,mulVec_surjective_iff_isUnit.mpr P.isUnit⟩
  unfold dim
  rw [mulVecLin_mul,range_comp_of_range_eq_top _ full,mulVecLin_mul,range_comp]
  exact (e.finrank_map_eq _).symm

lemma undo {B C : Mat m n K} (h : dim B = dim C) : Related B C := by
  obtain ⟨P,Q,u⟩ := byOperations B
  obtain ⟨S,T,v⟩ := byOperations C
  rw [h,← v] at u
  refine ⟨S⁻¹ * P,Q * T⁻¹,?_⟩
  rw [Units.val_mul,Units.val_mul,Matrix.mul_assoc (S⁻¹).val,← Matrix.mul_assoc,
    Matrix.mul_assoc (S⁻¹).val,u,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,
    Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

lemma limits (A : Mat m n K) : dim A ≤ min m n :=
  le_min (by simpa [dim] using (range A.mulVecLin).finrank_le)
    (by simpa [dim] using A.mulVecLin.finrank_range_le)

lemma realize (K : Type*) [Field K] (h : k ≤ min m n) : dim (J K m n k) = k := by
  obtain ⟨hm,hn⟩ := le_min_iff.mp h
  let v (i : Fin k) := (J K m n k).col (i.castLE hn)
  have independent : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have e := congrFun hc (i.castLE hm)
    have test (j : Fin k) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
    simpa [Finset.sum_apply,v,Matrix.col,J,test] using e
  have span : Submodule.span K (Set.range (J K m n k).col) =
      Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : j.val < k
      · exact Submodule.subset_span ⟨⟨j.val,hj⟩,rfl⟩
      · rw [show (J K m n k).col j = 0 by funext i; simp [Matrix.col,J,hj]]
        exact Submodule.zero_mem _
    · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hn,rfl⟩)
  unfold dim
  rw [range_mulVecLin,span,finrank_span_eq_card independent,Fintype.card_fin]

/-- lin.rank.equivalence.proof. Rank labels the classes bijectively
by the elements of Fin (min m n + 1). -/
theorem equivalence (B C : Mat m n K) :
    (Related B C ↔ dim B = dim C) ∧
    Function.Surjective (fun A : Mat m n K =>
      (⟨dim A,Nat.lt_succ_of_le (limits A)⟩ : Fin (min m n + 1))) := by
  refine ⟨⟨invariant,undo⟩,fun i => ⟨J K m n i.val,Fin.ext ?_⟩⟩
  exact realize K (Nat.le_of_lt_succ i.isLt)

end Arche.Lessons.Rank.NormalForm
