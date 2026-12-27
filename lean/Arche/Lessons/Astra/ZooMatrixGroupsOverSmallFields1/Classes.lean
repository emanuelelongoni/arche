import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special
open Matrix
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Classes
open Special Arche.Lessons.Linear.NonsplitTorus

abbrev Pairs (s : F) := {p : F × F // p.1^2 + s*p.1*p.2 + p.2^2 = 1}

private lemma pairs (x : G) (h : x ≠ 1) (h' : x ≠ -1) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card (Pairs x.val.trace) := by
  have ns : ∀ t : F, x.val ≠ t • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro t he
    have hd := x.property
    rw [he,det_smul,Fintype.card_fin,det_one,mul_one] at hd
    rcases sq_eq_one_iff.mp hd with rfl|rfl
    · exact h (Subtype.ext (by simpa using he))
    · exact h' (Subtype.ext (by simpa using he))
  let f : Pairs x.val.trace → Subgroup.centralizer ({x} : Set G) := fun p =>
    ⟨⟨pair x.val p.val, by
      rw [detPair, x.property, one_mul]
      exact p.property⟩, by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        apply Subtype.ext
        exact (normalForm _ _ ns).mpr ⟨p.val,rfl⟩⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun p q hp => ?_, ?_⟩
  · exact Subtype.ext (pairInjective _ ns (congrArg (fun z => z.val.val) hp))
  · rintro ⟨y,hy⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hy
    obtain ⟨⟨i,j⟩,he⟩ := (normalForm x.val y.val ns).mp (congrArg Subtype.val hy.eq)
    have hd := y.property
    rw [← he, detPair, x.property, one_mul] at hd
    exact ⟨⟨(i,j),hd⟩,Subtype.ext (Subtype.ext he)⟩

lemma classSize (x : G) (h : x ≠ 1) (h' : x ≠ -1) :
    (conjugatesOf x).ncard = if x.val.trace = 0 then 6 else 4 := by
  have ho := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
  rw [Nat.card_prod,ConjAct.orbit_eq_carrier_conjClasses,ConjAct.stabilizer_eq_centralizer] at ho
  change (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G at ho
  rw [card,pairs x h h',Nat.card_eq_fintype_card] at ho
  have hh : ∀ s : F, Fintype.card (Pairs s) = if s = 0 then 4 else 6 := by decide
  rw [hh] at ho
  split_ifs at ho ⊢ <;> omega

lemma separate : ¬ IsConj u u⁻¹ := by
  rw [isConj_iff]
  rintro ⟨k,h⟩
  rw [mul_inv_eq_iff_eq_mul] at h
  have h0 := congrArg (fun x : G => x.val 0 0) h
  have h1 := congrArg (fun x : G => x.val 0 1) h
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at h0 h1
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at h0 h1
  simp [u] at h0 h1
  have hd := k.property
  rw [det_fin_two] at hd
  have ne : ∀ x : F, -(x^2) ≠ 1 := by decide
  apply ne (k.val 0 0)
  grind

lemma classU : conjugatesOf u = ↑pos := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro x hx
    simp [pos] at hx
    rw [show x ∈ conjugatesOf u ↔ IsConj u x by rfl, isConj_iff]
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨a,by decide⟩
    · exact ⟨v⁻¹,by decide⟩
    · exact ⟨u⁻¹ * a,by decide⟩
  · rw [Set.ncard_coe_finset, classSize _ (by decide) (by decide)]
    decide

lemma classInv : conjugatesOf u⁻¹ = ↑negInv := by
  ext x
  have he : IsConj u⁻¹ x ↔ IsConj u x⁻¹ := by
    rw [isConj_iff,isConj_iff]
    constructor <;> rintro ⟨g,hg⟩ <;> refine ⟨g,?_⟩ <;>
      simpa [mul_assoc] using congrArg Inv.inv hg
  change IsConj u⁻¹ x ↔ _
  rw [he,← show x⁻¹ ∈ conjugatesOf u ↔ IsConj u x⁻¹ by rfl, classU]
  simp [negInv,pos,inv_eq_iff_eq_inv]

lemma negative (x : G) (s : Finset G) (hs : conjugatesOf x = ↑s) :
    conjugatesOf (-x) = ↑(s.image (-·)) := by
  ext y
  have hh : IsConj (-x) y ↔ IsConj x (-y) := by
    simp [isConj_iff,neg_eq_iff_eq_neg]
  change IsConj (-x) y ↔ _
  rw [hh,← show -y ∈ conjugatesOf x ↔ IsConj x (-y) by rfl, hs]
  simp

lemma classA : conjugatesOf a = ↑four := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rw [← traces.1]
    intro x hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hx
    change (g*a*g⁻¹).val.trace = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_left]
    decide
  · rw [Set.ncard_coe_finset,fcard,classSize _ (by decide) (by decide)]
    decide

def blocks : Fin 7 → Finset G :=
  ![{1},{-1},pos,negInv,pos.image (-·),negInv.image (-·),four]
def reps : Fin 7 → G := ![1,-1,u,u⁻¹,-u,-(u⁻¹),a]

lemma block (i : Fin 7) : conjugatesOf (reps i) = ↑(blocks i) := by
  fin_cases i
  · change conjugatesOf (1:G) = ↑({1} : Finset G)
    ext; simp [conjugatesOf]
  · change conjugatesOf (-(1:G)) = ↑({-1} : Finset G)
    ext x
    simp [conjugatesOf,isConj_iff,eq_comm]
  · exact classU
  · exact classInv
  · exact negative _ _ classU
  · exact negative _ _ classInv
  · exact classA

lemma cover (x : G) : ∃ i, x ∈ blocks i := by
  have he : ∀ x ∈ ({1,-1} ∪ three ∪ six ∪ four : Finset G), ∃ i, x ∈ blocks i := by decide
  apply he
  obtain ⟨_,_,ht,hf,hs⟩ := sets
  have t : orderOf x = 3 → x ∈ three := fun h => (show x ∈ (↑three : Set G) by rw [← ht]; exact h)
  have f : orderOf x = 4 → x ∈ four := fun h => (show x ∈ (↑four : Set G) by rw [← hf]; exact h)
  have s : orderOf x = 6 → x ∈ six := fun h => (show x ∈ (↑six : Set G) by rw [← hs]; exact h)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have := orderCases x
  grind

lemma seven : Nat.card (ConjClasses G) = 7 := by
  let f := fun i => ConjClasses.mk (reps i)
  have inj : Function.Injective f := by
    intro i j h
    have he : blocks i = blocks j := by
      apply Finset.coe_injective
      rw [← block, ← block]
      exact congrArg ConjClasses.carrier h
    exact (by decide : ∀ i j, blocks i = blocks j → i = j) i j he
  have surj : Function.Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,hi⟩ := cover x
      refine ⟨i,ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      change x ∈ conjugatesOf (reps i)
      rw [block]
      exact hi
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_fin]

def Data : Prop :=
  Nat.card (ConjClasses G) = 7 ∧ (∀ i, conjugatesOf (reps i) = ↑(blocks i)) ∧
  (∀ i, (blocks i).card = ![1,1,4,4,4,4,6] i) ∧
  (∀ x : G, ∃ i, x ∈ blocks i) ∧ ¬ IsConj u u⁻¹ ∧
  (∀ x : G, x ≠ 1 → x ≠ -1 →
    (conjugatesOf x).ncard = if x.val.trace = 0 then 6 else 4) ∧
  Nat.card G = 1 + 1 + 4 + 4 + 4 + 4 + 6

theorem data : Data := ⟨seven,block,by decide,cover,separate,classSize,card⟩
end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Classes
