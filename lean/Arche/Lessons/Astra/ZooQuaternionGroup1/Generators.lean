import Arche.Lessons.Products.QuaternionNoProduct
import Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic

namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Generators

open Products.QuaternionNoProduct QuaternionGroup Subgroup
open GroupProofs.FreePresentations1.Dicyclic GroupProofs.FreePresentations2.Shared
noncomputable section

abbrev Q := QuaternionGroup 2
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def labels : Fin 8 → Q := ![a 0,a 2,a 1,a 3,xa 0,xa 2,xa 3,xa 1]
def mats : Fin 8 → M := ![1,-1,A,-A,B,-B,C,-C]

def table : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,1,2,3,4,5,6,7],![1,0,3,2,5,4,7,6],
    ![2,3,1,0,6,7,5,4],![3,2,0,1,7,6,4,5],
    ![4,5,7,6,1,0,2,3],![5,4,6,7,0,1,3,2],
    ![6,7,4,5,3,2,1,0],![7,6,5,4,2,3,0,1]]

lemma nine :
    A*A = -1 ∧ B*B = -1 ∧ C*C = -1 ∧
    A*B = C ∧ B*C = A ∧ C*A = B ∧ B*A = -C ∧ C*B = -A ∧ A*C = -B := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,C,Matrix.mul_apply,Fin.sum_univ_two]

lemma listed (i : Fin 8) : representation (labels i) = mats i := by
  fin_cases i <;> rfl

lemma size : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; rfl

lemma labels_bijective : Function.Bijective labels := by
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨by unfold Function.Injective; decide,by rw [size,Nat.card_fin]⟩

lemma products (i j : Fin 8) : mats i * mats j = mats (table i j) := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := nine
  fin_cases i <;> fin_cases j <;>
    simp [mats,table,aa,bb,cc,ab,bc,ca,ba,cb,ac]

theorem multiplication :
    A^2 = -1 ∧ B^2 = -1 ∧ C^2 = -1 ∧ A*B*C = -1 ∧
    A*B = C ∧ B*C = A ∧ C*A = B ∧ B*A = -C ∧ C*B = -A ∧ A*C = -B ∧
    (∀ X Y : M, Commute (-1:M) X ∧ (-X)*Y = -(X*Y) ∧ X*(-Y) = -(X*Y) ∧ (-X)*(-Y) = X*Y) ∧
    (∃ H : Subgroup Mˣ, Set.range (fun u : H => (u.val : M)) =
      {1,-1,A,-A,B,-B,C,-C} ∧ Nat.card H = 8 ∧
      ∃ e : Q ≃* H, ∀ i, ((e (labels i)).val : M) = mats i) ∧
    Function.Bijective labels ∧
    (∀ i, (mats i).det = 1 ∧ (mats i)⁻¹ = if i < 2 then mats i else -mats i) ∧
    ∀ i j, mats i * mats j = mats (table i j) := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := nine
  refine ⟨by rw [sq,aa],by rw [sq,bb],by rw [sq,cc],by rw [ab,cc],ab,bc,ca,ba,cb,ac,
    fun X Y => ⟨by simp [Commute,SemiconjBy],neg_mul X Y,mul_neg X Y,neg_mul_neg X Y⟩,
    ⟨_,matrixRange,(Nat.card_congr matrixIso.toEquiv).symm.trans size,matrixIso,listed⟩,
    labels_bijective,?_,products⟩
  intro i
  constructor
  · fin_cases i <;> norm_num [mats,Matrix.det_fin_two,A,B,C]
  · apply Matrix.inv_eq_left_inv
    fin_cases i <;> norm_num [mats,aa,bb,cc]

abbrev iA : Q := a 1
abbrev iB : Q := xa 0
abbrev iC : Q := xa 3

def minimal (x y : Q) : Prop :=
  closure {x,y} = ⊤ ∧ ∀ T : Set Q, T ⊂ {x,y} → closure T ≠ ⊤

lemma orders : ∀ i, orderOf (labels i) = if i = 0 then 1 else if i = 1 then 2 else 4 := by
  intro i
  fin_cases i <;> simp [labels,orderOf_a,orderOf_xa] <;> rfl

lemma single (g : Q) : closure {g} ≠ ⊤ := by
  obtain ⟨i,rfl⟩ := labels_bijective.surjective g
  rw [← zpowers_eq_closure]
  intro e
  have card := Nat.card_zpowers (labels i)
  rw [e,card_top,size,orders] at card
  split_ifs at card <;> omega

lemma minimal_of {x y : Q} (h : closure {x,y} = ⊤) : minimal x y := by
  refine ⟨h,?_⟩
  rintro T ⟨sub,proper⟩ ht
  have one (g : Q) (le : T ⊆ {g}) := single g (top_unique (ht ▸ closure_mono le))
  apply proper
  rintro _ (rfl|rfl)
  · by_contra hn
    exact one y (fun z hz => (sub hz).resolve_left (by rintro rfl; contradiction))
  · by_contra hn
    exact one x (fun z hz => (sub hz).resolve_right (by rintro rfl; contradiction))

lemma pair (H : Subgroup Q) (ha : iA ∈ H) (hb : iB ∈ H) : H = ⊤ := by
  have hc : iC ∈ H := by rw [show iC = iA * iB by decide]; exact H.mul_mem ha hb
  have hm : a 2 ∈ H := by rw [show (a 2 : Q) = iA * iA by decide]; exact H.mul_mem ha ha
  apply top_unique
  intro g _
  obtain ⟨i,rfl⟩ := labels_bijective.surjective g
  fin_cases i
  · exact H.one_mem
  · exact hm
  · exact ha
  · exact H.mul_mem hm ha
  · exact hb
  · exact H.mul_mem hm hb
  · exact hc
  · exact H.mul_mem hm hc

lemma all_pairs : minimal iA iB ∧ minimal iB iC ∧ minimal iA iC := by
  refine ⟨minimal_of (pair _ (subset_closure (by simp)) (subset_closure (by simp))),
    minimal_of (pair _ ?_ (subset_closure (by simp))),minimal_of (pair _ (subset_closure (by simp)) ?_)⟩
  · exact (show iB * iC = iA by decide) ▸
      (show iB * iC ∈ closure {iB,iC} from mul_mem (subset_closure (by simp)) (subset_closure (by simp)))
  · exact (show iC * iA = iB by decide) ▸
      (show iC * iA ∈ closure {iA,iC} from mul_mem (subset_closure (by simp)) (subset_closure (by simp)))

lemma larger (x y : Q) (hx : orderOf x = 4) (hy : y ∉ zpowers x) : closure {x,y} = ⊤ := by
  let H := closure {x,y}
  have sub : zpowers x ≤ H := zpowers_le.mpr (subset_closure (by simp))
  have gt : 4 < Nat.card H := by
    by_contra! h
    have e := eq_of_le_of_card_ge sub (by rw [Nat.card_zpowers,hx]; exact h)
    exact hy (e.symm ▸ (show y ∈ H from subset_closure (by simp)))
  have d := H.card_subgroup_dvd_card
  rw [size] at d
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp d
  apply H.eq_top_of_card_eq
  rw [size]
  rw [h] at gt ⊢
  interval_cases k <;> norm_num at gt <;> norm_num

lemma presentation :
    OrderAndForms 2 ∧ ∃ e : Pres (dic 2) ≃* Q, e (gen (dic 2) 0) = iA ∧ e (gen (dic 2) 1) = iB := by
  have sur := form_surjective (n := 2) (by decide)
  have : Finite (Pres (dic 2)) := Finite.of_surjective _ sur
  have bound : Nat.card (Pres (dic 2)) ≤ 8 := by
    simpa [Nat.card_prod] using Nat.card_le_card_of_surjective _ sur
  let φ : Fin 2 → Q := ![iA,iB]
  have ok : ∀ r ∈ dic 2, val φ r = 1 := (relators_dic φ).mpr (by unfold φ; decide)
  let f := dyck φ ok
  have fa : f (gen (dic 2) 0) = iA := dyck_gen φ ok 0
  have fb : f (gen (dic 2) 1) = iB := dyck_gen φ ok 1
  have onto : Function.Surjective f :=
    MonoidHom.range_eq_top.mp (pair f.range ⟨_,fa⟩ ⟨_,fb⟩)
  have eq := bound.antisymm (size ▸ Nat.card_le_card_of_surjective _ onto)
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr ⟨onto,eq.trans size.symm⟩
  refine ⟨of_injective (by decide) ?_,MulEquiv.ofBijective f bij,fa,fb⟩
  apply ((Nat.bijective_iff_surjective_and_card _).mpr ⟨sur,?_⟩).injective
  simp [eq]

theorem generators :
    representation iA = A ∧ representation iB = B ∧ representation iC = C ∧
    (minimal iA iB ∧ minimal iB iC ∧ minimal iA iC) ∧
    (∀ x y : Q, orderOf x = 4 → orderOf y = 4 → y ∉ zpowers x → closure {x,y} = ⊤) ∧
    (∀ g : Q, closure {g} ≠ ⊤) ∧
    (∀ i, orderOf (labels i) = if i = 0 then 1 else if i = 1 then 2 else 4) ∧
    OrderAndForms 2 ∧ ∃ e : Pres (dic 2) ≃* Q, e (gen (dic 2) 0) = iA ∧ e (gen (dic 2) 1) = iB :=
  ⟨rfl,rfl,rfl,all_pairs,fun x y hx _ => larger x y hx,single,orders,presentation⟩

end
end Arche.Lessons.Astra.ZooQuaternionGroup1.Generators
