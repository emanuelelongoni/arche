import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLClasses
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLNormal
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Cycles

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Compare
open ZooMatrixGroupsOverSmallFields1 Special Lines Subgroup
open ZooSymmetricGroupS41
open Matrix.SpecialLinearGroup
abbrev C := Multiplicative (ZMod 2)

lemma scount (k : ℕ) : {x : S | orderOf x = k}.ncard = (Cycles.orders k).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [Cycles.orders]

/-- The generators of each subgroup of order three are one inverse pair. -/
lemma pairs : Nat.card {H : Subgroup S // Nat.card H = 3} = 4 := by
  classical
  let X := {x : S // orderOf x = 3}
  let Y := {H : Subgroup S // Nat.card H = 3}
  let f : X → Y := fun x => ⟨zpowers x.val,(Nat.card_zpowers _).trans x.property⟩
  have fibre (H : Y) : Nat.card {x // f x = H} = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card H.val by rw [H.property])
    have ox : orderOf (x.val : S) = 3 := (Subgroup.orderOf_coe x).trans hx
    have ne : x.val ≠ 1 := by intro h; rw [h,orderOf_one] at ox; omega
    have diff : x.val ≠ x.val⁻¹ := by
      intro h
      have d : orderOf x.val ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two,← eq_inv_iff_mul_eq_one]; exact h)
      rw [ox] at d
      contradiction
    have full : ({1,x.val,x.val⁻¹} : Set S) = H.val := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · rintro y (rfl|rfl|h)
        · exact H.val.one_mem
        · exact x.property
        · exact (show y = x.val⁻¹ from h).symm ▸ H.val.inv_mem x.property
      · rw [← Nat.card_coe_set_eq,show Nat.card ↥(H.val : Set S) = 3 from H.property,
          Set.ncard_eq_three.mpr ⟨1,x.val,x.val⁻¹,ne.symm,by simp [ne],diff,rfl⟩]
    let a : X := ⟨x.val,ox⟩
    let b : X := ⟨x.val⁻¹,by rw [orderOf_inv,ox]⟩
    have ha : f a = H := Subtype.ext (eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [H.property,Nat.card_zpowers,ox]))
    have hb : f b = H := by
      apply Subtype.ext
      change zpowers x.val⁻¹ = H.val
      rw [zpowers_inv]
      exact congrArg Subtype.val ha
    change {z : X | f z = H}.ncard = 2
    refine Set.ncard_eq_two.mpr ⟨a,b,fun h => diff (congrArg Subtype.val h),?_⟩
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    refine ⟨fun hz => ?_, by rintro (rfl|rfl) <;> assumption⟩
    have mem : z.val ∈ ({1,x.val,x.val⁻¹} : Set S) := by
      rw [full,← hz]
      exact mem_zpowers _
    have nz : z.val ≠ 1 := fun h => by have hz' := z.property; rw [h,orderOf_one] at hz'; omega
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,nz,false_or] at mem
    exact mem.imp Subtype.ext Subtype.ext
  let := Fintype.ofFinite Y
  have card : Nat.card X = 8 := (scount 3).trans Cycles.distributions.2.2.1
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma] at card
  simp only [fibre,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at card
  change Nat.card Y = 4
  omega

lemma same {A B : Type*} [Group A] [Group B] (e : A ≃* B) (k : ℕ) :
    {x : A | orderOf x = k}.ncard = {y : B | orderOf y = k}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => (e.orderOf_eq x).symm.congr_left)

theorem special :
    Nat.card G = 24 ∧ Nat.card S = 24 ∧
    Nat.card {H : Subgroup G // Nat.card H = 3} = 4 ∧
    Nat.card {H : Subgroup S // Nat.card H = 3} = 4 ∧
    {x : G | orderOf x = 2} = {-1} ∧ {x : G | orderOf x = 2}.ncard = 1 ∧
    {x : S | orderOf x = 2}.ncard = 9 ∧
    Nat.card (center G) = 2 ∧ center S = ⊥ ∧
    ¬ Nonempty (G ≃* S) ∧ Nonempty ((G ⧸ center G) ≃* alternatingGroup (Fin 4)) := by
  have h : {x : S | orderOf x = 2}.ncard = 9 := (scount 2).trans Cycles.distributions.2.1
  have k : {x : G | orderOf x = 2}.ncard = 1 := Special.orderCounts.2.1
  refine ⟨Special.card,Arche.Lessons.CertFour.PermSmall.Shared.card_S4,Sheet.nonCounts.1,pairs,
    Special.sets.2.1,k,h,Sheet.zcard,Cycles.center,?_,Sheet.alt⟩
  rintro ⟨e⟩
  have eq := same e 2
  omega

lemma ccard : Nat.card C = 2 := Nat.card_zmod 2

lemma product_order {A : Type*} [Group A] (x : A × C)
    (h : orderOf x.1 ∈ ({1,2,3,4,6} : Set ℕ)) :
    orderOf x ∈ ({1,2,3,4,6} : Set ℕ) := by
  have hc := orderOf_dvd_natCard x.2
  rw [ccard,Nat.dvd_prime Nat.prime_two] at hc
  rw [Prod.orderOf]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with h|h|h|h|h <;> rcases hc with hc|hc <;> rw [h,hc] <;> decide

lemma product_center : Nat.card (center (G × C)) = 4 := by
  rw [Subgroup.center_prod,Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod,CommGroup.center_eq_top,Subgroup.card_top,ccard]
  exact congrArg (· * 2) Sheet.zcard

lemma sOrders (x : S × C) : orderOf x ≠ 8 := by
  have h := Cycles.props x.1
  unfold Cycles.properties at h
  have e := product_order x (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  omega

lemma gOrders (x : G × C) : orderOf x ≠ 8 := by
  have h := Special.orderCases x.1
  have e := product_order x (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  omega

theorem general :
    GLNormal.D = GLNormal.δ.ker ∧
    (∃ _ : GLNormal.D.Normal, Nonempty (G ≃* GLNormal.D) ∧ Nonempty ((L ⧸ GLNormal.D) ≃* C)) ∧
    (center L : Set L) = {1,-1} ∧ Nat.card (center L) = 2 ∧
    Nonempty ((L ⧸ center L) ≃* S) ∧ Nat.card (center (G × C)) = 4 ∧
    {x : L | orderOf x = 8}.ncard = 12 ∧
    (∀ x : G × C, orderOf x ≠ 8) ∧ (∀ x : S × C, orderOf x ≠ 8) ∧
    ¬ Nonempty (L ≃* G × C) ∧ ¬ Nonempty (L ≃* S × C) := by
  have he : GLNormal.D = GLNormal.δ.ker := range_toGL_eq_ker_det
  have norm : GLNormal.D.Normal := he.symm ▸ GLNormal.δ.normal_ker
  have size : Nat.card (L ⧸ GLNormal.D) = 2 := by
    have e := GLNormal.D.card_mul_index
    rw [GLNormal.card_D,GLClasses.card] at e
    rw [← GLNormal.D.index_eq_card]
    omega
  have hZ : center L = π.ker := by
    apply SetLike.coe_injective
    rw [GLClasses.centre]
    exact Set.ext fun x => (Lines.kernel x).symm
  have hcard : Nat.card (center L) = 2 := by rw [hZ, Lines.kcard]
  have eight : {x : L | orderOf x = 8}.ncard = 12 := GLClasses.counted 5
  refine ⟨he,⟨norm,⟨MonoidHom.ofInjective toGL_injective⟩,⟨mulEquivOfPrimeCardEq size ccard⟩⟩,
    GLClasses.centre,hcard,⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans
      (QuotientGroup.quotientKerEquivOfSurjective π Lines.onto)⟩,
    product_center,eight,gOrders,sOrders,?_,?_⟩
  · rintro ⟨e⟩
    have eq := Nat.card_congr (Subgroup.centerCongr e).toEquiv
    rw [hcard,product_center] at eq
    contradiction
  · rintro ⟨e⟩
    obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show {x : L | orderOf x = 8}.ncard ≠ 0 by omega)
    exact sOrders (e x) ((e.orderOf_eq x).trans hx)

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Compare
