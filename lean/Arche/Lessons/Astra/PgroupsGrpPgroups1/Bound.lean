import Mathlib
import Arche.Lessons.PGroups.PCentre
import Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups

namespace Arche.Lessons.Astra.PgroupsGrpPgroups1.Bound

open Subgroup Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups
universe u
open QuotientGroup Arche.Lessons.PGroups.PCentre
theorem grow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (h : IsPGroup p G)
    (A B : Subgroup G) [ha : A.Normal] [B.Normal] (lt : B < A) :
    ∃ (C : Subgroup G) (x : G), C.Normal ∧ C ≤ A ∧ Nat.card C = Nat.card B * p ∧
      C = B ⊔ Subgroup.zpowers x ∧ ∀ g : G, x⁻¹ * (g*x*g⁻¹) ∈ B := by
  let f := mk' B
  have ker : f.ker = B := ker_mk' B
  have pre : (A.map f).comap f = A := comap_map_eq_self (ker.symm ▸ lt.le)
  have hn : (A.map f).Normal := ha.map f (mk'_surjective B)
  have ne : A.map f ≠ ⊥ := by
    intro e
    rw [e] at pre
    change f.ker = A at pre
    rw [ker] at pre
    exact lt.ne pre
  obtain ⟨n,hq⟩ := (h.to_quotient B).exists_card_eq
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p (normalFixed hq (A.map f) ne).1
  obtain ⟨x,hx⟩ := mk'_surjective B y.val
  change f x = y.val at hx
  have ho : orderOf (f x) = p := by rw [hx,Subgroup.orderOf_coe,hy]
  have hz : f x ∈ center (G ⧸ B) := hx.symm ▸ y.2.2
  have hem : f x ∈ A.map f := hx.symm ▸ y.2.1
  refine ⟨(zpowers (f x)).comap f,x,(normal_of_le_center (zpowers_le.mpr hz)).comap f,
    (comap_mono (zpowers_le.mpr hem)).trans_eq pre,?_,?_,?_⟩
  · rw [← ho,← Nat.card_zpowers,← Nat.card_prod]
    exact Nat.card_congr (preimageMkEquivSubgroupProdSet B (zpowers (f x)))
  · rw [← MonoidHom.map_zpowers,comap_map_eq,ker,sup_comm]
  · intro g
    rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,map_inv,
      mem_center_iff.mp hz (f g),mul_inv_cancel_right,inv_mul_cancel]


variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- At each step append the displacement of a new generator.
Matching all displacements forces equal conjugation on the subgroup generated so far. -/
lemma recordChain
    (h : IsPGroup p G)
    (A : Subgroup G) [A.Normal] {a : ℕ} (ha : Nat.card A = p^a)
    (i : ℕ) (hi : i ≤ a) :
    ∃ B : Subgroup G, B.Normal ∧ B ≤ A ∧ Nat.card B = p^i ∧
      ∃ (T : Type u) (_ : Finite T), Nat.card T = p^(∑ j ∈ Finset.range i, j) ∧
        ∃ f : G → T, ∀ g k, f g = f k → B ≤ centralizer {g⁻¹*k} := by
  induction i with
  | zero =>
    exact ⟨⊥,inferInstance,bot_le,by simp,PUnit,inferInstance,by simp,fun _ => .unit,
      fun _ _ _ => bot_le⟩
  | succ i ih =>
    obtain ⟨B,nb,le,hb,T,ft,ht,f,hf⟩ := ih (by omega)
    have lt : B < A := lt_of_le_of_ne le (fun e => by
      have h : p^i < p^a := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr hi
      rw [← hb,← ha,e] at h
      exact lt_irrefl _ h)
    obtain ⟨C,x,nc,ca,hc,gen,dis⟩ := grow h A B lt
    refine ⟨C,nc,ca,by rw [hc,hb,pow_succ],T × B,inferInstance,?_,
      fun g => (f g,⟨_,dis g⟩),?_⟩
    · rw [Nat.card_prod,ht,hb,Finset.sum_range_succ,pow_add]
    · intro g k eq
      rw [gen]
      apply sup_le (hf g k (congrArg Prod.fst eq))
      apply zpowers_le.mpr
      apply mem_centralizer_singleton_iff.mpr
      have he : g*x*g⁻¹ = k*x*k⁻¹ :=
        mul_left_cancel (congrArg (fun z : T × B => z.2.val) eq)
      change x * (g⁻¹*k) = g⁻¹*k*x
      calc
        _ = g⁻¹*(g*x*g⁻¹)*k := by group
        _ = g⁻¹*k*x := by rw [he]; group

omit [Finite G] in
theorem bound {n : ℕ} (size : Nat.card G = p^n) :
    ∃ (A : Subgroup G) (a : ℕ), A.Normal ∧ IsMulCommutative A ∧
      Nat.card A = p^a ∧ n ≤ a*(a+1)/2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (size ▸ pow_ne_zero _ hp.out.ne_zero)
  have h := IsPGroup.of_card size
  obtain ⟨⟨A,hA⟩,self⟩ := enlarge_by_a_central_element.{u,u}.1 p G h
  have eq := (self A hA).1
  have na := hA.prop.1
  obtain ⟨a,ha⟩ := (h.to_subgroup A).exists_card_eq
  refine ⟨A,a,na,le_centralizer_iff_isMulCommutative.mp eq.ge,ha,?_⟩
  obtain ⟨B,_,le,hb,T,ft,ht,f,hf⟩ := recordChain h A ha a le_rfl
  have he : B = A := eq_of_le_of_card_ge le (by rw [ha,hb])
  have inj : Function.Injective (fun y : G ⧸ A => f y.out) := by
    intro y z hy
    have cent := hf y.out z.out hy
    rw [he] at cent
    have key : y.out⁻¹*z.out ∈ A := by
      apply eq.le
      exact mem_centralizer_iff.mpr fun x hx =>
        (mem_centralizer_singleton_iff.mp (cent hx)).eq
    exact (QuotientGroup.out_eq' y).symm.trans
      ((QuotientGroup.eq.mpr key).trans (QuotientGroup.out_eq' z))
  have hi : A.index ≤ Nat.card T := Nat.card_le_card_of_injective _ inj
  have hi' : p^n ≤ p^a * p^(∑ j ∈ Finset.range a, j) := by
    rw [← size,← ha,← ht,← A.card_mul_index]
    exact Nat.mul_le_mul_left _ hi
  rw [← pow_add, Nat.pow_le_pow_iff_right hp.out.one_lt] at hi'
  apply hi'.trans_eq
  rw [add_comm,← Finset.sum_range_succ,Finset.sum_range_id,Nat.add_sub_cancel,mul_comm]

end Arche.Lessons.Astra.PgroupsGrpPgroups1.Bound
