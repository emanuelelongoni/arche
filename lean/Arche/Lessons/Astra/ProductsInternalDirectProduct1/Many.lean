import Arche.Lessons.Products.InternalDirectProduct

namespace Arche.Lessons.Astra.ProductsInternalDirectProduct1.Many

open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

variable {G : Type*} [Group G] {n : ℕ}

/-- The ordered set product of the first k factors is their normal join. -/
private lemma product_join (H : ℕ → Subgroup G) (normal : ∀ i, (H i).Normal) (k : ℕ) :
    (List.ofFn fun i : Fin k => (H i.val : Set G)).prod = (prefixJoin H k : Set G) ∧
    (prefixJoin H k).Normal := by
  constructor
  · induction k with
    | zero =>
      ext x
      simp [prefixJoin]
    | succ k ih =>
      let : (H k).Normal := normal k
      rw [prefixJoinSucc, normalProductByProjectionIsJoin, List.ofFn_succ',
        List.concat_eq_append, List.prod_append, List.prod_singleton]
      exact congrArg (· * (H k : Set G)) ih
  · let : ∀ i : Fin k, (H i.val).Normal := fun i => normal _
    unfold prefixJoin
    infer_instance

def Recognition (H : Fin n → Subgroup G) : Prop :=
  List.TFAE [
    IndependentFactors H ∧ (⨆ i, H i) = ⊤,
    ∃ e : (∀ i, H i) ≃* G, ∀ x, e x = (List.ofFn fun i => (x i : G)).prod,
    (List.ofFn fun i => (H i : Set G)).prod = Set.univ ∧
      ∀ i : Fin n, 0 < i.val →
        (List.ofFn fun j : Fin i.val => (H ⟨j.val, j.isLt.trans i.isLt⟩ : Set G)).prod ∩
          (H i : Set G) = {1}]

private theorem prefix_cycle (H : ℕ → Subgroup G) (normal : ∀ i, (H i).Normal) (n : ℕ) :
    Recognition (fun i : Fin n => H i.val) := by
  unfold Recognition
  tfae_have i_iii : 1 → 3 := by
    rintro ⟨indep, full⟩
    constructor
    · rw [(product_join H normal n).1]
      exact congrArg SetLike.coe (show prefixJoin H n = ⊤ from full)
    · intro i _
      have meet := independenceGivesEarlierMeet H n indep i.val i.isLt
      rw [(product_join H normal i.val).1]
      exact congrArg SetLike.coe meet
  tfae_have iii_ii : 3 → 2 := by
    rintro ⟨full, earlier⟩
    rw [(product_join H normal n).1] at full
    apply finiteFactorsFullEarlierMeetGivesRecognition H normal n (SetLike.coe_injective full)
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · simp [prefixJoin]
    have meet := earlier ⟨k,hk⟩ pos
    change (List.ofFn fun i : Fin k => (H i.val : Set G)).prod ∩ (H k : Set G) = {1} at meet
    rw [(product_join H normal k).1] at meet
    exact SetLike.coe_injective meet
  tfae_have ii_i : 2 → 1 := by
    rintro ⟨e, he⟩
    apply independenceFromOrderedFamilyIso _ (List.finRange n) (List.nodup_finRange n)
      (fun i => List.mem_finRange i) e
    intro x
    rw [he, List.ofFn_eq_map]
  tfae_finish

theorem recognition (H : Fin n → Subgroup G) (normal : ∀ i, (H i).Normal) :
    Recognition H := by
  let F : ℕ → Subgroup G := fun i => if hi : i < n then H ⟨i,hi⟩ else ⊥
  have hn (i : ℕ) : (F i).Normal := by
    unfold F
    split
    · exact normal _
    · infer_instance
  have eq : (fun i : Fin n => F i.val) = H := by
    funext i
    simp [F, i.isLt]
  exact eq ▸ prefix_cycle F hn n

def Coordinates (A : Fin n → Type*) [∀ i, Group (A i)] : Prop :=
  (∀ i (x : ∀ j, A j), x ∈ externalCoordinateFactor A i ↔ ∀ j, j ≠ i → x j = 1) ∧
  (∀ i, (externalCoordinateFactor A i).Normal) ∧
  IndependentFactors (externalCoordinateFactor A) ∧
  (⨆ i, externalCoordinateFactor A i) = ⊤

theorem coordinates (A : Fin n → Type*) [∀ i, Group (A i)] : Coordinates A := by
  refine ⟨?_, externalProductIsInternalByCoordinates A (List.finRange n)
    (List.nodup_finRange n) (fun i => List.mem_finRange i)⟩
  intro i x
  constructor
  · rintro ⟨a, rfl⟩ j h
    exact Pi.mulSingle_eq_of_ne h a
  · intro hx
    refine ⟨x i, ?_⟩
    funext j
    change Pi.mulSingle i (x i) j = x j
    by_cases h : j = i
    · subst j
      simp
    · rw [Pi.mulSingle_eq_of_ne h, hx j h]

theorem induction_on_factors :
    (∀ H : Fin n → Subgroup G, (∀ i, (H i).Normal) → Recognition H) ∧
    (∀ (A : Fin n → Type*) [∀ i, Group (A i)], Coordinates A) :=
  ⟨recognition, fun A _ => coordinates A⟩

end Arche.Lessons.Astra.ProductsInternalDirectProduct1.Many
