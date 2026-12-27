import Mathlib
import Arche.Lessons.Nilpotent.DirectProductOfSylows

namespace Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Primary
open Subgroup Arche.Lessons.Nilpotent.DirectProductOfSylows
variable {G : Type*} [Group G] {k : ℕ}

lemma sparse (x : Fin k → G) (i : Fin k) (h : ∀ j, j ≠ i → x j = 1) :
    (List.ofFn x).prod = x i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have e : (fun j : Fin k => x j.succ) = fun _ => 1 :=
        funext fun j => h _ j.succ_ne_zero
      simp [e]
    | succ i =>
      rw [h _ (Fin.succ_ne_zero i).symm, one_mul]
      exact ih _ i fun j hj => h _ fun he => hj (Fin.succ_injective _ he)

variable {P : Fin k → Subgroup G} (μ : (∀ i, P i) ≃* G)
  (hm : ∀ x, μ x = (List.ofFn fun i => (x i : G)).prod)
  (cop : Pairwise fun i j => (Nat.card (P i)).Coprime (Nat.card (P j)))

include hm in
lemma single (i : Fin k) (a : P i) : μ (Pi.mulSingle i a) = a := by
  rw [hm, sparse _ i]
  · simp
  · intro j hj
    simp [Pi.mulSingle_eq_of_ne hj]

include cop in
lemma orders [Finite G] (x : ∀ i, P i) :
    Pairwise fun i j => (orderOf (x i)).Coprime (orderOf (x j)) :=
  fun i j h => Nat.Coprime.of_dvd_left (orderOf_dvd_natCard (x i))
    (Nat.Coprime.of_dvd_right (orderOf_dvd_natCard (x j)) (cop h))

include cop hm in
lemma elements [Finite G] (x : ∀ i, P i) :
    orderOf (μ x) = ∏ i, orderOf (x i) ∧ ∀ i, ∃ n : ℕ, μ x ^ n = (x i : G) := by
  have co := orders cop x
  refine ⟨by rw [μ.orderOf_eq,Pi.orderOf]; exact Finset.lcm_eq_prod (co.set_pairwise _), ?_⟩
  intro i
  have c : (orderOf (x i)).Coprime (∏ j ∈ Finset.univ.erase i, orderOf (x j)) :=
    Nat.Coprime.prod_right fun j hj => co (Finset.mem_erase.mp hj).1.symm
  obtain ⟨u,hi,hj⟩ := Nat.chineseRemainder c 1 0
  refine ⟨u,?_⟩
  rw [← map_pow, ← single μ hm i (x i)]
  apply congrArg μ
  funext j
  rw [Pi.pow_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, ← pow_mod_orderOf, show u % orderOf (x i) = 1 % _ from hi,
      pow_mod_orderOf, pow_one]
  · rw [Pi.mulSingle_eq_of_ne h]
    exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)).trans (Nat.modEq_zero_iff_dvd.mp hj))

include hm cop in
lemma member [Finite G] (H : Subgroup G) (x : ∀ i, P i) :
    μ x ∈ H ↔ ∀ i, (x i : G) ∈ H := by
  constructor
  · intro hx i
    obtain ⟨n,hn⟩ := (elements μ hm cop x).2 i
    rw [← hn]
    exact H.pow_mem hx _
  · intro hx
    rw [hm]
    apply H.list_prod_mem
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact hx i

end Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Primary
