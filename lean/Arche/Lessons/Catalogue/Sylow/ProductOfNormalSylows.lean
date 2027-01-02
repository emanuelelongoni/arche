import Mathlib.GroupTheory.Sylow
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # A group whose Sylow subgroups are all normal is their direct product -/

namespace Arche.Lessons.Catalogue.Sylow.ProductOfNormalSylows

open Subgroup

variable {G : Type*} [Group G]

/-- Elements of two normal subgroups that meet in `e` commute: `x y x⁻¹ y⁻¹` lies in both. -/
lemma commute_of_normal {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal) (d : H ⊓ K = ⊥)
    {x y : G} (hx : x ∈ H) (hy : y ∈ K) : x * y = y * x := by
  have a : x * y * x⁻¹ * y⁻¹ ∈ K := K.mul_mem (hK.conj_mem y hy x) (K.inv_mem hy)
  have b : x * y * x⁻¹ * y⁻¹ ∈ H := by
    rw [mul_assoc, mul_assoc, ← mul_assoc y]
    exact H.mul_mem hx (hH.conj_mem _ (H.inv_mem hx) y)
  have c : x * y * x⁻¹ * y⁻¹ = 1 := mem_bot.mp (d ▸ ⟨b, a⟩)
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at c
  exact c

/-- Two factors of coprime orders, the second normal: the order of the product subgroup. -/
lemma card_sup [Finite G] {H K : Subgroup G} (hH : H.Normal)
    (co : (Nat.card H).Coprime (Nat.card K)) :
    Nat.card (H ⊔ K : Subgroup G) = Nat.card H * Nat.card K := by
  have a : H.relIndex (H ⊔ K) = H.relIndex K := relIndex_sup_left _ _
  have b : H.relIndex K = Nat.card K := by
    rw [← inf_relIndex_right, (disjoint_of_coprime_natCard co).eq_bot, relIndex_bot_left]
  have c := (H.subgroupOf (H ⊔ K)).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)).toEquiv] at c
  rw [← c, ← b, ← a, relIndex]

/-- Multiplying normal subgroups of pairwise coprime orders one at a time: the set of the products
`x_1 ⋯ x_k` contains a normal subgroup whose order is the product of the orders. -/
lemma grow [Finite G] (k : ℕ) : ∀ P : Fin k → Subgroup G, (∀ i, (P i).Normal) →
    (∀ i j, i ≠ j → (Nat.card (P i)).Coprime (Nat.card (P j))) →
    ∃ M : Subgroup G, M.Normal ∧ Nat.card M = ∏ i, Nat.card (P i) ∧
      ∀ g ∈ M, ∃ x : Fin k → G, (∀ i, x i ∈ P i) ∧ (List.ofFn x).prod = g := by
  induction k with
  | zero =>
    intro P _ _
    refine ⟨⊥, inferInstance, by simp, fun g hg => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩
    rw [mem_bot.mp hg]; simp
  | succ k ih =>
    intro P normal co
    obtain ⟨M, nM, cM, rep⟩ := ih (fun i => P i.castSucc) (fun i => normal _)
      fun i j ne => co _ _ fun h => ne (Fin.castSucc_injective k h)
    have nL := normal (Fin.last k)
    have coM : (Nat.card M).Coprime (Nat.card (P (Fin.last k))) := by
      rw [cM]
      exact Nat.Coprime.prod_left fun i _ => co _ _ (Fin.castSucc_lt_last i).ne
    refine ⟨M ⊔ P (Fin.last k), inferInstance, ?_, fun g hg => ?_⟩
    · rw [card_sup nM coM, cM, Fin.prod_univ_castSucc]
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hg
      obtain ⟨x, hx, rfl⟩ := rep a ha
      refine ⟨Fin.snoc x b, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hb
        · simpa using hx i
      · rw [List.ofFn_succ']
        simp

/-- When elements in different places commute, the product of the products is the product of
`x_i y_i`. -/
lemma rearrange (k : ℕ) : ∀ x y : Fin k → G, (∀ i j, i ≠ j → x i * y j = y j * x i) →
    (List.ofFn fun i => x i * y i).prod = (List.ofFn x).prod * (List.ofFn y).prod := by
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y h
    have c : Commute (y 0) (List.ofFn fun i => x (Fin.succ i)).prod := by
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact (h _ _ (Fin.succ_ne_zero i)).symm
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => x (Fin.succ i)) (fun i => y (Fin.succ i))
      fun i j ne => h _ _ fun e => ne (Fin.succ_injective k e)]
    simp only [mul_assoc]
    rw [← mul_assoc (y 0), c.eq, mul_assoc]

/-- Let `p_1, …, p_k` be the distinct primes dividing `|G|`, each with a normal Sylow subgroup `P_i`
(being normal is the same as being the only one). Elements of different `P_i` commute, and
`(x_1, …, x_k) ↦ x_1 ⋯ x_k` is an isomorphism from the direct product to `G`. -/
theorem product [Finite G] {k : ℕ} (p : Fin k → ℕ) (inj : Function.Injective p)
    (primes : Set.range p = {q | q.Prime ∧ q ∣ Nat.card G}) (P : ∀ i, Sylow (p i) G)
    (normal : ∀ i, (P i : Subgroup G).Normal) :
    (∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, x * y = y * x) ∧
    ∃ φ : (∀ i, P i) ≃* G, ∀ x, φ x = (List.ofFn fun i => (x i : G)).prod := by
  have hp (i : Fin k) : (p i).Prime ∧ p i ∣ Nat.card G := by
    have : p i ∈ Set.range p := ⟨i, rfl⟩
    rwa [primes] at this
  have full (i : Fin k) : Nat.card (P i) = p i ^ (Nat.card G).factorization (p i) := by
    have := Fact.mk (hp i).1
    exact (P i).card_eq_multiplicity
  have co (i j : Fin k) (ne : i ≠ j) : (Nat.card (P i)).Coprime (Nat.card (P j)) := by
    rw [full, full]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i).1 (hp j).1).mpr (inj.ne ne))
  have comm : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, x * y = y * x := fun i j ne x hx y hy =>
    commute_of_normal (normal i) (normal j) (disjoint_of_coprime_natCard (co i j ne)).eq_bot hx hy
  refine ⟨comm, ?_⟩
  have total : ∏ i, Nat.card (P i) = Nat.card G := by
    have img : Finset.univ.image p = (Nat.card G).primeFactors := by
      ext q
      have : q ∈ Set.range p ↔ q.Prime ∧ q ∣ Nat.card G := by rw [primes]; rfl
      rw [Nat.mem_primeFactors_of_ne_zero Nat.card_pos.ne', ← this]
      simp
    rw [Finset.prod_congr rfl fun i _ => full i,
      ← Finset.prod_image (f := fun q => q ^ (Nat.card G).factorization q) (inj.injOn), img]
    exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  obtain ⟨M, -, cM, rep⟩ := grow k (fun i => (P i : Subgroup G)) normal co
  have top : M = ⊤ := M.eq_top_of_card_eq (cM.trans total)
  let f : (∀ i, P i) →* G := MonoidHom.mk' (fun x => (List.ofFn fun i => (x i : G)).prod)
    fun x y => rearrange k (fun i => (x i : G)) (fun i => (y i : G))
      fun i j ne => comm i j ne _ (x i).2 _ (y j).2
  have onto : Function.Surjective f := fun g => by
    obtain ⟨x, hx, e⟩ := rep g (top ▸ mem_top g)
    exact ⟨fun i => ⟨x i, hx i⟩, e⟩
  have bij : Function.Bijective f := onto.bijective_of_nat_card_le (by
    rw [Nat.card_pi]; exact total.le)
  exact ⟨MulEquiv.ofBijective f bij, fun _ => rfl⟩

/-- In a direct product of groups `Q_i` of orders `p_i ^ a_i`, for distinct primes `p_i`, the factor
at `i` is a normal Sylow `p_i`-subgroup. -/
theorem converse {k : ℕ} (p a : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (Q : Fin k → Type*) [∀ i, Group (Q i)] (card : ∀ i, Nat.card (Q i) = p i ^ a i) (i : Fin k) :
    ∃ S : Sylow (p i) (∀ i, Q i), (S : Subgroup (∀ i, Q i)).Normal ∧
      ∀ x, x ∈ S ↔ ∀ j, j ≠ i → x j = 1 := by
  classical
  have := Fact.mk (hp i)
  have fin (j : Fin k) : Finite (Q j) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ (hp j).ne_zero)
  let F : Subgroup (∀ i, Q i) :=
    { carrier := {x | ∀ j, j ≠ i → x j = 1}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun hx hy j ne => by rw [Pi.mul_apply, hx j ne, hy j ne, one_mul]
      inv_mem' := fun hx j ne => by rw [Pi.inv_apply, hx j ne, inv_one] }
  have nF : F.Normal := ⟨fun x hx g j ne => by
    rw [Pi.mul_apply, Pi.mul_apply, hx j ne, mul_one, Pi.inv_apply, mul_inv_cancel]⟩
  have cF : Nat.card F = p i ^ a i := by
    rw [← card i]
    refine Nat.card_congr (Equiv.ofBijective (fun x : F => x.1 i) ⟨fun x y h => ?_, fun q => ?_⟩)
    · ext j
      by_cases e : j = i
      · subst e; exact h
      · rw [x.2 j e, y.2 j e]
    · exact ⟨⟨Pi.mulSingle i q, fun j ne => Pi.mulSingle_eq_of_ne ne q⟩, Pi.mulSingle_eq_same i q⟩
  have iF : ¬ p i ∣ F.index := by
    have mul := F.card_mul_index
    rw [Nat.card_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), cF, card i] at mul
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos (hp i).pos _) mul,
      Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (hp i))]
    rintro ⟨j, hj, d⟩
    rw [card j] at d
    exact (Finset.mem_erase.mp hj).1
      (inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp ((hp i).dvd_of_dvd_pow d))).symm
  exact ⟨(IsPGroup.of_card cF).toSylow iF, nF, fun _ => Iff.rfl⟩

/-- A Sylow subgroup is normal exactly when it is the only one. -/
lemma normal_iff [Finite G] {q : ℕ} (hq : q.Prime) (S : Sylow q G) :
    (S : Subgroup G).Normal ↔ Nat.card (Sylow q G) = 1 := by
  have := Fact.mk hq
  constructor
  · intro h
    have := Sylow.unique_of_normal S h
    exact Nat.card_unique
  · intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact S.normal_of_subsingleton

/-- **A group whose Sylow subgroups are all normal**, for a finite group `G` and an enumeration
`p_1, …, p_k` of the primes dividing its order: the hypothesis in its two forms, the isomorphism
`(x_1, …, x_k) ↦ x_1 ⋯ x_k`, and the converse for a direct product of groups of prime power orders.
Atom: `grp.sylow.all-sylow-normal.proof-grow-the-product`. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [Finite G] (k : ℕ) (p : Fin k → ℕ), Function.Injective p →
      Set.range p = {q | q.Prime ∧ q ∣ Nat.card G} → ∀ P : ∀ i, Sylow (p i) G,
      (∀ i, (P i : Subgroup G).Normal ↔ Nat.card (Sylow (p i) G) = 1) ∧
      ((∀ i, (P i : Subgroup G).Normal) →
        (∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, x * y = y * x) ∧
        ∃ φ : (∀ i, P i) ≃* G, ∀ x, φ x = (List.ofFn fun i => (x i : G)).prod)) ∧
    ∀ (k : ℕ) (p a : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
      ∀ (Q : Fin k → Type*) [∀ i, Group (Q i)], (∀ i, Nat.card (Q i) = p i ^ a i) → ∀ i,
      ∃ S : Sylow (p i) (∀ i, Q i), (S : Subgroup (∀ i, Q i)).Normal ∧
        ∀ x, x ∈ S ↔ ∀ j, j ≠ i → x j = 1 := by
  refine ⟨fun G _ _ k p inj primes P => ⟨fun i => normal_iff ?_ (P i), product p inj primes P⟩,
    fun k p a hp inj Q _ card i => converse p a hp inj Q card i⟩
  have : p i ∈ Set.range p := ⟨i, rfl⟩
  rw [primes] at this
  exact this.1

end Arche.Lessons.Catalogue.Sylow.ProductOfNormalSylows
