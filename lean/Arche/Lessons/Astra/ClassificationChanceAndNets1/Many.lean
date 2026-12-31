import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared
import Arche.Lessons.Products.OrderPQ
import Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared

/-! Almost every order has many groups. The quotient counted by gnu
is Archē's set of finite group models of order n up to isomorphism.
Each prefix of primes gives a different point of this quotient. The density
argument uses disjoint finite blocks of primes in one residue class. -/

noncomputable section
namespace Arche.Lessons.Astra.ClassificationChanceAndNets1.Many
open Finset
open Arche.Lessons.Products
open Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared
open SemidirectProduct
open Filter Topology
open Arche.Lessons.Next.N5Primes SharedShares
open Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared

section Derived

/-- If the commutators with t cover Q, the commutator subgroup in
the semidirect product is exactly the embedded copy of Q. -/
lemma derived_semi {Q P : Type*} [Group Q] [CommGroup P] (φ : P →* MulAut Q) (t : P)
    (surj : ∀ u : Q, ∃ v, φ t v * v⁻¹ = u) :
    commutator (Q ⋊[φ] P) = (inl : Q →* Q ⋊[φ] P).range := by
  apply le_antisymm
  · rw [range_inl_eq_ker_rightHom]
    exact Group.Abelianization.commutator_le_ker _
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := surj u
    rw [map_mul, map_inv, inl_aut, map_inv, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The extra direct factor is commutative and leaves the commutator
subgroup order unchanged. -/
lemma derived_card {Q P A : Type*} [Group Q] [CommGroup P] [CommGroup A]
    (φ : P →* MulAut Q) (t : P) (surj : ∀ u : Q, ∃ v, φ t v * v⁻¹ = u) :
    Nat.card (commutator ((Q ⋊[φ] P) × A)) = Nat.card Q := by
  have prod : commutator ((Q ⋊[φ] P) × A) =
      (commutator (Q ⋊[φ] P)).prod (commutator A) := by
    rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod]
    rfl
  rw [prod, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    commutator_eq_bot A, Subgroup.card_bot, mul_one, derived_semi φ t surj]
  exact (Nat.card_congr (MonoidHom.ofInjective (f := (inl : Q →* Q ⋊[φ] P)) inl_injective).toEquiv).symm

lemma derived_invariant {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (commutator G) = Nat.card (commutator H) := by
  have c := Nat.card_congr
    (Subgroup.equivMapOfInjective (commutator G) e.toMonoidHom e.injective).toEquiv
  rwa [map_commutator_of_surjective (f := e.toMonoidHom) e.surjective] at c

end Derived

section Turn

/-- An order-p multiplier r on one coordinate. The map u ↦ (r-1)u
is surjective because q is prime and r ≠ 1. -/
lemma turn {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : p ∣ q - 1) :
    ∃ φ : C p →* MulAut (C q),
      ∀ u : C q, ∃ v, φ (Multiplicative.ofAdd 1) v * v⁻¹ = u := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := (OrderPQ.existsUnitOrder_iff p q).mpr d
  have ne : (r : ZMod q) - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    hp.ne_one (hr.symm.trans (orderOf_eq_one_iff.mpr (Units.ext e)))
  refine ⟨OrderPQ.multiplierAction r hr.dvd, fun u =>
    ⟨Multiplicative.ofAdd (u.toAdd / (r - 1 : ZMod q)), ?_⟩⟩
  rw [OrderPQ.multiplierAction_generator]
  apply Multiplicative.toAdd.injective
  change (r : ZMod q) * (u.toAdd / (r - 1)) + -(u.toAdd / (r - 1)) = u.toAdd
  field_simp
  ring

/-- Coordinatewise action on a direct product. -/
def diagonal {P ι : Type*} [Group P] {N : ι → Type*} [∀ i, Group (N i)]
    (a : ∀ i, P →* MulAut (N i)) : P →* MulAut (∀ i, N i) where
  toFun t := MulEquiv.piCongrRight fun i => a i t
  map_one' := by
    ext x i
    change a i 1 (x i) = x i
    rw [map_one]; rfl
  map_mul' t s := by
    ext x i
    change a i (t * s) (x i) = a i t (a i s (x i))
    rw [map_mul]; rfl

/-- The product indexed by S includes the empty product for j = 0. -/
abbrev factors (S : Finset ℕ) := (i : S) → C i.val

lemma turns {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ p ∣ q - 1) :
    ∃ φ : C p →* MulAut (factors S),
      ∀ u : factors S, ∃ v, φ (Multiplicative.ofAdd 1) v * v⁻¹ = u := by
  choose a ha using fun i : S => turn hp (hs i i.2).1 (hs i i.2).2
  refine ⟨diagonal a, fun u => ?_⟩
  choose v hv using fun i : S => ha i (u i)
  exact ⟨v, funext hv⟩

lemma size_cyclic (m : ℕ) : Nat.card (C m) = m := by
  rw [Nat.card_congr (Multiplicative.toAdd : C m ≃ ZMod m), Nat.card_zmod]

lemma size_factors (S : Finset ℕ) : Nat.card (factors S) = ∏ q ∈ S, q := by
  rw [factors, Nat.card_pi]
  simp_rw [size_cyclic]
  exact prod_coe_sort S (fun q => q)

end Turn

section Models

/-- Include the prime p exactly once, and use only one copy of each q.
Any remaining part of n, with arbitrary prime powers, goes into a
cyclic direct factor. -/
lemma build_model {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (pd : p ∣ n)
    (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime ∧ p ∣ q - 1 ∧ q ∣ n) :
    ∃ G : Model n, Nat.card (commutator G.carrier) = ∏ q ∈ S, q := by
  have pm : p ∉ S := fun h =>
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos)) (hs p h).2.1
  let D := ∏ q ∈ S, q
  have dvd : p * D ∣ n := by
    unfold D
    rw [← prod_insert (f := fun q : ℕ => q) pm]
    apply Finset.prod_primes_dvd
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp.prime
      · exact (hs q hq).1.prime
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact pd
      · exact (hs q hq).2.2
  obtain ⟨φ, act⟩ := turns hp (S := S) fun q hq => ⟨(hs q hq).1, (hs q hq).2.1⟩
  let G := (factors S ⋊[φ] C p) × C (n / (p * D))
  have card : Nat.card G = n := by
    unfold G
    rw [Nat.card_prod, SemidirectProduct.card, size_factors, size_cyclic, size_cyclic,
      Nat.mul_comm _ p, Nat.mul_div_cancel' dvd]
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; omega)
  refine ⟨⟨G, inferInstance, fin, card⟩, ?_⟩
  change Nat.card (commutator ((factors S ⋊[φ] C p) × C (n / (p * D)))) = _
  rw [derived_card φ (Multiplicative.ofAdd 1) act, size_factors]

/-- Step 1. Take the first j primes of the given injection for each
j from 0 to k. The prime factors of the derived order recover this prefix. -/
theorem many {n k p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (pd : p ∣ n)
    (q : Fin k → ℕ) (inj : Function.Injective q)
    (hq : ∀ i, (q i).Prime ∧ p ∣ q i - 1 ∧ q i ∣ n) : k + 1 ≤ gnu n := by
  let S (j : Fin (k+1)) := (univ.filter (fun i : Fin k => i.val < j.val)).image q
  have good (j : Fin (k+1)) (r : ℕ) (hr : r ∈ S j) :
      r.Prime ∧ p ∣ r - 1 ∧ r ∣ n := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact hq i
  have different {i j : Fin (k+1)} (lt : i < j) : S i ≠ S j := by
    have ij : i.val < j.val := lt
    let a : Fin k := ⟨i, by omega⟩
    have ha : q a ∈ S j := mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ij⟩, rfl⟩
    intro e
    obtain ⟨b, hb, eq⟩ := mem_image.mp (e.symm ▸ ha : q a ∈ S i)
    have hba := (mem_filter.mp hb).2
    exact (ne_of_lt hba) (congrArg Fin.val (inj eq))
  choose G card using fun j => build_model hn hp pd (S j) (good j)
  let cls (j) := Quotient.mk (iso n) (G j)
  have f : Function.Injective cls := by
    intro i j e
    obtain ⟨u⟩ := Quotient.exact e
    have hd := derived_invariant u
    rw [card i, card j] at hd
    have eq := congrArg Nat.primeFactors hd
    rw [Nat.primeFactors_prod (fun r hr => (good i r hr).1),
      Nat.primeFactors_prod (fun r hr => (good j r hr).1)] at eq
    exact le_antisymm (le_of_not_gt fun h => different h eq.symm) (le_of_not_gt fun h => different h eq)
  rw [← Nat.card_fin (k + 1)]
  exact Nat.card_le_card_of_injective cls f

end Models

section Blocks

/-- Even after discarding a finite set F, a progression with unbounded
reciprocal sums has finite subsets with arbitrarily small avoidance share. -/
lemma fresh {S : Set ℕ} (hS : ∀ q ∈ S, q.Prime) (hu : ¬ BddAbove (sums S))
    {δ : ℝ} (hd : 0 < δ) (F : Finset ℕ) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ share T < δ ∧ Disjoint T F := by
  obtain ⟨_, ⟨U, hU, rfl⟩, h⟩ := not_bddAbove_iff.mp hu (recip F - Real.log δ)
  have sub : (↑(U \ F) : Set ℕ) ⊆ S := fun _ hq => hU (mem_sdiff.mp hq).1
  refine ⟨U \ F, sub, ?_, disjoint_left.mpr fun _ hq => (mem_sdiff.mp hq).2⟩
  have split : recip U = recip (U \ F) + recip (U ∩ F) := by
    unfold recip
    rw [← sum_union (disjoint_sdiff_inter U F), sdiff_union_inter]
  have le : recip (U ∩ F) ≤ recip F :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
  have upper := (Avoiding.compare fun q hq => hS q (sub hq)).2
  exact upper.trans_lt ((Real.exp_lt_exp.mpr (by linarith : -recip (U \ F) < Real.log δ)).trans_eq
    (Real.exp_log hd))

/-- Step 2. At each stage discard the union of the earlier finite sets. -/
lemma blocks {p : ℕ} (hp : p.Prime) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ T : Fin k → Finset ℕ, (∀ i, (T i : Set ℕ) ⊆ Progression p ∧ share (T i) < δ) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨T, good, sep⟩ := ih
    obtain ⟨A, ha, sm, disj⟩ :=
      fresh (S := Progression p) (fun q hq => hq.1) (progression_unbounded hp) hd (univ.biUnion T)
    have away (i : Fin k) : Disjoint A (T i) :=
      disj.mono_right (subset_biUnion_of_mem T (mem_univ i))
    refine ⟨Fin.cons A T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro ha sm
      | succ i => simpa using good i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [away, fun i => (away i).symm]
      exact sep _ _

end Blocks

section Cover

/-- The exceptions miss either T or one of the k blocks for some p in T.
Choosing one divisor per block produces the injection needed in Step 1. -/
lemma cover {k : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime)
    (B : T → Fin k → Finset ℕ)
    (hb : ∀ (p : T) i, (B p i : Set ℕ) ⊆ Progression p)
    (sep : ∀ (p : T) i j, i ≠ j → Disjoint (B p i) (B p j)) (x : ℝ) :
    number (fun n => gnu n ≤ k) x ≤ number (Avoids T) x +
      ∑ a : T × Fin k, number (Avoids (B a.1 a.2)) x := by
  classical
  let D := Icc 1 ⌊x⌋₊
  let fail (a : T × Fin k) := D.filter (Avoids (B a.1 a.2))
  have sub : D.filter (fun n => gnu n ≤ k) ⊆ D.filter (Avoids T) ∪ univ.biUnion fail := by
    intro n h
    obtain ⟨hd, hk⟩ := mem_filter.mp h
    by_cases hT : Avoids T n
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hT⟩)
    obtain ⟨p, hp, pd⟩ : ∃ p ∈ T, p ∣ n := by simpa [Avoids] using hT
    let r : T := ⟨p, hp⟩
    by_cases miss : ∃ i, Avoids (B r i) n
    · obtain ⟨i, hi⟩ := miss
      exact mem_union_right _ (mem_biUnion.mpr ⟨(r, i), mem_univ _, mem_filter.mpr ⟨hd, hi⟩⟩)
    have hit (i) : ∃ q ∈ B r i, q ∣ n := by
      have hn : ¬ Avoids (B r i) n := fun a => miss ⟨i, a⟩
      simpa [Avoids] using hn
    choose q mem dvd using hit
    have inj : Function.Injective q := by
      intro i j e
      by_contra ne
      exact disjoint_left.mp (sep r i j ne) (mem i) (e.symm ▸ mem j)
    have low := many (mem_Icc.mp hd).1 (ht p hp) pd q inj fun i =>
      ⟨(hb r i (mem i)).1, progression_dvd (hb r i (mem i)), dvd i⟩
    exact False.elim (Nat.not_succ_le_self k (low.trans hk))
  have estimate := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simpa only [number_eq, D, fail] using estimate

end Cover

section Conclusion

/-- Step 3. Bound the total share of the exceptions by the sum of the
finite avoidance shares. The extra 1 in the denominator also allows
an empty set T when ε is large. -/
theorem certificate (k : ℕ) (_hk : 1 ≤ k) :
    Tendsto (fun x : ℝ => (number (fun n => gnu n ≤ k) x : ℝ) / x) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, ht, sm, _⟩ :=
    fresh (S := SharedShares.P) (fun _ hp => hp) ByShares.step_two
      (show 0 < ε / 2 by positivity) ∅
  have ht' : ∀ p ∈ T, p.Prime := fun p hp => ht hp
  let J := T × Fin k
  let δ := (ε / 2) / ((Fintype.card J : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose B hb sep using fun p : T => blocks (ht' p p.2) hd k
  let U (a : T × Fin k) := B a.1 a.2
  have hU (a : T × Fin k) : ∀ q ∈ U a, q.Prime := fun _ hq => ((hb a.1 a.2).1 hq).1
  have sum : (∑ a, share (U a)) < ε / 2 := by
    calc
      _ ≤ ∑ _a : T × Fin k, δ := sum_le_sum fun a _ => (hb a.1 a.2).2.le
      _ = Fintype.card J * δ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ < (Fintype.card J + 1 : ℝ) * δ := by rw [add_mul, one_mul]; linarith
      _ = ε / 2 := by
        unfold δ
        field_simp
  have lim : Tendsto (fun x : ℝ => ∑ a, (number (Avoids (U a)) x : ℝ) / x)
      atTop (𝓝 (∑ a, share (U a))) :=
    tendsto_finsetSum _ fun a _ => finite_share (hU a)
  have upper := ((finite_share ht').add lim).eventually_lt_const
    (show share T + (∑ a, share (U a)) < ε by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), upper] with x hx h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have count : (number (fun n => gnu n ≤ k) x : ℝ) ≤
      (number (Avoids T) x : ℝ) + ∑ a, (number (Avoids (U a)) x : ℝ) := by
    exact_mod_cast cover ht' B (fun p i => (hb p i).1) sep x
  have est := div_le_div_of_nonneg_right count hx.le
  rw [add_div, sum_div] at est
  exact est.trans_lt h

end Conclusion

end Arche.Lessons.Astra.ClassificationChanceAndNets1.Many
