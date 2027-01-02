import Mathlib
import Arche.Lessons.CertFour.PermSmall.A5Census
import Arche.Lessons.CertFour.PermSmall.Classes

/-! `A₅` is simple: three proofs. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.A5Simple

open Equiv Equiv.Perm Shared

/-- The only normal subgroups of `A₅` are `{e}` and `A₅`; it has `60` elements; so it is simple. -/
def Claim : Prop :=
  (∀ N : Subgroup (A 5), N.Normal ↔ N = ⊥ ∨ N = ⊤) ∧ Nat.card (A 5) = 60 ∧ IsSimpleGroup (A 5)

theorem claim_of (h : ∀ N : Subgroup (A 5), N.Normal → N = ⊥ ∨ N = ⊤) : Claim := by
  have : Nontrivial (A 5) := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_A5]; omega)
  refine ⟨fun N => ⟨h N, ?_⟩, card_A5, ⟨h⟩⟩
  rintro (rfl | rfl) <;> infer_instance

/-- Certifies `grp.permutations.a5-simple.proof-add-up-class-sizes`. -/
theorem byClassSizes : Claim := by
  classical
  refine claim_of fun N hN => ?_
  obtain ⟨L, f, -, -, sum⟩ := normal_sum (τ := (typeA : A 5 → Multiset ℕ))
    (T := [({2, 2}, 15), ({3}, 20), ({5}, 12), ({5}, 12)]) (by simpa [typeA] using Classes.table5)
    (by simp [typeA])
  have sum := sum N
  have dvd := N.card_subgroup_dvd_card
  rw [card_A5] at dvd
  obtain ⟨C1, L1, h1, f1, rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨C2, L2, h2, f2, rfl⟩ := List.forall₂_cons_right_iff.mp f1
  obtain ⟨C3, L3, h3, f3, rfl⟩ := List.forall₂_cons_right_iff.mp f2
  obtain ⟨C4, L4, h4, f4, rfl⟩ := List.forall₂_cons_right_iff.mp f3
  obtain rfl := List.forall₂_nil_right_iff.mp f4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1.2, h2.2, h3.2,
    h4.2] at sum
  -- the sixteen sums; only `1` and `60` divide `60`
  have : Nat.card N = 1 ∨ Nat.card N = 60 := by
    split_ifs at sum <;> rw [sum] at dvd ⊢ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd dvd (by decide)
  rcases this with h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Subgroup.eq_top_of_card_eq N (by rw [h, card_A5]))

/-! ### Proof B -/

/-- The lemma on `3`-cycles: they are conjugate in `A₅` and generate it. -/
theorem top_of_three {N : Subgroup (A 5)} (hN : N.Normal) {c : A 5} (hc : c ∈ N)
    (h : c.1.IsThreeCycle) : N = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro y hy
  obtain ⟨g, rfl⟩ := isConj_iff.mp
    (alternatingGroup.isThreeCycle_isConj (by simp) h (show y.1.IsThreeCycle from hy))
  exact hN.conj_mem c hc g

/-- Write a double transposition as `(a b)(c d)`, with `f` the fifth point. -/
theorem as_double : ∀ x : A 5, x ^ 2 = 1 → x ≠ 1 → ∃ a, ∃ c, ∃ f, [a, x.1 a, c, x.1 c, f].Nodup ∧
    x.1 = swap a (x.1 a) * swap c (x.1 c) := by decide +kernel

/-- Write a `5`-cycle as `(a b c d f)`. -/
theorem as_five : ∀ x : A 5, x ^ 5 = 1 → x ≠ 1 → ∃ a b c d f, [a, b, c, d, f].Nodup ∧
    x.1 = swap a b * swap b c * swap c d * swap d f := by
  have h : ∀ x : A 5, x ^ 5 = 1 → x ≠ 1 →
      [0, x.1 0, x.1 (x.1 0), x.1 (x.1 (x.1 0)), x.1 (x.1 (x.1 (x.1 0)))].Nodup ∧
      x.1 = swap 0 (x.1 0) * swap (x.1 0) (x.1 (x.1 0)) *
        swap (x.1 (x.1 0)) (x.1 (x.1 (x.1 0))) *
        swap (x.1 (x.1 (x.1 0))) (x.1 (x.1 (x.1 (x.1 0)))) := by decide +kernel
  exact fun x h5 h1 => ⟨_, _, _, _, _, h x h5 h1⟩

/-- Case 2: with `g = (a b f)`, `g x g⁻¹ = (b f)(c d)` and `g x g⁻¹ x⁻¹ = (a f b)`. -/
theorem case_double : ∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
    let x := swap a b * swap c d
    let g := swap a b * swap b f
    g * x * g⁻¹ = swap b f * swap c d ∧ g * x * g⁻¹ * x⁻¹ = swap b f * swap a b ∧
    swap b f * swap a b = swap a f * swap f b := by decide +kernel

/-- Case 3: with `g = (a b c)`, `g x g⁻¹ = (b c a d f)` and `g x g⁻¹ x⁻¹ = (a b d)`. -/
theorem case_five : ∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
    let x := swap a b * swap b c * swap c d * swap d f
    let g := swap a b * swap b c
    g * x * g⁻¹ = swap b c * swap c a * swap a d * swap d f ∧
    g * x * g⁻¹ * x⁻¹ = swap a b * swap b d := by decide +kernel

theorem three {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (swap a b * swap b c).IsThreeCycle := (A5Census.cyc_facts a b c ab ac bc).1

theorem pow_of_order {G : Type*} [Group G] {x : G} {k : ℕ} (h : orderOf x = k) : x ^ k = 1 := by
  rw [← h, pow_orderOf_eq_one]

/-- `w = (g x g⁻¹) x⁻¹` lies in `N`. -/
theorem w_mem {N : Subgroup (A 5)} (hN : N.Normal) {x : A 5} (hx : x ∈ N) (g : A 5) :
    g * x * g⁻¹ * x⁻¹ ∈ N := N.mul_mem (hN.conj_mem x hx g) (N.inv_mem hx)

/-- Certifies `grp.permutations.a5-simple.proof-force-a-3-cycle`. -/
theorem byThreeCycle : Claim := by
  refine claim_of fun N hN => or_iff_not_imp_left.mpr fun ne => ?_
  obtain ⟨x, hx, x1⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra! all
    exact ne ((Subgroup.eq_bot_iff_forall N).mpr all)
  have ord := A5Census.order_type x
  rcases A5Census.types x with t | t | t | t
  · exact absurd (Subtype.ext (cycleType_eq_zero.mp t)) x1
  · -- a double transposition
    obtain ⟨a, c, f, nd, form⟩ := as_double x (pow_of_order (ord.2.1.mpr t)) x1
    have eq := (case_double _ _ _ _ _ nd).2.1.trans (case_double _ _ _ _ _ nd).2.2
    rw [← form] at eq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd
    obtain ⟨⟨ab, -, -, af⟩, ⟨-, -, bf⟩, -⟩ := nd
    let g : A 5 := ⟨_, (three ab af bf).mem_alternatingGroup⟩
    refine top_of_three hN (w_mem hN hx g) ?_
    change (g.1 * x.1 * g.1⁻¹ * x.1⁻¹).IsThreeCycle
    rw [show g.1 * x.1 * g.1⁻¹ * x.1⁻¹ = _ from eq]
    exact three af ab (Ne.symm bf)
  · exact top_of_three hN hx t
  · -- a `5`-cycle
    obtain ⟨a, b, c, d, f, nd, form⟩ := as_five x (pow_of_order (ord.2.2.2.mpr t)) x1
    have eq := (case_five a b c d f nd).2
    rw [← form] at eq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd
    obtain ⟨⟨ab, ac, ad, -⟩, ⟨bc, bd, -⟩, -⟩ := nd
    let g : A 5 := ⟨_, (three ab ac bc).mem_alternatingGroup⟩
    refine top_of_three hN (w_mem hN hx g) ?_
    change (g.1 * x.1 * g.1⁻¹ * x.1⁻¹).IsThreeCycle
    rw [show g.1 * x.1 * g.1⁻¹ * x.1⁻¹ = _ from eq]
    exact three ab ad bd

/-! ### Proof C -/

/-- An element of prime order `p` lies in every normal subgroup of index not divisible by `p`. -/
theorem mem_of_not_dvd {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ}
    (hp : p.Prime) (h : ¬ p ∣ N.index) {x : G} (hx : orderOf x = p) : x ∈ N := by
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have d1 : orderOf (x : G ⧸ N) ∣ p := hx ▸ orderOf_map_dvd (QuotientGroup.mk' N) x
  have d2 : orderOf (x : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
  exact ((Nat.dvd_prime hp).mp d1).resolve_right fun q => h (q ▸ d2)

/-- If `N` contains all elements of `A₅` of each order in `s`, and `1` is not in `s`, then `N` has at
least as many elements as there are elements of these orders in `A₅`, and one more. -/
theorem count_orders (N : Subgroup (A 5)) (s : Finset ℕ) (h1 : 1 ∉ s)
    (h : ∀ p ∈ s, ∀ x : A 5, orderOf x = p → x ∈ N) :
    1 + ∑ p ∈ s, {x : A 5 | orderOf x = p}.ncard ≤ Nat.card N := by
  classical
  have e (p : ℕ) : {x : A 5 | orderOf x = p}.ncard =
      (Finset.univ.filter fun x : A 5 => orderOf x = p).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  have u : ((insert 1 s).biUnion fun p => Finset.univ.filter fun x : A 5 => orderOf x = p).card =
      1 + ∑ p ∈ s, {x : A 5 | orderOf x = p}.ncard := by
    rw [Finset.card_biUnion, Finset.sum_insert h1, ← e 1, A5Census.count1]
    · simp only [e]
    · intro p _ q _ pq
      refine Finset.disjoint_left.mpr fun x hx hx' => pq ?_
      rw [← (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx').2]
  rw [← u, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (t := (N : Set (A 5))) fun x hx => ?_
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
  have hx := (Finset.mem_filter.mp hx).2
  rcases Finset.mem_insert.mp hp with rfl | hp
  · rw [orderOf_eq_one_iff.mp hx]; exact N.one_mem
  · exact h p hp x hx

/-- No element of `A₅` other than `e` commutes with every element. -/
theorem no_central {z : A 5} (hz : z ≠ 1) : ∃ g : A 5, g * z * g⁻¹ ≠ z := by
  obtain ⟨a, ha⟩ : ∃ a, z.1 a ≠ a := by
    by_contra! all
    exact hz (Subtype.ext (Equiv.ext all))
  have pick : ∀ a b : Fin 5, b ≠ a → ∃ u v, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ u ≠ v := by decide
  obtain ⟨u, v, ua, ub, va, vb, uv⟩ := pick a (z.1 a) ha
  -- `g = (b u v)` with `b = z(a)` fixes `a` and sends `b` to `u`
  refine ⟨⟨_, (three (Ne.symm ub) (Ne.symm vb) uv).mem_alternatingGroup⟩, fun h => ub ?_⟩
  have h := congrArg (fun k : A 5 => k.1 a) h
  change (swap (z.1 a) u * swap u v) (z.1 ((swap (z.1 a) u * swap u v)⁻¹ a)) = z.1 a at h
  have fix : (swap (z.1 a) u * swap u v)⁻¹ a = a := by
    rw [inv_eq_iff_eq, mul_apply, swap_apply_of_ne_of_ne (Ne.symm ua) (Ne.symm va),
      swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ua)]
  rw [fix, mul_apply, swap_apply_of_ne_of_ne (Ne.symm ub) (Ne.symm vb), swap_apply_left] at h
  exact h

/-- Certifies `grp.permutations.a5-simple.proof-orders-in-the-quotient`. -/
theorem byOrders : Claim := by
  refine claim_of fun N hN => ?_
  have md : N.index * Nat.card N = 60 := by rw [N.index_mul_card, card_A5]
  have five (h : ¬ 5 ∣ N.index) (x : A 5) (hx : orderOf x = 5) : x ∈ N :=
    mem_of_not_dvd Nat.prime_five h hx
  have three (h : ¬ 3 ∣ N.index) (x : A 5) (hx : orderOf x = 3) : x ∈ N :=
    mem_of_not_dvd Nat.prime_three h hx
  have two (h : ¬ 2 ∣ N.index) (x : A 5) (hx : orderOf x = 2) : x ∈ N :=
    mem_of_not_dvd Nat.prime_two h hx
  have m0 : 0 < Nat.card N := Nat.card_pos
  by_cases h5 : 5 ∣ N.index
  · by_cases h3 : 3 ∣ N.index
    · -- Case 3: the order divides `4`
      obtain ⟨k, hk⟩ : 15 ∣ N.index := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h3
      have k4 : k * Nat.card N = 4 := by
        rw [hk, mul_assoc] at md; omega
      have m4 : Nat.card N ∣ 4 := ⟨k, by rw [mul_comm, k4]⟩
      have cases : Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 := by
        have := Nat.le_of_dvd (by omega) m4
        interval_cases Nat.card N <;> omega
      rcases cases with m | m | m
      · exact Or.inl (Subgroup.card_eq_one.mp m)
      · obtain ⟨z, -, z1, fixed⟩ := fixed_of_two hN m
        obtain ⟨g, hg⟩ := no_central z1
        exact absurd (fixed g) hg
      · have h2 : ¬ 2 ∣ N.index := by rw [m] at md; omega
        have := count_orders N {2} (by decide) (by simpa using two h2)
        rw [Finset.sum_singleton, A5Census.count2] at this
        omega
    · -- Case 2: the order divides `12` but is at least `21`
      have := count_orders N {3} (by decide) (by simpa using three h3)
      rw [Finset.sum_singleton, A5Census.count3] at this
      obtain ⟨k, hk⟩ := h5
      have k12 : k * Nat.card N = 12 := by rw [hk, mul_assoc] at md; omega
      have := Nat.le_of_dvd (by omega) (Dvd.intro_left k k12)
      omega
  · -- Case 1: the order is at least `25`, so the index is `1` or `2`
    have c1 := count_orders N {5} (by decide) (by simpa using five h5)
    rw [Finset.sum_singleton, A5Census.count5] at c1
    have i0 : N.index ≤ 2 := by
      by_contra! big
      have := Nat.mul_le_mul big c1
      omega
    have h3 : ¬ 3 ∣ N.index := by
      intro d
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) d
      omega
    have c2 := count_orders N {5, 3} (by decide) (by
      intro p hp x hx
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact five h5 x hx
      · obtain rfl := Finset.mem_singleton.mp hp
        exact three h3 x hx)
    rw [Finset.sum_pair (by decide), A5Census.count5, A5Census.count3] at c2
    refine Or.inr (Subgroup.index_eq_one.mp ?_)
    have i1 := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
    interval_cases N.index <;> omega

end Arche.Lessons.CertFour.PermSmall.A5Simple
