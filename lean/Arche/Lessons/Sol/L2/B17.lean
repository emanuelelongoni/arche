import Mathlib

/-! Worked solutions of the exercises on equivalence relations and partitions,
problems 12 to 19. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L2.B17

open Relation
open scoped Pointwise

/-! ### Problem 12 -/

/-- `x ~_S y` when `x⁻¹ y ∈ S`. -/
def sim {G : Type*} [Group G] (S : Set G) (x y : G) : Prop := x⁻¹ * y ∈ S

private lemma comp_equiv_iff {X : Type*} {r s : X → X → Prop} (hr : Equivalence r)
    (hs : Equivalence s) : Equivalence (Comp r s) ↔ Comp r s = Comp s r := by
  have hflip : flip (Comp r s) = Comp s r := by
    funext a b
    apply propext
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, hs.symm h2, hr.symm h1⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, hr.symm h2, hs.symm h1⟩
  constructor
  · intro h
    rw [← hflip]
    funext a b
    exact propext ⟨fun hab => h.symm hab, fun hba => h.symm hba⟩
  · intro h
    refine ⟨fun x => ⟨x, hr.refl x, hs.refl x⟩, ?_, ?_⟩
    · intro x y hxy
      have : Comp s r y x := by rw [← hflip]; exact hxy
      rwa [← h] at this
    · rintro x y z ⟨a, hxa, hay⟩ ⟨b, hyb, hbz⟩
      have h1 : Comp s r a b := ⟨y, hay, hyb⟩
      rw [← h] at h1
      obtain ⟨c, hac, hcb⟩ := h1
      exact ⟨c, hr.trans hxa hac, hs.trans hcb hbz⟩

private lemma comp_sim {G : Type*} [Group G] (H K : Subgroup G) :
    Comp (sim (H : Set G)) (sim (K : Set G)) = sim ((H : Set G) * (K : Set G)) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨x⁻¹ * y, h1, y⁻¹ * z, h2, by group⟩
  · rintro ⟨h, hh, k, hk, e⟩
    change h * k = x⁻¹ * z at e
    refine ⟨x * h, ?_, ?_⟩
    · change x⁻¹ * (x * h) ∈ H
      simpa using hh
    · change (x * h)⁻¹ * z ∈ K
      have : (x * h)⁻¹ * z = k := by
        rw [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]
      rw [this]; exact hk

private lemma sim_equiv {G : Type*} [Group G] (H : Subgroup G) : Equivalence (sim (H : Set G)) := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · change x⁻¹ * x ∈ H; simp
  · have := H.inv_mem h
    change y⁻¹ * x ∈ H
    simpa using this
  · have := H.mul_mem h1 h2
    change x⁻¹ * z ∈ H
    simpa [mul_assoc] using this

/-- x.grp.order.equivalence-and-partition.12.solution -/
theorem ex12 :
    (∀ (X : Type*) (r s : X → X → Prop), Equivalence r → Equivalence s →
      (Equivalence (Comp r s) ↔ Comp r s = Comp s r) ∧
      (Equivalence (Comp r s) →
        (∀ x y, r x y → Comp r s x y) ∧ (∀ x y, s x y → Comp r s x y) ∧
        (∀ T : X → X → Prop, Equivalence T → (∀ x y, r x y → T x y) → (∀ x y, s x y → T x y) →
          ∀ x y, Comp r s x y → T x y))) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      Comp (sim (H : Set G)) (sim (K : Set G)) = sim ((H : Set G) * (K : Set G)) ∧
      (Equivalence (sim ((H : Set G) * (K : Set G))) ↔
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
      ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
      (∀ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) → L = H ⊔ K)) := by
  constructor
  · intro X r s hr hs
    refine ⟨comp_equiv_iff hr hs, fun _ => ⟨fun x y h => ⟨y, h, hs.refl y⟩,
      fun x y h => ⟨x, hr.refl x, h⟩, ?_⟩⟩
    rintro T hT h1 h2 x z ⟨y, a, b⟩
    exact hT.trans (h1 _ _ a) (h2 _ _ b)
  · intro G _ H K
    have key : ∀ L : Set G, Equivalence (sim L) → ∃ M : Subgroup G, (M : Set G) = L := by
      intro L hL
      have h1 : ∀ a, sim L 1 a ↔ a ∈ L := fun a => by simp [sim]
      have htr : ∀ x a b : G, sim L x (x * a) → b ∈ L → sim L x (x * a * b) := by
        intro x a b h hb
        refine hL.trans h ?_
        change (x * a)⁻¹ * (x * a * b) ∈ L
        rw [inv_mul_cancel_left]; exact hb
      refine ⟨{ carrier := L
                one_mem' := (h1 1).1 (hL.refl 1)
                mul_mem' := ?_
                inv_mem' := ?_ }, rfl⟩
      · intro a b ha hb
        have := htr 1 a b (by simpa using (h1 a).2 ha) hb
        exact (h1 _).1 (by simpa using this)
      · intro a ha
        have := hL.symm ((h1 a).2 ha)
        have h2 : a⁻¹ * 1 ∈ L := this
        simpa using h2
    have eqv : Equivalence (sim ((H : Set G) * (K : Set G))) ↔
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) := by
      constructor
      · exact key _
      · rintro ⟨L, hL⟩
        rw [← hL]; exact sim_equiv L
    refine ⟨comp_sim H K, eqv, ?_, ?_⟩
    · rw [← eqv, ← comp_sim H K, comp_equiv_iff (sim_equiv H) (sim_equiv K), comp_sim H K,
        comp_sim K H]
      constructor
      · intro h
        ext a
        have := congrFun (congrFun h 1) a
        simpa [sim] using this
      · intro h; rw [h]
    · intro L hL
      apply le_antisymm
      · intro a ha
        have : a ∈ (H : Set G) * (K : Set G) := by rw [← hL]; exact ha
        obtain ⟨h, hh, k, hk, rfl⟩ := this
        exact Subgroup.mul_mem_sup hh hk
      · apply sup_le
        · intro a ha
          change a ∈ (L : Set G)
          rw [hL]; exact ⟨a, ha, 1, K.one_mem, mul_one a⟩
        · intro a ha
          change a ∈ (L : Set G)
          rw [hL]; exact ⟨1, H.one_mem, a, ha, one_mul a⟩

/-! ### Problem 13 -/

/-- The steps `x R x+4`, `x R x+6`. -/
def R46 {A : Type*} [Ring A] (x y : A) : Prop := y = x + 4 ∨ y = x + 6

private lemma add_two {A : Type*} [Ring A] (x : A) : EqvGen (R46 (A := A)) x (x + 2) := by
  refine .trans _ (x + 6) _ (.rel _ _ (Or.inr rfl)) (.symm _ _ (.rel _ _ (Or.inl ?_)))
  rw [add_assoc]; norm_num

private lemma add_two_mul {A : Type*} [Ring A] (x : A) (k : ℤ) :
    EqvGen (R46 (A := A)) x (x + 2 * (k : A)) := by
  induction k using Int.induction_on with
  | zero => simpa using EqvGen.refl x
  | succ i ih =>
    refine .trans _ _ _ ih ?_
    have := add_two (x + 2 * ((i : ℤ) : A))
    have e : x + 2 * (((i : ℤ) + 1 : ℤ) : A) = x + 2 * ((i : ℤ) : A) + 2 := by
      rw [Int.cast_add, Int.cast_one, mul_add, mul_one, add_assoc]
    rw [e]; exact this
  | pred i ih =>
    refine .trans _ _ _ ih (.symm _ _ ?_)
    have := add_two (x + 2 * ((-(i : ℤ) - 1 : ℤ) : A))
    have e : x + 2 * ((-(i : ℤ) - 1 : ℤ) : A) + 2 = x + 2 * ((-(i : ℤ) : ℤ) : A) := by
      rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, add_assoc, sub_add_cancel]
    rwa [e] at this

private lemma inv_of_step {X Y : Type*} {R : X → X → Prop} (f : X → Y)
    (h : ∀ a b, R a b → f a = f b) {a b : X} (hab : EqvGen R a b) : f a = f b := by
  induction hab with
  | rel x y r => exact h _ _ r
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

private lemma z12 (x y : ZMod 12) : EqvGen (R46 (A := ZMod 12)) x y ↔ x.val % 2 = y.val % 2 := by
  constructor
  · refine inv_of_step (fun x : ZMod 12 => x.val % 2) ?_
    unfold R46; decide
  · intro h
    have : ∃ k : Fin 6, y = x + 2 * ((k.val : ℤ) : ZMod 12) := by
      revert h; revert x y; decide
    obtain ⟨k, hk⟩ := this
    rw [hk]; exact add_two_mul x _

private lemma zint (x y : ℤ) : EqvGen (R46 (A := ℤ)) x y ↔ x % 2 = y % 2 := by
  constructor
  · refine inv_of_step (fun x : ℤ => x % 2) ?_
    rintro a b (h | h) <;> omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, y = x + 2 * k := ⟨(y - x) / 2, by omega⟩
    have := add_two_mul (A := ℤ) x k
    rw [Int.cast_id] at this
    rwa [← hk] at this

/-- The permutation of part (b), with the points `1..6` written `0..5`. -/
def s13 : Fin 6 → Fin 6 := ![2, 5, 4, 3, 0, 1]

/-- The label of the block of each point in part (b). -/
def c13 : Fin 6 → Fin 3 := ![0, 1, 0, 2, 0, 1]

private lemma s6 (i j : Fin 6) : EqvGen (fun a b => b = s13 a) i j ↔ c13 i = c13 j := by
  constructor
  · refine inv_of_step c13 ?_
    unfold c13 s13; decide
  · intro h
    have key : ∀ a b : Fin 6, c13 a = c13 b → b = a ∨ b = s13 a ∨ b = s13 (s13 a) := by
      unfold c13 s13; decide
    rcases key i j h with h | h | h
    · rw [h]; exact .refl _
    · exact .rel _ _ h
    · exact .trans _ (s13 i) _ (.rel _ _ rfl) (.rel _ _ h)

/-- x.grp.order.equivalence-and-partition.13.solution -/
theorem ex13 :
    ((∀ x y : ZMod 12, EqvGen (R46 (A := ZMod 12)) x y ↔ x.val % 2 = y.val % 2) ∧
      (∀ x y : ZMod 12, EqvGen (R46 (A := ZMod 12)) x y ↔
        y - x ∈ AddSubgroup.closure ({4, 6} : Set (ZMod 12))) ∧
      (∀ a : ZMod 12, a ∈ AddSubgroup.closure ({4, 6} : Set (ZMod 12)) ↔
        a ∈ ({0, 2, 4, 6, 8, 10} : Finset (ZMod 12))) ∧
      ¬ EqvGen (R46 (A := ZMod 12)) 0 1) ∧
    (∀ i j : Fin 6, EqvGen (fun a b => b = s13 a) i j ↔ c13 i = c13 j) ∧
    ((∀ x y : ℤ, EqvGen (R46 (A := ℤ)) x y ↔ x % 2 = y % 2) ∧ ¬ EqvGen (R46 (A := ℤ)) 0 1) := by
  have hcl : ∀ a : ZMod 12, a ∈ AddSubgroup.closure ({4, 6} : Set (ZMod 12)) ↔ a.val % 2 = 0 := by
    intro a
    constructor
    · intro h
      induction h using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · decide
        · rw [Set.mem_singleton_iff] at hx; subst hx; decide
      | zero => decide
      | add x y _ _ ih1 ih2 =>
        have key : ∀ x y : ZMod 12, x.val % 2 = 0 → y.val % 2 = 0 → (x + y).val % 2 = 0 := by
          decide
        exact key x y ih1 ih2
      | neg x _ ih =>
        have key : ∀ x : ZMod 12, x.val % 2 = 0 → (-x).val % 2 = 0 := by decide
        exact key x ih
    · intro h
      have h2 : (2 : ZMod 12) ∈ AddSubgroup.closure ({4, 6} : Set (ZMod 12)) := by
        have e : (2 : ZMod 12) = 6 - 4 := by decide
        rw [e]
        exact sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
      have : ∃ k : Fin 6, a = k.val • (2 : ZMod 12) := by revert h; revert a; decide
      obtain ⟨k, rfl⟩ := this
      exact nsmul_mem h2 _
  refine ⟨⟨z12, fun x y => ?_, fun a => ?_, ?_⟩, s6, zint, ?_⟩
  · rw [z12, hcl]; revert x y; decide
  · rw [hcl]; revert a; decide
  · rw [z12]; decide
  · rw [zint]; decide

/-! ### Problem 14 -/

private lemma step14 (X : Type*) (s : Equiv.Perm X) (i a b : X) (m : ℤ) (ha : a = (s ^ m) i) :
    (b = s a → b = (s ^ (m + 1)) i) ∧ (a = s b → b = s⁻¹ a ∧ b = (s ^ (m - 1)) i) := by
  constructor
  · intro h
    rw [h, ha, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  · intro h
    have hb : b = s⁻¹ a := by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    refine ⟨hb, ?_⟩
    rw [hb, ha, sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]

/-- x.grp.order.equivalence-and-partition.14.solution -/
theorem ex14 :
    (∀ (X : Type*) (s : Equiv.Perm X) (i a b : X) (m : ℤ), a = (s ^ m) i →
      (b = s a → b = (s ^ (m + 1)) i) ∧ (a = s b → b = s⁻¹ a ∧ b = (s ^ (m - 1)) i)) ∧
    (∀ (X : Type*) (s : Equiv.Perm X) (n : ℕ) (x : ℕ → X),
      (∀ k < n, x (k + 1) = s (x k) ∨ x k = s (x (k + 1))) → ∃ m : ℤ, x n = (s ^ m) (x 0)) ∧
    (∃ f : Fin 2 → Fin 2, f 0 = 0 ∧ f 1 = 0 ∧ ¬ Function.Bijective f ∧
      (0 = f 1) ∧ ∀ m : ℕ, f^[m] 0 ≠ 1) := by
  refine ⟨step14, ?_, ?_⟩
  · intro X s n x
    induction n with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ n ih =>
      intro h
      obtain ⟨m, hm⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have st := step14 X s (x 0) (x n) (x (n + 1)) m hm
      rcases h n (Nat.lt_succ_self n) with h' | h'
      · exact ⟨m + 1, st.1 h'⟩
      · exact ⟨m - 1, (st.2 h').2⟩
  · refine ⟨fun _ => 0, rfl, rfl, ?_, rfl, ?_⟩
    · intro h
      exact absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)
    · intro m
      cases m with
      | zero => simp
      | succ m => rw [Function.iterate_succ_apply']; simp

/-! ### Problem 15 -/

/-- x.grp.order.equivalence-and-partition.15.solution -/
theorem ex15 (G : Type*) [Group G] [Finite G] :
    (Nat.card G = Nat.card {x : G // x ^ 2 = 1}
        + 2 * Set.ncard {C : Set G | ∃ x : G, x ^ 2 ≠ 1 ∧ C = {x, x⁻¹}}) ∧
    (Nat.card {x : G // x ^ 2 = 1} % 2 = Nat.card G % 2) ∧
    (Even (Nat.card G) → ∃ x : G, orderOf x = 2) ∧
    (∀ d : ℕ, 1 ≤ d →
      Nat.card {x : G // orderOf x = d}
        = Nat.totient d * Set.ncard {C : Subgroup G | IsCyclic C ∧ Nat.card C = d} ∧
      Nat.totient d ∣ Nat.card {x : G // orderOf x = d}) := by
  classical
  have := Fintype.ofFinite G
  have sub : ∀ (p : G → Prop) [DecidablePred p],
      Nat.card {x : G // p x} = (Finset.univ.filter p).card := by
    intro p _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have main : Nat.card G = Nat.card {x : G // x ^ 2 = 1}
        + 2 * Set.ncard {C : Set G | ∃ x : G, x ^ 2 ≠ 1 ∧ C = {x, x⁻¹}} := by
    set N := Finset.univ.filter (fun x : G => ¬ x ^ 2 = 1) with hN
    let f : G → Set G := fun x => {x, x⁻¹}
    have hset : {C : Set G | ∃ x : G, x ^ 2 ≠ 1 ∧ C = {x, x⁻¹}} = ((N.image f : Finset (Set G)) : Set (Set G)) := by
      ext C
      simp [hN, f, eq_comm]
    have hfib : ∀ C ∈ N.image f, (N.filter (fun x => f x = C)).card = 2 := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      have hx' : x ^ 2 ≠ 1 := (Finset.mem_filter.1 hx).2
      have hne : x ≠ x⁻¹ := by
        intro h
        apply hx'
        rw [pow_two]
        nth_rewrite 2 [h]
        exact mul_inv_cancel x
      have : N.filter (fun y => f y = f x) = {x, x⁻¹} := by
        ext y
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          have : y ∈ f x := by rw [← h]; exact Set.mem_insert _ _
          simpa [f] using this
        · rintro (h | h)
          · rw [h]; exact ⟨hx, rfl⟩
          · rw [h]
            refine ⟨?_, ?_⟩
            · simpa [hN, inv_pow, inv_eq_one] using hx'
            · simp only [f, inv_inv]; exact Set.pair_comm _ _
      rw [this, Finset.card_pair hne]
    have h2 : N.card = 2 * (N.image f).card := by
      rw [Finset.card_eq_sum_card_image f N, Finset.sum_congr rfl hfib, Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [hset, Set.ncard_coe_finset, ← h2, sub (fun x => x ^ 2 = 1), Nat.card_eq_fintype_card]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G => x ^ 2 = 1)).symm
  have par : Nat.card {x : G // x ^ 2 = 1} % 2 = Nat.card G % 2 := by
    rw [main]; omega
  refine ⟨main, par, ?_, ?_⟩
  · intro he
    have h1 : (1 : G) ∈ Finset.univ.filter (fun x : G => x ^ 2 = 1) := by simp
    have hpos := Finset.card_pos.2 ⟨_, h1⟩
    have h2 : 1 < (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card := by
      have e := Nat.even_iff.1 he
      rw [← par, sub (fun x => x ^ 2 = 1)] at e
      omega
    obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne h2 1
    exact ⟨x, orderOf_eq_prime (Finset.mem_filter.1 hx).2 hne⟩
  · intro d hd
    have key : Nat.card {x : G // orderOf x = d}
        = Nat.totient d * Set.ncard {C : Subgroup G | IsCyclic C ∧ Nat.card C = d} := by
      set X := Finset.univ.filter (fun x : G => orderOf x = d) with hX
      let f : G → Subgroup G := fun x => Subgroup.zpowers x
      have hset : {C : Subgroup G | IsCyclic C ∧ Nat.card C = d}
          = ((X.image f : Finset (Subgroup G)) : Set (Subgroup G)) := by
        ext C
        simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hX,
          Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨hc, hd'⟩
          obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).1 hc
          refine ⟨g, ?_, hg⟩
          rw [← Nat.card_zpowers, hg, hd']
        · rintro ⟨x, hx, rfl⟩
          exact ⟨inferInstance, by rw [Nat.card_zpowers, hx]⟩
      have hfib : ∀ C ∈ X.image f, (X.filter (fun x => f x = C)).card = Nat.totient d := by
        intro C hC
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
        have hx' : orderOf x = d := (Finset.mem_filter.1 hx).2
        have hc : Fintype.card (Subgroup.zpowers x) = d := by
          rw [Fintype.card_zpowers, hx']
        have h1 := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers x) (d := d)
          (by rw [hc])
        rw [← h1]
        symm
        refine Finset.card_bij (fun a _ => (a : G)) ?_ ?_ ?_
        · intro a ha
          have ha' : orderOf (a : G) = d := by
            rw [Subgroup.orderOf_coe]; exact (Finset.mem_filter.1 ha).2
          rw [Finset.mem_filter, hX, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ha'⟩, ?_⟩
          apply Subgroup.eq_of_le_of_card_ge
          · exact Subgroup.zpowers_le.2 a.2
          · change Nat.card (Subgroup.zpowers x) ≤ Nat.card (Subgroup.zpowers (a : G))
            rw [Nat.card_zpowers, Nat.card_zpowers, ha', hx']
        · intro a _ b _ h
          exact Subtype.ext h
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hmem : y ∈ Subgroup.zpowers x := by
            change y ∈ f x
            rw [← hy.2]; exact Subgroup.mem_zpowers y
          refine ⟨⟨y, hmem⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Subgroup.orderOf_mk]
          exact (Finset.mem_filter.1 hy.1).2
      rw [hset, Set.ncard_coe_finset, sub (fun x => orderOf x = d), ← hX,
        Finset.card_eq_sum_card_image f X, Finset.sum_congr rfl hfib, Finset.sum_const,
        smul_eq_mul, mul_comm]
    exact ⟨key, ⟨_, key⟩⟩

/-! ### Problem 16 -/

/-- x.grp.order.equivalence-and-partition.16.solution -/
theorem ex16 (G : Type*) [Group G] [Finite G] (K H : Subgroup G) (hKH : K ≤ H) :
    (∀ x y : G, x⁻¹ * y ∈ K → x⁻¹ * y ∈ H) ∧
    (∀ x : G, x • (H : Set G) = ⋃ y ∈ x • (H : Set G), y • (K : Set G)) ∧
    (∀ x : G, Set.ncard {C : Set G | (∃ y : G, C = y • (K : Set G)) ∧ C ⊆ x • (H : Set G)}
      = K.relIndex H) ∧
    K.index = H.index * K.relIndex H := by
  have incl : ∀ x y : G, y ∈ x • (H : Set G) → y • (K : Set G) ⊆ x • (H : Set G) := by
    intro x y hy z hz
    rw [mem_leftCoset_iff] at hy hz ⊢
    have := H.mul_mem hy (hKH hz)
    simpa [mul_assoc] using this
  have self : ∀ y : G, y ∈ y • (K : Set G) := fun y => by
    rw [mem_leftCoset_iff]; simp
  refine ⟨fun x y h => hKH h, ?_, ?_, ?_⟩
  · intro x
    apply Set.Subset.antisymm
    · intro y hy
      exact Set.mem_biUnion hy (self y)
    · exact Set.iUnion₂_subset (fun y hy => incl x y hy)
  · intro x
    let f : H ⧸ K.subgroupOf H → Set G :=
      Quotient.lift (fun h : H => (x * (h : G)) • (K : Set G)) (by
        intro a b hab
        have hab' : (a : G)⁻¹ * (b : G) ∈ K := (QuotientGroup.leftRel_apply (s := K.subgroupOf H)).1 hab
        apply (leftCoset_eq_iff K).2
        simpa [mul_assoc] using hab')
    have finj : Function.Injective f := by
      intro a b
      refine Quotient.inductionOn₂ a b (fun a b h => ?_)
      have h' := (leftCoset_eq_iff K).1 h
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.2
      change (a : G)⁻¹ * (b : G) ∈ K
      simpa [mul_assoc] using h'
    have frange : Set.range f
        = {C : Set G | (∃ y : G, C = y • (K : Set G)) ∧ C ⊆ x • (H : Set G)} := by
      ext C
      constructor
      · rintro ⟨q, rfl⟩
        refine Quotient.inductionOn q (fun h => ?_)
        refine ⟨⟨_, rfl⟩, incl x _ ?_⟩
        rw [mem_leftCoset_iff]
        simp
      · rintro ⟨⟨y, rfl⟩, hsub⟩
        have hy := hsub (self y)
        rw [mem_leftCoset_iff] at hy
        refine ⟨Quotient.mk _ ⟨x⁻¹ * y, hy⟩, ?_⟩
        change (x * (x⁻¹ * y)) • (K : Set G) = y • (K : Set G)
        rw [mul_inv_cancel_left]
    rw [← frange, Set.ncard_range_of_injective finj]
    rfl
  · rw [mul_comm]; exact (Subgroup.relIndex_mul_index hKH).symm

/-! ### Problem 17 -/

/-- The classes of `r` are the left cosets of `H`. -/
def IsLeftCosets {G : Type*} [Group G] (r : G → G → Prop) (H : Subgroup G) : Prop :=
  ∀ x y, r x y ↔ x⁻¹ * y ∈ H

/-- The classes of `r` are the right cosets of `H`. -/
def IsRightCosets {G : Type*} [Group G] (r : G → G → Prop) (H : Subgroup G) : Prop :=
  ∀ x y, r x y ↔ y * x⁻¹ ∈ H

/-- All classes have the same number of elements. -/
def EqualClasses {G : Type*} (r : G → G → Prop) : Prop :=
  ∀ x y : G, Nat.card {z // r x z} = Nat.card {z // r y z}

/-- Not a left or right coset partition of any subgroup. -/
def NoCosets {G : Type*} [Group G] (r : G → G → Prop) : Prop :=
  ∀ H : Subgroup G, ¬ IsLeftCosets r H ∧ ¬ IsRightCosets r H

private lemma coset_block {G : Type*} [Group G] {r : G → G → Prop} {H : Subgroup G}
    (h : IsLeftCosets r H ∨ IsRightCosets r H) : ∀ x, x ∈ H ↔ r 1 x := by
  intro x
  rcases h with h | h
  · rw [h]; simp
  · rw [h]; simp

private lemma noCosets_of {G : Type*} [Group G] {r : G → G → Prop} (a b : G)
    (ha : r 1 a) (hb : r 1 b) (hab : ¬ r 1 (a * b)) : NoCosets r := by
  intro H
  constructor <;> intro h
  · have hH := coset_block (Or.inl h)
    exact hab ((hH _).1 (H.mul_mem ((hH a).2 ha) ((hH b).2 hb)))
  · have hH := coset_block (Or.inr h)
    exact hab ((hH _).1 (H.mul_mem ((hH a).2 ha) ((hH b).2 hb)))

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev a4 : C4 := Multiplicative.ofAdd 1

private lemma small (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 4)
    (r : G → G → Prop) (hr : Equivalence r) (he : EqualClasses r) :
    ∃ H : Subgroup G, IsLeftCosets r H := by
  classical
  have := Fintype.ofFinite G
  let k := Nat.card {z // r 1 z}
  have hdvd : k ∣ Nat.card G := by
    let s : Setoid G := ⟨r, hr⟩
    have hfib : ∀ q : Quotient s, Nat.card {x : G // Quotient.mk s x = q} = k := by
      intro q
      refine Quotient.inductionOn q (fun y => ?_)
      have : Nat.card {x : G // Quotient.mk s x = Quotient.mk s y} = Nat.card {z // r y z} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
          rw [Quotient.eq]; exact ⟨fun h => hr.symm h, fun h => hr.symm h⟩))
      rw [this]; exact he y 1
    have h1 := Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s))
    have : Fintype (Quotient s) := Fintype.ofFinite _
    rw [Nat.card_sigma] at h1
    rw [Finset.sum_congr rfl (fun q _ => hfib q), Finset.sum_const, smul_eq_mul] at h1
    exact ⟨_, by rw [← h1, mul_comm]⟩
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hk : k = 1 ∨ k = Nat.card G := by
    have hle : k ≤ Nat.card G := Nat.le_of_dvd hpos hdvd
    obtain ⟨m, hm⟩ := hdvd
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    have hk0 : k ≠ 0 := by
      intro h; rw [h] at hm; omega
    rcases this with h | h | h
    · omega
    · rcases (show k = 1 ∨ k = 2 by omega) with h' | h' <;> omega
    · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h' | h' | h'
      · omega
      · rw [h, h'] at hm; omega
      · omega
  rcases hk with hk | hk
  · refine ⟨⊥, fun x y => ?_⟩
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      have h1 : Nat.card {z // r x z} = 1 := (he x 1).trans hk
      have := (Nat.card_eq_one_iff_unique.1 h1).1
      exact congrArg Subtype.val (Subsingleton.elim (α := {z // r x z}) ⟨x, hr.refl x⟩ ⟨y, h⟩)
    · rintro rfl; exact hr.refl x
  · refine ⟨⊤, fun x y => ?_⟩
    simp only [Subgroup.mem_top, iff_true]
    have h1 : Nat.card {z // r x z} = Nat.card G := (he x 1).trans hk
    have : ∀ z, r x z := by
      intro z
      by_contra hz
      have := Fintype.card_subtype_lt (p := fun z => r x z) hz
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1] at this
      exact lt_irrefl _ this
    exact this y

private lemma klein (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 4) (hnc : ¬ IsCyclic G)
    (r : G → G → Prop) (hr : Equivalence r) (he : EqualClasses r) :
    ∃ H : Subgroup G, IsLeftCosets r H := by
  classical
  have := Fintype.ofFinite G
  have hsq : ∀ g : G, g * g = 1 := by
    intro g
    have hd : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [hG] at this
    obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have : i ≠ 2 := by
      rintro rfl
      exact hnc (isCyclic_of_orderOf_eq_card g (by rw [h, hG]; rfl))
    have : orderOf g ∣ 2 := by
      rw [h]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 this
  have cardc : ∀ x, Nat.card {z // r x z} = (Finset.univ.filter (r x)).card := by
    intro x; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have huniv : (Finset.univ : Finset G).card = 4 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hG]
  set k := (Finset.univ.filter (r 1)).card with hk
  have hall : ∀ x, (Finset.univ.filter (r x)).card = k := fun x => by
    rw [hk, ← cardc, ← cardc]; exact he x 1
  have hkpos : 0 < k := Finset.card_pos.2 ⟨1, by simp [hr.refl]⟩
  have hkle : k ≤ 4 := huniv ▸ Finset.card_filter_le _ _
  have h3 : k ≠ 3 := by
    intro h
    obtain ⟨y, hy⟩ : ∃ y, ¬ r 1 y := by
      by_contra hc
      push Not at hc
      rw [hk, Finset.filter_true_of_mem (fun y _ => hc y), huniv] at h
      omega
    have hdis : Disjoint (Finset.univ.filter (r 1)) (Finset.univ.filter (r y)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp at h1 h2
      exact hy (hr.trans h1 (hr.symm h2))
    have := Finset.card_le_univ ((Finset.univ.filter (r 1)) ∪ (Finset.univ.filter (r y)))
    rw [Finset.card_union_of_disjoint hdis, ← hk, hall, ← Finset.card_univ, huniv] at this
    omega
  rcases (show k = 1 ∨ k = 2 ∨ k = 4 by omega) with h | h | h
  · refine ⟨⊥, fun x y => ?_⟩
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro hxy
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 ((hall x).trans h)
      have hx : x ∈ Finset.univ.filter (r x) := by simp [hr.refl]
      have hy : y ∈ Finset.univ.filter (r x) := by simp [hxy]
      rw [hc, Finset.mem_singleton] at hx hy
      rw [hx, hy]
    · rintro rfl; exact hr.refl x
  · obtain ⟨t, ht1, ht⟩ : ∃ t, t ≠ 1 ∧ Finset.univ.filter (r 1) = {1, t} := by
      have h1 : (1 : G) ∈ Finset.univ.filter (r 1) := by simp [hr.refl]
      obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (s := Finset.univ.filter (r 1)) (by omega) 1
      refine ⟨t, hne, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact h1
        · rw [hz]; exact ht
      · rw [Finset.card_pair hne.symm, ← hk, h]
    have htt : t⁻¹ = t := inv_eq_of_mul_eq_one_left (hsq t)
    let H : Subgroup G :=
      { carrier := {1, t}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro a b ha hb
          change a = 1 ∨ a = t at ha
          change b = 1 ∨ b = t at hb
          change a * b = 1 ∨ a * b = t
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> simp [hsq]
        inv_mem' := by
          intro a ha
          change a = 1 ∨ a = t at ha
          change a⁻¹ = 1 ∨ a⁻¹ = t
          rcases ha with ha | ha <;> rw [ha] <;> simp [htt] }
    have memH : ∀ z : G, z ∈ H ↔ z = 1 ∨ z = t := fun z => Iff.rfl
    have r1 : ∀ z, r 1 z ↔ z = 1 ∨ z = t := by
      intro z
      have := Finset.ext_iff.1 ht z
      simpa using this
    refine ⟨H, fun x y => ?_⟩
    rw [memH, ← r1]
    by_cases hx : r 1 x
    · constructor
      · intro hxy
        have hy : r 1 y := hr.trans hx hxy
        rw [r1] at hx hy ⊢
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx <;> subst hy <;>
          simp [hsq, htt]
      · intro hxy
        have hy : r 1 y := by
          rw [r1] at hx hxy ⊢
          have e : y = x * (x⁻¹ * y) := by group
          rcases hx with hx | hx <;> rcases hxy with h' | h' <;> rw [e, h', hx] <;> simp [hsq]
        exact hr.trans (hr.symm hx) hy
    · have hcompl : Finset.univ.filter (r x) = Finset.univ \ {1, t} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hz' => ?_⟩
          rw [← ht] at hz'
          simp at hz hz'
          exact hx (hr.trans hz' (hr.symm hz))
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv,
            Finset.card_pair ht1.symm, hall, h]
      have rx : ∀ z, r x z ↔ ¬ (z = 1 ∨ z = t) := by
        intro z
        have := Finset.ext_iff.1 hcompl z
        simpa [not_or] using this
      have hx' : ¬ (x = 1 ∨ x = t) := by rwa [← r1]
      have e : y = x * (x⁻¹ * y) := by group
      constructor
      · intro hxy
        have hy := (rx y).1 hxy
        by_contra hc
        rw [r1] at hc
        -- the four elements `1, t, x, x * t` exhaust the group
        have hxt : ¬ (x * t = 1 ∨ x * t = t) := by
          rintro (h' | h')
          · apply hx'; right
            have := eq_inv_of_mul_eq_one_left h'
            rw [this, htt]
          · apply hx'; left
            have : x * t = 1 * t := by rw [h', one_mul]
            exact mul_right_cancel this
        have hxxt : x ≠ x * t := by
          intro h'
          exact ht1 (mul_left_cancel (show x * t = x * 1 by rw [mul_one, ← h']))
        have hS : Finset.univ.filter (r x) = {x, x * t} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases hz with hz | hz
            · rw [hz]; exact hr.refl x
            · rw [hz, rx]; exact hxt
          · rw [hall, h, Finset.card_pair hxxt]
        have hym : y ∈ Finset.univ.filter (r x) := by simp [hxy]
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hym
        rcases hym with h' | h'
        · apply hc; left; rw [h', inv_mul_cancel]
        · apply hc; right; rw [h', inv_mul_cancel_left]
      · intro hxy
        rw [r1] at hxy
        rw [rx]
        intro hy
        apply hx'
        obtain ⟨w, hw⟩ : ∃ w, w = x⁻¹ * y := ⟨_, rfl⟩
        have e' : x = y * w⁻¹ := by rw [hw]; group
        rw [← hw] at hxy
        rcases hy with hy | hy <;> rcases hxy with h' | h' <;> rw [e', hy, h'] <;> simp [hsq, htt]
  · refine ⟨⊤, fun x y => ?_⟩
    simp only [Subgroup.mem_top, iff_true]
    have : Finset.univ.filter (r x) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [huniv, hall, h])
    have hy := Finset.mem_univ y
    rw [← this] at hy
    simpa using hy

/-- x.grp.order.equivalence-and-partition.17.solution -/
theorem ex17 :
    (∀ (G : Type*) [Group G] (r : G → G → Prop) (H : Subgroup G),
      (IsLeftCosets r H ∨ IsRightCosets r H) → ∀ x, x ∈ H ↔ r 1 x) ∧
    (Nat.card C4 = 4 ∧ ∀ f ∈ [(![0, 0, 1, 1] : Fin 4 → Fin 2), ![0, 1, 1, 0]],
      let r : C4 → C4 → Prop := fun x y => f x.toAdd = f y.toAdd
      Equivalence r ∧ (∀ x, Nat.card {z // r x z} = 2) ∧ NoCosets r) ∧
    (∀ x y : C4, x⁻¹ * y ∈ Subgroup.zpowers (a4 ^ 2) ↔
      (![0, 1, 0, 1] : Fin 4 → Fin 2) x.toAdd = (![0, 1, 0, 1] : Fin 4 → Fin 2) y.toAdd) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → ∀ r : G → G → Prop, Equivalence r →
      EqualClasses r → ¬ NoCosets r) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 4 → ¬ IsCyclic G → ∀ r : G → G → Prop,
      Equivalence r → EqualClasses r → ¬ NoCosets r) ∧
    (∃ (r : Multiplicative (ZMod 6) → Multiplicative (ZMod 6) → Prop)
      (H : Subgroup (Multiplicative (ZMod 6))), Equivalence r ∧ (∀ x, x ∈ H ↔ r 1 x) ∧
      (∀ x, Nat.card {z // r x z} = Nat.card H) ∧ ¬ IsLeftCosets r H) := by
  refine ⟨fun G _ r H h => coset_block h, ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro f hf r
    have hr : Equivalence r := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    refine ⟨hr, ?_, ?_⟩
    · intro x
      rw [Nat.card_eq_fintype_card]
      revert x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> dsimp only [r] <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · refine noCosets_of a4 a4 ?_ ?_ ?_ <;> dsimp only [r] <;> decide
      · refine noCosets_of (a4 ^ 3) (a4 ^ 3) ?_ ?_ ?_ <;> dsimp only [r] <;> decide
  · intro x y
    have : ∀ z : C4, z ∈ Subgroup.zpowers (a4 ^ 2) ↔ z = 1 ∨ z = a4 ^ 2 := by
      intro z
      constructor
      · rintro ⟨n, rfl⟩
        have h2 : (a4 ^ 2) ^ (2 : ℤ) = 1 := by
          rw [zpow_two]; decide
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · left
          change (a4 ^ 2) ^ (2 * k) = 1
          rw [zpow_mul, h2, one_zpow]
        · right
          change (a4 ^ 2) ^ (2 * k + 1) = a4 ^ 2
          rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers _
    rw [this]
    revert x y; decide
  · intro G _ _ hG r hr he h
    obtain ⟨H, hH⟩ := small G hG r hr he
    exact (h H).1 hH
  · intro G _ _ hG hnc r hr he h
    obtain ⟨H, hH⟩ := klein G hG hnc r hr he
    exact (h H).1 hH
  · let f : ZMod 6 → Fin 3 := ![0, 1, 1, 0, 2, 2]
    let r : Multiplicative (ZMod 6) → Multiplicative (ZMod 6) → Prop :=
      fun x y => f x.toAdd = f y.toAdd
    let H : Subgroup (Multiplicative (ZMod 6)) :=
      { carrier := {x | x = 1 ∨ x = Multiplicative.ofAdd 3}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ a b : Multiplicative (ZMod 6), (a = 1 ∨ a = Multiplicative.ofAdd 3) →
              (b = 1 ∨ b = Multiplicative.ofAdd 3) →
              (a * b = 1 ∨ a * b = Multiplicative.ofAdd 3) := by decide
          exact fun {a b} => this a b
        inv_mem' := by
          have : ∀ a : Multiplicative (ZMod 6), (a = 1 ∨ a = Multiplicative.ofAdd 3) →
              (a⁻¹ = 1 ∨ a⁻¹ = Multiplicative.ofAdd 3) := by decide
          exact fun {a} => this a }
    have memH : ∀ x, x ∈ H ↔ (x = 1 ∨ x = Multiplicative.ofAdd 3) := fun _ => Iff.rfl
    refine ⟨r, H, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_, ?_, ?_⟩
    · intro x
      rw [memH]
      revert x; dsimp only [r, f]; decide
    · intro x
      have e : Nat.card H = Nat.card {x : Multiplicative (ZMod 6) // x = 1 ∨ x = Multiplicative.ofAdd 3} :=
        rfl
      rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      revert x; dsimp only [r, f]; decide
    · intro h
      have h1 := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
      rw [memH] at h1
      revert h1
      dsimp only [r, f]; decide

/-! ### Problem 18 -/

/-- Conjugacy of subgroups. -/
def ConjSub {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom

/-- Isomorphism of subgroups. -/
def IsoSub {G : Type*} [Group G] (H K : Subgroup G) : Prop := Nonempty (H ≃* K)

private lemma conj_iso {G : Type*} [Group G] {H K : Subgroup G} (h : ConjSub H K) : IsoSub H K := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨(MulAut.conj g).subgroupMap H⟩

private lemma conj_equiv (G : Type*) [Group G] : Equivalence (ConjSub (G := G)) := by
  refine ⟨fun H => ⟨1, ?_⟩, fun {H K} h => ?_, fun {H K L} h1 h2 => ?_⟩
  · ext x; simp [Subgroup.mem_map]
  · obtain ⟨g, rfl⟩ := h
    refine ⟨g⁻¹, ?_⟩
    rw [Subgroup.map_map]
    have : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
      ext x; simp [mul_assoc]
    rw [this, Subgroup.map_id]
  · obtain ⟨g, rfl⟩ := h1
    obtain ⟨k, rfl⟩ := h2
    refine ⟨k * g, ?_⟩
    rw [Subgroup.map_map]
    congr 1
    ext x; simp [mul_assoc]

private lemma iso_equiv (G : Type*) [Group G] : Equivalence (IsoSub (G := G)) :=
  ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

private lemma conj_zpowers {G : Type*} [Group G] (x y : G) (hx : orderOf x = 2)
    (hy : orderOf y = 2) : ConjSub (Subgroup.zpowers x) (Subgroup.zpowers y) ↔ IsConj x y := by
  classical
  unfold ConjSub
  rw [isConj_iff]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g, ?_⟩
    rw [MonoidHom.map_zpowers] at h
    change Subgroup.zpowers y = Subgroup.zpowers (g * x * g⁻¹) at h
    have hm : g * x * g⁻¹ ∈ Subgroup.zpowers y := h ▸ Subgroup.mem_zpowers _
    have hfo : IsOfFinOrder y := orderOf_pos_iff.1 (by omega)
    rw [← hfo.mem_powers_iff_mem_zpowers, hfo.mem_powers_iff_mem_range_orderOf, hy] at hm
    have hne : g * x * g⁻¹ ≠ 1 := by
      intro h1
      rw [conj_eq_one_iff] at h1
      rw [h1, orderOf_one] at hx
      omega
    simp [Finset.range_add_one] at hm
    rcases hm with h' | h'
    · exact h'
    · rw [h', orderOf_one] at hx
      omega
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    rw [MonoidHom.map_zpowers]
    rfl

private lemma card_of_coe {G : Type*} [Group G] {H : Subgroup G} {s : Finset G}
    (h : (H : Set G) = s) : Nat.card H = s.card := by
  have : Nat.card H = Nat.card (s : Set G) := by rw [← h]; rfl
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private def invol {G : Type*} [Group G] [DecidableEq G] (s : Finset G) : ℕ :=
  (s.filter (fun x => x * x = 1)).card

private lemma invol_of_coe {G : Type*} [Group G] [DecidableEq G] {H : Subgroup G} {s : Finset G}
    (h : (H : Set G) = s) : Nat.card {x : H // x * x = 1} = invol s := by
  have hm : ∀ x, x ∈ H ↔ x ∈ s := fun x => by
    change x ∈ (H : Set G) ↔ _
    rw [h]; rfl
  let e : {x : H // x * x = 1} ≃ {x : G // x ∈ s.filter (fun x => x * x = 1)} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.2 ⟨(hm _).1 x.1.2, congrArg Subtype.val x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (hm _).2 (Finset.mem_filter.1 y.2).1⟩,
        Subtype.ext (Finset.mem_filter.1 y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private lemma iso_inv {G : Type*} [Group G] [DecidableEq G] {H K : Subgroup G} {s t : Finset G}
    (hH : (H : Set G) = s) (hK : (K : Set G) = t) (h : IsoSub H K) :
    s.card = t.card ∧ invol s = invol t := by
  obtain ⟨e⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← card_of_coe hH, ← card_of_coe hK]; exact Nat.card_congr e.toEquiv
  · rw [← invol_of_coe hH, ← invol_of_coe hK]
    refine Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => ?_))
    change x * x = 1 ↔ e x * e x = 1
    rw [← map_mul, map_eq_one_iff e e.injective]

/-- The bookkeeping for a finite group whose subgroups are the finsets `F i`. -/
private lemma table {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*}
    (F : ι → Finset G) (h1 : ∀ i, (1 : G) ∈ F i) (hm : ∀ i, ∀ a ∈ F i, ∀ b ∈ F i, a * b ∈ F i)
    (hi : ∀ i, ∀ a ∈ F i, a⁻¹ ∈ F i) (inj : ∀ i j, F i = F j → i = j)
    (all : ∀ s : Finset G, (1 : G) ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, s = F i) :
    ∃ L : ι → Subgroup G, (∀ i, (L i : Set G) = F i) ∧ Function.Bijective L ∧
      (∀ i j, ConjSub (L i) (L j) ↔ ∃ g : G, F j = (F i).image (fun x => g * x * g⁻¹)) := by
  classical
  let L : ι → Subgroup G := fun i =>
    { carrier := F i
      one_mem' := h1 i
      mul_mem' := fun ha hb => hm i _ ha _ hb
      inv_mem' := fun ha => hi i _ ha }
  refine ⟨L, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    apply inj
    apply Finset.coe_injective
    exact congrArg (fun H : Subgroup G => (H : Set G)) h
  · intro H
    obtain ⟨i, hi'⟩ := all (Finset.univ.filter (· ∈ H)) (by simp)
      (by simpa using fun a ha b hb => H.mul_mem ha hb)
    refine ⟨i, ?_⟩
    ext x
    change x ∈ F i ↔ x ∈ H
    rw [← hi']; simp
  · intro i j
    refine exists_congr (fun g => ?_)
    have e : (((L i).map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)
        = (((F i).image (fun x => g * x * g⁻¹) : Finset G) : Set G) := by
      rw [Finset.coe_image]; rfl
    constructor
    · intro h
      apply Finset.coe_injective
      rw [← e, ← h]; rfl
    · intro h
      apply SetLike.coe_injective
      rw [e, ← h]; rfl

/-- The six subgroups of `S₃`; `swap 0 1` is `(1 2)`, and so on. -/
def F3 : Fin 6 → Finset (Equiv.Perm (Fin 3)) :=
  ![{1}, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1}, Finset.univ]

/-- The class of each subgroup of `S₃`, for both relations. -/
def c3 : Fin 6 → Fin 4 := ![0, 1, 1, 1, 2, 3]

private lemma all3 : ∀ s : Finset (Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)) ∈ s →
    (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, s = F3 i := by
  unfold F3; decide +kernel

private theorem partA : ∃ L : Fin 6 → Subgroup (Equiv.Perm (Fin 3)),
    (∀ i, (L i : Set (Equiv.Perm (Fin 3))) = F3 i) ∧ L 4 = alternatingGroup (Fin 3) ∧
    Function.Bijective L ∧
    (∀ i j, ConjSub (L i) (L j) ↔ c3 i = c3 j) ∧ (∀ i j, IsoSub (L i) (L j) ↔ c3 i = c3 j) := by
  obtain ⟨L, hL, hb, hc⟩ := table F3 (by unfold F3; decide) (by unfold F3; decide +kernel)
    (by unfold F3; decide +kernel) (by unfold F3; decide +kernel) all3
  have hconj : ∀ i j, ConjSub (L i) (L j) ↔ c3 i = c3 j := by
    intro i j
    rw [hc]
    revert i j; unfold F3 c3; decide +kernel
  refine ⟨L, hL, ?_, hb, hconj, fun i j => ⟨fun h => ?_, fun h => conj_iso ((hconj i j).2 h)⟩⟩
  · ext x
    have : x ∈ L 4 ↔ x ∈ F3 4 := by
      change x ∈ (L 4 : Set _) ↔ _
      rw [hL]; rfl
    rw [this, Equiv.Perm.mem_alternatingGroup]
    clear this
    revert x; unfold F3; decide
  · have key : ∀ i j, (F3 i).card = (F3 j).card → c3 i = c3 j := by
      unfold F3 c3; decide +kernel
    exact key i j (iso_inv (hL i) (hL j) h).1

/-- The ten subgroups of `D₄`; `sr 0, sr 3, sr 2, sr 1` are `s, rs, r²s, r³s`. -/
def F4 : Fin 10 → Finset (DihedralGroup 4) :=
  ![{.r 0}, {.r 0, .r 2}, {.r 0, .sr 0}, {.r 0, .sr 2}, {.r 0, .sr 3}, {.r 0, .sr 1},
    {.r 0, .r 1, .r 2, .r 3}, {.r 0, .r 2, .sr 0, .sr 2}, {.r 0, .r 2, .sr 3, .sr 1},
    Finset.univ]

/-- Conjugacy classes of the subgroups of `D₄`. -/
def cc4 : Fin 10 → Fin 8 := ![0, 1, 2, 2, 3, 3, 4, 5, 6, 7]

/-- Isomorphism classes of the subgroups of `D₄`. -/
def ic4 : Fin 10 → Fin 5 := ![0, 1, 1, 1, 1, 1, 2, 3, 3, 4]

private lemma all4 : ∀ s : Finset (DihedralGroup 4), (1 : DihedralGroup 4) ∈ s →
    (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, s = F4 i := by
  unfold F4; decide +kernel

private def shiftFun (c : ZMod 4) : DihedralGroup 4 → DihedralGroup 4
  | .r k => .r k
  | .sr k => .sr (k + c)

private def shift : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun := shiftFun 1
  invFun := shiftFun (-1)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

private theorem partB : ∃ L : Fin 10 → Subgroup (DihedralGroup 4),
    (∀ i, (L i : Set (DihedralGroup 4)) = F4 i) ∧ Function.Bijective L ∧
    (∀ i j, ConjSub (L i) (L j) ↔ cc4 i = cc4 j) ∧ (∀ i j, IsoSub (L i) (L j) ↔ ic4 i = ic4 j) ∧
    IsCyclic (L 6) ∧ ¬ IsCyclic (L 7) ∧ ¬ IsCyclic (L 8) ∧
    IsKleinFour (L 7) ∧ IsKleinFour (L 8) := by
  obtain ⟨L, hL, hb, hc⟩ := table F4 (by unfold F4; decide) (by unfold F4; decide +kernel)
    (by unfold F4; decide +kernel) (by unfold F4; decide +kernel) all4
  have mem : ∀ i x, x ∈ L i ↔ x ∈ F4 i := fun i x => by
    change x ∈ (L i : Set _) ↔ _
    rw [hL]; rfl
  have hconj : ∀ i j, ConjSub (L i) (L j) ↔ cc4 i = cc4 j := by
    intro i j
    rw [hc]
    revert i j; unfold F4 cc4; decide +kernel
  have hiso : ∀ i j, IsoSub (L i) (L j) ↔ ic4 i = ic4 j := by
    intro i j
    constructor
    · intro h
      have key : ∀ i j, (F4 i).card = (F4 j).card → invol (F4 i) = invol (F4 j) → ic4 i = ic4 j := by
        unfold F4 ic4 invol; decide +kernel
      have := iso_inv (hL i) (hL j) h
      exact key i j this.1 this.2
    · intro h
      have key : ∀ i j, ic4 i = ic4 j → i = j ∨ ((F4 i).card = 2 ∧ (F4 j).card = 2) ∨
          F4 j = (F4 i).image (shiftFun 1) ∨ F4 i = (F4 j).image (shiftFun 1) := by
        unfold F4 ic4 shiftFun; decide +kernel
      have viaShift : ∀ i j, F4 j = (F4 i).image (shiftFun 1) → IsoSub (L i) (L j) := by
        intro i j h
        have : L j = (L i).map shift.toMonoidHom := by
          apply SetLike.coe_injective
          rw [hL, h, Finset.coe_image, Subgroup.coe_map, hL]
          rfl
        rw [this]
        exact ⟨shift.subgroupMap (L i)⟩
      rcases key i j h with h | ⟨h1, h2⟩ | h | h
      · rw [h]; exact (iso_equiv _).refl _
      · exact ⟨mulEquivOfPrimeCardEq (p := 2) (by rw [card_of_coe (hL i), h1])
          (by rw [card_of_coe (hL j), h2])⟩
      · exact viaShift i j h
      · exact (iso_equiv _).symm (viaShift j i h)
  have klein : ∀ i : Fin 10, i = 7 ∨ i = 8 → IsKleinFour (L i) ∧ ¬ IsCyclic (L i) := by
    intro i hi
    have key : ∀ i : Fin 10, i = 7 ∨ i = 8 → (F4 i).card = 4 ∧ (∀ x ∈ F4 i, x * x = 1) := by
      unfold F4; decide +kernel
    have hcard : Nat.card (L i) = 4 := by rw [card_of_coe (hL i)]; exact (key i hi).1
    have hsq : ∀ x : L i, x * x = 1 := fun x =>
      Subtype.ext ((key i hi).2 _ ((mem i _).1 x.2))
    have hnc : ¬ IsCyclic (L i) := by
      intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L i)
      have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hsq g)
      have := Nat.le_of_dvd two_pos this
      omega
    have : Nontrivial (L i) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨⟨hcard, ?_⟩, hnc⟩
    exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 (fun g hg =>
      orderOf_eq_prime (by rw [pow_two]; exact hsq g) hg)
  have cyc : IsCyclic (L 6) := by
    have : L 6 = Subgroup.zpowers (DihedralGroup.r 1) := by
      symm
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le, mem]; unfold F4; decide
      · rw [card_of_coe (hL 6), Nat.card_zpowers, DihedralGroup.orderOf_r_one]
        unfold F4; decide
    rw [this]; infer_instance
  exact ⟨L, hL, hb, hconj, hiso, cyc, (klein 7 (Or.inl rfl)).2, (klein 8 (Or.inr rfl)).2,
    (klein 7 (Or.inl rfl)).1, (klein 8 (Or.inr rfl)).1⟩

/-- x.grp.order.equivalence-and-partition.18.solution -/
theorem ex18 :
    (∃ L : Fin 6 → Subgroup (Equiv.Perm (Fin 3)),
      (∀ i, (L i : Set (Equiv.Perm (Fin 3))) = F3 i) ∧ L 4 = alternatingGroup (Fin 3) ∧
      Function.Bijective L ∧
      (∀ i j, ConjSub (L i) (L j) ↔ c3 i = c3 j) ∧ (∀ i j, IsoSub (L i) (L j) ↔ c3 i = c3 j)) ∧
    (∃ L : Fin 10 → Subgroup (DihedralGroup 4),
      (∀ i, (L i : Set (DihedralGroup 4)) = F4 i) ∧ Function.Bijective L ∧
      (∀ i j, ConjSub (L i) (L j) ↔ cc4 i = cc4 j) ∧ (∀ i j, IsoSub (L i) (L j) ↔ ic4 i = ic4 j) ∧
      IsCyclic (L 6) ∧ ¬ IsCyclic (L 7) ∧ ¬ IsCyclic (L 8) ∧
      IsKleinFour (L 7) ∧ IsKleinFour (L 8)) ∧
    (∀ x : DihedralGroup 4, DihedralGroup.r 2 * x = x * DihedralGroup.r 2) ∧
    (∀ (G : Type*) [Group G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      (ConjSub (Subgroup.zpowers x) (Subgroup.zpowers y) ↔ IsConj x y)) ∧
    (∀ (G : Type*) [Group G],
      Equivalence (ConjSub (G := G)) ∧ Equivalence (IsoSub (G := G)) ∧
      (∀ (H : Subgroup G) (g : G), IsoSub H (H.map (MulAut.conj g).toMonoidHom)) ∧
      (∀ H K : Subgroup G, ConjSub H K → IsoSub H K) ∧
      (∀ H : Subgroup G, {K | ConjSub H K} ⊆ {K | IsoSub H K})) :=
  ⟨partA, partB, by decide, fun _ _ x y hx hy => conj_zpowers x y hx hy,
    fun G _ => ⟨conj_equiv G, iso_equiv G, fun _ g => conj_iso ⟨g, rfl⟩, fun _ _ h => conj_iso h,
      fun _ _ h => conj_iso h⟩⟩

/-! ### Problem 19 -/

/-- `x ~ y` when both lie in a common cyclic subgroup. -/
def Com (G : Type*) [Group G] (x y : {x : G // x ≠ 1}) : Prop :=
  ∃ z : G, x.1 ∈ Subgroup.zpowers z ∧ y.1 ∈ Subgroup.zpowers z

/-- Transitivity of a relation. -/
def Trans19 {X : Type*} (r : X → X → Prop) : Prop := ∀ x y z, r x y → r y z → r x z

/-- Maximal cyclic subgroups. -/
def MaxCyc {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  IsCyclic M ∧ ∀ N : Subgroup G, IsCyclic N → M ≤ N → M = N

/-- Different maximal cyclic subgroups meet only in `e`. -/
def Cond (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, MaxCyc A → MaxCyc B → A ≠ B → A ⊓ B = ⊥

private lemma exists_max {G : Type*} [Group G] [Finite G] (z : G) :
    ∃ M : Subgroup G, MaxCyc M ∧ Subgroup.zpowers z ≤ M := by
  obtain ⟨M, h1, h2⟩ := Finite.exists_le_maximal (p := fun M : Subgroup G => IsCyclic M)
    (a := Subgroup.zpowers z) inferInstance
  exact ⟨M, ⟨h2.1, fun N hN h => le_antisymm h (h2.2 hN h)⟩, h1⟩

private lemma trans_iff (G : Type*) [Group G] [Finite G] : Trans19 (Com G) ↔ Cond G := by
  constructor
  · intro ht A B hA hB hne
    by_contra hbot
    obtain ⟨z, hz, hz1⟩ := (Subgroup.bot_or_exists_ne_one (A ⊓ B)).resolve_left hbot
    obtain ⟨a, ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq A).1 hA.1
    obtain ⟨b, hb⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq B).1 hB.1
    have ha1 : a ≠ 1 := by
      intro h
      rw [h, Subgroup.zpowers_one_eq_bot] at ha
      exact hz1 (Subgroup.mem_bot.1 (ha ▸ hz.1))
    have hb1 : b ≠ 1 := by
      intro h
      rw [h, Subgroup.zpowers_one_eq_bot] at hb
      exact hz1 (Subgroup.mem_bot.1 (hb ▸ hz.2))
    have h1 : Com G ⟨a, ha1⟩ ⟨z, hz1⟩ := ⟨a, Subgroup.mem_zpowers a, ha.symm ▸ hz.1⟩
    have h2 : Com G ⟨z, hz1⟩ ⟨b, hb1⟩ := ⟨b, hb.symm ▸ hz.2, Subgroup.mem_zpowers b⟩
    obtain ⟨c, hac, hbc⟩ := ht _ _ _ h1 h2
    have e1 := hA.2 (Subgroup.zpowers c) inferInstance (ha ▸ Subgroup.zpowers_le.2 hac)
    have e2 := hB.2 (Subgroup.zpowers c) inferInstance (hb ▸ Subgroup.zpowers_le.2 hbc)
    exact hne (e1.trans e2.symm)
  · intro h x y z h1 h2
    obtain ⟨a, hxa, hya⟩ := h1
    obtain ⟨b, hyb, hzb⟩ := h2
    obtain ⟨A, hA, haA⟩ := exists_max a
    obtain ⟨B, hB, hbB⟩ := exists_max b
    have : A = B := by
      by_contra hne
      have := h A B hA hB hne
      have hy : y.1 ∈ A ⊓ B := ⟨haA hya, hbB hyb⟩
      rw [this, Subgroup.mem_bot] at hy
      exact y.2 hy
    obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq A).1 hA.1
    refine ⟨c, ?_, ?_⟩
    · rw [hc]; exact haA hxa
    · rw [hc, this]; exact hbB hzb

private lemma of_gens {G : Type*} [Group G] (C : Finset G)
    (cover : ∀ g : G, ∃ c ∈ C, g ∈ Subgroup.zpowers c)
    (top : ∀ c ∈ C, ∀ c' ∈ C, c ∈ Subgroup.zpowers c' → c' ∈ Subgroup.zpowers c)
    (M : Subgroup G) : MaxCyc M ↔ ∃ c ∈ C, M = Subgroup.zpowers c := by
  constructor
  · intro hM
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M).1 hM.1
    obtain ⟨c, hc, hgc⟩ := cover g
    exact ⟨c, hc, hM.2 _ inferInstance (hg ▸ Subgroup.zpowers_le.2 hgc)⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨inferInstance, fun N hN hle => le_antisymm hle ?_⟩
    obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).1 hN
    obtain ⟨c', hc', hhc⟩ := cover h
    have hNc : N ≤ Subgroup.zpowers c' := hh ▸ Subgroup.zpowers_le.2 hhc
    have := top c hc c' hc' (hNc (hle (Subgroup.mem_zpowers c)))
    exact hNc.trans (Subgroup.zpowers_le.2 this)

private lemma cond_of_gens {G : Type*} [Group G] (C : Finset G)
    (cover : ∀ g : G, ∃ c ∈ C, g ∈ Subgroup.zpowers c)
    (top : ∀ c ∈ C, ∀ c' ∈ C, c ∈ Subgroup.zpowers c' → c' ∈ Subgroup.zpowers c)
    (meet : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ g, g ∈ Subgroup.zpowers c → g ∈ Subgroup.zpowers c' →
      g = 1) : Cond G := by
  intro A B hA hB hne
  obtain ⟨c, hc, rfl⟩ := (of_gens C cover top A).1 hA
  obtain ⟨c', hc', rfl⟩ := (of_gens C cover top B).1 hB
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  exact meet c hc c' hc' (fun h => hne (by rw [h])) g hg.1 hg.2

private lemma mem_zp {G : Type*} [Group G] (n : ℕ) [NeZero n] (h : ∀ g : G, g ^ n = 1) (x z : G) :
    x ∈ Subgroup.zpowers z ↔ ∃ k : Fin n, z ^ (k : ℕ) = x := by
  constructor
  · rintro ⟨m, rfl⟩
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have h0 := Int.emod_nonneg m hn
    have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < n by exact_mod_cast NeZero.pos n)
    refine ⟨⟨(m % n).toNat, by omega⟩, ?_⟩
    change z ^ (m % (n : ℤ)).toNat = z ^ m
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_rhs => rw [← Int.emod_add_mul_ediv m n, zpow_add, zpow_mul, zpow_natCast, h, one_zpow,
      mul_one]
  · rintro ⟨k, rfl⟩
    exact Subgroup.npow_mem_zpowers _ _

private abbrev C24 := Multiplicative (ZMod 2 × ZMod 4)
private abbrev e24 (a : ZMod 2) (b : ZMod 4) : C24 := Multiplicative.ofAdd (a, b)
private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev S4 := Equiv.Perm (Fin 4)
private abbrev Q8 := QuaternionGroup 2

private lemma h24 : ∀ g : C24, g ^ 4 = 1 := by decide
private lemma h3 : ∀ g : S3, g ^ 6 = 1 := by decide
private lemma h4 : ∀ g : S4, g ^ 12 = 1 := by decide +kernel
private lemma hQ : ∀ g : Q8, g ^ 4 = 1 := by decide
private lemma hD : ∀ g : DihedralGroup 4, g ^ 4 = 1 := by decide

private lemma ex19_c24 : ¬ Trans19 (Com C24) ∧
    MaxCyc (Subgroup.zpowers (e24 0 1)) ∧ MaxCyc (Subgroup.zpowers (e24 1 1)) ∧
    Subgroup.zpowers (e24 0 1) ≠ Subgroup.zpowers (e24 1 1) ∧
    e24 0 2 ∈ Subgroup.zpowers (e24 0 1) ∧ e24 0 2 ∈ Subgroup.zpowers (e24 1 1) := by
  have M := of_gens (G := C24) {e24 0 1, e24 1 1, e24 1 0, e24 1 2}
    (by simp only [mem_zp 4 h24]; decide +kernel) (by simp only [mem_zp 4 h24]; decide +kernel)
  have a : e24 0 2 ∈ Subgroup.zpowers (e24 0 1) := by rw [mem_zp 4 h24]; decide
  have b : e24 0 2 ∈ Subgroup.zpowers (e24 1 1) := by rw [mem_zp 4 h24]; decide
  refine ⟨?_, (M _).2 ⟨_, by simp, rfl⟩, (M _).2 ⟨_, by simp, rfl⟩, ?_, a, b⟩
  · intro ht
    have n1 : e24 0 1 ≠ 1 := by decide
    have n2 : e24 0 2 ≠ 1 := by decide
    have n3 : e24 1 1 ≠ 1 := by decide
    have h1 : Com C24 ⟨_, n1⟩ ⟨_, n2⟩ := ⟨e24 0 1, Subgroup.mem_zpowers _, a⟩
    have h2 : Com C24 ⟨_, n2⟩ ⟨_, n3⟩ := ⟨e24 1 1, b, Subgroup.mem_zpowers _⟩
    have h := ht _ _ _ h1 h2
    simp only [Com, mem_zp 4 h24] at h
    revert h; decide +kernel
  · intro h
    have : e24 0 1 ∈ Subgroup.zpowers (e24 1 1) := h ▸ Subgroup.mem_zpowers _
    rw [mem_zp 4 h24] at this
    revert this; decide

private lemma ex19_c6 : Trans19 (Com (Multiplicative (ZMod 6))) ∧
    ∀ x y, Com (Multiplicative (ZMod 6)) x y := by
  have all : ∀ x y, Com (Multiplicative (ZMod 6)) x y := by
    intro x y
    have h6 : ∀ g : Multiplicative (ZMod 6), g ^ 6 = 1 := by decide
    have : ∀ g : Multiplicative (ZMod 6), g ∈ Subgroup.zpowers (Multiplicative.ofAdd 1) := by
      simp only [mem_zp 6 h6]; decide
    exact ⟨_, this _, this _⟩
  exact ⟨fun x _ z _ _ => all x z, all⟩

/-- Labels of the classes in `S₃`. -/
def l3 (x : Equiv.Perm (Fin 3)) : Fin 4 :=
  if x = Equiv.swap 0 1 then 0 else if x = Equiv.swap 0 2 then 1
  else if x = Equiv.swap 1 2 then 2 else 3

private lemma ex19_s3 : Trans19 (Com S3) ∧ (∀ x y, Com S3 x y ↔ l3 x.1 = l3 y.1) ∧
    (∀ M : Subgroup S3, MaxCyc M ↔ ∃ c ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2} : Finset S3), M = Subgroup.zpowers c) ∧
    Nat.card (Subgroup.zpowers (Equiv.swap 0 1 : S3)) = 2 ∧
    Nat.card (Subgroup.zpowers (Equiv.swap 0 2 : S3)) = 2 ∧
    Nat.card (Subgroup.zpowers (Equiv.swap 1 2 : S3)) = 2 ∧
    Nat.card (Subgroup.zpowers (Equiv.swap 0 1 * Equiv.swap 1 2 : S3)) = 3 := by
  have cls : ∀ x y, Com S3 x y ↔ l3 x.1 = l3 y.1 := by
    have key : ∀ x y : S3, x ≠ 1 → y ≠ 1 →
        ((∃ z : S3, (∃ k : Fin 6, z ^ (k : ℕ) = x) ∧ (∃ k : Fin 6, z ^ (k : ℕ) = y)) ↔
          l3 x = l3 y) := by
      unfold l3; decide +kernel
    intro x y
    simp only [Com, mem_zp 6 h3]
    exact key _ _ x.2 y.2
  have two : ∀ t : S3, t * t = 1 → t ≠ 1 → Nat.card (Subgroup.zpowers t) = 2 := by
    intro t h1 h2
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two, h1]) h2
  refine ⟨fun x y z h1 h2 => (cls x z).2 (((cls x y).1 h1).trans ((cls y z).1 h2)), cls,
    of_gens _ (by simp only [mem_zp 6 h3]; decide +kernel)
      (by simp only [mem_zp 6 h3]; decide +kernel),
    two _ (by decide) (by decide), two _ (by decide) (by decide), two _ (by decide) (by decide), ?_⟩
  rw [Nat.card_zpowers]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

private lemma ex19_q8 : ¬ Trans19 (Com Q8) ∧
    (∀ M : Subgroup Q8, MaxCyc M ↔ ∃ c ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0,
      QuaternionGroup.xa 1} : Finset Q8), M = Subgroup.zpowers c) ∧
    (∀ c ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Finset Q8),
      QuaternionGroup.a 2 ∈ Subgroup.zpowers c) := by
  have m : ∀ c ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Finset Q8),
      QuaternionGroup.a 2 ∈ Subgroup.zpowers c := by
    simp only [mem_zp 4 hQ]; decide +kernel
  refine ⟨?_, of_gens _ (by simp only [mem_zp 4 hQ]; decide +kernel)
    (by simp only [mem_zp 4 hQ]; decide +kernel), m⟩
  intro ht
  have n1 : (QuaternionGroup.a 1 : Q8) ≠ 1 := by decide
  have n2 : (QuaternionGroup.a 2 : Q8) ≠ 1 := by decide
  have n3 : (QuaternionGroup.xa 0 : Q8) ≠ 1 := by decide
  have h1 : Com Q8 ⟨_, n1⟩ ⟨_, n2⟩ := ⟨_, Subgroup.mem_zpowers _, m _ (by simp)⟩
  have h2 : Com Q8 ⟨_, n2⟩ ⟨_, n3⟩ := ⟨_, m _ (by simp), Subgroup.mem_zpowers _⟩
  have h := ht _ _ _ h1 h2
  simp only [Com, mem_zp 4 hQ] at h
  revert h; decide +kernel

private lemma ex19_d4 : Cond (DihedralGroup 4) ∧
    (∀ M : Subgroup (DihedralGroup 4), MaxCyc M ↔ ∃ c ∈ ({.r 1, .sr 0, .sr 1, .sr 2, .sr 3} :
      Finset (DihedralGroup 4)), M = Subgroup.zpowers c) := by
  have cover : ∀ g : DihedralGroup 4, ∃ c ∈ ({.r 1, .sr 0, .sr 1, .sr 2, .sr 3} :
      Finset (DihedralGroup 4)), g ∈ Subgroup.zpowers c := by
    simp only [mem_zp 4 hD]; decide +kernel
  have top : ∀ c ∈ ({.r 1, .sr 0, .sr 1, .sr 2, .sr 3} : Finset (DihedralGroup 4)),
      ∀ c' ∈ ({.r 1, .sr 0, .sr 1, .sr 2, .sr 3} : Finset (DihedralGroup 4)),
      c ∈ Subgroup.zpowers c' → c' ∈ Subgroup.zpowers c := by
    simp only [mem_zp 4 hD]; decide +kernel
  refine ⟨cond_of_gens _ cover top ?_, of_gens _ cover top⟩
  simp only [mem_zp 4 hD]; decide +kernel

/-- Generators of the maximal cyclic subgroups of `S₄`. -/
def gens4 : Finset (Equiv.Perm (Fin 4)) :=
  {Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
    Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3,
    Equiv.swap 2 3}

private lemma ex19_s4 : Cond S4 := by
  refine cond_of_gens gens4 ?_ ?_ ?_ <;> simp only [mem_zp 12 h4] <;> unfold gens4 <;>
    decide +kernel

/-- x.grp.order.equivalence-and-partition.19.solution -/
theorem ex19 :
    (∀ (G : Type*) [Group G], (∀ x, Com G x x) ∧ (∀ x y, Com G x y → Com G y x)) ∧
    (¬ Trans19 (Com (Multiplicative (ZMod 2 × ZMod 4))) ∧
      Trans19 (Com (Multiplicative (ZMod 6))) ∧
      (∀ x y, Com (Multiplicative (ZMod 6)) x y) ∧
      ¬ Trans19 (Com (QuaternionGroup 2)) ∧
      Trans19 (Com (Equiv.Perm (Fin 3))) ∧
      (∀ x y, Com (Equiv.Perm (Fin 3)) x y ↔ l3 x.1 = l3 y.1)) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ z : G, ∃ M : Subgroup G, MaxCyc M ∧ Subgroup.zpowers z ≤ M) ∧
      (Trans19 (Com G) ↔ Cond G) ∧
      (Cond G →
        (∀ x : G, x ≠ 1 → ∃! M : Subgroup G, MaxCyc M ∧ x ∈ M) ∧
        (∀ (x y : {x : G // x ≠ 1}), Com G x y ↔ ∃ M : Subgroup G, MaxCyc M ∧ x.1 ∈ M ∧ y.1 ∈ M) ∧
        Equivalence (Com G) ∧
        Nat.card G - 1 = ∑ᶠ M ∈ {M : Subgroup G | MaxCyc M}, (Nat.card M - 1))) ∧
    ((MaxCyc (Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 4))) ∧
        MaxCyc (Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 4))) ∧
        Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 4))
          ≠ Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 4)) ∧
        Multiplicative.ofAdd ((0, 2) : ZMod 2 × ZMod 4)
          ∈ Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 4)) ∧
        Multiplicative.ofAdd ((0, 2) : ZMod 2 × ZMod 4)
          ∈ Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 4))) ∧
      (∀ M : Subgroup (QuaternionGroup 2), MaxCyc M ↔ ∃ c ∈ ({QuaternionGroup.a 1,
        QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Finset (QuaternionGroup 2)),
        M = Subgroup.zpowers c) ∧
      (∀ c ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1} :
        Finset (QuaternionGroup 2)), QuaternionGroup.a 2 ∈ Subgroup.zpowers c) ∧
      (∀ M : Subgroup (Equiv.Perm (Fin 3)), MaxCyc M ↔ ∃ c ∈ ({Equiv.swap 0 1, Equiv.swap 0 2,
        Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))),
        M = Subgroup.zpowers c) ∧
      Nat.card (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))) = 2 ∧
      Nat.card (Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3))) = 2 ∧
      Nat.card (Subgroup.zpowers (Equiv.swap 1 2 : Equiv.Perm (Fin 3))) = 2 ∧
      Nat.card (Subgroup.zpowers
        (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) = 3) ∧
    (Cond (DihedralGroup 4) ∧
      (∀ M : Subgroup (DihedralGroup 4), MaxCyc M ↔ ∃ c ∈ ({.r 1, .sr 0, .sr 1, .sr 2, .sr 3} :
        Finset (DihedralGroup 4)), M = Subgroup.zpowers c) ∧
      Cond (Equiv.Perm (Fin 4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, x ≠ 1 → (orderOf x).Prime) → Cond G) ∧
    (∀ (G : Type*) [Group G] (x y : G), orderOf x = 4 → orderOf y = 4 → x ^ 2 = y ^ 2 →
      ¬ IsCyclic (Subgroup.closure {x, y}) → ¬ Trans19 (Com G)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _
    exact ⟨fun x => ⟨x.1, Subgroup.mem_zpowers _, Subgroup.mem_zpowers _⟩,
      fun _ _ ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩
  · exact ⟨ex19_c24.1, ex19_c6.1, ex19_c6.2, ex19_q8.1, ex19_s3.1, ex19_s3.2.1⟩
  · intro G _ _
    refine ⟨exists_max, trans_iff G, fun h => ?_⟩
    have uniq : ∀ x : G, x ≠ 1 → ∀ A B : Subgroup G, MaxCyc A → MaxCyc B → x ∈ A → x ∈ B →
        A = B := by
      intro x hx A B hA hB ha hb
      by_contra hne
      have hy : x ∈ A ⊓ B := ⟨ha, hb⟩
      rw [h A B hA hB hne, Subgroup.mem_bot] at hy
      exact hx hy
    have ex : ∀ x : G, ∃ M : Subgroup G, MaxCyc M ∧ x ∈ M := by
      intro x
      obtain ⟨M, hM, hle⟩ := exists_max x
      exact ⟨M, hM, hle (Subgroup.mem_zpowers x)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨M, hM⟩ := ex x
      exact ⟨M, hM, fun N hN => uniq x hx N M hN.1 hM.1 hN.2 hM.2⟩
    · intro x y
      constructor
      · rintro ⟨z, hx, hy⟩
        obtain ⟨M, hM, hle⟩ := exists_max z
        exact ⟨M, hM, hle hx, hle hy⟩
      · rintro ⟨M, hM, hx, hy⟩
        obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M).1 hM.1
        exact ⟨c, hc.symm ▸ hx, hc.symm ▸ hy⟩
    · refine ⟨fun x => ⟨x.1, Subgroup.mem_zpowers _, Subgroup.mem_zpowers _⟩,
        fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun h1 h2 => (trans_iff G).2 h _ _ _ h1 h2⟩
    · classical
      have := Fintype.ofFinite G
      have := Fintype.ofFinite (Subgroup G)
      set T := Finset.univ.filter (fun M : Subgroup G => MaxCyc M) with hT
      have hset : {M : Subgroup G | MaxCyc M} = (T : Set (Subgroup G)) := by
        ext M; simp [hT]
      rw [hset, finsum_mem_coe_finset]
      let P : Subgroup G → Finset G := fun M => (Finset.univ.filter (· ∈ M)).erase 1
      have hU : Finset.univ.erase (1 : G) = T.biUnion P := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, P,
          Finset.mem_filter, true_and, hT]
        constructor
        · intro hx
          obtain ⟨M, hM, hm⟩ := ex x
          exact ⟨M, hM, hx, hm⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      have hdis : (T : Set (Subgroup G)).PairwiseDisjoint P := by
        intro A hA B hB hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x ha hb
        simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rw [Finset.mem_coe, hT, Finset.mem_filter] at hA hB
        exact hne (uniq x ha.1 A B hA.2 hB.2 ha.2 hb.2)
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), hU, Finset.card_biUnion hdis]
      refine Finset.sum_congr rfl (fun M _ => ?_)
      simp only [P]
      rw [Finset.card_erase_of_mem (by simp), Nat.card_eq_fintype_card, Fintype.card_subtype]
  · exact ⟨ex19_c24.2, ex19_q8.2.1, ex19_q8.2.2, ex19_s3.2.2⟩
  · exact ⟨ex19_d4.1, ex19_d4.2, ex19_s4⟩
  · intro G _ _ hp A B hA hB hne
    by_contra hbot
    obtain ⟨z, hz, hz1⟩ := (Subgroup.bot_or_exists_ne_one (A ⊓ B)).resolve_left hbot
    have key : ∀ M : Subgroup G, MaxCyc M → z ∈ M → M = Subgroup.zpowers z := by
      intro M hM hzM
      obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M).1 hM.1
      have hc1 : c ≠ 1 := by
        intro h
        rw [h, Subgroup.zpowers_one_eq_bot] at hc
        exact hz1 (Subgroup.mem_bot.1 (hc ▸ hzM))
      have hpr := hp c hc1
      symm
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hzM)
      have h1 : Nat.card M = orderOf c := by rw [← hc, Nat.card_zpowers]
      have h2 : orderOf z ∣ orderOf c := by
        have h3 := orderOf_dvd_natCard (⟨z, hzM⟩ : M)
        rw [Subgroup.orderOf_mk] at h3
        rwa [h1] at h3
      rw [Nat.card_zpowers, h1]
      rcases (Nat.dvd_prime hpr).1 h2 with h | h
      · exact absurd (orderOf_eq_one_iff.1 h) hz1
      · exact h.ge
    exact hne ((key A hA hz.1).trans (key B hB hz.2).symm)
  · intro G _ x y hx hy hxy hnc ht
    have n2 : x ^ 2 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hx] at this
      exact absurd (Nat.le_of_dvd two_pos this) (by omega)
    have n1 : x ≠ 1 := by
      intro h; rw [h, orderOf_one] at hx; omega
    have n3 : y ≠ 1 := by
      intro h; rw [h, orderOf_one] at hy; omega
    have h1 : Com G ⟨x, n1⟩ ⟨x ^ 2, n2⟩ :=
      ⟨x, Subgroup.mem_zpowers _, Subgroup.npow_mem_zpowers _ _⟩
    have h2 : Com G ⟨x ^ 2, n2⟩ ⟨y, n3⟩ :=
      ⟨y, show x ^ 2 ∈ Subgroup.zpowers y by rw [hxy]; exact Subgroup.npow_mem_zpowers _ _, Subgroup.mem_zpowers _⟩
    obtain ⟨c, hxc, hyc⟩ := ht _ _ _ h1 h2
    have hle : Subgroup.closure {x, y} ≤ Subgroup.zpowers c := by
      rw [Subgroup.closure_le]
      rintro w (rfl | hw)
      · exact hxc
      · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hyc
    exact hnc (isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle))

end Arche.Lessons.Sol.L2.B17
