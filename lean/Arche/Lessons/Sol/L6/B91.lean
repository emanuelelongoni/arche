import Arche.Lessons.Sol.L6.B90
import Arche.Lessons.Sol.L6.B24
import Arche.Lessons.Sol.L6.B27

/-!
Repairs of four certificates that a reader rejected. Each theorem states the earlier certified claims
together with what was missing from them.
-/

namespace Arche.Lessons.Sol.L6.B91

open Subgroup DihedralGroup
open scoped commutatorElement Quaternion
open Arche.Lessons.PGroups
open CyclicIndexModels CyclicIndexNormalForm
open Arche.Lessons.Astra.PgroupsOrderPSquared1
open Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1
open Arche.Lessons.Sol.L6.B06

universe u v w

/-- x.grp.pgroups.unique-subgroup-of-order-p.06.solution -/
theorem uniqueSubgroupSix :
    ((
    -- (a)
    ((∀ (G : Type u) [Group G], Nat.card G = 16 →
        (Nat.card {g : G // orderOf g = 2} = 1 ↔
          IsCyclic G ∨ Nonempty (G ≃* QuaternionGroup 4))) ∧
      (Nat.card (Multiplicative (ZMod 16)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 16) // orderOf g = 2} = 1) ∧
      (Nat.card (QuaternionGroup 4) = 16 ∧ Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1) ∧
      ¬ IsCyclic (QuaternionGroup 4)) ∧
    -- (b): orders and involutions
    ((Nat.card (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) // orderOf g = 2} = 3) ∧
      (Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) // orderOf g = 2} = 3) ∧
      (Nat.card (Modular 2 4 (by omega)) = 16 ∧
        Nat.card {g : Modular 2 4 (by omega) // orderOf g = 2} = 3) ∧
      (Nat.card C4C4 = 16 ∧ Nat.card {g : C4C4 // orderOf g = 2} = 3 ∧
        Nat.card {g : C4C4 // orderOf g = 1} = 1 ∧ Nat.card {g : C4C4 // orderOf g = 4} = 12) ∧
      (Nat.card (Multiplicative (ZMod 2) × QuaternionGroup 2) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 2) × QuaternionGroup 2 // orderOf g = 2} = 3)) ∧
    -- (b): no two are isomorphic
    (IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* C4C4) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (C4C4 ≃* Multiplicative (ZMod 2) × QuaternionGroup 2)) ∧
    -- (c)
    (∀ (G : Type v) [Group G], IsPGroup 2 G → Nat.card {g : G // orderOf g = 2} = 3 →
      ∃ V : Subgroup G, V.Normal ∧ (∀ g, g ∈ V ↔ g = 1 ∨ orderOf g = 2) ∧ IsKleinFour V)) ∧
    -- the invariants used to tell the five groups apart
    ((∃ g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), orderOf g = 8) ∧
      (∀ g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), orderOf g ≠ 8) ∧
      (∃ g : Modular 2 4 (by omega), orderOf g = 8) ∧
      (∀ g : C4C4, orderOf g ≠ 8) ∧
      (∀ g : Multiplicative (ZMod 2) × QuaternionGroup 2, orderOf g ≠ 8)) ∧
    ((∀ g : Multiplicative (ZMod 2) × QuaternionGroup 2,
        orderOf g = 4 → g ^ 2 = (1, .a 2)) ∧
      Nat.card (Set.range fun g : Multiplicative (ZMod 2) × QuaternionGroup 2 => g ^ 2) = 2 ∧
      (∀ (u : Multiplicative (ZMod 2)) (q : QuaternionGroup 2),
        (u, q) ^ 2 = 1 ↔ q = 1 ∨ q = .a 2)) ∧
    (let a : C4C4 := SemidirectProduct.inl (.ofAdd 1)
     let b : C4C4 := SemidirectProduct.inr (.ofAdd 1)
     orderOf a = 4 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧ zpowers a ⊓ zpowers b = ⊥ ∧
       (1 : C4C4) ≠ a ^ 2 ∧ (1 : C4C4) ≠ b ^ 2 ∧ a ^ 2 ≠ b ^ 2)) ∧
    -- which of the five are abelian
    (∀ x y : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), x * y = y * x) ∧
    (∀ x y : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), x * y = y * x) ∧
    (¬ ∀ x y : Modular 2 4 (show 3 ≤ 4 by omega), x * y = y * x) ∧
    (¬ ∀ x y : C4C4, x * y = y * x) ∧
    (¬ ∀ x y : Multiplicative (ZMod 2) × QuaternionGroup 2, x * y = y * x) := by
  refine ⟨Arche.Lessons.Sol.L6.B90.unique_subgroup_06.{u, v}, fun x y => mul_comm x y,
    fun x y => mul_comm x y, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    have e : x ^ (5 : ℤ) = x := by
      have a := hy.act
      rw [h y x, mul_inv_cancel_right] at a
      norm_num at a ⊢
      exact a.symm
    have four : x ^ 4 = 1 := by
      have e' : x ^ 5 = x := by exact_mod_cast e
      rw [pow_succ] at e'
      exact mul_right_cancel (e'.trans (one_mul x).symm)
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one four)
    rw [hy.order] at this
    norm_num at this
  · decide +kernel
  · decide +kernel

/-- x.grp.nilpotent.frattini-subgroup.02.solution -/
theorem dihedralMaximalSets :
    (    let A : Subgroup (DihedralGroup 6) := closure {r 1}
      let B : Subgroup (DihedralGroup 6) := closure {r 2, sr 0}
      let C : Subgroup (DihedralGroup 6) := closure {r 2, sr (-1)}
      let D : Subgroup (DihedralGroup 6) := closure {r 3, sr 0}
      let E : Subgroup (DihedralGroup 6) := closure {r 3, sr (-1)}
      let F : Subgroup (DihedralGroup 6) := closure {r 3, sr (-2)}
      let P : Subgroup (DihedralGroup 9) := closure {r 1}
      let Q : Subgroup (DihedralGroup 9) := closure {r 3, sr 0}
      let R : Subgroup (DihedralGroup 9) := closure {r 3, sr (-1)}
      let S : Subgroup (DihedralGroup 9) := closure {r 3, sr (-2)}
      ((∀ H, IsCoatom H ↔ H ∈ [A, B, C, D, E, F]) ∧ [A, B, C, D, E, F].Nodup ∧
        [A, B, C, D, E, F].map (fun M : Subgroup (DihedralGroup 6) => Nat.card M) = [6, 6, 6, 4, 4, 4] ∧
        A ⊓ B ⊓ C ⊓ D ⊓ E ⊓ F = ⊥ ∧ frattini (DihedralGroup 6) = ⊥) ∧
      (∀ x : DihedralGroup 6, x ≠ 1 →
        ∃ X : Set (DihedralGroup 6), closure (insert x X) = ⊤ ∧ closure X ≠ ⊤) ∧
      ((∀ H, IsCoatom H ↔ H ∈ [P, Q, R, S]) ∧ [P, Q, R, S].Nodup ∧
        [P, Q, R, S].map (fun M : Subgroup (DihedralGroup 9) => Nat.card M) = [9, 6, 6, 6] ∧
        P ⊓ Q ⊓ R ⊓ S = closure {r 3} ∧ frattini (DihedralGroup 9) = closure {r 3}) ∧
      ∀ X : Set (DihedralGroup 9), closure (insert (r 3) X) = ⊤ → closure X = ⊤) ∧
    -- the named sets of part (a)
    (closure ({r 2, sr 0} : Set (DihedralGroup 6)) ≠ ⊤ ∧
      Nat.card (closure ({r 2, sr 0} : Set (DihedralGroup 6))) = 6 ∧
      ∀ x ∈ [(r 1 : DihedralGroup 6), r 5, r 3], closure (insert x {r 2, sr 0}) = ⊤) ∧
    (closure ({r 3, sr 0} : Set (DihedralGroup 6)) ≠ ⊤ ∧
      ∀ x ∈ [(r 2 : DihedralGroup 6), r 4], closure (insert x {r 3, sr 0}) = ⊤) ∧
    (closure ({r 1} : Set (DihedralGroup 6)) ≠ ⊤ ∧
      ∀ i : ZMod 6, closure (insert (sr i : DihedralGroup 6) {r 1}) = ⊤) := by
  have old := Arche.Lessons.Sol.L6.B24.dihedralMaximal
  refine ⟨old, ?_⟩
  have gen : ∀ H : Subgroup (DihedralGroup 6), r 1 ∈ H → sr 0 ∈ H → H = ⊤ := by
    intro H h1 h0
    have hr : ∀ i : ZMod 6, (r i : DihedralGroup 6) ∈ H := by
      intro i
      have : (r 1 : DihedralGroup 6) ^ i.val = r i := by
        rw [r_one_pow, ZMod.natCast_zmod_val]
      exact this ▸ pow_mem h1 _
    rw [eq_top_iff]
    intro g _
    cases g with
    | r i => exact hr i
    | sr i =>
      have : (sr 0 : DihedralGroup 6) * r i = sr i := by rw [sr_mul_r, zero_add]
      exact this ▸ mul_mem h0 (hr i)
  obtain ⟨⟨co, -, cards, -, -⟩, -⟩ := old
  have coB := (co (closure {r 2, sr 0})).mpr (by simp)
  have coD := (co (closure {r 3, sr 0})).mpr (by simp)
  have coA := (co (closure {r 1})).mpr (by simp)
  simp only [List.map_cons, List.cons.injEq] at cards
  have base : ∀ (x : DihedralGroup 6) (S : Set (DihedralGroup 6)) (a b : DihedralGroup 6),
      a ∈ closure (insert x S) → b ∈ closure (insert x S) → a = r 1 → b = sr 0 →
      closure (insert x S) = ⊤ := by
    rintro x S a b ha hb rfl rfl
    exact gen _ ha hb
  refine ⟨⟨coB.1, cards.2.1, ?_⟩, ⟨coD.1, ?_⟩, coA.1, ?_⟩
  · intro x hx
    have mx : x ∈ closure (insert x {r 2, sr 0}) := subset_closure (Set.mem_insert _ _)
    have m2 : (r 2 : DihedralGroup 6) ∈ closure (insert x {r 2, sr 0}) :=
      subset_closure (by simp)
    have m0 : (sr 0 : DihedralGroup 6) ∈ closure (insert x {r 2, sr 0}) :=
      subset_closure (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact base _ _ _ _ mx m0 rfl rfl
    · exact base _ _ _ _ (inv_mem mx) m0 (by decide) rfl
    · exact base _ _ _ _ (mul_mem mx (inv_mem m2)) m0 (by decide) rfl
  · intro x hx
    have mx : x ∈ closure (insert x {r 3, sr 0}) := subset_closure (Set.mem_insert _ _)
    have m3 : (r 3 : DihedralGroup 6) ∈ closure (insert x {r 3, sr 0}) :=
      subset_closure (by simp)
    have m0 : (sr 0 : DihedralGroup 6) ∈ closure (insert x {r 3, sr 0}) :=
      subset_closure (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact base _ _ _ _ (mul_mem m3 (inv_mem mx)) m0 (by decide) rfl
    · exact base _ _ _ _ (mul_mem mx (inv_mem m3)) m0 (by decide) rfl
  · intro i
    have mx : (sr i : DihedralGroup 6) ∈ closure (insert (sr i) {r 1}) :=
      subset_closure (Set.mem_insert _ _)
    have m1 : (r 1 : DihedralGroup 6) ∈ closure (insert (sr i) {r 1}) :=
      subset_closure (by simp)
    have e : (sr i : DihedralGroup 6) * (r 1) ^ ((-i).val) = sr 0 := by
      rw [r_one_pow, ZMod.natCast_zmod_val, sr_mul_r, add_neg_cancel]
    exact base _ _ _ _ m1 (e ▸ mul_mem mx (pow_mem m1 _)) rfl rfl

/-- x.grp.nilpotent.nilpotent-groups.09.solution -/
theorem flawedStep :
    -- the conclusion is false, and step (4) fails for every series of `N`
    (∃ N : Subgroup (DihedralGroup 3), ∃ _ : N.Normal,
      Nat.card N = 3 ∧ Group.IsNilpotent N ∧ Group.IsNilpotent (DihedralGroup 3 ⧸ N) ∧
      ¬ Group.IsNilpotent (DihedralGroup 3) ∧ ⁅N, (⊤ : Subgroup (DihedralGroup 3))⁆ = N ∧
      (∀ H ≤ N, H = ⊥ ∨ H = N) ∧
      ∀ (a : ℕ) (s : ℕ → Subgroup (DihedralGroup 3)), s 0 = ⊥ → s a = N →
        ¬ ∀ i < a, ⁅s (i + 1), (⊤ : Subgroup (DihedralGroup 3))⁆ ≤ s i) ∧
    -- `S₃` is the dihedral group of order 6
    Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) ∧
    -- step (3)
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (b : ℕ) (t : ℕ → Subgroup (G ⧸ N)),
      (∀ j < b, ⁅t (j + 1), (⊤ : Subgroup (G ⧸ N))⁆ ≤ t j) →
      ∀ j < b, ⁅(t (j + 1)).comap (QuotientGroup.mk' N), (⊤ : Subgroup G)⁆ ≤
        (t j).comap (QuotientGroup.mk' N)) ∧
    -- the argument is right when `N` has a chain central in `G`
    (∀ (G : Type v) [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)]
      (a : ℕ) (s : ℕ → Subgroup G), s 0 = ⊥ → s a = N →
      (∀ i < a, ⁅s (i + 1), (⊤ : Subgroup G)⁆ ≤ s i) → Group.IsNilpotent G) ∧
    (∀ (G : Type w) [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)],
      N ≤ center G → ⁅N, (⊤ : Subgroup G)⁆ ≤ ⊥ ∧ Group.IsNilpotent G) ∧
    -- for instance when `N ≤ Z_i(G)`
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)] (i : ℕ),
      N ≤ Subgroup.upperCentralSeries G i →
      (∃ s : ℕ → Subgroup G, s 0 = ⊥ ∧ s i = N ∧ ∀ k < i, ⁅s (k + 1), (⊤ : Subgroup G)⁆ ≤ s k) ∧
      Group.IsNilpotent G) ∧
    -- the terms of a central series of `N` need not be normal in `G`
    (∃ N : Subgroup (DihedralGroup 4), ∃ _ : N.Normal, ∃ s : ℕ → Subgroup (DihedralGroup 4),
      s 0 = ⊥ ∧ s 2 = N ∧ (∀ i < 2, s i ≤ s (i + 1) ∧ ⁅s (i + 1), N⁆ ≤ s i) ∧ ¬ (s 1).Normal) := by
  obtain ⟨⟨N, hN, card, nil, qnil, nn, comm, series⟩, step3, chain, central⟩ :=
    Arche.Lessons.Sol.L6.B27.flawed_step.{u, v, w}
  refine ⟨⟨N, hN, card, nil, qnil, nn, comm, ?_, series⟩, ?_, step3, chain, ?_, ?_, ?_⟩
  · intro H hH
    have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have d := Subgroup.card_dvd_of_le hH
    rw [card] at d
    rcases (Nat.dvd_prime Nat.prime_three).1 d with h | h
    · exact Or.inl (Subgroup.card_eq_one.1 h)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hH (by rw [card, h]))
  · let f : DihedralGroup 3 → Equiv.Perm (Fin 3) := fun g => match g with
      | .r i => (finRotate 3) ^ i.val
      | .sr i => Equiv.swap 1 2 * (finRotate 3) ^ i.val
    have hm : ∀ a b, f (a * b) = f a * f b := by decide
    have hb : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨by decide, by decide⟩
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hm) hb⟩
  · intro G _ N _ _ h
    refine ⟨?_, central G N h⟩
    rw [commutator_le]
    intro x hx g _
    rw [mem_bot, commutatorElement_eq_one_iff_commute]
    exact (mem_center_iff.1 (h hx) g).symm
  · intro G _ N _ _ i h
    have h0 : N ⊓ Subgroup.upperCentralSeries G 0 = ⊥ := by
      rw [Subgroup.upperCentralSeries_zero, inf_bot_eq]
    have step : ∀ k < i, ⁅N ⊓ Subgroup.upperCentralSeries G (k + 1), (⊤ : Subgroup G)⁆ ≤
        N ⊓ Subgroup.upperCentralSeries G k := by
      intro k _
      refine le_inf ((commutator_mono inf_le_left le_rfl).trans (commutator_le_left _ _)) ?_
      rw [commutator_le]
      intro x hx g _
      exact Subgroup.mem_upperCentralSeries_succ_iff.1 hx.2 g
    exact ⟨⟨fun k => N ⊓ Subgroup.upperCentralSeries G k, h0, inf_eq_left.2 h, step⟩,
      Arche.Lessons.Sol.L6.B27.five N i (fun k => N ⊓ Subgroup.upperCentralSeries G k) h0
        (inf_eq_left.2 h) step⟩
  · let N : Subgroup (DihedralGroup 4) :=
      { carrier := {g | g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
              (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) →
              (a * b = 1 ∨ a * b = r 2 ∨ a * b = sr 0 ∨ a * b = sr 2) := by decide
          exact fun {a b} ha hb => this a b ha hb
        inv_mem' := by
          have : ∀ a : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
              (a⁻¹ = 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2) := by decide
          exact fun {a} ha => this a ha }
    have hN : N.Normal := ⟨by
      have : ∀ a g : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
          (g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = r 2 ∨ g * a * g⁻¹ = sr 0 ∨ g * a * g⁻¹ = sr 2) := by
        decide
      exact fun a ha g => this a g ha⟩
    let M : Subgroup (DihedralGroup 4) := zpowers (sr 0)
    have mem : ∀ x, x ∈ M → x = 1 ∨ x = sr 0 := by
      intro x hx
      let K : Subgroup (DihedralGroup 4) :=
        { carrier := {g | g = 1 ∨ g = sr 0}
          one_mem' := Or.inl rfl
          mul_mem' := by
            have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = sr 0) → (b = 1 ∨ b = sr 0) →
                (a * b = 1 ∨ a * b = sr 0) := by decide
            exact fun {a b} ha hb => this a b ha hb
          inv_mem' := by
            have : ∀ a : DihedralGroup 4, (a = 1 ∨ a = sr 0) → (a⁻¹ = 1 ∨ a⁻¹ = sr 0) := by decide
            exact fun {a} ha => this a ha }
      have : M ≤ K := zpowers_le.2 (Or.inr rfl)
      exact this hx
    have MN : M ≤ N := zpowers_le.2 (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨N, hN, fun i => if i = 0 then ⊥ else if i = 1 then M else N, rfl, rfl, ?_, ?_⟩
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · refine ⟨bot_le, ?_⟩
        change ⁅M, N⁆ ≤ ⊥
        rw [commutator_le]
        intro x hx g hg
        have : ∀ x g : DihedralGroup 4, (x = 1 ∨ x = sr 0) →
            (g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2) → ⁅x, g⁆ = 1 := by decide
        exact mem_bot.2 (this x g (mem x hx) hg)
      · refine ⟨MN, ?_⟩
        change ⁅N, N⁆ ≤ M
        rw [commutator_le]
        intro x hx g hg
        have : ∀ x g : DihedralGroup 4, (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
            (g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2) → ⁅x, g⁆ = 1 := by decide
        rw [this x g hx hg]
        exact one_mem _
    · change ¬ M.Normal
      intro h
      have := mem _ (h.conj_mem (sr 0) (mem_zpowers _) (r 1))
      revert this
      decide

/-- x.grp.nilpotent.nilpotent-groups.10.solution -/
theorem missingStep :
    (∀ (G : Type*) [Group G] (N : Subgroup G) (s : ℕ → Subgroup G), s 1 = N →
      (∀ k, 1 ≤ k → s (k + 1) = ⁅s k, (⊤ : Subgroup G)⁆) →
      ∀ k, 1 ≤ k → s k ≤ (⊤ : Subgroup G).lowerCentralSeries (k - 1)) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (N : Subgroup G), N ≠ ⊥ →
      ⁅N, (⊤ : Subgroup G)⁆ ≠ N) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] [Nontrivial G],
      commutator G ≠ ⊤ ∧ Nontrivial (Group.Abelianization G)) ∧
    -- the last line of the proof: `γ_{c+1} = 1`
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G],
      (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass G) = ⊥) := by
  refine ⟨fun G _ N s h1 hs k hk => ?_,
    fun G _ _ N hN => Arche.Lessons.Sol.L6.B27.commutator_ne_self G N hN, fun G _ _ _ => ?_,
    fun G _ _ => Subgroup.lowerCentralSeries_nilpotencyClass⟩
  · induction k, hk using Nat.le_induction with
    | base => exact le_top
    | succ k hk ih =>
      rw [hs k hk, show k + 1 - 1 = (k - 1) + 1 by omega]
      exact commutator_mono ih le_rfl
  · have h : commutator G ≠ ⊤ := by
      have := Arche.Lessons.Sol.L6.B27.commutator_ne_self G ⊤ top_ne_bot
      rwa [← _root_.commutator_def] at this
    exact ⟨h, QuotientGroup.nontrivial_iff.2 h⟩

end Arche.Lessons.Sol.L6.B91
