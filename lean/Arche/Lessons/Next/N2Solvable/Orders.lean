import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Orders that allow only solvable groups

The theorem grp.layers.orders. The reduction to simple groups that the proof cites is proved here by
induction on the order. The example is `120`.
-/

namespace Arche.Lessons.Next.N2Solvable.Orders
open Subgroup Equiv
open Arche.Lessons.Catalogue.Sylow.SimpleInAlternating

universe u

/-- A simple group that is not abelian is not solvable. -/
lemma simple_not_solvable {S : Type u} [Group S] [IsSimpleGroup S] (h : ∃ a b : S, a * b ≠ b * a) :
    ¬ Group.IsSolvable S := by
  intro s
  obtain ⟨a, b, ab⟩ := h
  exact ab (IsSimpleGroup.comm_iff_isSolvable.2 s a b)

/-- Step 1. The group `S × C_{n/|S|}` has `n` elements and is not solvable. -/
theorem fill_up {n : ℕ} {S : Type u} [Group S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) (d : Nat.card S ∣ n) :
    Nat.card (S × Multiplicative (ZMod (n / Nat.card S))) = n ∧
      ¬ Group.IsSolvable (S × Multiplicative (ZMod (n / Nat.card S))) := by
  constructor
  · rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.mul_div_cancel' d]
  · intro s
    -- the subgroup isomorphic to `S`
    exact simple_not_solvable h (Group.isSolvable_of_isSolvable_injective
      (f := MonoidHom.inl S (Multiplicative (ZMod (n / Nat.card S)))) fun _ _ e => congrArg Prod.fst e)

/-- The cited reduction: if `D` contains the divisors of its members and no non-abelian simple
group has its order in `D`, all groups with an order in `D` are solvable. -/
theorem reduction (D : Set ℕ) (h0 : 0 ∉ D) (hD : ∀ m ∈ D, ∀ d, d ∣ m → d ∈ D)
    (simple : ∀ (S : Type u) [Group S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      Nat.card S ∉ D) (m : ℕ) :
    ∀ (G : Type u) [Group G], Nat.card G = m → m ∈ D → Group.IsSolvable G := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ hG hm
    have pos : 0 < m := Nat.pos_of_ne_zero fun e => h0 (e ▸ hm)
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    rcases subsingleton_or_nontrivial G with t | t
    · infer_instance
    by_cases s : IsSimpleGroup G
    · refine Group.isSolvable_of_comm fun a b => ?_
      by_contra ab
      exact simple G s ⟨a, b, ab⟩ (hG ▸ hm)
    · obtain ⟨N, nN, bot, top⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! c
        exact s ⟨fun N nN => or_iff_not_imp_left.2 (c N nN)⟩
      have prod : N.index * Nat.card N = m := by rw [N.index_mul_card, hG]
      have big : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.2 bot
      have ind : N.index ≠ 1 := fun e => top (index_eq_one.1 e)
      have ind0 : N.index ≠ 0 := N.index_ne_zero_of_finite
      have sN : Group.IsSolvable N :=
        ih (Nat.card N) (by nlinarith [show 2 ≤ N.index by omega]) N rfl
          (hD m hm _ ⟨N.index, by rw [mul_comm, prod]⟩)
      have sQ : Group.IsSolvable (G ⧸ N) :=
        ih N.index (by nlinarith [show 1 ≤ N.index by omega]) (G ⧸ N) rfl
          (hD m hm _ ⟨Nat.card N, prod.symm⟩)
      exact Group.isSolvable_of_subgroup_quotient N

/-- Steps 1 and 2. The equivalence. -/
theorem equivalence {n : ℕ} (hn : 1 ≤ n) :
    (∀ (G : Type u) [Group G], Nat.card G = n → Group.IsSolvable G) ↔
      ∀ (S : Type u) [Group S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
        ¬ Nat.card S ∣ n := by
  constructor
  · intro h S _ s ab d
    obtain ⟨c, ns⟩ := fill_up ab d
    exact ns (h _ c)
  · intro h G _ hG
    exact reduction {d | d ∣ n} (fun z => by have := Nat.eq_zero_of_zero_dvd z; omega)
      (fun m hm d hd => hd.trans hm) h n G hG dvd_rfl

/-- Step 3. `A₅` is simple with `60` elements and not abelian, and `S₅` has `120`. -/
lemma five_letters : IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧
    (∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a) ∧ Nat.card (Perm (Fin 5)) = 120 := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_, ?_, ?_⟩
  · rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  · exact ⟨⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩,
      ⟨swap 1 2 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩,
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  · rw [Nat.card_perm, Nat.card_fin]; rfl

/-- Step 3. `S₅` contains `A₅` and is not solvable. -/
lemma s5_not_solvable : ¬ Group.IsSolvable (Perm (Fin 5)) := by
  intro s
  have := five_letters.1
  exact simple_not_solvable five_letters.2.2.1 inferInstance

/-- A simple group of order `120` is not abelian, since `120` is not a prime. -/
lemma nonabelian {G : Type u} [Group G] [IsSimpleGroup G] (hG : Nat.card G = 120) :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra! h
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
  have p : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [hG] at p
  exact absurd p (by norm_num)

/-- Step 3. Sylow's theorem gives six subgroups with five elements. -/
lemma six {G : Type u} [Group G] [IsSimpleGroup G] (hG : Nat.card G = 120) :
    Nat.card (Sylow 5 G) = 6 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have more := several (nonabelian hG) 5 (by rw [hG]; decide)
  have mod : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
  have P : Sylow 5 G := default
  have d : Nat.card (Sylow 5 G) ∣ 5 * 24 :=
    (P.card_dvd_index.trans (P : Subgroup G).index_dvd_card).trans (by rw [hG])
  have cop : Nat.Coprime (Nat.card (Sylow 5 G)) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (by omega)).symm
  have d24 : Nat.card (Sylow 5 G) ∣ 24 := cop.dvd_of_dvd_mul_left d
  have le := Nat.le_of_dvd (by norm_num) d24
  interval_cases Nat.card (Sylow 5 G) <;> omega

/-- Step 3. There is no simple group with `120` elements. -/
theorem no_simple_120 (G : Type u) [Group G] [IsSimpleGroup G] : Nat.card G ≠ 120 := by
  intro hG
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- `G` is isomorphic to a subgroup `K` of `A₆`, by its action on the six subgroups
  have act := (signOfTheAction (nonabelian hG)).2.1 5 (by decide) (by rw [six hG]; decide)
  rw [six hG] at act
  obtain ⟨φ, hφ, -⟩ := act.2.2.1 act.2.1.some
  have cK : Nat.card φ.range = 120 := by
    rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv).symm
  have cA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  -- the index is `3`
  have iK : φ.range.index = 3 := by
    have := φ.range.index_mul_card
    rw [cK, cA] at this
    omega
  -- `A₆` is simple and acts on the three cosets, so it would embed in `S₃`
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have inj := faithful (moves_cosets φ.range (by omega))
  have : Finite (alternatingGroup (Fin 6) ⧸ φ.range) :=
    Nat.finite_of_card_ne_zero (by change φ.range.index ≠ 0; omega)
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_perm, show Nat.card (alternatingGroup (Fin 6) ⧸ φ.range) = 3 from iK, cA] at le
  exact absurd le (by decide)

/-- Atom: `grp.layers.orders.proof`. The two conditions on `n ≥ 1` are equivalent; the group `S₅` has
`120` elements and is not solvable, and no simple group has `120` elements. -/
theorem orders :
    (∀ n : ℕ, 1 ≤ n → ((∀ (G : Type u) [Group G], Nat.card G = n → Group.IsSolvable G) ↔
      ∀ (S : Type u) [Group S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
        ¬ Nat.card S ∣ n)) ∧
    (Nat.card (Perm (Fin 5)) = 120 ∧ ¬ Group.IsSolvable (Perm (Fin 5))) ∧
    ∀ (G : Type u) [Group G], IsSimpleGroup G → Nat.card G ≠ 120 :=
  ⟨fun _ hn => equivalence hn, ⟨five_letters.2.2.2, s5_not_solvable⟩,
    fun G _ _ => no_simple_120 G⟩

end Arche.Lessons.Next.N2Solvable.Orders
