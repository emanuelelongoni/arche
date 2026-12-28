import Mathlib

/-!
Worked solutions of exercises on the quaternion group `Q₈ = QuaternionGroup 2`.
Here `A = a 1`, `B = xa 0`, `C = A * B`, and `-I = a 2`.
-/

namespace Arche.Lessons.Sol.L8.B26

open QuaternionGroup

local notation "Q" => QuaternionGroup 2

/-! ### Exercise 05 -/

theorem center_Q (g : Q) : g ∈ Subgroup.center Q ↔ g = 1 ∨ g = a 2 := by
  rw [Subgroup.mem_center_iff]; revert g; decide

theorem center_D (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2 := by
  rw [Subgroup.mem_center_iff]; revert g; decide

theorem card_two {G : Type*} [Group G] (N : Subgroup G) (z : G) (hz : z ≠ 1)
    (h : ∀ g, g ∈ N ↔ g = 1 ∨ g = z) : Nat.card N = 2 := by
  have e : (N : Set G) = {1, z} := by ext g; simp [h]
  show Nat.card (N : Set G) = 2
  rw [Nat.card_coe_set_eq, e, Set.ncard_pair hz.symm]

theorem klein {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (N : Subgroup G) [N.Normal] (h8 : Nat.card G = 8) (h2 : Nat.card N = 2)
    (hne : ∀ g : G ⧸ N, g * g = 1) : IsKleinFour (G ⧸ N) := by
  have hc : Nat.card (G ⧸ N) = 4 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [h8, h2] at this; omega
  have : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨hc, ?_⟩
  have hd : Monoid.exponent (G ⧸ N) ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by rw [pow_two]; exact hne g
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
  · rw [Monoid.exp_eq_one_iff] at h
    exact absurd h (not_subsingleton _)
  · exact h

theorem klein' {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (h8 : Nat.card G = 8) (h2 : Nat.card N = 2)
    (hsq : ∀ g : G, g * g ∈ N) : IsKleinFour (G ⧸ N) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine klein N h8 h2 fun g => ?_
  induction g using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact hsq g

theorem sq_V (g : Multiplicative (ZMod 2 × ZMod 2)) : g ^ 2 = 1 := by
  revert g; decide

theorem two_C4 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
  rw [orderOf_eq_prime_iff]; exact ⟨by decide, by decide⟩

theorem two_V : orderOf (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) = 2 := by
  rw [orderOf_eq_prime_iff]; exact ⟨by decide, by decide⟩

/-- x.grp.zoo.quaternion-group.05.solution -/
theorem sol05 :
    (¬ Nonempty (Q ≃* DihedralGroup 4)) ∧
    Nat.card {g : Q // orderOf g = 2} = 1 ∧
    Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 ∧
    (∀ g : Q, g ∈ Subgroup.center Q ↔ g = 1 ∨ g = a 2) ∧
    (∀ g : DihedralGroup 4, g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2) ∧
    Nat.card (Subgroup.center Q) = 2 ∧ Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
    IsCyclic (Subgroup.center Q) ∧ IsCyclic (Subgroup.center (DihedralGroup 4)) ∧
    Nonempty (Subgroup.center Q ≃* Subgroup.center (DihedralGroup 4)) ∧
    (∀ g : DihedralGroup 4, g * g = 1 ∨ g * g = .r 2) ∧
    IsKleinFour (Q ⧸ Subgroup.center Q) ∧
    IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∧
    Nonempty (Q ⧸ Subgroup.center Q ≃*
      DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∧
    (∀ (N : Subgroup (Multiplicative (ZMod 4)))
       (M : Subgroup (Multiplicative (ZMod 2 × ZMod 2))),
       Nat.card N = 2 → Nat.card M = 2 →
       N ≤ Subgroup.center _ ∧ M ≤ Subgroup.center _ ∧
       Nonempty (N ≃* M) ∧
       Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 ∧
       Nat.card (Multiplicative (ZMod 2 × ZMod 2) ⧸ M) = 2 ∧
       Nonempty (Multiplicative (ZMod 4) ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2) ⧸ M)) ∧
    (∃ N : Subgroup (Multiplicative (ZMod 4)), Nat.card N = 2) ∧
    (∃ M : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card M = 2) ∧
    (∃ g : Multiplicative (ZMod 4), orderOf g = 4) ∧
    (∀ g : Multiplicative (ZMod 2 × ZMod 2), orderOf g ≠ 4) ∧
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
    (∀ H : Subgroup (Multiplicative (ZMod 4)), H ≤ Subgroup.center _) ∧
    (∀ H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), H ≤ Subgroup.center _) ∧
    (∃ x y : Q, x * y ≠ y * x) ∧ (∃ x y : DihedralGroup 4, x * y ≠ y * x) := by
  have ord : ∀ {G : Type} [Group G] (g : G), orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := by
    intro G _ g; rw [orderOf_eq_prime_iff, pow_two]
  have o1 : Nat.card {g : Q // orderOf g = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : Q => ord g)),
      Nat.card_eq_fintype_card]
    decide
  have o2 : Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : DihedralGroup 4 => ord g)),
      Nat.card_eq_fintype_card]
    decide
  have niso : ¬ Nonempty (Q ≃* DihedralGroup 4) := by
    rintro ⟨e⟩
    have := Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun g => orderOf g = 2)
      (q := fun g => orderOf g = 2) (fun g => by
        show _ ↔ orderOf (e g) = 2
        rw [MulEquiv.orderOf_eq]))
    omega
  have c1 : Nat.card (Subgroup.center Q) = 2 := card_two _ (a 2) (by decide) center_Q
  have c2 : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 :=
    card_two _ (.r 2) (by decide) center_D
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sqD : ∀ g : DihedralGroup 4, g * g = 1 ∨ g * g = .r 2 := by decide
  have sqQ : ∀ g : Q, g * g = 1 ∨ g * g = a 2 := by decide
  have k1 : IsKleinFour (Q ⧸ Subgroup.center Q) :=
    klein' _ (by rw [Nat.card_eq_fintype_card]; decide) c1
      (fun g => (center_Q _).2 (sqQ g))
  have k2 : IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) :=
    klein' _ (by rw [DihedralGroup.nat_card]) c2 (fun g => (center_D _).2 (sqD g))
  have o4 : ∃ g : Multiplicative (ZMod 4), orderOf g = 4 :=
    ⟨Multiplicative.ofAdd 1, by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩
  have no4 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), orderOf g ≠ 4 := by
    intro g h
    have := orderOf_dvd_of_pow_eq_one (sq_V g)
    rw [h] at this; omega
  refine ⟨niso, o1, o2, center_Q, center_D, c1, c2, isCyclic_of_prime_card c1,
    isCyclic_of_prime_card c2, ⟨mulEquivOfPrimeCardEq c1 c2⟩, sqD, k1, k2,
    IsKleinFour.nonempty_mulEquiv, ?_, ?_, ?_, o4, no4, ?_⟩
  · intro N M hN hM
    have q1 : Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have h4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [h4, hN] at this; omega
    have q2 : Nat.card (Multiplicative (ZMod 2 × ZMod 2) ⧸ M) = 2 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      have h4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [h4, hM] at this; omega
    exact ⟨fun x _ => Subgroup.mem_center_iff.2 fun y => mul_comm y x,
      fun x _ => Subgroup.mem_center_iff.2 fun y => mul_comm y x,
      ⟨mulEquivOfPrimeCardEq hN hM⟩, q1, q2, ⟨mulEquivOfPrimeCardEq q1 q2⟩⟩
  · refine ⟨Subgroup.zpowers (Multiplicative.ofAdd 2), ?_⟩
    rw [Nat.card_zpowers, two_C4]
  · refine ⟨Subgroup.zpowers (Multiplicative.ofAdd (1, 0)), ?_⟩
    rw [Nat.card_zpowers, two_V]
  · refine ⟨?_, fun H x _ => Subgroup.mem_center_iff.2 fun y => mul_comm y x,
      fun H x _ => Subgroup.mem_center_iff.2 fun y => mul_comm y x,
      ⟨a 1, xa 0, by decide⟩, ⟨.r 1, .sr 0, by decide⟩⟩
    rintro ⟨e⟩
    obtain ⟨g, hg⟩ := o4
    exact no4 (e g) (by rw [MulEquiv.orderOf_eq, hg])

/-! ### Exercise 07 -/

/-- x.grp.zoo.quaternion-group.07.solution -/
theorem sol07 (x y : Q) (hx : orderOf x = 4) (_hy : orderOf y = 4)
    (hyx : y ∉ Subgroup.zpowers x) :
    Nat.card (Subgroup.zpowers x) = 4 ∧
    5 ≤ Nat.card (Subgroup.closure {x, y}) ∧
    Nat.card (Subgroup.closure {x, y}) ∣ 8 ∧
    Nat.card (Subgroup.closure {x, y}) = 8 ∧
    Subgroup.closure {x, y} = ⊤ := by
  have h8 : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have c4 : Nat.card (Subgroup.zpowers x) = 4 := by rw [Nat.card_zpowers, hx]
  have hle : Subgroup.zpowers x ≤ Subgroup.closure {x, y} :=
    Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp))
  have hym : y ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
  have hlt : Subgroup.zpowers x < Subgroup.closure {x, y} :=
    lt_of_le_of_ne hle (fun h => hyx (h ▸ hym))
  have h5 : 5 ≤ Nat.card (Subgroup.closure {x, y}) := by
    have := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 hlt) (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    have e1 : Nat.card ((Subgroup.zpowers x : Set Q)) = 4 := c4
    change _ < Nat.card (Subgroup.closure {x, y}) at this
    omega
  have hd : Nat.card (Subgroup.closure {x, y}) ∣ 8 := h8 ▸ Subgroup.card_subgroup_dvd_card _
  have he : Nat.card (Subgroup.closure {x, y}) = 8 := by
    have := Nat.le_of_dvd (by norm_num) hd
    obtain ⟨k, hk⟩ := hd
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  exact ⟨c4, h5, hd, he, Subgroup.eq_top_of_card_eq _ (he.trans h8.symm)⟩

/-! ### Exercises 08 and 12: faithful actions -/

theorem neg_one_mem (K : Subgroup Q) (hK : K ≠ ⊥) : (a 2 : Q) ∈ K := by
  have h : ∀ g : Q, g ≠ 1 → g = a 2 ∨ g * g = a 2 := by decide
  obtain ⟨⟨g, hg⟩, hne⟩ := K.ne_bot_iff_exists_ne_one.1 hK
  have hg1 : g ≠ 1 := fun e => hne (Subtype.ext e)
  rcases h _ hg1 with e | e
  · exact e ▸ hg
  · exact e ▸ K.mul_mem hg hg

theorem faithful_lines (X : Type*) [MulAction Q X] [FaithfulSMul Q X] :
    ((∀ x : X, MulAction.stabilizer Q x ≠ ⊥) → ∀ x : X, (a 2 : Q) ∈ MulAction.stabilizer Q x) ∧
    ((∀ x : X, MulAction.stabilizer Q x ≠ ⊥) → False) ∧
    (∃ x : X, MulAction.stabilizer Q x = ⊥ ∧ Nat.card (MulAction.orbit Q x) = 8) ∧
    (Finite X → 8 ≤ Nat.card X) := by
  have lineA : (∀ x : X, MulAction.stabilizer Q x ≠ ⊥) →
      ∀ x : X, (a 2 : Q) ∈ MulAction.stabilizer Q x := fun h x => neg_one_mem _ (h x)
  have lineD : (∀ x : X, MulAction.stabilizer Q x ≠ ⊥) → False := by
    intro h
    have h1 : (a 2 : Q) = 1 :=
      FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by
        rw [one_smul]; exact MulAction.mem_stabilizer_iff.1 (lineA h x)
    exact absurd h1 (by decide)
  have lineB : ∃ x : X, MulAction.stabilizer Q x = ⊥ ∧ Nat.card (MulAction.orbit Q x) = 8 := by
    obtain ⟨x, hx⟩ := not_forall.1 lineD
    have hx' : MulAction.stabilizer Q x = ⊥ := not_not.1 hx
    refine ⟨x, hx', ?_⟩
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Q x), hx',
      ← Subgroup.index_eq_card, Subgroup.index_bot, Nat.card_eq_fintype_card]
    decide
  refine ⟨lineA, lineD, lineB, fun _ => ?_⟩
  obtain ⟨x, _, hx⟩ := lineB
  rw [← hx]
  exact Finite.card_subtype_le _

theorem not_in_S7 (f : Q →* Equiv.Perm (Fin 7)) : ¬ Function.Injective f := by
  intro hf
  let _ : MulAction Q (Fin 7) := MulAction.compHom _ f
  have : FaithfulSMul Q (Fin 7) := ⟨fun h => hf (Equiv.ext h)⟩
  have h := (faithful_lines (Fin 7)).2.2.2 inferInstance
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- x.grp.zoo.quaternion-group.08.solution -/
theorem sol08 :
    (∀ (n : ℕ) (f : Q →* Equiv.Perm (Fin n)), Function.Injective f →
      ∃ (_ : MulAction Q (Fin n)), FaithfulSMul Q (Fin n)) ∧
    (∀ (X : Type) [MulAction Q X] [FaithfulSMul Q X],
      ((∀ x : X, MulAction.stabilizer Q x ≠ ⊥) → ∀ x : X, (a 2 : Q) ∈ MulAction.stabilizer Q x) ∧
      ((∀ x : X, MulAction.stabilizer Q x ≠ ⊥) → False) ∧
      (∃ x : X, MulAction.stabilizer Q x = ⊥ ∧ Nat.card (MulAction.orbit Q x) = 8) ∧
      (Finite X → 8 ≤ Nat.card X)) ∧
    (∀ f : Q →* Equiv.Perm (Fin 7), ¬ Function.Injective f) ∧
    (∃ x y : Q, x * y ≠ y * x) ∧
    (∃ (_ : MulAction Q (Option Q)), FaithfulSMul Q (Option Q) ∧
      (∀ (g x : Q), g • (some x : Option Q) = some (g * x)) ∧
      (∀ g : Q, g • (none : Option Q) = none) ∧ Nat.card (Option Q) = 9) := by
  refine ⟨?_, fun X _ _ => faithful_lines X, not_in_S7, ⟨a 1, xa 0, by decide⟩, ?_⟩
  · intro n f hf
    let _ : MulAction Q (Fin n) := MulAction.compHom _ f
    exact ⟨inferInstance, ⟨fun h => hf (Equiv.ext h)⟩⟩
  · refine ⟨inferInstance, ⟨fun {g h} e => ?_⟩, fun _ _ => rfl, fun _ => rfl, ?_⟩
    · have := e (some 1)
      simpa using this
    · rw [Nat.card_eq_fintype_card]; decide

/-! ### Exercise 09 -/

theorem subgroups_Q (N : Subgroup Q) :
    N = ⊥ ∨ N = Subgroup.zpowers (a 2) ∨ N = Subgroup.zpowers (a 1) ∨
    N = Subgroup.zpowers (xa 0) ∨ N = Subgroup.zpowers (a 1 * xa 0) ∨ N = ⊤ := by
  classical
  have key : ∀ S : Finset Q, (1 : Q) ∈ S → (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
      S = {1} ∨ S = {1, a 2} ∨ S = {1, a 1, a 2, a 3} ∨ S = {1, xa 0, a 2, xa 2} ∨
      S = {1, a 1 * xa 0, a 2, xa 1} ∨ S = Finset.univ := by
    decide +kernel
  have m : ∀ g : Q, g ∈ N ↔ g ∈ (N : Set Q).toFinset := by simp
  have z : ∀ (g : Q) (s : Finset Q), (∀ h, h ∈ Subgroup.zpowers g ↔ h ∈ s) →
      (N : Set Q).toFinset = s → N = Subgroup.zpowers g := by
    intro g s hs e
    ext h; rw [hs, m, e]
  have zp : ∀ (g h : Q), h ∈ Subgroup.zpowers g ↔ ∃ n : Fin 4, g ^ (n : ℕ) = h := by
    intro g h
    have g4 : ∀ g : Q, g ^ 4 = 1 := by decide
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n (g4 g)).symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, hn⟩
  rcases key (N : Set Q).toFinset (by simp) (by
      intro x hx y hy; rw [← m] at hx hy ⊢; exact N.mul_mem hx hy) with h | h | h | h | h | h
  · left; ext g; rw [m, h, Subgroup.mem_bot, Finset.mem_singleton]
  · right; left
    refine z _ _ (fun g => ?_) h
    rw [zp]; revert g; decide
  · right; right; left
    refine z _ _ (fun g => ?_) h
    rw [zp]; revert g; decide
  · right; right; right; left
    refine z _ _ (fun g => ?_) h
    rw [zp]; revert g; decide
  · right; right; right; right; left
    refine z _ _ (fun g => ?_) h
    rw [zp]; revert g; decide
  · right; right; right; right; right
    ext g; rw [m, h]; simp

theorem normal_Q (N : Subgroup Q) : N.Normal := by
  have h : ∀ g x : Q, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x ^ 3 := by decide
  refine ⟨fun x hx g => ?_⟩
  rcases h g x with e | e <;> rw [e]
  exacts [hx, N.pow_mem hx 3]

/-- x.grp.zoo.quaternion-group.09.solution -/
theorem sol09 :
    (∀ N : Subgroup Q, N.Normal) ∧
    (∀ N : Subgroup Q, N = ⊥ ∨ N = Subgroup.zpowers (a 2) ∨ N = Subgroup.zpowers (a 1) ∨
      N = Subgroup.zpowers (xa 0) ∨ N = Subgroup.zpowers (a 1 * xa 0) ∨ N = ⊤) ∧
    [⊥, Subgroup.zpowers (a 2), Subgroup.zpowers (a 1), Subgroup.zpowers (xa 0),
      Subgroup.zpowers (a 1 * xa 0), (⊤ : Subgroup Q)].Nodup ∧
    Subgroup.center Q = Subgroup.zpowers (a 2) ∧
    (∀ (N : Subgroup Q) [N.Normal],
      (N = ⊥ → Nonempty (Q ⧸ N ≃* Q)) ∧
      (N = Subgroup.zpowers (a 2) → IsKleinFour (Q ⧸ N)) ∧
      (N = Subgroup.zpowers (a 1) ∨ N = Subgroup.zpowers (xa 0) ∨
          N = Subgroup.zpowers (a 1 * xa 0) → IsCyclic (Q ⧸ N) ∧ Nat.card (Q ⧸ N) = 2) ∧
      (N = ⊤ → Nat.card (Q ⧸ N) = 1)) := by
  have h8 : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have o2 : orderOf (a 2 : Q) = 2 := by rw [orderOf_eq_prime_iff]; decide
  have o4 : ∀ g : Q, g ^ 2 ≠ 1 → g ^ 4 = 1 → orderOf g = 4 := fun g h h' =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h h'
  have oA : orderOf (a 1 : Q) = 4 := o4 _ (by decide) (by decide)
  have oB : orderOf (xa 0 : Q) = 4 := o4 _ (by decide) (by decide)
  have oC : orderOf (a 1 * xa 0 : Q) = 4 := o4 _ (by decide) (by decide)
  have nmem : ∀ g h : Q, (∀ n : Fin 4, g ^ (n : ℕ) ≠ h) → g ^ 4 = 1 → h ∉ Subgroup.zpowers g := by
    intro g h hn g4 hm
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hm
    obtain ⟨n, rfl⟩ := hm
    exact hn ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ (pow_eq_pow_mod n g4).symm
  have ne : ∀ g h k : Q, k ∈ Subgroup.zpowers g → (∀ n : Fin 4, h ^ (n : ℕ) ≠ k) → h ^ 4 = 1 →
      Subgroup.zpowers g ≠ Subgroup.zpowers h :=
    fun g h k hk hn h4 e => nmem h k hn h4 (e ▸ hk)
  have nb : ∀ g : Q, g ≠ 1 → (⊥ : Subgroup Q) ≠ Subgroup.zpowers g :=
    fun g hg e => hg (Subgroup.zpowers_eq_bot.1 e.symm)
  have nt : ∀ g : Q, orderOf g ≠ 8 → Subgroup.zpowers g ≠ (⊤ : Subgroup Q) := by
    intro g hg e
    apply hg
    rw [← Nat.card_zpowers, e, Subgroup.card_top, h8]
  have bt : (⊥ : Subgroup Q) ≠ ⊤ := by
    intro e
    have := congrArg (fun K : Subgroup Q => Nat.card K) e
    simp only [Subgroup.card_bot, Subgroup.card_top, h8] at this
    omega
  refine ⟨normal_Q, subgroups_Q, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨nb _ (by decide), nb _ (by decide), nb _ (by decide), nb _ (by decide), bt⟩,
      ⟨?_, ?_, ?_, nt _ (by omega)⟩, ⟨?_, ?_, nt _ (by omega)⟩, ⟨?_, nt _ (by omega)⟩,
      nt _ (by omega)⟩
    · exact (ne (a 1) (a 2) (a 1) (Subgroup.mem_zpowers _) (by decide) (by decide)).symm
    · exact (ne (xa 0) (a 2) (xa 0) (Subgroup.mem_zpowers _) (by decide) (by decide)).symm
    · exact (ne (a 1 * xa 0) (a 2) (a 1 * xa 0) (Subgroup.mem_zpowers _) (by decide)
        (by decide)).symm
    · exact ne (a 1) (xa 0) (a 1) (Subgroup.mem_zpowers _) (by decide) (by decide)
    · exact ne (a 1) (a 1 * xa 0) (a 1) (Subgroup.mem_zpowers _) (by decide) (by decide)
    · exact ne (xa 0) (a 1 * xa 0) (xa 0) (Subgroup.mem_zpowers _) (by decide) (by decide)
  · ext g
    have hz : g ∈ Subgroup.zpowers (a 2 : Q) ↔ g = 1 ∨ g = a 2 := by
      have g2 : (a 2 : Q) ^ 2 = 1 := by decide
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨n, rfl⟩
        rw [pow_eq_pow_mod n g2]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
        · exact Or.inl (pow_zero _)
        · exact Or.inr (pow_one _)
      · rintro (rfl | rfl)
        exacts [⟨0, pow_zero _⟩, ⟨1, pow_one _⟩]
    rw [center_Q, hz]
  · intro N _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact ⟨QuotientGroup.quotientBot⟩
    · intro h
      have hz : ∀ g : Q, g * g = 1 ∨ g * g = a 2 := by decide
      refine klein' N h8 (by rw [h, Nat.card_zpowers, o2]) (fun g => ?_)
      rcases hz g with e | e <;> rw [e]
      · exact one_mem _
      · rw [h]; exact Subgroup.mem_zpowers _
    · intro h
      have hN : Nat.card N = 4 := by
        rcases h with h | h | h <;> rw [h, Nat.card_zpowers]
        exacts [oA, oB, oC]
      have h2 : Nat.card (Q ⧸ N) = 2 := by
        have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [h8, hN] at this; omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨isCyclic_of_prime_card h2, h2⟩
    · intro h
      rw [← Subgroup.index_eq_card, h, Subgroup.index_top]

/-! ### Exercise 11 -/

theorem normal_of_cyclic {G : Type*} [Group G] (h : ∀ x : G, (Subgroup.zpowers x).Normal)
    (H : Subgroup G) : H.Normal := by
  refine ⟨fun x hx g => ?_⟩
  exact Subgroup.zpowers_le.2 hx ((h x).conj_mem x (Subgroup.mem_zpowers x) g)

/-- x.grp.zoo.quaternion-group.11.solution -/
theorem sol11 :
    (∀ (G : Type) [Group G], (∀ x : G, (Subgroup.zpowers x).Normal) → ∀ H : Subgroup G, H.Normal) ∧
    (∀ H : Subgroup (Q × Multiplicative (ZMod 2)), H.Normal) ∧
    Nat.card (Q × Multiplicative (ZMod 2)) = 16 ∧
    (∃ x y : Q × Multiplicative (ZMod 2), x * y ≠ y * x) ∧
    (let g : Q × Multiplicative (ZMod 4) := (a 1, Multiplicative.ofAdd 1)
     orderOf g = 4 ∧
     (∀ z, z ∈ Subgroup.zpowers g ↔ z = 1 ∨ z = g ∨ z = (a 2, Multiplicative.ofAdd 2) ∨
        z = (a 3, Multiplicative.ofAdd 3)) ∧
     (xa 0, 1) * g * (xa 0, (1 : Multiplicative (ZMod 4)))⁻¹ = (a 3, Multiplicative.ofAdd 1) ∧
     (a 3, Multiplicative.ofAdd (1 : ZMod 4)) ∉ Subgroup.zpowers g ∧
     ¬ (Subgroup.zpowers g).Normal ∧
     ((a 1 : Q)⁻¹, Multiplicative.ofAdd (1 : ZMod 4)) ≠ g⁻¹) := by
  have conj : ∀ x g : Q × Multiplicative (ZMod 2), g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by
    decide +kernel
  refine ⟨fun G _ h H => normal_of_cyclic h H, ?_, ?_, ?_, ?_⟩
  · refine fun H => normal_of_cyclic (fun x => ⟨fun y hy g => ?_⟩) H
    have hx : g * x * g⁻¹ ∈ Subgroup.zpowers x := by
      rcases conj x g with e | e <;> rw [e]
      exacts [Subgroup.mem_zpowers x, inv_mem (Subgroup.mem_zpowers x)]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [← conj_zpow]
    exact zpow_mem hx n
  · rw [Nat.card_eq_fintype_card]; decide
  · exact ⟨(a 1, 1), (xa 0, 1), by decide⟩
  · intro g
    have g4 : g ^ 4 = 1 := by decide
    have o : orderOf g = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) g4
    have mem : ∀ z, z ∈ Subgroup.zpowers g ↔ ∃ n : Fin 4, g ^ (n : ℕ) = z := by
      intro z
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n g4).symm⟩
      · rintro ⟨n, hn⟩; exact ⟨n, hn⟩
    have list : ∀ z, z ∈ Subgroup.zpowers g ↔ z = 1 ∨ z = g ∨
        z = (a 2, Multiplicative.ofAdd 2) ∨ z = (a 3, Multiplicative.ofAdd 3) := by
      intro z
      rw [mem]
      have e0 : g ^ 0 = 1 := pow_zero _
      have e1 : g ^ 1 = g := pow_one _
      have e2 : g ^ 2 = (a 2, Multiplicative.ofAdd 2) := by decide
      have e3 : g ^ 3 = (a 3, Multiplicative.ofAdd 3) := by decide
      constructor
      · rintro ⟨n, rfl⟩
        fin_cases n
        · exact Or.inl e0
        · exact Or.inr (Or.inl e1)
        · exact Or.inr (Or.inr (Or.inl e2))
        · exact Or.inr (Or.inr (Or.inr e3))
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨0, e0⟩, ⟨1, e1⟩, ⟨2, e2⟩, ⟨3, e3⟩]
    have hc : (xa 0, 1) * g * (xa 0, (1 : Multiplicative (ZMod 4)))⁻¹
        = (a 3, Multiplicative.ofAdd 1) := by decide
    have hn : (a 3, Multiplicative.ofAdd (1 : ZMod 4)) ∉ Subgroup.zpowers g := by
      rw [list]; decide
    refine ⟨o, list, hc, hn, fun h => hn ?_, by decide⟩
    rw [← hc]
    exact h.conj_mem g (Subgroup.mem_zpowers g) _

/-! ### Automorphisms: exercise 10 -/

/-- The map with `a i ↦ x^i`, `xa i ↦ y x^i`. -/
def f (x y : Q) : Q → Q
  | .a i => x ^ i.val
  | .xa i => y * x ^ i.val

def Good (x y : Q) : Prop :=
  (∀ g h, f x y (g * h) = f x y g * f x y h) ∧ Function.Bijective (f x y)

instance (x y : Q) : Decidable (Good x y) := by unfold Good; infer_instance

noncomputable def aut (x y : Q) (h : Good x y) : MulAut Q :=
  { Equiv.ofBijective (f x y) h.2 with map_mul' := h.1 }

theorem aut_apply (x y : Q) (h : Good x y) (g : Q) : aut x y h g = f x y g := rfl

theorem eq_f (φ : MulAut Q) : ⇑φ = f (φ (a 1)) (φ (xa 0)) := by
  have h1 : ∀ i : ZMod (2 * 2), (a i : Q) = a 1 ^ i.val := by decide
  have h2 : ∀ i : ZMod (2 * 2), (xa i : Q) = xa 0 * a 1 ^ i.val := by decide
  funext g
  cases g with
  | a i => conv_lhs => rw [h1 i, map_pow]
           rfl
  | xa i => conv_lhs => rw [h2 i, map_mul, map_pow]
            rfl

theorem good_of (φ : MulAut Q) : Good (φ (a 1)) (φ (xa 0)) := by
  unfold Good
  rw [← eq_f φ]
  exact ⟨map_mul φ, φ.bijective⟩

theorem aut_ext (φ ψ : MulAut Q) (h1 : φ (a 1) = ψ (a 1)) (h2 : φ (xa 0) = ψ (xa 0)) : φ = ψ := by
  apply DFunLike.coe_injective
  rw [eq_f φ, eq_f ψ, h1, h2]

theorem vals (x y : Q) (h : Good x y) (hx : f x y (a 1) = x) (hy : f x y (xa 0) = y) :
    aut x y h (a 1) = x ∧ aut x y h (xa 0) = y := ⟨hx, hy⟩

/-- x.grp.zoo.quaternion-group.10.solution -/
theorem sol10 :
    -- (a)
    Nat.card {φ : MulAut Q // φ (a 1) = xa 0} = 4 ∧
    (∀ φ : MulAut Q, φ (a 1) = xa 0 → ∀ g : Q, MulAut.conj g ≠ φ) ∧
    -- (b)
    Nat.card {φ : MulAut Q // φ (a 1) = a 1} = 4 ∧
    (∀ y : Q, (y = xa 0 ∨ y = a 2 * xa 0 ∨ y = a 1 * xa 0 ∨ y = a 2 * (a 1 * xa 0)) ↔
      ∃ φ : MulAut Q, φ (a 1) = a 1 ∧ φ (xa 0) = y) ∧
    (∃ τ : MulAut Q, τ (a 1) = a 1 ∧ τ (xa 0) = a 1 * xa 0 ∧
      τ (a 1 * xa 0) = a 2 * xa 0 ∧ orderOf τ = 4 ∧
      (∀ φ : MulAut Q, φ (a 1) = a 1 ↔ φ ∈ Subgroup.zpowers τ) ∧
      (∀ φ : MulAut Q, φ (a 1) = a 1 → ((∃ g : Q, MulAut.conj g = φ) ↔ φ = 1 ∨ φ = τ ^ 2))) ∧
    (∀ g : Q, MulAut.conj g (a 1) = a 1 ↔ g = 1 ∨ g = a 2 ∨ g = a 1 ∨ g = a 2 * a 1) ∧
    MulAut.conj (a 1 : Q) (xa 0) = a 2 * xa 0 ∧
    -- (c)
    (∃ σ : MulAut Q, σ (a 1) = xa 0 ∧ σ (xa 0) = a 1 * xa 0 ∧ σ (a 1 * xa 0) = a 1 ∧
      orderOf σ = 3) := by
  have count : ∀ x : Q, Nat.card {φ : MulAut Q // φ (a 1) = x}
      = Nat.card {y : Q // Good x y} := by
    intro x
    refine Nat.card_congr
      { toFun := fun φ => ⟨φ.1 (xa 0), by have := good_of φ.1; rwa [φ.2] at this⟩
        invFun := fun y => ⟨aut x y.1 y.2, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have h : ∀ x y : Q, Good x y → f x y (a 1) = x := by decide +kernel
      exact h x y.1 y.2
    · intro φ
      have h : ∀ x y : Q, Good x y → f x y (a 1) = x ∧ f x y (xa 0) = y := by decide +kernel
      have g := good_of φ.1
      rw [φ.2] at g
      apply Subtype.ext
      apply aut_ext
      · exact (h _ _ g).1.trans φ.2.symm
      · exact (h _ _ g).2
    · intro y
      have h : ∀ x y : Q, Good x y → f x y (xa 0) = y := by decide +kernel
      exact Subtype.ext (h x y.1 y.2)
  have na : Nat.card {φ : MulAut Q // φ (a 1) = xa 0} = 4 := by
    rw [count, Nat.card_eq_fintype_card]; decide +kernel
  have nb : Nat.card {φ : MulAut Q // φ (a 1) = a 1} = 4 := by
    rw [count, Nat.card_eq_fintype_card]; decide +kernel
  have notinner : ∀ φ : MulAut Q, φ (a 1) = xa 0 → ∀ g : Q, MulAut.conj g ≠ φ := by
    intro φ h g e
    have k : ∀ g : Q, g * a 1 * g⁻¹ ≠ xa 0 := by decide
    rw [← e, MulAut.conj_apply] at h
    exact k g h
  have gτ : Good (a 1) (a 1 * xa 0) := by decide +kernel
  have gσ : Good (xa 0) (a 1 * xa 0) := by decide +kernel
  set τ := aut _ _ gτ with hτ
  set σ := aut _ _ gσ with hσ
  have t1 : τ (a 1) = a 1 := by rw [hτ, aut_apply]; decide
  have t2 : τ (xa 0) = a 1 * xa 0 := by rw [hτ, aut_apply]; decide
  have t3 : τ (a 1 * xa 0) = a 2 * xa 0 := by rw [hτ, aut_apply]; decide
  have t4 : τ (a 2 * xa 0) = a 2 * (a 1 * xa 0) := by rw [hτ, aut_apply]; decide
  have t5 : τ (a 2 * (a 1 * xa 0)) = xa 0 := by rw [hτ, aut_apply]; decide
  have s1 : σ (a 1) = xa 0 := by rw [hσ, aut_apply]; decide
  have s2 : σ (xa 0) = a 1 * xa 0 := by rw [hσ, aut_apply]; decide
  have s3 : σ (a 1 * xa 0) = a 1 := by rw [hσ, aut_apply]; decide
  have p2 : ∀ (φ : MulAut Q) g, (φ ^ 2) g = φ (φ g) := fun _ _ => rfl
  have p3 : ∀ (φ : MulAut Q) g, (φ ^ 3) g = φ (φ (φ g)) := fun _ _ => rfl
  have p4 : ∀ (φ : MulAut Q) g, (φ ^ 4) g = φ (φ (φ (φ g))) := fun _ _ => rfl
  have τ4 : τ ^ 4 = 1 := by
    apply aut_ext
    · rw [p4, t1, t1, t1, t1]; rfl
    · rw [p4, t2, t3, t4, t5]; rfl
  have τ2 : τ ^ 2 ≠ 1 := by
    intro e
    have := DFunLike.congr_fun e (xa 0)
    rw [p2, t2, t3, MulAut.one_apply] at this
    exact absurd this (by decide)
  have oτ : orderOf τ = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) τ2 τ4
  have σ3 : σ ^ 3 = 1 := by
    apply aut_ext
    · rw [p3, s1, s2, s3]; rfl
    · rw [p3, s2, s3, s1]; rfl
  have oσ : orderOf σ = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime σ3 (fun e => ?_)
    have := DFunLike.congr_fun e (a 1)
    rw [s1, MulAut.one_apply] at this
    exact absurd this (by decide)
  have fixτ : ∀ n : ℕ, (τ ^ n) (a 1) = a 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, MulAut.mul_apply, t1, ih]
  have mem : ∀ φ : MulAut Q, φ ∈ Subgroup.zpowers τ → φ (a 1) = a 1 := by
    intro φ h
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at h
    obtain ⟨n, rfl⟩ := h
    exact fixτ n
  have conv : ∀ φ : MulAut Q, φ (a 1) = a 1 → φ ∈ Subgroup.zpowers τ := by
    intro φ h
    have inj : Function.Injective
        (fun z : Subgroup.zpowers τ => (⟨z.1, mem _ z.2⟩ : {φ : MulAut Q // φ (a 1) = a 1})) :=
      fun z w e => Subtype.ext (Subtype.ext_iff.1 e :)
    have : Finite (MulAut Q) :=
      Finite.of_injective (fun φ : MulAut Q => ⇑φ) DFunLike.coe_injective
    have bij := (Nat.bijective_iff_injective_and_card _).2
      ⟨inj, by rw [Nat.card_zpowers, oτ, nb]⟩
    obtain ⟨z, hz⟩ := bij.2 ⟨φ, h⟩
    have e : z.1 = φ := Subtype.ext_iff.1 hz
    exact e ▸ z.2
  have cg : ∀ g : Q, MulAut.conj g (a 1) = a 1 ↔
      g = 1 ∨ g = a 2 ∨ g = a 1 ∨ g = a 2 * a 1 := by
    simp only [MulAut.conj_apply]; decide
  have cA : MulAut.conj (a 1 : Q) (xa 0) = a 2 * xa 0 := by rw [MulAut.conj_apply]; decide
  have list : ∀ y : Q, (y = xa 0 ∨ y = a 2 * xa 0 ∨ y = a 1 * xa 0 ∨ y = a 2 * (a 1 * xa 0)) ↔
      ∃ φ : MulAut Q, φ (a 1) = a 1 ∧ φ (xa 0) = y := by
    intro y
    have k : ∀ y : Q, (y = xa 0 ∨ y = a 2 * xa 0 ∨ y = a 1 * xa 0 ∨ y = a 2 * (a 1 * xa 0)) ↔
        Good (a 1) y := by decide +kernel
    rw [k]
    constructor
    · intro h
      have e : ∀ x y : Q, Good x y → f x y (a 1) = x ∧ f x y (xa 0) = y := by decide +kernel
      exact ⟨aut _ _ h, (e _ _ h).1, (e _ _ h).2⟩
    · rintro ⟨φ, h1, h2⟩
      have := good_of φ
      rwa [h1, h2] at this
  have inner : ∀ φ : MulAut Q, φ (a 1) = a 1 →
      ((∃ g : Q, MulAut.conj g = φ) ↔ φ = 1 ∨ φ = τ ^ 2) := by
    intro φ h
    have sq : (τ ^ 2) (a 1) = a 1 := fixτ 2
    have sqb : (τ ^ 2) (xa 0) = a 2 * xa 0 := by rw [p2, t2, t3]
    constructor
    · rintro ⟨g, rfl⟩
      have k : ∀ g : Q, g * a 1 * g⁻¹ = a 1 →
          g * xa 0 * g⁻¹ = xa 0 ∨ g * xa 0 * g⁻¹ = a 2 * xa 0 := by decide
      rw [MulAut.conj_apply] at h
      rcases k g h with e | e
      · left
        apply aut_ext
        · rw [MulAut.one_apply, MulAut.conj_apply]; exact h
        · rw [MulAut.one_apply, MulAut.conj_apply]; exact e
      · right
        apply aut_ext
        · rw [sq, MulAut.conj_apply]; exact h
        · rw [sqb, MulAut.conj_apply]; exact e
    · rintro (rfl | rfl)
      · exact ⟨1, map_one _⟩
      · refine ⟨a 1, aut_ext _ _ ?_ ?_⟩
        · rw [sq]; exact (cg _).2 (Or.inr (Or.inr (Or.inl rfl)))
        · rw [sqb, cA]
  exact ⟨na, notinner, nb, list,
    ⟨τ, t1, t2, t3, oτ, fun φ => ⟨conv φ, mem φ⟩, inner⟩, cg, cA,
    ⟨σ, s1, s2, s3, oσ⟩⟩

/-! ### Exercise 12 -/

def A3 : GL (Fin 2) (ZMod 3) := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by decide, by decide⟩
def B3 : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 1, -1], !![-1, -1; -1, 1], by decide, by decide⟩

def m : Q → GL (Fin 2) (ZMod 3)
  | .a i => A3 ^ i.val
  | .xa i => B3 * A3 ^ i.val

def mHom : Q →* GL (Fin 2) (ZMod 3) :=
  MonoidHom.mk' m (by decide +kernel)

/-- x.grp.zoo.quaternion-group.12.solution -/
theorem sol12 :
    -- (a)
    (∀ g x : Q, g • x = x → g = 1) ∧
    (∃ φ : Q →* Equiv.Perm (Fin 8), Function.Injective φ) ∧
    -- (b)
    (∀ φ : Q →* Equiv.Perm (Fin 7), ¬ Function.Injective φ) ∧
    -- (c)
    (A3 * A3 = -1 ∧ B3 * B3 = -1 ∧ B3 * A3 = -(A3 * B3) ∧ B3 * A3 * B3⁻¹ = A3⁻¹ ∧
      ∃ φ : Q →* GL (Fin 2) (ZMod 3), Function.Injective φ ∧ φ (a 1) = A3 ∧ φ (xa 0) = B3 ∧
        φ.range = Subgroup.closure {A3, B3}) ∧
    -- (d)
    (∃ φ : Q →* alternatingGroup (Fin 8), Function.Injective φ ∧
      ∃ e : Q ≃ Fin 8, ∀ g x : Q, (φ g : Equiv.Perm (Fin 8)) (e x) = e (g * x)) ∧
    (MulAction.toPermHom Q Q (a 2)).cycleType = {2, 2, 2, 2} ∧
    (∀ g : Q, orderOf g = 4 → (MulAction.toPermHom Q Q g).cycleType = {4, 4}) := by
  have free : ∀ g x : Q, g • x = x → g = 1 := fun g x h => mul_eq_right.1 h
  have e : Q ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let φ : Q →* Equiv.Perm (Fin 8) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q)
  have app : ∀ g x : Q, φ g (e x) = e (g * x) := by
    intro g x
    show e (g • e.symm (e x)) = e (g * x)
    rw [e.symm_apply_apply]; rfl
  have inj : Function.Injective φ := by
    intro g h hgh
    have := DFunLike.congr_fun hgh (e 1)
    rw [app, app] at this
    simpa using e.injective this
  have sgn : ∀ g : Q, Equiv.Perm.sign (MulAction.toPermHom Q Q g) = 1 := by
    have hA : Equiv.Perm.sign (MulAction.toPermHom Q Q (a 1)) = 1 := by decide +kernel
    have hB : Equiv.Perm.sign (MulAction.toPermHom Q Q (xa 0)) = 1 := by decide +kernel
    have h1 : ∀ i : ZMod (2 * 2), (a i : Q) = a 1 ^ i.val := by decide
    have h2 : ∀ i : ZMod (2 * 2), (xa i : Q) = xa 0 * a 1 ^ i.val := by decide
    intro g
    cases g with
    | a i => rw [h1 i, map_pow, map_pow, hA, one_pow]
    | xa i => rw [h2 i, map_mul, map_mul, map_pow, map_pow, hA, hB, one_pow, one_mul]
  have even : ∀ g, φ g ∈ alternatingGroup (Fin 8) := by
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    show Equiv.Perm.sign (e.permCongr (MulAction.toPermHom Q Q g)) = 1
    rw [Equiv.Perm.sign_permCongr, sgn]
  have minj : Function.Injective mHom := by
    change Function.Injective m
    decide +kernel
  have rng : mHom.range = Subgroup.closure {A3, B3} := by
    have hA : A3 ∈ Subgroup.closure {A3, B3} := Subgroup.subset_closure (by simp)
    have hB : B3 ∈ Subgroup.closure {A3, B3} := Subgroup.subset_closure (by simp)
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      cases g with
      | a i => exact pow_mem hA _
      | xa i => exact mul_mem hB (pow_mem hA _)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨a 1, show m (a 1) = A3 by decide⟩
      · exact ⟨xa 0, show m (xa 0) = B3 by decide⟩
  have c2 : (MulAction.toPermHom Q Q (a 2)).cycleType = {2, 2, 2, 2} := by decide +kernel
  have c4 : ∀ g : Q, orderOf g = 4 → (MulAction.toPermHom Q Q g).cycleType = {4, 4} := by
    have k : ∀ g : Q, g ^ 2 ≠ 1 → (MulAction.toPermHom Q Q g).cycleType = {4, 4} := by
      decide +kernel
    intro g hg
    refine k g fun h => ?_
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg] at this; omega
  refine ⟨free, ⟨φ, inj⟩, not_in_S7, ⟨by decide, by decide, by decide, by decide,
    mHom, minj, show m (a 1) = A3 by decide, show m (xa 0) = B3 by decide, rng⟩,
    ⟨φ.codRestrict _ even, ?_, e, app⟩, c2, c4⟩
  intro g h hgh
  exact inj (Subtype.ext_iff.1 hgh :)

end Arche.Lessons.Sol.L8.B26
