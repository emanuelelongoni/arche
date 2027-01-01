import Mathlib
import Arche.Lessons.GroupProofs.Foundations.RationalSubgroups

/-!
# Witnesses of false claims (foundations)
-/

namespace Arche.Lessons.Sol.L1.B01

/-! ## A finite set is not a group -/

def IsGroupOp {S : Type*} (op : S → S → S) : Prop :=
  (∀ a b c, op (op a b) c = op a (op b c)) ∧
    ∃ e, (∀ a, op e a = a ∧ op a e = a) ∧ ∀ a, ∃ b, op b a = e ∧ op a b = e

instance {S : Type*} [Fintype S] [DecidableEq S] (op : S → S → S) : Decidable (IsGroupOp op) := by
  unfold IsGroupOp; infer_instance

/-- Atom `grp.foundations.false-a-finite-set-is-a-group.witness`. -/
theorem finite_set_not_group :
    (¬ ∀ (S : Type) [Finite S] [Nonempty S] (op : S → S → S), IsGroupOp op) ∧
    Fintype.card (Fin 2 → Fin 2 → Fin 2) = 16 ∧
    (Finset.univ.filter (fun op : Fin 2 → Fin 2 → Fin 2 => IsGroupOp op)).card = 2 ∧
    (∀ e : Fin 2, ∃! op : Fin 2 → Fin 2 → Fin 2,
      IsGroupOp op ∧ ∀ a, op e a = a ∧ op a e = a) ∧
    (∀ a b : Fin 2, ((a * b : Fin 2).val : ℤ) = (a.val : ℤ) * (b.val : ℤ)) ∧
    ((∀ a b c : Fin 2, a * b * c = a * (b * c)) ∧ (∀ a : Fin 2, 1 * a = a ∧ a * 1 = a) ∧
      (¬ ∃ b : Fin 2, b * 0 = 1) ∧ ¬ IsGroupOp (fun a b : Fin 2 => a * b)) ∧
    (¬ ∃ b : ℤ, 0 * b = 1) ∧
    (∀ (S : Type) [Finite S] [Nonempty S], ∃ op : S → S → S, IsGroupOp op) := by
  have h3 : ¬ IsGroupOp (fun a b : Fin 2 => a * b) := by decide
  refine ⟨?_, by decide, by decide, ?_, by decide, ⟨by decide, by decide, by decide, h3⟩,
    by simp, ?_⟩
  · intro h
    exact h3 (h (Fin 2) (fun a b => a * b))
  · unfold ExistsUnique
    decide
  · intro S _ _
    have := Fintype.ofFinite S
    have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
    let f : S ≃ ZMod (Fintype.card S) :=
      (Fintype.equivFin S).trans (ZMod.finEquiv _).toEquiv
    refine ⟨fun a b => f.symm (f a + f b), ?_, f.symm 0, ?_, ?_⟩
    · intro a b c; simp [add_assoc]
    · intro a; simp
    · intro a; exact ⟨f.symm (-f a), by simp, by simp⟩

/-! ## The Klein four group -/

abbrev V : Type := Multiplicative (ZMod 2 × ZMod 2)
def va : V := Multiplicative.ofAdd (1, 0)
def vb : V := Multiplicative.ofAdd (0, 1)

theorem V_sq : ∀ x : V, x * x = 1 := by decide

theorem V_not_cyclic : ¬ IsCyclic V := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  have key : ∀ g : V, ∃ x : V, x ≠ 1 ∧ x ≠ g := by decide
  obtain ⟨x, h1, h2⟩ := key g
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  have hg2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact V_sq g
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · apply h1; rw [← hn, zpow_mul, hg2, one_zpow]
  · apply h2; rw [← hn, zpow_add, zpow_mul, hg2, one_zpow, one_mul, zpow_one]

theorem small_cyclic (G : Type*) [Group G]
    (h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) : IsCyclic G := by
  rcases h with h | h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    infer_instance
  · exact isCyclic_of_prime_card (p := 2) h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card (p := 3) h

/-- Atom `grp.foundations.false-abelian-is-cyclic.witness`. -/
theorem abelian_not_cyclic :
    (¬ ∀ (G : Type) [CommGroup G], IsCyclic G) ∧
    Nat.card V = 4 ∧ (∀ x : V, x = 1 ∨ x = va ∨ x = vb ∨ x = va * vb) ∧
    va ^ 2 = 1 ∧ vb ^ 2 = 1 ∧ va * vb = vb * va ∧ (∀ x y : V, x * y = y * x) ∧
    (∀ x : V, orderOf x ≤ 2) ∧ (¬ ∃ x : V, orderOf x = 4) ∧ ¬ IsCyclic V ∧
    (∀ (G : Type*) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 → IsCyclic G) ∧
    (∀ n : ℤ, va ^ n ≠ vb) ∧ (∀ n : ℤ, vb ^ n ≠ va) := by
  have ho : ∀ x : V, orderOf x ≤ 2 := fun x =>
    orderOf_le_of_pow_eq_one (by norm_num) (by rw [pow_two]; exact V_sq x)
  have hpow : ∀ x y : V, y ≠ 1 → y ≠ x → ∀ n : ℤ, x ^ n ≠ y := by
    intro x y h1 h2 n hn
    have hx2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact V_sq x
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · apply h1; rw [← hn, zpow_mul, hx2, one_zpow]
    · apply h2; rw [← hn, zpow_add, zpow_mul, hx2, one_zpow, one_mul, zpow_one]
  refine ⟨fun h => V_not_cyclic (h V), by simp [Nat.card_eq_fintype_card], by decide,
    by decide, by decide, mul_comm _ _, fun x y => mul_comm x y, ho, ?_, V_not_cyclic,
    fun G _ h => small_cyclic G h, hpow _ _ (by decide) (by decide),
    hpow _ _ (by decide) (by decide)⟩
  rintro ⟨x, hx⟩
  have := ho x
  omega

/-! ## All proper subgroups cyclic -/

theorem order_six (G : Type*) [Group G] (h6 : Nat.card G = 6) (H : Subgroup G) (hH : H ≠ ⊤) :
    IsCyclic H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hd : Nat.card H ∣ 6 := h6 ▸ Subgroup.card_subgroup_dvd_card H
  have hne : Nat.card H ≠ 6 := fun h => hH (Subgroup.eq_top_of_card_eq H (by rw [h, h6]))
  have hle : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  apply small_cyclic
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases h : Nat.card H <;> omega

theorem V_proper (H : Subgroup V) (hH : H ≠ ⊤) :
    H = ⊥ ∨ H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨
      H = Subgroup.zpowers (va * vb) := by
  by_cases hb : H = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hx1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left hb
  have hall : ∀ y ∈ H, y = 1 ∨ y = x := by
    intro y hy
    by_contra hc
    rw [not_or] at hc
    apply hH
    rw [eq_top_iff]
    intro z _
    have key : ∀ x y z : V, x ≠ 1 → y ≠ 1 → y ≠ x → z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
      decide
    rcases key x y z hx1 hc.1 hc.2 with h | h | h | h <;> subst h
    exacts [H.one_mem, hx, hy, H.mul_mem hx hy]
  have hH' : H = Subgroup.zpowers x := by
    apply le_antisymm
    · intro y hy
      rcases hall y hy with rfl | rfl
      exacts [one_mem _, Subgroup.mem_zpowers _]
    · exact Subgroup.zpowers_le.mpr hx
  have key : ∀ x : V, x ≠ 1 → x = va ∨ x = vb ∨ x = va * vb := by decide
  rcases key x hx1 with h | h | h <;> rw [hH', h] <;> simp

theorem Q_proper (H : Subgroup (QuaternionGroup 2)) (hH : H ≠ ⊤) : IsCyclic H := by
  have h8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hd : Nat.card H ∣ 8 := h8 ▸ Subgroup.card_subgroup_dvd_card H
  have hne : Nat.card H ≠ 8 := fun h => hH (Subgroup.eq_top_of_card_eq H (by rw [h, h8]))
  have hle : Nat.card H ≤ 4 := by
    have hle8 : Nat.card H ≤ 8 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : Nat.card H <;> omega
  by_cases hc : ∀ x ∈ H, x * x = 1
  · have two : ∀ x : QuaternionGroup 2, x * x = 1 → x = 1 ∨ x = QuaternionGroup.a 2 := by decide
    have hsub : (H : Set (QuaternionGroup 2)) ⊆ {1, QuaternionGroup.a 2} := by
      intro x hx
      exact two x (hc x hx)
    have : Nat.card H ≤ 2 := by
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [← Nat.card_coe_set_eq] at this
      exact this.trans ((Set.ncard_insert_le _ _).trans (by simp))
    apply small_cyclic
    have hpos : 0 < Nat.card H := Nat.card_pos
    omega
  · push Not at hc
    obtain ⟨x, hx, hx2⟩ := hc
    have four : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
    have ho : orderOf x = 4 := by
      have : orderOf x = 2 ^ (1 + 1) :=
        orderOf_eq_prime_pow (p := 2) (by rwa [pow_one, pow_two]) (four x)
      simpa using this
    have heq : Subgroup.zpowers x = H := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
      rw [Nat.card_zpowers, ho]; exact hle
    rw [← heq]
    infer_instance

/-- Atom `grp.foundations.false-all-proper-subgroups-cyclic.witness`. -/
theorem proper_cyclic_not_cyclic :
    (¬ ∀ (G : Type) [Group G], (∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H) → IsCyclic G) ∧
    (va * va = 1 ∧ vb * vb = 1 ∧ (va * vb) * (va * vb) = 1 ∧ va * vb = vb * va ∧
      va * (va * vb) = vb ∧ vb * (va * vb) = va) ∧
    (∀ H : Subgroup V, H ≠ ⊤ ↔ H = ⊥ ∨ H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨
      H = Subgroup.zpowers (va * vb)) ∧
    (∀ H : Subgroup V, H ≠ ⊤ → IsCyclic H) ∧ (¬ ∃ x : V, orderOf x = 4) ∧ ¬ IsCyclic V ∧
    (∀ x : V, x ∈ Subgroup.zpowers va ∨ x ∈ Subgroup.zpowers vb ∨
      x ∈ Subgroup.zpowers (va * vb)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 → IsCyclic G) ∧
    ((∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → IsCyclic H) ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3))) ∧
    ((∃ x y : QuaternionGroup 2, x * y ≠ y * x) ∧
      (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊤ → IsCyclic H) ∧
      ¬ IsCyclic (QuaternionGroup 2)) := by
  have hproper : ∀ H : Subgroup V, H ≠ ⊤ → IsCyclic H := by
    intro H hH
    rcases V_proper H hH with rfl | rfl | rfl | rfl <;> infer_instance
  have nc : ∀ (G : Type) [Group G], (∃ x y : G, x * y ≠ y * x) → ¬ IsCyclic G := by
    intro G _ ⟨x, y, h⟩ hc
    exact h (IsCyclic.commGroup.mul_comm x y)
  have hS : ∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hQ : ∃ x y : QuaternionGroup 2, x * y ≠ y * x :=
    ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩
  have hne : ∀ x : V, Nat.card (Subgroup.zpowers x) ≤ 2 → Subgroup.zpowers x ≠ ⊤ := by
    intro x h ht
    rw [ht, Subgroup.card_top] at h
    simp [Nat.card_eq_fintype_card] at h
  have hz : ∀ x : V, Nat.card (Subgroup.zpowers x) ≤ 2 := by
    intro x
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by norm_num) (by rw [pow_two]; exact V_sq x)
  refine ⟨fun h => V_not_cyclic (h V hproper), by decide, ?_, hproper,
    fun ⟨x, hx⟩ => absurd (hx ▸ orderOf_le_of_pow_eq_one (by norm_num) (by rw [pow_two]; exact V_sq x) : (4 : ℕ) ≤ 2) (by norm_num), V_not_cyclic, ?_,
    fun G _ h => small_cyclic G h,
    ⟨hS, fun H hH => order_six _ (by rw [Nat.card_eq_fintype_card]; rfl) H hH, nc _ hS⟩,
    ⟨hQ, Q_proper, nc _ hQ⟩⟩
  · intro H
    constructor
    · exact V_proper H
    · rintro (rfl | rfl | rfl | rfl)
      · exact bot_ne_top
      all_goals exact hne _ (hz _)
  · intro x
    have key : ∀ x : V, x = 1 ∨ x = va ∨ x = vb ∨ x = va * vb := by decide
    rcases key x with h | h | h | h <;> rw [h]
    · exact Or.inl (one_mem _)
    · exact Or.inl (Subgroup.mem_zpowers _)
    · exact Or.inr (Or.inl (Subgroup.mem_zpowers _))
    · exact Or.inr (Or.inr (Subgroup.mem_zpowers _))

/-! ## Cancellative monoids and semigroups -/

/-- Atom `grp.foundations.false-cancellative-monoid-is-a-group.witness`. -/
theorem cancellative_monoid_not_group :
    (¬ ∀ (M : Type) [Monoid M], (∀ a x y : M, a * x = a * y → x = y) →
      (∀ a x y : M, x * a = y * a → x = y) → ∀ a : M, ∃ b : M, b * a = 1 ∧ a * b = 1) ∧
    (∀ x : ℕ, 0 + x = x ∧ x + 0 = x) ∧ (∀ m x y : ℕ, m + x = m + y → x = y) ∧
    (∀ m x y : ℕ, x + m = y + m → x = y) ∧ (¬ ∃ x : ℕ, 1 + x = 0) ∧
    Function.Injective (fun x : ℕ => 1 + x) ∧ (0 ∉ Set.range (fun x : ℕ => 1 + x)) ∧
    Function.Injective (fun n : ℕ => (n + 1) • (1 : ℕ)) := by
  refine ⟨?_, by simp, fun m x y h => by omega, fun m x y h => by omega,
    fun ⟨x, h⟩ => by omega, fun x y h => by simpa using h, fun ⟨x, h⟩ => by simp at h,
    fun x y h => by simpa using h⟩
  intro h
  obtain ⟨b, hb, _⟩ := h (Multiplicative ℕ) (fun a x y e => mul_left_cancel e)
    (fun a x y e => mul_right_cancel e) (Multiplicative.ofAdd 1)
  have := congrArg Multiplicative.toAdd hb
  simp at this

/-- Atom `grp.foundations.false-cancellative-semigroup-is-group.witness`. -/
theorem cancellative_semigroup_not_group :
    (¬ ∀ (S : Type) [Semigroup S] [Nonempty S], (∀ a x y : S, a * x = a * y → x = y) →
      (∀ a x y : S, x * a = y * a → x = y) →
      ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧ ∀ a, ∃ b, b * a = e ∧ a * b = e) ∧
    Nonempty ℕ+ ∧ (∀ a b c : ℕ+, a + b + c = a + (b + c)) ∧
    (∀ a x y : ℕ+, a + x = a + y → x = y) ∧ (∀ a x y : ℕ+, x + a = y + a → x = y) ∧
    (¬ ∃ e : ℕ+, 1 + e = 1) ∧ (¬ ∃ e : ℕ+, ∀ a : ℕ+, e + a = a ∧ a + e = a) := by
  have h1 : ¬ ∃ e : ℕ+, 1 + e = 1 := by
    rintro ⟨e, he⟩
    have := congrArg PNat.val he
    rw [PNat.add_coe, PNat.one_coe] at this
    have := e.pos
    omega
  refine ⟨?_, ⟨1⟩, add_assoc, fun a x y h => add_left_cancel h,
    fun a x y h => add_right_cancel h, h1, fun ⟨e, he⟩ => h1 ⟨e, (he 1).2⟩⟩
  intro h
  obtain ⟨e, he, _⟩ := h (Multiplicative ℕ+) (fun a x y e => mul_left_cancel e)
    (fun a x y e => mul_right_cancel e)
  exact h1 ⟨Multiplicative.toAdd e,
    congrArg Multiplicative.toAdd (he (Multiplicative.ofAdd 1)).2⟩

/-! ## Central involutions -/

/-- Atom `grp.foundations.false-central-involution-is-unique.witness`. -/
theorem central_involution_not_unique :
    (¬ ∀ (G : Type) [Group G] (t : G), orderOf t = 2 → (∀ x : G, x * t = t * x) →
      ∀ s : G, orderOf s = 2 → s = t) ∧
    ((∀ x y : V, x * y = y * x) ∧
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf c = 2 ∧
        ∀ x : V, orderOf x = 2 → x = a ∨ x = b ∨ x = c) ∧
    ((∃ x y : DihedralGroup 4, x * y ≠ y * x) ∧
      orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 ∧
      (∀ x : DihedralGroup 4, x * DihedralGroup.r 2 = DihedralGroup.r 2 * x) ∧
      (∀ i : ZMod 4, orderOf (DihedralGroup.sr i : DihedralGroup 4) = 2 ∧
        (DihedralGroup.sr i : DihedralGroup 4) ≠ DihedralGroup.r 2) ∧
      Function.Injective (DihedralGroup.sr : ZMod 4 → DihedralGroup 4)) ∧
    (∀ (G : Type*) [Group G] (t : G), (∀ x : G, x * t = t * x) → ∀ x : G, x * t * x⁻¹ = t) := by
  have o2 : ∀ {G : Type} [Group G] (x : G), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 :=
    fun x h h' => orderOf_eq_prime h h'
  have hr : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 := o2 _ (by decide) (by decide)
  have hc : ∀ x : DihedralGroup 4, x * DihedralGroup.r 2 = DihedralGroup.r 2 * x := by decide
  have hs : ∀ i : ZMod 4, orderOf (DihedralGroup.sr i : DihedralGroup 4) = 2 :=
    fun i => DihedralGroup.orderOf_sr i
  have hs' : ∀ i : ZMod 4, (DihedralGroup.sr i : DihedralGroup 4) ≠ DihedralGroup.r 2 :=
    fun i h => by cases h
  refine ⟨?_, ⟨fun x y => mul_comm x y, va, vb, va * vb, by decide, by decide, by decide,
    o2 _ (by decide) (by decide), o2 _ (by decide) (by decide), o2 _ (by decide) (by decide),
    fun x hx => by
      have key : ∀ x : V, x = 1 ∨ x = va ∨ x = vb ∨ x = va * vb := by decide
      rcases key x with rfl | h
      · simp at hx
      · exact h⟩,
    ⟨⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩, hr, hc, fun i => ⟨hs i, hs' i⟩,
      fun i j h => by injection h⟩, fun G _ t h x => by rw [h x, mul_inv_cancel_right]⟩
  intro h
  exact hs' 0 (h (DihedralGroup 4) (DihedralGroup.r 2) hr hc (DihedralGroup.sr 0) (hs 0))

/-! ## Closed subsets -/

theorem closed_finite_order {G : Type*} [Group G] (S : Set G) (hne : S.Nonempty)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hfin : ∀ a ∈ S, IsOfFinOrder a) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  have hpow : ∀ a ∈ S, ∀ n : ℕ, a ^ (n + 1) ∈ S := by
    intro a ha n
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ ha
  have hone : ∀ a ∈ S, (1 : G) ∈ S := by
    intro a ha
    have hp := (hfin a ha).orderOf_pos
    have := hpow a ha (orderOf a - 1)
    rwa [Nat.sub_add_cancel hp, pow_orderOf_eq_one] at this
  have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
    intro a ha
    have hp := (hfin a ha).orderOf_pos
    have h1 : a⁻¹ = a ^ (orderOf a - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hp, pow_orderOf_eq_one]
    rw [h1]
    rcases Nat.eq_zero_or_pos (orderOf a - 1) with h | h
    · rw [h, pow_zero]; exact hone a ha
    · have := hpow a ha (orderOf a - 1 - 1)
      rwa [Nat.sub_add_cancel h] at this
  obtain ⟨a, ha⟩ := hne
  exact ⟨{ carrier := S, mul_mem' := fun hx hy => hmul _ hx _ hy, one_mem' := hone a ha,
           inv_mem' := fun hx => hinv _ hx }, rfl⟩

/-- The powers `2 ^ k`, `k ≥ 0`, among the non-zero rationals. -/
def PowTwo : Set ℚˣ := {x | ∃ k : ℕ, (x : ℚ) = 2 ^ k}

/-- Atom `grp.foundations.false-closed-subset-is-subgroup.witness`. -/
theorem closed_subset_not_subgroup :
    (¬ ∀ (G : Type) [Group G] (S : Set G), S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      ∃ H : Subgroup G, (H : Set G) = S) ∧
    ((∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧ ¬ (0 : ℤ) < 0 ∧ ¬ (0 : ℤ) < -1 ∧
      ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {x | 0 < x}) ∧
    (PowTwo.Nonempty ∧ (∀ a ∈ PowTwo, ∀ b ∈ PowTwo, a * b ∈ PowTwo) ∧
      (∀ x : ℚˣ, (x : ℚ) = 1 / 2 → x ∉ PowTwo) ∧
      ¬ ∃ H : Subgroup ℚˣ, (H : Set ℚˣ) = PowTwo) ∧
    (∀ (G : Type*) [Group G] (S : Set G), S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      (∀ a ∈ S, IsOfFinOrder a) → ∃ H : Subgroup G, (H : Set G) = S) ∧
    (∀ (G : Type*) [Group G] (S : Set G), S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      (¬ ∃ H : Subgroup G, (H : Set G) = S) →
      S.Infinite ∧ ∃ a ∈ S, ¬ IsOfFinOrder a ∧ (∀ n : ℕ, a ^ (n + 1) ∈ S) ∧
        Function.Injective (fun n : ℕ => a ^ (n + 1))) ∧
    (¬ IsOfFinAddOrder (1 : ℤ) ∧ (∀ n : ℕ, 0 < n → n • (1 : ℤ) ≠ 0) ∧
      (∀ n : ℕ, 0 < n → n • (1 : ℤ) ≠ -1)) ∧
    (Set.MapsTo (fun x : ℤ => 1 + x) {x | 0 < x} {x | 0 < x} ∧
      Set.InjOn (fun x : ℤ => 1 + x) {x | 0 < x} ∧
      (1 : ℤ) ∉ (fun x : ℤ => 1 + x) '' {x | 0 < x}) := by
  have hQ : PowTwo.Nonempty ∧ (∀ a ∈ PowTwo, ∀ b ∈ PowTwo, a * b ∈ PowTwo) ∧
      (∀ x : ℚˣ, (x : ℚ) = 1 / 2 → x ∉ PowTwo) ∧
      ¬ ∃ H : Subgroup ℚˣ, (H : Set ℚˣ) = PowTwo := by
    have hne : PowTwo.Nonempty := ⟨1, 0, by simp⟩
    have hmul : ∀ a ∈ PowTwo, ∀ b ∈ PowTwo, a * b ∈ PowTwo := by
      rintro a ⟨k, hk⟩ b ⟨l, hl⟩
      exact ⟨k + l, by rw [Units.val_mul, hk, hl, pow_add]⟩
    have hhalf : ∀ x : ℚˣ, (x : ℚ) = 1 / 2 → x ∉ PowTwo := by
      rintro x hx ⟨k, hk⟩
      have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [← hk, hx] at this
      norm_num at this
    refine ⟨hne, hmul, hhalf, ?_⟩
    rintro ⟨H, hH⟩
    have h2 : Units.mk0 (2 : ℚ) (by norm_num) ∈ PowTwo := ⟨1, by simp⟩
    rw [← hH] at h2
    have h3 := H.inv_mem h2
    rw [← SetLike.mem_coe, hH] at h3
    exact hhalf _ (by simp) h3
  refine ⟨?_, ⟨fun a b => add_pos, lt_irrefl 0, by norm_num, ?_⟩, hQ,
    fun G _ S hne hmul hfin => closed_finite_order S hne hmul hfin, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨hne, hmul, _, hno⟩ := hQ
    exact hno (h ℚˣ _ hne hmul)
  · rintro ⟨H, hH⟩
    have := H.zero_mem
    rw [← SetLike.mem_coe, hH] at this
    exact lt_irrefl (0 : ℤ) this
  · intro G _ S hne hmul hno
    have : ¬ ∀ a ∈ S, IsOfFinOrder a := fun h => hno (closed_finite_order S hne hmul h)
    push Not at this
    obtain ⟨a, ha, hinf⟩ := this
    have hpow : ∀ n : ℕ, a ^ (n + 1) ∈ S := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ ha
    have hinj : Function.Injective (fun n : ℕ => a ^ (n + 1)) := by
      intro m n h
      have := injective_pow_iff_not_isOfFinOrder.mpr hinf h
      omega
    exact ⟨Set.infinite_of_injective_forall_mem hinj hpow, a, ha, hinf, hpow, hinj⟩
  · refine ⟨?_, fun n hn => by simp; omega, fun n hn => by simp⟩
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    simp at h
    omega
  · refine ⟨fun x (hx : 0 < x) => show 0 < 1 + x by omega,
      fun x _ y _ h => by simpa using h, ?_⟩
    rintro ⟨x, hx, h⟩
    have h0 : (0 : ℤ) < x := hx
    have h' : 1 + x = 1 := h
    omega

/-- Atom `grp.foundations.false-closed-subset-keeps-the-neutral-element.witness`. -/
theorem closed_subset_loses_neutral :
    (¬ ∀ (M : Type) [Monoid M] (S : Set M), (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (1 : M) ∈ S) ∧
    (¬ ∀ (M : Type) [Monoid M] (S : Set M), (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      ∃ e ∈ S, ∀ b ∈ S, e * b = b ∧ b * e = b) ∧
    (∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧ (¬ (0 : ℤ) < 0) ∧
    (∀ e : ℤ, 1 + e = 1 → e = 0) ∧
    (¬ ∃ e : ℤ, 0 < e ∧ ∀ b : ℤ, 0 < b → e + b = b ∧ b = b + e) ∧
    (∀ (G : Type*) [Group G] (S : Set G), S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      (∀ a ∈ S, a⁻¹ ∈ S) → (1 : G) ∈ S) ∧
    (∃ S : Set ℤ, (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
      ∃ e ∈ S, (∀ b ∈ S, e * b = b ∧ b * e = b) ∧ e ≠ 1) ∧
    (∀ (M : Type*) [Monoid M] (S : Set M), (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (1 : M) ∈ S →
      ∃ e ∈ S, ∀ b ∈ S, e * b = b ∧ b * e = b) := by
  have hno : ¬ ∃ e : ℤ, 0 < e ∧ ∀ b : ℤ, 0 < b → e + b = b ∧ b = b + e := by
    rintro ⟨e, he, h⟩
    have := (h 1 one_pos).1
    omega
  let P : Set (Multiplicative ℤ) := {x | 0 < Multiplicative.toAdd x}
  have hP : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P := fun a ha b hb => add_pos (α := ℤ) ha hb
  refine ⟨?_, ?_, fun a b => add_pos, lt_irrefl 0, fun e h => by omega, hno, ?_, ?_,
    fun M _ S _ h => ⟨1, h, fun b _ => ⟨one_mul b, mul_one b⟩⟩⟩
  · intro h
    exact lt_irrefl (0 : ℤ) (h (Multiplicative ℤ) P hP)
  · intro h
    obtain ⟨e, he, h'⟩ := h (Multiplicative ℤ) P hP
    apply hno
    refine ⟨Multiplicative.toAdd e, he, fun b hb => ?_⟩
    have := h' (Multiplicative.ofAdd b) hb
    exact ⟨congrArg Multiplicative.toAdd this.1, (congrArg Multiplicative.toAdd this.2).symm⟩
  · rintro G _ S ⟨h, hh⟩ hmul hinv
    simpa using hmul h hh _ (hinv h hh)
  · refine ⟨{0}, by simp, 0, rfl, by simp, by norm_num⟩

/-! ## Closure under two intersections -/

open AddSubgroup

theorem fg_of_le_zmultiples {K : AddSubgroup ℚ} {c : ℚ} (h : K ≤ zmultiples c) :
    ∃ d : ℤ, K = zmultiples (d • c) := by
  obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    (inferInstance : IsAddCyclic (K.comap (zmultiplesHom ℚ c)))
  refine ⟨d, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := mem_zmultiples_iff.mp (h hx)
    have hk : k ∈ K.comap (zmultiplesHom ℚ c) := by simpa using hx
    rw [← hd, mem_zmultiples_iff] at hk
    obtain ⟨m, rfl⟩ := hk
    exact mem_zmultiples_iff.mpr ⟨m, by rw [smul_assoc]⟩
  · rw [zmultiples_le]
    have : d ∈ K.comap (zmultiplesHom ℚ c) := by
      rw [← hd]; exact mem_zmultiples d
    simpa using this

theorem fg_zmultiples (c : ℚ) : (zmultiples c).FG :=
  (AddSubgroup.fg_iff _).mpr ⟨{c}, (zmultiples_eq_closure c).symm, Set.finite_singleton _⟩

theorem isFinGen_of_fg {H : AddSubgroup ℚ} (h : H.FG) :
    Arche.Lessons.GroupProofs.Foundations.RationalSubgroups.IsFinGen H := by
  obtain ⟨S, hS, hf⟩ := (AddSubgroup.fg_iff H).mp h
  exact ⟨hf.toFinset, by simpa using hS⟩

theorem fg_cyc {H : AddSubgroup ℚ} (h : H.FG) : ∃ c : ℚ, H = zmultiples c := by
  obtain ⟨c, hc, _⟩ :=
    Arche.Lessons.GroupProofs.Foundations.RationalSubgroups.rationals_not_finitely_generated.1 H (isFinGen_of_fg h)
  exact ⟨c, hc⟩

theorem top_not_fg : ¬ (⊤ : AddSubgroup ℚ).FG := fun h =>
  Arche.Lessons.GroupProofs.Foundations.RationalSubgroups.rationals_not_finitely_generated.2
    (isFinGen_of_fg h)

theorem fg_of_le {K H : AddSubgroup ℚ} (hH : H.FG) (h : K ≤ H) : K.FG := by
  obtain ⟨c, rfl⟩ := fg_cyc hH
  obtain ⟨d, hd⟩ := fg_of_le_zmultiples h
  rw [hd]; exact fg_zmultiples _

/-- The finitely generated subgroups of `ℚ`, as subsets. -/
def Fam : Set (Set ℚ) := {A | ∃ H : AddSubgroup ℚ, H.FG ∧ (H : Set ℚ) = A}

/-- The cofinite subsets of `ℕ`. -/
def Cof : Set (Set ℕ) := {A | Aᶜ.Finite}

/-- Atom `grp.foundations.false-closure-under-two-intersections-suffices.witness`. -/
theorem two_intersections_not_complete :
    (¬ ∀ (α : Type) (F : Set (Set α)), (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
      ∀ S : Set F, ∃ x : F, IsLUB S x) ∧
    (¬ ∀ (α : Type) (F : Set (Set α)), Set.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
      ∀ S : Set F, ∃ x : F, IsLUB S x) ∧
    (∀ H : AddSubgroup ℚ, H.FG → ∃ c : ℚ, H = zmultiples c) ∧
    (∀ A ∈ Fam, ∀ B ∈ Fam, A ∩ B ∈ Fam) ∧
    (∀ H K : AddSubgroup ℚ, H.FG → K.FG → (H ⊓ K).FG ∧ (H ⊔ K).FG) ∧
    (∀ A B : Fam, (∃ x : Fam, IsGLB {A, B} x ∧ (x : Set ℚ) = (A : Set ℚ) ∩ B) ∧
      ∃ y : Fam, IsLUB {A, B} y) ∧
    (∀ T : Set (Set ℚ), T.Nonempty → T ⊆ Fam → ⋂₀ T ∈ Fam) ∧
    (⋂₀ (∅ : Set (Set ℚ)) ∉ Fam) ∧
    (∀ H : AddSubgroup ℚ, H.FG → ¬ ∀ n : ℕ, 1 ≤ n → zmultiples (1 / n : ℚ) ≤ H) ∧
    (¬ ∃ x : Fam, IsLUB {A : Fam | ∃ n : ℕ, 1 ≤ n ∧
      (A : Set ℚ) = (zmultiples (1 / n : ℚ) : Set ℚ)} x) ∧
    (Set.univ ∈ Cof ∧ (∀ A ∈ Cof, ∀ B ∈ Cof, A ∩ B ∈ Cof) ∧
      (∀ n : ℕ, Set.Ioi n ∈ Cof) ∧ ⋂ n : ℕ, Set.Ioi n = ∅ ∧ ∅ ∉ Cof ∧
      (¬ ∃ L ∈ Cof, ∀ n : ℕ, L ⊆ Set.Ioi n) ∧
      (¬ ∃ x : Cof, IsGLB {A : Cof | ∃ n : ℕ, (A : Set ℕ) = Set.Ioi n} x)) := by
  have hinter : ∀ A ∈ Fam, ∀ B ∈ Fam, A ∩ B ∈ Fam := by
    rintro A ⟨H, hH, rfl⟩ B ⟨K, _, rfl⟩
    exact ⟨H ⊓ K, fg_of_le hH inf_le_left, rfl⟩
  have hsup : ∀ H K : AddSubgroup ℚ, H.FG → K.FG → (H ⊔ K).FG := by
    intro H K hH hK
    obtain ⟨s, hs, hsf⟩ := (AddSubgroup.fg_iff H).mp hH
    obtain ⟨t, ht, htf⟩ := (AddSubgroup.fg_iff K).mp hK
    exact (AddSubgroup.fg_iff _).mpr ⟨s ∪ t, by rw [AddSubgroup.closure_union, hs, ht], hsf.union htf⟩
  have hno : ∀ H : AddSubgroup ℚ, H.FG → ¬ ∀ n : ℕ, 1 ≤ n → zmultiples (1 / n : ℚ) ≤ H := by
    intro H hH h
    have : H = ⊤ := by
      rw [AddSubgroup.eq_top_iff']
      intro q
      have h1 : (1 / q.den : ℚ) ∈ H := h q.den q.pos (mem_zmultiples _)
      have h2 := H.zsmul_mem h1 q.num
      rwa [zsmul_eq_mul, mul_one_div, Rat.num_div_den] at h2
    exact top_not_fg (this ▸ hH)
  have hnolub : ¬ ∃ x : Fam, IsLUB {A : Fam | ∃ n : ℕ, 1 ≤ n ∧
      (A : Set ℚ) = (zmultiples (1 / n : ℚ) : Set ℚ)} x := by
    rintro ⟨⟨_, H, hH, rfl⟩, hx⟩
    apply hno H hH
    intro n hn
    have := hx.1 (show (⟨(zmultiples (1 / n : ℚ) : Set ℚ), _, fg_zmultiples _, rfl⟩ : Fam) ∈ _ from
      ⟨n, hn, rfl⟩)
    exact this
  have c1 : Set.univ ∈ Cof := by simp [Cof]
  have c2 : ∀ A ∈ Cof, ∀ B ∈ Cof, A ∩ B ∈ Cof := by
    intro A hA B hB
    change (A ∩ B)ᶜ.Finite
    rw [Set.compl_inter]; exact Set.Finite.union hA hB
  have c3 : ∀ n : ℕ, Set.Ioi n ∈ Cof := by
    intro n
    change (Set.Ioi n)ᶜ.Finite
    rw [Set.compl_Ioi]; exact Set.finite_Iic n
  have c4 : ⋂ n : ℕ, Set.Ioi n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact lt_irrefl x (Set.mem_iInter.mp hx x)
  have c5 : (∅ : Set ℕ) ∉ Cof := by
    change ¬ (∅ : Set ℕ)ᶜ.Finite
    rw [Set.compl_empty]; exact Set.infinite_univ
  have c6 : ¬ ∃ L ∈ Cof, ∀ n : ℕ, L ⊆ Set.Ioi n := by
    rintro ⟨L, hL, h⟩
    have : L = ∅ := by
      apply Set.subset_empty_iff.mp
      rw [← c4]; exact Set.subset_iInter h
    exact c5 (this ▸ hL)
  have c7 : ¬ ∃ x : Cof, IsGLB {A : Cof | ∃ n : ℕ, (A : Set ℕ) = Set.Ioi n} x := by
    rintro ⟨x, hx⟩
    refine c6 ⟨x, x.2, fun n => ?_⟩
    exact hx.1 (show (⟨Set.Ioi n, c3 n⟩ : Cof) ∈ _ from ⟨n, rfl⟩)
  have cbot : ¬ ∃ x : Cof, IsLUB (∅ : Set Cof) x := by
    rintro ⟨x, hx⟩
    refine c6 ⟨x, x.2, fun n => ?_⟩
    exact hx.2 (show (⟨Set.Ioi n, c3 n⟩ : Cof) ∈ upperBounds ∅ by simp)
  refine ⟨fun h => hnolub (h ℚ Fam hinter _), fun h => cbot (h ℕ Cof c1 c2 _),
    fun H hH => fg_cyc hH, hinter, fun H K hH hK => ⟨fg_of_le hH inf_le_left, hsup H K hH hK⟩,
    ?_, ?_, ?_, hno, hnolub, c1, c2, c3, c4, c5, c6, c7⟩
  · intro A B
    constructor
    · refine ⟨⟨_, hinter _ A.2 _ B.2⟩, ?_, rfl⟩
      constructor
      · rintro C (rfl | rfl)
        · exact Set.inter_subset_left (s := (C : Set ℚ))
        · exact Set.inter_subset_right (t := (C : Set ℚ))
      · intro C hC
        exact Set.subset_inter (hC (Set.mem_insert _ _))
          (hC (Set.mem_insert_of_mem _ rfl))
    · obtain ⟨_, H, hH, rfl⟩ := A
      obtain ⟨_, K, hK, rfl⟩ := B
      refine ⟨⟨_, H ⊔ K, hsup H K hH hK, rfl⟩, ?_, ?_⟩
      · rintro C (rfl | rfl)
        · exact (le_sup_left : H ≤ H ⊔ K)
        · exact (le_sup_right : K ≤ H ⊔ K)
      · rintro ⟨_, L, hL, rfl⟩ hC
        have h1 : H ≤ L := hC (Set.mem_insert _ _)
        have h2 : K ≤ L := hC (Set.mem_insert_of_mem _ rfl)
        exact (sup_le h1 h2 : H ⊔ K ≤ L)
  · rintro T ⟨A, hA⟩ hT
    choose H hH hHA using hT
    let M : AddSubgroup ℚ := ⨅ (B : Set ℚ) (hB : B ∈ T), H hB
    have hM : (M : Set ℚ) = ⋂₀ T := by
      rw [Set.sInter_eq_biInter]
      simp only [M, AddSubgroup.coe_iInf]
      exact Set.iInter_congr fun B => Set.iInter_congr fun hB => hHA hB
    refine ⟨M, fg_of_le (hH hA) ?_, hM⟩
    exact iInf₂_le A hA
  · rintro ⟨H, hH, h⟩
    rw [Set.sInter_empty, AddSubgroup.coe_eq_univ] at h
    exact top_not_fg (h ▸ hH)

/-! ## Commutative is not associative -/

def mean (a b : ℚ) : ℚ := (a + b) / 2
def absDiff (a b : ℤ) : ℤ := |a - b|

/-- Atom `grp.foundations.false-commutative-implies-associative.witness`. -/
theorem commutative_not_associative :
    (¬ ∀ (α : Type) (op : α → α → α), (∀ a b, op a b = op b a) →
      ∀ a b c, op (op a b) c = op a (op b c)) ∧
    ((∀ a b, mean a b = mean b a) ∧ mean (mean 0 0) 4 = 2 ∧ mean 0 4 = 2 ∧
      mean 0 (mean 0 4) = 1 ∧ mean 0 2 = 1) ∧
    ((∀ a b, absDiff a b = absDiff b a) ∧ absDiff (absDiff 1 2) 3 = 2 ∧
      absDiff 1 (absDiff 2 3) = 0) ∧
    (∀ (α : Type*) (op : α → α → α), (∀ a b, op a b = op b a) → ∀ a b c,
      op (op a b) c = op c (op a b) ∧ op (op a b) c = op (op b a) c ∧
      op (op a b) c = op c (op b a)) ∧
    ((∀ f g h : Fin 2 → Fin 2, (f ∘ g) ∘ h = f ∘ (g ∘ h)) ∧
      ∃ f g : Fin 2 → Fin 2, f ∘ g ≠ g ∘ f) := by
  have hm : (∀ a b, mean a b = mean b a) ∧ mean (mean 0 0) 4 = 2 ∧ mean 0 4 = 2 ∧
      mean 0 (mean 0 4) = 1 ∧ mean 0 2 = 1 := by
    refine ⟨fun a b => by simp only [mean, add_comm], ?_, ?_, ?_, ?_⟩ <;> norm_num [mean]
  refine ⟨?_, hm, ?_, ?_, fun _ _ _ => rfl,
    fun _ => 0, fun _ => 1, fun h => absurd (congrFun h 0) (by decide)⟩
  · intro h
    have := h ℚ (fun a b => (a + b) / 2) (fun a b => by rw [add_comm]) 0 0 4
    norm_num at this
  · exact ⟨fun a b => abs_sub_comm a b, by decide, by decide⟩
  · intro α op h a b c
    refine ⟨h _ _, by rw [h a b], by rw [h (op a b) c, h a b]⟩

end Arche.Lessons.Sol.L1.B01
