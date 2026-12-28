import Mathlib
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table
import Arche.Lessons.Catalogue.Sylow.OrderTwicePrime
import Arche.Lessons.PGroups.Order16Models
import Arche.Lessons.Nilpotent.DihedralLowerSeries

/-!
Solutions of the nilpotent group exercises 6 to 13 (lane 6, batch B27).
`γ_n(G)` is `(⊤ : Subgroup G).lowerCentralSeries (n - 1)`.
-/

namespace Arche.Lessons.Sol.L6.B27

open Subgroup
open scoped commutatorElement

set_option maxRecDepth 4000

/-! ### General facts -/

/-- A set of commutators of its own members with anything stays in every term of the lower series. -/
lemma mem_lcs_of_self_commutators {G : Type*} [Group G] (S : Set G)
    (h : ∀ x ∈ S, ∃ y ∈ S, ∃ g : G, x = ⁅y, g⁆) :
    ∀ n, ∀ x ∈ S, x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  intro n
  induction n with
  | zero => intro x _; rw [lowerCentralSeries_zero]; exact mem_top x
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, g, rfl⟩ := h x hx
    exact commutator_mem_commutator (ih y hy) (mem_top g)

lemma not_nilpotent_of_self_commutators {G : Type*} [Group G] (S : Set G)
    (h : ∀ x ∈ S, ∃ y ∈ S, ∃ g : G, x = ⁅y, g⁆) (ne : ∃ x ∈ S, x ≠ 1) :
    ¬ Group.IsNilpotent G := by
  intro hn
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hn
  obtain ⟨x, hx, hx1⟩ := ne
  have := mem_lcs_of_self_commutators S h n x hx
  rw [hn, mem_bot] at this
  exact hx1 this

lemma nil_of_equiv {G H : Type*} [Group G] [Group H] [Group.IsNilpotent H] (e : G ≃* H) :
    Group.IsNilpotent G :=
  Group.nilpotent_of_mulEquiv e.symm

lemma nil_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) : Group.IsNilpotent G :=
  let _ : CommGroup G := { ‹Group G› with mul_comm := h }
  inferInstance

lemma nil_of_card_prime_pow {G : Type*} [Group G] [Finite G] (p k : ℕ) [Fact p.Prime]
    (h : Nat.card G = p ^ k) : Group.IsNilpotent G :=
  (IsPGroup.of_card h).isNilpotent

/-! ### Exercise 6 -/

lemma not_nil_D3 : ¬ Group.IsNilpotent (DihedralGroup 3) :=
  not_nilpotent_of_self_commutators {x | x = .r 1 ∨ x = .r 2}
    (by
      have : ∀ x : DihedralGroup 3, (x = .r 1 ∨ x = .r 2) →
          ∃ y : DihedralGroup 3, (y = .r 1 ∨ y = .r 2) ∧ ∃ g, x = ⁅y, g⁆ := by decide
      exact this)
    ⟨.r 1, .inl rfl, by decide⟩

lemma not_nil_D5 : ¬ Group.IsNilpotent (DihedralGroup 5) :=
  not_nilpotent_of_self_commutators {x | x = .r 1 ∨ x = .r 2 ∨ x = .r 3 ∨ x = .r 4}
    (by
      have : ∀ x : DihedralGroup 5, (x = .r 1 ∨ x = .r 2 ∨ x = .r 3 ∨ x = .r 4) →
          ∃ y : DihedralGroup 5, (y = .r 1 ∨ y = .r 2 ∨ y = .r 3 ∨ y = .r 4) ∧
            ∃ g, x = ⁅y, g⁆ := by decide
      exact this)
    ⟨.r 1, .inl rfl, by decide⟩

lemma not_nil_D6 : ¬ Group.IsNilpotent (DihedralGroup 6) :=
  not_nilpotent_of_self_commutators {x | x = .r 2 ∨ x = .r 4}
    (by
      have : ∀ x : DihedralGroup 6, (x = .r 2 ∨ x = .r 4) →
          ∃ y : DihedralGroup 6, (y = .r 2 ∨ y = .r 4) ∧ ∃ g, x = ⁅y, g⁆ := by decide
      exact this)
    ⟨.r 2, .inl rfl, by decide⟩

lemma not_nil_Dic3 : ¬ Group.IsNilpotent (QuaternionGroup 3) :=
  not_nilpotent_of_self_commutators {x | x = .a 2 ∨ x = .a 4}
    (by
      have : ∀ x : QuaternionGroup 3, (x = .a 2 ∨ x = .a 4) →
          ∃ y : QuaternionGroup 3, (y = .a 2 ∨ y = .a 4) ∧ ∃ g, x = ⁅y, g⁆ := by decide
      exact this)
    ⟨.a 2, .inl rfl, by decide⟩

abbrev A4 := alternatingGroup (Fin 4)

lemma not_nil_A4 : ¬ Group.IsNilpotent A4 :=
  not_nilpotent_of_self_commutators {x : A4 | x ^ 2 = 1 ∧ x ≠ 1}
    (by
      have : ∀ x : A4, (x ^ 2 = 1 ∧ x ≠ 1) →
          ∃ y : A4, (y ^ 2 = 1 ∧ y ≠ 1) ∧ ∃ g : A4, x = y * g * y⁻¹ * g⁻¹ := by decide +kernel
      exact this)
    (by
      have : ∃ x : A4, (x ^ 2 = 1 ∧ x ≠ 1) ∧ x ≠ 1 := by decide +kernel
      exact this)

lemma centre_orders :
    Nat.card (center (DihedralGroup 3)) = 1 ∧ Nat.card (center (DihedralGroup 5)) = 1 ∧
    Nat.card (center A4) = 1 ∧ Nat.card (center (DihedralGroup 6)) = 2 ∧
    Nat.card (center (QuaternionGroup 3)) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

/-- x.grp.nilpotent.nilpotent-groups.06.solution -/
theorem non_nilpotent_up_to_twelve :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 12 → ¬ Group.IsNilpotent G →
      Nonempty (G ≃* DihedralGroup 3) ∨ Nonempty (G ≃* DihedralGroup 5) ∨
      Nonempty (G ≃* A4) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
      Nonempty (G ≃* QuaternionGroup 3)) ∧
    (¬ Group.IsNilpotent (DihedralGroup 3) ∧ ¬ Group.IsNilpotent (DihedralGroup 5) ∧
      ¬ Group.IsNilpotent A4 ∧ ¬ Group.IsNilpotent (DihedralGroup 6) ∧
      ¬ Group.IsNilpotent (QuaternionGroup 3)) ∧
    (Nat.card (DihedralGroup 3) = 6 ∧ Nat.card (DihedralGroup 5) = 10 ∧ Nat.card A4 = 12 ∧
      Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (QuaternionGroup 3) = 12) ∧
    (IsEmpty (A4 ≃* DihedralGroup 6) ∧ IsEmpty (A4 ≃* QuaternionGroup 3) ∧
      IsEmpty (DihedralGroup 6 ≃* QuaternionGroup 3)) ∧
    (Nat.card (center (DihedralGroup 3)) = 1 ∧ Nat.card (center (DihedralGroup 5)) = 1 ∧
      Nat.card (center A4) = 1 ∧ Nat.card (center (DihedralGroup 6)) = 2 ∧
      Nat.card (center (QuaternionGroup 3)) = 2) := by
  refine ⟨?_, ⟨not_nil_D3, not_nil_D5, not_nil_A4, not_nil_D6, not_nil_Dic3⟩, ?_, ?_,
    centre_orders⟩
  · intro G _ _ hle hnil
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have h11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have pos : 0 < Nat.card G := Nat.card_pos
    have key : ∀ n, Nat.card G = n → n ≤ 12 → 0 < n →
        Nonempty (G ≃* DihedralGroup 3) ∨ Nonempty (G ≃* DihedralGroup 5) ∨
        Nonempty (G ≃* A4) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
        Nonempty (G ≃* QuaternionGroup 3) := by
      intro n hn hn12 hn0
      interval_cases n
      · exact absurd (nil_of_card_prime_pow (G := G) 2 0 (by simpa using hn)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 2 1 (by simpa using hn)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 3 1 (by simpa using hn)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 2 2 (by rw [hn]; norm_num)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 5 1 (by simpa using hn)) hnil
      · rcases (((Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate Nat.prime_three
            (by norm_num)).1 G (by rw [hn])).1) with ⟨⟨e⟩⟩ | h
        · exact absurd (nil_of_equiv e) hnil
        · exact .inl h
      · exact absurd (nil_of_card_prime_pow (G := G) 7 1 (by simpa using hn)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 2 3 (by rw [hn]; norm_num)) hnil
      · exact absurd (nil_of_card_prime_pow (G := G) 3 2 (by rw [hn]; norm_num)) hnil
      · rcases (((Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate Nat.prime_five
            (by norm_num)).1 G (by rw [hn])).1) with ⟨⟨e⟩⟩ | h
        · exact absurd (nil_of_equiv e) hnil
        · exact .inr (.inl h)
      · exact absurd (nil_of_card_prime_pow (G := G) 11 1 (by simpa using hn)) hnil
      · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
        rcases (Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table.classification hn P).2.2
          with ⟨_, _, _, _, h⟩ | ⟨_, h⟩
        · exact .inr (.inr (.inl h))
        rcases h with ⟨_, _, ⟨_, ⟨e⟩⟩ | ⟨_, h⟩⟩ | ⟨_, _, ⟨_, ⟨e⟩⟩ | ⟨_, h⟩⟩
        · exact absurd (nil_of_equiv e) hnil
        · exact .inr (.inr (.inr (.inr h)))
        · exact absurd (nil_of_equiv e) hnil
        · exact .inr (.inr (.inr (.inl h)))
    exact key _ rfl hle pos
  · refine ⟨DihedralGroup.nat_card, DihedralGroup.nat_card, ?_, DihedralGroup.nat_card, ?_⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · have sq : ∀ {H K : Type} [Group H] [Group K], Nat.card {x : H // x ^ 2 = 1} ≠
        Nat.card {x : K // x ^ 2 = 1} → IsEmpty (H ≃* K) := by
      intro H K _ _ h
      refine ⟨fun e => h (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_))⟩
      change x ^ 2 = 1 ↔ e x ^ 2 = 1
      rw [← map_pow, map_eq_one_iff e e.injective]
    have a : Nat.card {x : A4 // x ^ 2 = 1} = 4 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have d : Nat.card {x : DihedralGroup 6 // x ^ 2 = 1} = 8 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have q : Nat.card {x : QuaternionGroup 3 // x ^ 2 = 1} = 2 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    exact ⟨sq (by omega), sq (by omega), sq (by omega)⟩

/-! ### The rule of Exercise 13 -/

section Rule

variable {G : Type*} [Group G] {a g : G} {u : ℤ}

lemma conj_zpow_out (hA : (zpowers a).index = 2) (hg : g ∉ zpowers a) (hu : g⁻¹ * a * g = a ^ u)
    {h : G} (hh : h ∉ zpowers a) (m : ℤ) : h * a ^ m * h⁻¹ = a ^ (u * m) := by
  have g2 : g * g ∈ zpowers a := (mul_mem_iff_of_index_two hA).2 (iff_of_false hg hg)
  have hb : h * g⁻¹ ∈ zpowers a :=
    (mul_mem_iff_of_index_two hA).2 (iff_of_false hh (by rwa [inv_mem_iff]))
  have comm : ∀ x ∈ zpowers a, x * a * x⁻¹ = a := by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    rw [(Commute.zpow_self a k).eq, mul_inv_cancel_right]
  have gag : g * a * g⁻¹ = a ^ u := by
    have e : g * a * g⁻¹ = g⁻¹ * ((g * g) * a * (g * g)⁻¹) * g := by group
    rw [e, comm _ g2, hu]
  have hah : h * a * h⁻¹ = a ^ u := by
    have e : h * a * h⁻¹ = (h * g⁻¹) * (g * a * g⁻¹) * (h * g⁻¹)⁻¹ := by group
    rw [e, gag]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hb
    rw [← hk, ← zpow_add, ← zpow_neg, ← zpow_add]
    congr 1; ring
  rw [← conj_zpow, hah, ← zpow_mul]

lemma series_rule (hA : (zpowers a).index = 2) (hg : g ∉ zpowers a) (hu : g⁻¹ * a * g = a ^ u) :
    ∀ n, 1 ≤ n → (⊤ : Subgroup G).lowerCentralSeries n = zpowers (a ^ ((u - 1) ^ n)) := by
  have out := fun {h : G} (hh : h ∉ zpowers a) (m : ℤ) => conj_zpow_out hA hg hu hh m
  have inn : ∀ {h : G}, h ∈ zpowers a → ∀ m : ℤ, h * a ^ m * h⁻¹ = a ^ m := by
    intro h hh m
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    rw [zpow_mul_comm a k m, mul_inv_cancel_right]
  have gen : ∀ j : ℤ, ⁅g, a ^ j⁆ = a ^ ((u - 1) * j) := by
    intro j
    rw [commutatorElement_def, out hg, ← zpow_neg, ← zpow_add]
    congr 1; ring
  have normal : ∀ j : ℤ, (zpowers (a ^ j)).Normal := by
    intro j
    refine ⟨fun x hx h => ?_⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    rw [← zpow_mul]
    by_cases hh : h ∈ zpowers a
    · rw [inn hh]; exact mem_zpowers_iff.2 ⟨k, by rw [← zpow_mul]⟩
    · rw [out hh]; refine mem_zpowers_iff.2 ⟨u * k, ?_⟩
      rw [← zpow_mul]; congr 1; ring
  have base : (⊤ : Subgroup G).lowerCentralSeries 1 = zpowers (a ^ (u - 1)) := by
    have e1 : (⊤ : Subgroup G).lowerCentralSeries 1 = ⁅(⊤ : Subgroup G), ⊤⁆ := rfl
    rw [e1]
    have := normal (u - 1)
    apply le_antisymm
    · let f := QuotientGroup.mk' (zpowers (a ^ (u - 1)))
      have top : closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) = ⊤ := by
        rw [eq_top_iff]
        rintro x -
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (zpowers (a ^ (u - 1))) x
        have ha : f a ∈ closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) :=
          subset_closure (Set.mem_insert _ _)
        have hg' : f g ∈ closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) :=
          subset_closure (Set.mem_insert_of_mem _ rfl)
        have pw : ∀ z ∈ zpowers a, f z ∈ closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) := by
          intro z hz
          obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hz
          rw [map_zpow]; exact zpow_mem ha k
        change f y ∈ _
        by_cases hy : y ∈ zpowers a
        · exact pw y hy
        · have : y * g⁻¹ ∈ zpowers a :=
            (mul_mem_iff_of_index_two hA).2 (iff_of_false hy (by rwa [inv_mem_iff]))
          have := mul_mem (pw _ this) hg'
          rwa [← map_mul, inv_mul_cancel_right] at this
      have com : Commute (f g) (f a) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        have := gen 1
        rw [zpow_one, mul_one] at this
        rw [this]
        exact (QuotientGroup.eq_one_iff _).2 (mem_zpowers _)
      have : IsMulCommutative (closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1))))) := by
        apply isMulCommutative_closure
        rintro x (rfl | rfl) y (rfl | rfl) ne
        · exact absurd rfl ne
        · exact com.symm
        · exact com
        · exact absurd rfl ne
      rw [commutator_le]
      intro p _ q _
      rw [← QuotientGroup.eq_one_iff]
      change f ⁅p, q⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      have hp : f p ∈ closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) := by
        rw [top]; trivial
      have hq : f q ∈ closure ({f a, f g} : Set (G ⧸ zpowers (a ^ (u - 1)))) := by
        rw [top]; trivial
      have := this.is_comm.comm ⟨_, hp⟩ ⟨_, hq⟩
      exact congrArg Subtype.val this
    · rw [zpowers_le]
      have := gen 1
      rw [zpow_one, mul_one] at this
      rw [← this]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [base, pow_one]
  | succ n hn ih =>
    change ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = _
    rw [ih, pow_succ']
    set j := (u - 1) ^ n
    apply le_antisymm
    · rw [commutator_le]
      intro p hp q _
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hp
      rw [← zpow_mul, commutatorElement_def]
      by_cases hq : q ∈ zpowers a
      · have : a ^ (j * k) * q * (a ^ (j * k))⁻¹ * q⁻¹ = a ^ (j * k) * (q * a ^ (-(j * k)) * q⁻¹) := by
          group
        rw [this, inn hq, ← zpow_add, add_neg_cancel, zpow_zero]
        exact one_mem _
      · have : a ^ (j * k) * q * (a ^ (j * k))⁻¹ * q⁻¹ = a ^ (j * k) * (q * a ^ (-(j * k)) * q⁻¹) := by
          group
        rw [this, out hq, ← zpow_add]
        refine mem_zpowers_iff.2 ⟨-k, ?_⟩
        rw [← zpow_mul]; congr 1; ring
    · rw [zpowers_le, ← gen, commutator_comm]
      exact commutator_mem_commutator (mem_top _) (mem_zpowers _)

lemma bot_iff (hA : (zpowers a).index = 2) (hg : g ∉ zpowers a) (hu : g⁻¹ * a * g = a ^ u)
    (n : ℕ) (hn : 1 ≤ n) :
    (⊤ : Subgroup G).lowerCentralSeries n = ⊥ ↔ (orderOf a : ℤ) ∣ (u - 1) ^ n := by
  rw [series_rule hA hg hu n hn, zpowers_eq_bot, orderOf_dvd_iff_zpow_eq_one]

lemma nil_iff (hA : (zpowers a).index = 2) (hg : g ∉ zpowers a) (hu : g⁻¹ * a * g = a ^ u) :
    Group.IsNilpotent G ↔ ∃ n, (orderOf a : ℤ) ∣ (u - 1) ^ n := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, (bot_iff hA hg hu (n + 1) (by omega)).1 ?_⟩
    exact le_bot_iff.1 (hn ▸ Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ n))
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (bot_iff hA hg hu (n + 1) (by omega)).2 (hn.trans (pow_dvd_pow _ (by omega)))⟩

lemma class_eq [Nontrivial G] (hA : (zpowers a).index = 2) (hg : g ∉ zpowers a)
    (hu : g⁻¹ * a * g = a ^ u) (k : ℕ) (hk : 1 ≤ k) (h1 : (orderOf a : ℤ) ∣ (u - 1) ^ k)
    (h2 : k = 1 ∨ ¬ (orderOf a : ℤ) ∣ (u - 1) ^ (k - 1)) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = k := by
  have hn : Group.IsNilpotent G := (nil_iff hA hg hu).2 ⟨k, h1⟩
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 ((bot_iff hA hg hu k hk).2 h1)
  · by_contra h
    have : (⊤ : Subgroup G).lowerCentralSeries (k - 1) = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega)
    rcases h2 with rfl | h2
    · rw [show 1 - 1 = 0 from rfl, lowerCentralSeries_zero] at this
      exact top_ne_bot this
    · rcases Nat.lt_or_ge (k - 1) 1 with h0 | h0
      · rw [show k - 1 = 0 by omega, lowerCentralSeries_zero] at this
        exact top_ne_bot this
      · exact h2 ((bot_iff hA hg hu _ h0).1 this)

end Rule

/-- The arithmetic form of the rule. -/
lemma dvd_pow_iff_primes (l : ℕ) (hl : 0 < l) (m : ℤ) :
    (∃ n, (l : ℤ) ∣ m ^ n) ↔ ∀ p : ℕ, p.Prime → p ∣ l → (p : ℤ) ∣ m := by
  constructor
  · rintro ⟨n, hn⟩ p hp hpl
    have : (p : ℤ) ∣ m ^ n := (Int.natCast_dvd_natCast.2 hpl).trans hn
    exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow this
  · intro h
    refine ⟨l, ?_⟩
    rw [Int.natCast_dvd, Int.natAbs_pow]
    rcases eq_or_ne m.natAbs 0 with h0 | h0
    · rw [h0, zero_pow hl.ne']; exact dvd_zero _
    rw [← Nat.factorization_le_iff_dvd hl.ne' (pow_ne_zero _ h0), Nat.factorization_pow]
    intro p
    rcases Nat.eq_zero_or_pos (l.factorization p) with h1 | h1
    · rw [h1]; exact Nat.zero_le _
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h1.ne')
    have hpl : p ∣ l := Nat.dvd_of_factorization_pos h1.ne'
    have hpm : p ∣ m.natAbs := Int.natCast_dvd.1 (h p hp hpl)
    have : 1 ≤ m.natAbs.factorization p := hp.factorization_pos_of_dvd h0 hpm
    have := Nat.factorization_lt p hl.ne'
    simp only [Finsupp.smul_apply, smul_eq_mul]
    calc l.factorization p ≤ l * 1 := by omega
      _ ≤ l * m.natAbs.factorization p := Nat.mul_le_mul_left _ ‹1 ≤ _›

lemma dvd_two_pow_iff (l : ℕ) (c : ℕ) : (l : ℤ) ∣ (-1 - 1) ^ c ↔ l ∣ 2 ^ c := by
  rw [show (-1 - 1 : ℤ) = -2 by norm_num, neg_pow, (isUnit_one.neg.pow c).dvd_mul_left]
  exact_mod_cast Iff.rfl

lemma index_two {G : Type*} [Group G] {a : G} {l : ℕ} (hl : 0 < l) (ha : orderOf a = l)
    (hG : Nat.card G = 2 * l) : (zpowers a).index = 2 := by
  have := (zpowers a).card_mul_index
  rw [Nat.card_zpowers, ha, hG, mul_comm 2] at this
  exact Nat.eq_of_mul_eq_mul_left hl this

/-! #### Dihedral groups -/

section Dihedral

variable (n : ℕ) [NeZero n]

lemma D_data : (zpowers (DihedralGroup.r 1 : DihedralGroup n)).index = 2 ∧
    (DihedralGroup.sr 0 : DihedralGroup n) ∉ zpowers (DihedralGroup.r 1) ∧
    (DihedralGroup.sr 0 : DihedralGroup n)⁻¹ * .r 1 * .sr 0 = (.r 1) ^ (-1 : ℤ) := by
  refine ⟨index_two (Nat.pos_of_ne_zero (NeZero.ne n)) DihedralGroup.orderOf_r_one
    DihedralGroup.nat_card, ?_, by simp⟩
  intro h
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
  rw [DihedralGroup.r_one_zpow] at hk
  cases hk

lemma D_nontrivial : Nontrivial (DihedralGroup n) :=
  ⟨⟨.sr 0, 1, by rw [DihedralGroup.one_def]; exact fun h => by cases h⟩⟩

lemma D_nil : Group.IsNilpotent (DihedralGroup n) ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨hA, hg, hu⟩ := D_data n
  rw [nil_iff hA hg hu, DihedralGroup.orderOf_r_one]
  simp only [dvd_two_pow_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hc
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, hk ▸ dvd_rfl⟩

end Dihedral

lemma D_class (k : ℕ) (hk : 1 ≤ k) : Group.IsNilpotent (DihedralGroup (2 ^ k)) ∧
    Group.nilpotencyClass (DihedralGroup (2 ^ k)) = k := by
  obtain ⟨hA, hg, hu⟩ := D_data (2 ^ k)
  have := D_nontrivial (2 ^ k)
  refine class_eq hA hg hu k hk ?_ (.inr ?_) <;> rw [DihedralGroup.orderOf_r_one, dvd_two_pow_iff]
  rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)]; omega

lemma D_one : Group.IsNilpotent (DihedralGroup 1) ∧ Group.nilpotencyClass (DihedralGroup 1) = 1 := by
  obtain ⟨hA, hg, hu⟩ := D_data 1
  have := D_nontrivial 1
  refine class_eq hA hg hu 1 le_rfl ?_ (.inl rfl)
  rw [DihedralGroup.orderOf_r_one]; exact one_dvd _

lemma Q_data (n : ℕ) [NeZero n] :
    (zpowers (QuaternionGroup.a 1 : QuaternionGroup n)).index = 2 ∧
    (QuaternionGroup.xa 0 : QuaternionGroup n) ∉ zpowers (QuaternionGroup.a 1) ∧
    (QuaternionGroup.xa 0 : QuaternionGroup n)⁻¹ * .a 1 * .xa 0 = (.a 1) ^ (-1 : ℤ) := by
  have card : Nat.card (QuaternionGroup n) = 2 * (2 * n) := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; ring
  refine ⟨index_two (Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne n)))
    QuaternionGroup.orderOf_a_one card, ?_, ?_⟩
  · intro h
    have key : ∀ x ∈ zpowers (QuaternionGroup.a 1 : QuaternionGroup n), ∃ j, x = .a j := by
      intro x hx
      obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.2 hx
      exact ⟨_, hm.symm.trans (QuaternionGroup.a_one_pow m)⟩
    obtain ⟨j, hj⟩ := key _ h
    cases hj
  · rw [zpow_neg_one, mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
    simp

lemma Q_nontrivial (n : ℕ) [NeZero n] : Nontrivial (QuaternionGroup n) :=
  ⟨⟨.xa 0, 1, by rw [QuaternionGroup.one_def]; exact fun h => by cases h⟩⟩

lemma Q_nil (n : ℕ) [NeZero n] : Group.IsNilpotent (QuaternionGroup n) ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨hA, hg, hu⟩ := Q_data n
  rw [nil_iff hA hg hu, QuaternionGroup.orderOf_a_one]
  simp only [dvd_two_pow_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (dvd_trans (dvd_mul_left n 2) hc)
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, pow_succ']⟩

lemma Q_class (k : ℕ) : Group.IsNilpotent (QuaternionGroup (2 ^ k)) ∧
    Group.nilpotencyClass (QuaternionGroup (2 ^ k)) = k + 1 := by
  obtain ⟨hA, hg, hu⟩ := Q_data (2 ^ k)
  have := Q_nontrivial (2 ^ k)
  refine class_eq hA hg hu (k + 1) (by omega) ?_ (.inr ?_) <;>
    rw [QuaternionGroup.orderOf_a_one, dvd_two_pow_iff, ← pow_succ']
  rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)]; omega

open Arche.Lessons.Nilpotent.DihedralLowerSeries in
lemma SD_class (m : ℕ) (hm : 4 ≤ m) {G : Type*} [Group G] (r s : G) (h : SemidihedralPair m r s) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = m - 1 := by
  have hA : (zpowers r).index = 2 := by
    refine index_two (l := 2 ^ (m - 1)) (by positivity) h.order ?_
    rw [h.card, ← pow_succ']; congr 1; omega
  have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rw [← sq, h.involution])
  have hu : s⁻¹ * r * s = r ^ ((2 : ℤ) ^ (m - 2) - 1) := by
    have := h.conj
    rw [hs] at this ⊢
    exact this
  have : Nontrivial G := ⟨⟨s, 1, fun e => h.notMem (e ▸ one_mem _)⟩⟩
  have e : ((2 : ℤ) ^ (m - 2) - 1) - 1 = 2 * (2 ^ (m - 3) - 1) := by
    rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]; ring
  have odd : Odd ((2 : ℤ) ^ (m - 3) - 1) := by
    have : Even ((2 : ℤ) ^ (m - 3)) := (even_two).pow_of_ne_zero (by omega)
    exact this.sub_odd odd_one
  have key : ∀ c, ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (((2 : ℤ) ^ (m - 2) - 1) - 1) ^ c ↔ m - 1 ≤ c := by
    intro c
    have cop : IsCoprime ((2 : ℤ) ^ (m - 1)) (((2 : ℤ) ^ (m - 3) - 1) ^ c) := by
      refine IsCoprime.pow ?_
      obtain ⟨w, hw⟩ := odd
      exact ⟨-w, 1, by rw [hw]; ring⟩
    rw [e, mul_pow]
    push_cast
    constructor
    · intro d
      exact (pow_dvd_pow_iff two_ne_zero (by decide +kernel : ¬ IsUnit (2 : ℤ))).1
        (cop.dvd_of_dvd_mul_right d)
    · intro d; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 d) _
  refine class_eq (u := (2 : ℤ) ^ (m - 2) - 1) hA h.notMem hu (m - 1) (by omega) ?_ (.inr ?_)
  · rw [h.order]; exact (key _).2 le_rfl
  · rw [h.order, key]; omega

/-- x.grp.nilpotent.nilpotent-groups.13.solution -/
theorem three_families :
    -- (a)
    (∀ n : ℕ, 1 ≤ n → (Group.IsNilpotent (DihedralGroup n) ↔ ∃ k, n = 2 ^ k)) ∧
    Group.nilpotencyClass (DihedralGroup 1) = 1 ∧
    (∀ k : ℕ, 1 ≤ k → Group.nilpotencyClass (DihedralGroup (2 ^ k)) = k) ∧
    -- (b)
    (∀ n : ℕ, 1 ≤ n → (Group.IsNilpotent (QuaternionGroup n) ↔ ∃ k, n = 2 ^ k)) ∧
    (∀ k : ℕ, Group.nilpotencyClass (QuaternionGroup (2 ^ k)) = k + 1) ∧
    -- (c)
    (∀ m : ℕ, 4 ≤ m →
      (∃ (G : Type) (_ : Group G) (r s : G),
        Arche.Lessons.Nilpotent.DihedralLowerSeries.SemidihedralPair m r s) ∧
      ∀ (G : Type*) [Group G] (r s : G),
        Arche.Lessons.Nilpotent.DihedralLowerSeries.SemidihedralPair m r s →
          Group.IsNilpotent G ∧ Group.nilpotencyClass G = m - 1) ∧
    -- (d)
    (∀ (G : Type*) [Group G] (a g : G) (u : ℤ), (zpowers a).index = 2 → 0 < orderOf a →
      g ∉ zpowers a → g⁻¹ * a * g = a ^ u →
      (∀ i, 2 ≤ i → (⊤ : Subgroup G).lowerCentralSeries (i - 1) = zpowers (a ^ ((u - 1) ^ (i - 1)))) ∧
      (Group.IsNilpotent G ↔ ∃ n, (orderOf a : ℤ) ∣ (u - 1) ^ n) ∧
      (Group.IsNilpotent G ↔ ∀ p : ℕ, p.Prime → p ∣ orderOf a → (p : ℤ) ∣ u - 1)) := by
  refine ⟨fun n hn => ?_, D_one.2, fun k hk => (D_class k hk).2, fun n hn => ?_,
    fun k => (Q_class k).2, fun m hm => ⟨?_, ?_⟩, ?_⟩
  · have : NeZero n := ⟨by omega⟩
    exact D_nil n
  · have : NeZero n := ⟨by omega⟩
    exact Q_nil n
  · exact Arche.Lessons.Nilpotent.DihedralLowerSeries.exists_semidihedralPair hm
  · intro G _ r s h; exact SD_class m hm r s h
  · intro G _ a g u hA hl hg hu
    exact ⟨fun i hi => series_rule hA hg hu _ (by omega), nil_iff hA hg hu,
      (nil_iff hA hg hu).trans (dvd_pow_iff_primes _ hl _)⟩

/-! ### Exercise 7 -/

def fD8 : DihedralGroup 8 →* DihedralGroup 4 :=
  MonoidHom.mk' (fun x => match x with
    | .r i => .r (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) i)
    | .sr i => .sr (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) i)) (by decide +kernel)

def fQ16 : QuaternionGroup 4 →* DihedralGroup 4 :=
  MonoidHom.mk' (fun x => match x with
    | .a i => .r (ZMod.castHom (by norm_num : 4 ∣ 2 * 4) (ZMod 4) i)
    | .xa i => .sr (ZMod.castHom (by norm_num : 4 ∣ 2 * 4) (ZMod 4) i)) (by decide +kernel)

open Arche.Lessons.PGroups.Order16Models in
def fSD16 : SD16 →* DihedralGroup 4 :=
  MonoidHom.mk' (fun x => if x.j = 0 then .r (x.i.val : ZMod 4) else .sr (-(x.i.val : ZMod 4)))
    (by decide +kernel)

lemma quot_centre {G : Type*} [Group G] (f : G →* DihedralGroup 4) (hs : Function.Surjective f)
    (hk : ∀ g, f g = 1 ↔ g ∈ center G) : Nonempty (G ⧸ center G ≃* DihedralGroup 4) := by
  have e : f.ker = center G := by ext g; exact hk g
  exact ⟨(QuotientGroup.quotientMulEquivOfEq e.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩

lemma count_ne {H K : Type*} [Group H] [Group K]
    (h : Nat.card {x : H // x ^ 2 = 1} ≠ Nat.card {x : K // x ^ 2 = 1}) : IsEmpty (H ≃* K) := by
  refine ⟨fun e => h (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_))⟩
  change x ^ 2 = 1 ↔ e x ^ 2 = 1
  rw [← map_pow, map_eq_one_iff e e.injective]

lemma class_three (G : Type*) [Group G] (e : G ⧸ center G ≃* DihedralGroup 4) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 := by
  have d4 := D_class 2 (by norm_num)
  change Group.IsNilpotent (DihedralGroup 4) ∧ Group.nilpotencyClass (DihedralGroup 4) = 2 at d4
  have := d4.1
  have hq : Group.IsNilpotent (G ⧸ center G) := nil_of_equiv e
  have hn : Group.IsNilpotent G := Group.of_quotient_center_nilpotent hq
  have h1 := Group.nilpotencyClass_le_of_surjective (e : G ⧸ center G →* DihedralGroup 4) e.surjective
  have h2 := Group.nilpotencyClass_le_of_surjective (e.symm : DihedralGroup 4 →* G ⧸ center G)
    e.symm.surjective
  have h3 := Group.nilpotencyClass_quotient_center (G := G)
  exact ⟨hn, by omega⟩

lemma inn (G : Type*) [Group G] :
    Nonempty (G ⧸ center G ≃* (MulAut.conj : G →* MulAut G).range) := by
  have ker : (MulAut.conj : G →* MulAut G).ker = center G := by
    ext g
    rw [MonoidHom.mem_ker, mem_center_iff]
    constructor
    · intro h x
      have := DFunLike.congr_fun h x
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    · intro h
      ext x
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
      exact (h x).symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans (QuotientGroup.quotientKerEquivRange _)⟩

lemma toQ (G : Type*) [Group G] (h : Nonempty (G ⧸ center G ≃* DihedralGroup 4)) :
    Nonempty ((MulAut.conj : G →* MulAut G).range ≃* DihedralGroup 4) := by
  obtain ⟨e⟩ := h
  obtain ⟨i⟩ := inn G
  exact ⟨i.symm.trans e⟩

open Arche.Lessons.PGroups.Order16Models in
/-- x.grp.nilpotent.nilpotent-groups.07.solution -/
theorem inner_automorphism_groups :
    -- (a)
    (∀ (G : Type*) [Group G], Nonempty ((MulAut.conj : G →* MulAut G).range ≃* DihedralGroup 4) →
        Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3) ∧
    (Nat.card (DihedralGroup 8) = 16 ∧ Nat.card SD16 = 16 ∧ Nat.card (QuaternionGroup 4) = 16) ∧
    (Nonempty ((MulAut.conj : DihedralGroup 8 →* MulAut (DihedralGroup 8)).range ≃*
        DihedralGroup 4) ∧
      Nonempty ((MulAut.conj : SD16 →* MulAut SD16).range ≃* DihedralGroup 4) ∧
      Nonempty ((MulAut.conj : QuaternionGroup 4 →* MulAut (QuaternionGroup 4)).range ≃*
        DihedralGroup 4)) ∧
    (IsEmpty (DihedralGroup 8 ≃* SD16) ∧ IsEmpty (DihedralGroup 8 ≃* QuaternionGroup 4) ∧
      IsEmpty (SD16 ≃* QuaternionGroup 4)) ∧
    -- (b)
    (∀ (G : Type*) [Group G], IsCyclic (MulAut.conj : G →* MulAut G).range →
      Nat.card (MulAut.conj : G →* MulAut G).range = 1) ∧
    -- (c)
    (∀ (G : Type*) [Group G],
      IsEmpty ((MulAut.conj : G →* MulAut G).range ≃* QuaternionGroup 2)) := by
  refine ⟨fun G _ ⟨e⟩ => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨i⟩ := inn G
    exact class_three G (i.trans e)
  · exact DihedralGroup.nat_card
  · rw [Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · exact toQ _ (quot_centre fD8 (show ∀ b, ∃ a, fD8 a = b by decide +kernel) (by decide +kernel))
  · exact toQ _ (quot_centre fSD16 (show ∀ b, ∃ a, fSD16 a = b by decide +kernel) (by decide +kernel))
  · exact toQ _ (quot_centre fQ16 (show ∀ b, ∃ a, fQ16 a = b by decide +kernel) (by decide +kernel))
  all_goals try (
    have a : Nat.card {x : DihedralGroup 8 // x ^ 2 = 1} = 10 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have b : Nat.card {x : SD16 // x ^ 2 = 1} = 6 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have c : Nat.card {x : QuaternionGroup 4 // x ^ 2 = 1} = 2 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    exact count_ne (by omega))
  · intro G _ h
    obtain ⟨i⟩ := inn G
    have : IsCyclic (G ⧸ center G) := isCyclic_of_surjective i.symm i.symm.surjective
    have comm := (QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk'])
    have top : center G = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_center_iff]
      intro y
      exact comm.is_comm.comm y x
    have : Subsingleton (G ⧸ center G) := QuotientGroup.subsingleton_iff.2 top
    rw [← Nat.card_congr i.toEquiv]
    exact Nat.card_of_subsingleton (1 : G ⧸ center G)
  · intro G _
    refine ⟨fun e => ?_⟩
    obtain ⟨i⟩ := inn G
    let f : G →* QuaternionGroup 2 := (i.trans e).toMonoidHom.comp (QuotientGroup.mk' (center G))
    have fs : Function.Surjective f := (i.trans e).surjective.comp (QuotientGroup.mk'_surjective _)
    have fk : ∀ z, f z = 1 → z ∈ center G := by
      intro z hz
      have : (i.trans e) (z : G ⧸ center G) = 1 := hz
      rw [map_eq_one_iff _ (i.trans e).injective] at this
      exact (QuotientGroup.eq_one_iff z).1 this
    obtain ⟨a, ha⟩ := fs (.a 1)
    obtain ⟨b, hb⟩ := fs (.xa 0)
    have z : (b ^ 2)⁻¹ * a ^ 2 ∈ center G := by
      apply fk
      rw [map_mul, map_inv, map_pow, map_pow, ha, hb]
      decide
    have c1 : Commute (a ^ 2) b := by
      have e1 : a ^ 2 = b ^ 2 * ((b ^ 2)⁻¹ * a ^ 2) := by group
      rw [e1]
      exact (Commute.pow_self b 2).mul_left (mem_center_iff.1 z b).symm
    have c2 : Commute (a ^ 2) a := Commute.pow_self a 2
    have gen : ∀ q : QuaternionGroup 2, ∃ k : Fin 4, ∃ l : Fin 2,
        q = (.a 1) ^ (k : ℕ) * (.xa 0) ^ (l : ℕ) := by decide
    have cen : a ^ 2 ∈ center G := by
      rw [mem_center_iff]
      intro x
      obtain ⟨k, l, h⟩ := gen (f x)
      have m : (a ^ (k : ℕ) * b ^ (l : ℕ))⁻¹ * x ∈ center G := by
        apply fk
        rw [map_mul, map_inv, map_mul, map_pow, map_pow, ha, hb, h, inv_mul_cancel]
      have e1 : x = (a ^ (k : ℕ) * b ^ (l : ℕ)) * ((a ^ (k : ℕ) * b ^ (l : ℕ))⁻¹ * x) := by group
      have : Commute (a ^ 2) x := by
        rw [e1]
        exact ((c2.pow_right _).mul_right (c1.pow_right _)).mul_right (mem_center_iff.1 m (a ^ 2))
      exact this.symm.eq
    have : f (a ^ 2) = 1 := by
      have : (QuotientGroup.mk' (center G)) (a ^ 2) = 1 := (QuotientGroup.eq_one_iff _).2 cen
      change (i.trans e) ((QuotientGroup.mk' (center G)) (a ^ 2)) = 1
      rw [this, map_one]
    rw [map_pow, ha] at this
    exact absurd this (by decide)

/-! ### Exercise 8 -/

lemma eq_top_of_sup_commutator (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∀ H : Subgroup G, H ⊔ commutator G = ⊤ → H = ⊤ := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => ∀ H : Subgroup G, H ⊔ commutator G = ⊤ → H = ⊤) G ?_ ?_
  · intro G _ _ H _
    exact Subsingleton.elim _ _
  · intro G _ _ ih H hH
    let f := QuotientGroup.mk' (center G)
    have fs : Function.Surjective f := QuotientGroup.mk'_surjective _
    have h1 : H.map f = ⊤ := by
      apply ih
      have c : (commutator G).map f = commutator (G ⧸ center G) := by
        rw [commutator_def, commutator_def, map_commutator, map_top_of_surjective f fs]
      rw [← c, ← Subgroup.map_sup, hH, map_top_of_surjective f fs]
    have h2 : H ⊔ center G = ⊤ := by
      have := congrArg (Subgroup.comap f) h1
      rwa [comap_map_eq, comap_top, QuotientGroup.ker_mk'] at this
    have deco : ∀ x : G, ∃ h ∈ H, ∃ z ∈ center G, h * z = x := by
      intro x
      have : x ∈ H ⊔ center G := by rw [h2]; trivial
      exact mem_sup_of_normal_right.1 this
    have le : commutator G ≤ H := by
      rw [commutator_def, commutator_le]
      intro p _ q _
      obtain ⟨h1, hh1, z1, hz1, rfl⟩ := deco p
      obtain ⟨h2', hh2, z2, hz2, rfl⟩ := deco q
      have : ⁅h1 * z1, h2' * z2⁆ = ⁅h1, h2'⁆ := by
        have c1 : ∀ y, z1 * y = y * z1 := fun y => (mem_center_iff.1 hz1 y).symm
        have c2 : ∀ y, z2 * y = y * z2 := fun y => (mem_center_iff.1 hz2 y).symm
        have e1 : h1 * z1 * (h2' * z2) * (h1 * z1)⁻¹ = h1 * (h2' * z2) * h1⁻¹ := by
          rw [mul_assoc h1 z1, c1]; group
        have e2 : h1 * (h2' * z2) * h1⁻¹ * (h2' * z2)⁻¹ = h1 * h2' * h1⁻¹ * h2'⁻¹ := by
          have : h1 * (h2' * z2) * h1⁻¹ = h1 * h2' * h1⁻¹ * z2 := by
            rw [← mul_assoc, mul_assoc (h1 * h2'), c2]; group
          rw [this]; group
        rw [commutatorElement_def, commutatorElement_def, e1, e2]
      rw [this, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hh1 hh2) (inv_mem hh1)) (inv_mem hh2)
    rwa [sup_eq_left.2 le] at hH

/-- x.grp.nilpotent.nilpotent-groups.08.solution -/
theorem cyclic_abelianisation :
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G], IsCyclic (Group.Abelianization G) → IsCyclic G) ∧
    (IsCyclic (Group.Abelianization (DihedralGroup 3)) ∧ ¬ IsCyclic (DihedralGroup 3) ∧
      ¬ Group.IsNilpotent (DihedralGroup 3)) := by
  refine ⟨fun G _ _ h => ?_, ?_, ?_, not_nil_D3⟩
  · obtain ⟨x, hx⟩ := h.exists_generator
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have : zpowers y = ⊤ := by
      apply eq_top_of_sup_commutator G
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hx (Group.Abelianization.of g))
      have hk : ((y ^ k : G) : G ⧸ commutator G) = (g : G ⧸ commutator G) := hk
      have m := QuotientGroup.eq.1 hk
      have e : g = y ^ k * ((y ^ k)⁻¹ * g) := by group
      rw [e]
      exact mul_mem (Subgroup.mem_sup_left (zpow_mem (mem_zpowers y) k)) (Subgroup.mem_sup_right m)
    exact ⟨⟨y, fun g => show g ∈ zpowers y by rw [this]; trivial⟩⟩
  · have r1 : Group.Abelianization.of (DihedralGroup.r 1 : DihedralGroup 3) = 1 := by
      have e : (DihedralGroup.r 1 : DihedralGroup 3) = ⁅(.r 2 : DihedralGroup 3), .sr 0⁆ := by decide
      rw [e, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    have rr : ∀ i : ZMod 3, Group.Abelianization.of (DihedralGroup.r i : DihedralGroup 3) = 1 := by
      intro i
      have e : (DihedralGroup.r i : DihedralGroup 3) = (.r 1) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      rw [e, map_pow, r1, one_pow]
    refine ⟨⟨Group.Abelianization.of (DihedralGroup.sr 0 : DihedralGroup 3), fun q => ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    show Group.Abelianization.of g ∈ zpowers (Group.Abelianization.of (DihedralGroup.sr 0 : DihedralGroup 3))
    cases g with
    | r i => rw [rr]; exact one_mem _
    | sr i =>
      have e : (DihedralGroup.sr i : DihedralGroup 3) = .sr 0 * .r i := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [e, map_mul, rr, mul_one]; exact mem_zpowers _
  · intro h
    have : ∀ a b : DihedralGroup 3, a * b = b * a := fun a b => h.commGroup.mul_comm a b
    exact absurd (this (.r 1) (.sr 0)) (by decide)

lemma lcs_map {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f = (⊤ : Subgroup H).lowerCentralSeries n := by
  rw [map_lowerCentralSeries, map_top_of_surjective f hf]

/-! ### Exercise 9 -/

lemma five {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)]
    (a : ℕ) (s : ℕ → Subgroup G) (s0 : s 0 = ⊥) (sa : s a = N)
    (hs : ∀ i < a, ⁅s (i + 1), (⊤ : Subgroup G)⁆ ≤ s i) : Group.IsNilpotent G := by
  obtain ⟨d, hd⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent (G ⧸ N)›
  have le : (⊤ : Subgroup G).lowerCentralSeries d ≤ N := by
    have := lcs_map (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) d
    rw [hd, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
    exact this
  have step : ∀ m ≤ a, (⊤ : Subgroup G).lowerCentralSeries (d + m) ≤ s (a - m) := by
    intro m
    induction m with
    | zero => intro _; simpa [sa] using le
    | succ m ih =>
      intro hm
      have e : a - m = (a - (m + 1)) + 1 := by omega
      change ⁅(⊤ : Subgroup G).lowerCentralSeries (d + m), (⊤ : Subgroup G)⁆ ≤ _
      refine (commutator_mono (ih (by omega)) le_rfl).trans ?_
      rw [e]; exact hs _ (by omega)
  refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨d + a, le_bot_iff.1 ?_⟩
  simpa [s0] using step a le_rfl

lemma d3 : ⁅(DihedralGroup.r 1 : DihedralGroup 3), (DihedralGroup.sr 0 : DihedralGroup 3)⁆ =
      (DihedralGroup.r 1) ^ 2 ∧
    ((DihedralGroup.r 1 : DihedralGroup 3) ^ 2)⁻¹ = DihedralGroup.r 1 ∧
    ⁅(DihedralGroup.r 1 : DihedralGroup 3) ^ 2, (DihedralGroup.sr 0 : DihedralGroup 3)⁆ =
      DihedralGroup.r 1 ∧
    (DihedralGroup.r 1 : DihedralGroup 3) ≠ 1 := by decide

/-- x.grp.nilpotent.nilpotent-groups.09.solution -/
theorem flawed_step :
    -- the conclusion is false, and step (4) fails for every series of `N`
    (∃ N : Subgroup (DihedralGroup 3), ∃ _ : N.Normal,
      Nat.card N = 3 ∧ Group.IsNilpotent N ∧ Group.IsNilpotent (DihedralGroup 3 ⧸ N) ∧
      ¬ Group.IsNilpotent (DihedralGroup 3) ∧ ⁅N, (⊤ : Subgroup (DihedralGroup 3))⁆ = N ∧
      ∀ (a : ℕ) (s : ℕ → Subgroup (DihedralGroup 3)), s 0 = ⊥ → s a = N →
        ¬ ∀ i < a, ⁅s (i + 1), (⊤ : Subgroup (DihedralGroup 3))⁆ ≤ s i) ∧
    -- step (3)
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (b : ℕ) (t : ℕ → Subgroup (G ⧸ N)),
      (∀ j < b, ⁅t (j + 1), (⊤ : Subgroup (G ⧸ N))⁆ ≤ t j) →
      ∀ j < b, ⁅(t (j + 1)).comap (QuotientGroup.mk' N), (⊤ : Subgroup G)⁆ ≤
        (t j).comap (QuotientGroup.mk' N)) ∧
    -- the argument is right when `N` has a chain central in `G`
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)]
      (a : ℕ) (s : ℕ → Subgroup G), s 0 = ⊥ → s a = N →
      (∀ i < a, ⁅s (i + 1), (⊤ : Subgroup G)⁆ ≤ s i) → Group.IsNilpotent G) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)],
      N ≤ center G → Group.IsNilpotent G) := by
  refine ⟨?_, fun G _ N _ b t h j hj => ?_, fun G _ N _ _ a s h0 ha h => five N a s h0 ha h,
    fun G _ N _ _ h => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r : DihedralGroup 3, r = .r 1 := ⟨_, rfl⟩
    have card : Nat.card (zpowers r) = 3 := by
      rw [Nat.card_zpowers, hr]; exact DihedralGroup.orderOf_r_one
    have idx : (zpowers r).index = 2 := by rw [hr]; exact (D_data 3).1
    have hn : (zpowers r).Normal := normal_of_index_eq_two idx
    have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have c1 : ⁅r, (DihedralGroup.sr 0 : DihedralGroup 3)⁆ = r ^ 2 := by rw [hr]; exact d3.1
    have c2 : (r ^ 2)⁻¹ = r := by rw [hr]; exact d3.2.1
    refine ⟨zpowers r, hn, card, nil_of_card_prime_pow 3 1 (by simpa using card),
      nil_of_card_prime_pow 2 1 (by rw [← Subgroup.index_eq_card, idx, pow_one]), not_nil_D3,
      le_antisymm (commutator_le_left _ _) ?_, ?_⟩
    · rw [zpowers_le]
      have c3 : ⁅r ^ 2, (DihedralGroup.sr 0 : DihedralGroup 3)⁆ = r := by rw [hr]; exact d3.2.2.1
      have m := commutator_mem_commutator (H₁ := zpowers r) (H₂ := ⊤)
        (pow_mem (mem_zpowers r) 2) (mem_top (DihedralGroup.sr 0 : DihedralGroup 3))
      rwa [c3] at m
    · intro a s h0 ha h
      have key : ∀ i ≤ a, r ∉ s i := by
        intro i
        induction i with
        | zero =>
          intro _ mr
          rw [h0, mem_bot] at mr
          exact d3.2.2.2 (hr.symm.trans mr)
        | succ i ih =>
          intro hi hr
          have m : ⁅r, (DihedralGroup.sr 0 : DihedralGroup 3)⁆ ∈ s i :=
            h i (by omega) (commutator_mem_commutator hr (mem_top _))
          rw [c1] at m
          have := inv_mem m
          rw [c2] at this
          exact ih (by omega) this
      exact key a le_rfl (ha ▸ mem_zpowers r)
  · rw [commutator_le]
    intro x hx g _
    rw [mem_comap, map_commutatorElement]
    exact h j hj (commutator_mem_commutator hx (mem_top _))
  · refine five N 1 (fun i => if i = 0 then ⊥ else N) rfl rfl fun i hi => ?_
    have : i = 0 := by omega
    subst this
    change ⁅N, (⊤ : Subgroup G)⁆ ≤ ⊥
    rw [commutator_le]
    intro x hx g _
    rw [mem_bot, commutatorElement_eq_one_iff_commute]
    exact (mem_center_iff.1 (h hx) g).symm

/-! ### Exercise 10 -/

lemma commutator_ne_self (G : Type*) [Group G] [Group.IsNilpotent G] (N : Subgroup G) (hN : N ≠ ⊥) :
    ⁅N, (⊤ : Subgroup G)⁆ ≠ N := by
  intro h
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent G›
  have : ∀ n, N ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      conv_lhs => rw [← h]
      exact commutator_mono ih le_rfl
  exact hN (le_bot_iff.1 (hc ▸ this c))

/-- x.grp.nilpotent.nilpotent-groups.10.solution -/
theorem missing_step :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (s : ℕ → Subgroup G), s 1 = N →
      (∀ k, 1 ≤ k → s (k + 1) = ⁅s k, (⊤ : Subgroup G)⁆) →
      ∀ k, 1 ≤ k → s k ≤ (⊤ : Subgroup G).lowerCentralSeries (k - 1)) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      ⁅N, (⊤ : Subgroup G)⁆ ≠ N) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] [Nontrivial G],
      commutator G ≠ ⊤ ∧ Nontrivial (Abelianization G)) := by
  refine ⟨fun G _ N _ s h1 hs k hk => ?_, fun G _ _ N _ hN => commutator_ne_self G N hN, fun G _ _ _ => ?_⟩
  · induction k, hk using Nat.le_induction with
    | base => exact le_top
    | succ k hk ih =>
      rw [hs k hk, show k + 1 - 1 = (k - 1) + 1 by omega]
      exact commutator_mono ih le_rfl
  · have h : commutator G ≠ ⊤ := by
      have := commutator_ne_self G ⊤ top_ne_bot
      rwa [← _root_.commutator_def] at this
    exact ⟨h, QuotientGroup.nontrivial_iff.2 h⟩

/-! ### Exercise 11 -/

lemma quot_inf {G : Type*} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]
    [Group.IsNilpotent (G ⧸ N)] [Group.IsNilpotent (G ⧸ M)] : Group.IsNilpotent (G ⧸ (N ⊓ M)) := by
  let φ := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
  have k : φ.ker = N ⊓ M := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  have e : G ⧸ (N ⊓ M) ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq k.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  exact nil_of_equiv e

/-- x.grp.nilpotent.nilpotent-groups.11.solution -/
theorem ordered_lines :
    (∀ (G : Type*) [Group G] (N M : Subgroup G) [N.Normal] [M.Normal],
      ∃ φ : G →* (G ⧸ N) × (G ⧸ M), (∀ g, φ g = ((g : G ⧸ N), (g : G ⧸ M))) ∧
        φ.ker = N ⊓ M ∧ Nonempty (G ⧸ (N ⊓ M) ≃* φ.range) ∧
        (Function.Surjective φ ↔ N ⊔ M = ⊤) ∧
        (Group.IsNilpotent (G ⧸ N) → Group.IsNilpotent (G ⧸ M) →
          Group.IsNilpotent ((G ⧸ N) × (G ⧸ M)) ∧ Group.IsNilpotent φ.range ∧
          Group.IsNilpotent (G ⧸ (N ⊓ M)))) ∧
    -- line E is false
    IsEmpty (Multiplicative (ZMod 2) ⧸ ((⊥ : Subgroup (Multiplicative (ZMod 2))) ⊓ ⊥) ≃*
      (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2)))) ×
        (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))) ∧
    -- line H is false
    ¬ (⊤ : Subgroup (DihedralGroup 3)) ⊓ ⊤ ≤ center (DihedralGroup 3) := by
  refine ⟨fun G _ N M _ _ => ?_, ⟨fun e => ?_⟩, fun h => ?_⟩
  · let φ := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
    have k : φ.ker = N ⊓ M := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    refine ⟨φ, fun _ => rfl, k, ⟨(QuotientGroup.quotientMulEquivOfEq k.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)⟩, ?_, fun _ _ => ⟨inferInstance, inferInstance,
        quot_inf N M⟩⟩
    constructor
    · intro s
      rw [eq_top_iff]
      intro g _
      obtain ⟨x, hx⟩ := s ((g : G ⧸ N), 1)
      have h1 : (x : G ⧸ N) = g := congrArg Prod.fst hx
      have h2 : (x : G ⧸ M) = 1 := congrArg Prod.snd hx
      rw [QuotientGroup.eq_one_iff] at h2
      have e : g = x * (x⁻¹ * g) := by group
      rw [e, sup_comm]
      exact mul_mem (Subgroup.mem_sup_left h2) (Subgroup.mem_sup_right (QuotientGroup.eq.1 h1))
    · rintro s ⟨p, q⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      have : x⁻¹ * y ∈ N ⊔ M := by rw [s]; trivial
      obtain ⟨n, hn, m, hm, e⟩ := mem_sup_of_normal_right.1 this
      refine ⟨x * n, Prod.ext ?_ ?_⟩
      · change ((x * n : G) : G ⧸ N) = x
        exact QuotientGroup.mk_mul_of_mem x hn
      · change ((x * n : G) : G ⧸ M) = y
        have : y = (x * n) * m := by rw [mul_assoc, e]; group
        rw [this]
        exact (QuotientGroup.mk_mul_of_mem _ hm).symm
  · have c : ∀ K : Subgroup (Multiplicative (ZMod 2)), K = ⊥ →
        Nat.card (Multiplicative (ZMod 2) ⧸ K) = 2 := by
      intro K hK
      rw [← Subgroup.index_eq_card, hK, index_bot]
      exact Nat.card_zmod 2
    have := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, c _ (inf_idem _), c _ rfl] at this
    omega
  · have m : (DihedralGroup.r 1 : DihedralGroup 3) ∈ center (DihedralGroup 3) :=
      h ⟨mem_top _, mem_top _⟩
    exact absurd (mem_center_iff.1 m (.sr 0)) (by decide)

/-! ### Exercise 12 -/

lemma residual (G : Type*) [Group G] [Finite G] :
    ∃ R : Subgroup G, ∃ _ : R.Normal, Group.IsNilpotent (G ⧸ R) ∧
      (∀ (N : Subgroup G) [N.Normal], Group.IsNilpotent (G ⧸ N) → R ≤ N) ∧
      ∃ k, ∀ j, k ≤ j → (⊤ : Subgroup G).lowerCentralSeries (j - 1) = R := by
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition (α := (Subgroup G)ᵒᵈ)
    ⟨fun n => OrderDual.toDual ((⊤ : Subgroup G).lowerCentralSeries n),
      fun _ _ h => Subgroup.lowerCentralSeries_antitone _ h⟩
  have st : ∀ m, k ≤ m → (⊤ : Subgroup G).lowerCentralSeries m =
      (⊤ : Subgroup G).lowerCentralSeries k := fun m hm => (hk m hm).symm
  refine ⟨(⊤ : Subgroup G).lowerCentralSeries k, inferInstance, ?_, ?_, k + 1,
    fun j hj => st _ (by omega)⟩
  · refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨k, ?_⟩
    rw [← lcs_map
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries k))
      (QuotientGroup.mk'_surjective _) k, QuotientGroup.map_mk'_self]
  · intro N _ hN
    obtain ⟨d, hd⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hN
    have le : (⊤ : Subgroup G).lowerCentralSeries d ≤ N := by
      have := lcs_map (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) d
      rw [hd, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
      exact this
    rw [← st (max d k) (le_max_right _ _)]
    exact (Subgroup.lowerCentralSeries_antitone _ (le_max_left _ _)).trans le

/-- `x ↦ x + 1`. -/
def rr : Equiv.Perm ℤ := Equiv.addRight 1

/-- `x ↦ -x`. -/
def ss : Equiv.Perm ℤ := Equiv.neg ℤ

/-- `DihedralGroup 0` acting on `ℤ`. -/
def act : DihedralGroup 0 →* Equiv.Perm ℤ :=
  MonoidHom.mk' (fun x => match x with
    | .r i => Equiv.addRight (show ℤ from i)
    | .sr i => (Equiv.addRight (show ℤ from i)).trans (Equiv.neg ℤ)) (by
    rintro (i | i) (j | j) <;> ext x <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.coe_addRight,
        Equiv.neg_apply] <;>
      (change ℤ at i j) <;>
      first
        | (show x + (i + j : ℤ) = x + j + i; ring)
        | (show -(x + (j - i : ℤ)) = -(x + j) + i; ring)
        | (show -(x + (i + j : ℤ)) = -(x + j + i); ring)
        | (show x + (j - i : ℤ) = -(-(x + j) + i); ring))

lemma act_range : act.range = closure ({rr, ss} : Set (Equiv.Perm ℤ)) := by
  have h1 : act (.r 1) = rr := by ext x; rfl
  have h2 : act (.sr 0) = ss := by
    ext x
    change -(x + 0) = -x
    rw [add_zero]
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have pw : ∀ i : ZMod 0, act (.r i) ∈ closure ({rr, ss} : Set (Equiv.Perm ℤ)) := by
      intro i
      have e : (DihedralGroup.r i : DihedralGroup 0) = (.r 1) ^ (show ℤ from i) := by
        rw [DihedralGroup.r_one_zpow]; rfl
      rw [e, map_zpow, h1]
      exact zpow_mem (subset_closure (Set.mem_insert _ _)) _
    cases g with
    | r i => exact pw i
    | sr i =>
      have e : (DihedralGroup.sr i : DihedralGroup 0) = .sr 0 * .r i := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [e, map_mul, h2]
      exact mul_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) (pw i)
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩

lemma act_inj : Function.Injective act := by
  rw [injective_iff_map_eq_one]
  intro g hg
  cases g with
  | r i =>
    have h := Equiv.ext_iff.1 hg 0
    change (0 : ℤ) + (show ℤ from i) = 0 at h
    rw [zero_add] at h
    change DihedralGroup.r i = DihedralGroup.r 0
    exact congrArg _ h
  | sr i =>
    have h0 := Equiv.ext_iff.1 hg 0
    have h1 := Equiv.ext_iff.1 hg 1
    change -((0 : ℤ) + (show ℤ from i)) = 0 at h0
    change -((1 : ℤ) + (show ℤ from i)) = 1 at h1
    omega

def red (i : ℕ) : DihedralGroup 0 →* DihedralGroup (2 ^ i) :=
  MonoidHom.mk' (fun x => match x with
    | .r k => .r (ZMod.castHom (dvd_zero _) (ZMod (2 ^ i)) k)
    | .sr k => .sr (ZMod.castHom (dvd_zero _) (ZMod (2 ^ i)) k)) (by
    rintro (a | a) (b | b) <;> simp [map_add, map_sub])

lemma no_smallest :
    ¬ ∃ R : Subgroup (DihedralGroup 0), ∃ _ : R.Normal,
      Group.IsNilpotent (DihedralGroup 0 ⧸ R) ∧
      ∀ (N : Subgroup (DihedralGroup 0)) [N.Normal],
        Group.IsNilpotent (DihedralGroup 0 ⧸ N) → R ≤ N := by
  rintro ⟨R, _, hR, hmin⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have le : ∀ i, R ≤ (red i).ker := by
    intro i
    apply hmin
    have : Group.IsNilpotent (DihedralGroup (2 ^ i)) :=
      nil_of_card_prime_pow 2 (i + 1) (by rw [DihedralGroup.nat_card, pow_succ'])
    exact nil_of_equiv (QuotientGroup.quotientKerEquivRange (red i))
  have bot : R = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_bot]
    cases x with
    | r k =>
      obtain ⟨z, hz⟩ : ∃ z : ℤ, k = (z : ZMod 0) := ⟨k, (Int.cast_id (n := k)).symm⟩
      rw [hz] at hx ⊢
      have hk : ∀ i : ℕ, ((2 ^ i : ℕ) : ℤ) ∣ z := by
        intro i
        have := (MonoidHom.mem_ker.1 (le i hx))
        have e : (z : ZMod (2 ^ i)) = 0 := by
          exact DihedralGroup.r.inj this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e
      have : z = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd (hk z.natAbs) ?_
        rw [Int.abs_eq_natAbs]
        exact_mod_cast Nat.lt_two_pow_self
      rw [this]; rfl
    | sr k =>
      have : red 0 (.sr k) = 1 := le 0 hx
      rw [DihedralGroup.one_def] at this
      cases this
  have nil : Group.IsNilpotent (DihedralGroup 0) := by
    subst bot
    exact nil_of_equiv (QuotientGroup.quotientBot (G := DihedralGroup 0)).symm
  refine not_nilpotent_of_self_commutators_lcs nil
where
  not_nilpotent_of_self_commutators_lcs (nil : Group.IsNilpotent (DihedralGroup 0)) : False := by
    have mem : ∀ n : ℕ, (DihedralGroup.r ((2 : ZMod 0) ^ n) : DihedralGroup 0) ∈
        (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n := by
      intro n
      induction n with
      | zero => exact mem_top _
      | succ n ih =>
        have e : (DihedralGroup.r ((2 : ZMod 0) ^ (n + 1)) : DihedralGroup 0) =
            ⁅(DihedralGroup.r ((2 : ZMod 0) ^ n) : DihedralGroup 0),
              (DihedralGroup.sr 0 : DihedralGroup 0)⁆ := by
          rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
            DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
          congr 1
          ring
        rw [e]
        exact commutator_mem_commutator ih (mem_top _)
    obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 nil
    have := mem c
    rw [hc, mem_bot, DihedralGroup.one_def] at this
    have h : (2 : ℤ) ^ c = 0 := by
      have := DihedralGroup.r.inj this
      exact this
    exact pow_ne_zero c two_ne_zero h

/-- x.grp.nilpotent.nilpotent-groups.12.solution -/
theorem smallest_nilpotent_quotient :
    (∀ (G : Type*) [Group G] [Finite G],
      ∃ R : Subgroup G, ∃ _ : R.Normal, Group.IsNilpotent (G ⧸ R) ∧
        (∀ (N : Subgroup G) [N.Normal], Group.IsNilpotent (G ⧸ N) → R ≤ N) ∧
        ∃ k, ∀ j, k ≤ j → (⊤ : Subgroup G).lowerCentralSeries (j - 1) = R) ∧
    (let D := closure ({rr, ss} : Set (Equiv.Perm ℤ))
     ¬ ∃ R : Subgroup D, ∃ _ : R.Normal, Group.IsNilpotent (D ⧸ R) ∧
      ∀ (N : Subgroup D) [N.Normal], Group.IsNilpotent (D ⧸ N) → R ≤ N) := by
  refine ⟨fun G _ _ => residual G, ?_⟩
  intro D
  have e : DihedralGroup 0 ≃* D :=
    (MonoidHom.ofInjective act_inj).trans (MulEquiv.subgroupCongr act_range)
  rintro ⟨R, _, hR, hmin⟩
  apply no_smallest
  have tr : ∀ {G H : Type} [Group G] [Group H] (e : G ≃* H) (N : Subgroup G) [N.Normal]
      (M : Subgroup H) [M.Normal], N.map (e : G →* H) = M →
      Group.IsNilpotent (G ⧸ N) → Group.IsNilpotent (H ⧸ M) := by
    intro G H _ _ e N _ M _ h _
    exact nil_of_equiv (QuotientGroup.congr N M e h).symm
  have n1 : (R.map (e.symm : D →* DihedralGroup 0)).Normal :=
    Subgroup.Normal.map ‹_› _ e.symm.surjective
  refine ⟨R.map (e.symm : D →* DihedralGroup 0), n1, tr e.symm R _ rfl hR, ?_⟩
  intro N _ hN
  have n2 : (N.map (e : DihedralGroup 0 →* D)).Normal := Subgroup.Normal.map ‹_› _ e.surjective
  have := hmin (N.map (e : DihedralGroup 0 →* D)) (tr e N _ rfl hN)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := this hx
  simpa using hy

end Arche.Lessons.Sol.L6.B27
