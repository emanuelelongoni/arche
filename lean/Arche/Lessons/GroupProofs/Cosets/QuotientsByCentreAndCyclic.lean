import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic

/-!
# Quotients by the centre, what passes to a quotient, quotients of cyclic groups

If the quotient by the centre is cyclic then the group is abelian, proved twice: by writing every element as
a power times a central element, and by showing that the centraliser of a generator is everything. Then the
properties that pass from a group to its quotients, and the quotients of cyclic groups, whose orders are read
off from the least exponent that lands in the subgroup.
-/

namespace Arche.Lessons.GroupProofs.Cosets.QuotientsByCentreAndCyclic

open Subgroup
open scoped Pointwise

universe u

/-! ## A cyclic quotient by the centre -/

/-- The whole claim on `G / Z(G)`: if it is cyclic then `G` is abelian, the centre is everything and the
quotient is trivial; if `G` is not abelian the quotient is not cyclic; and the quotient is never infinite
cyclic, nor cyclic of an order other than `1`. -/
def CyclicCentreQuotient (G : Type*) [Group G] : Prop :=
  (IsCyclic (G ⧸ center G) →
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G)) ∧
  ((¬ ∀ x y : G, x * y = y * x) → ¬ IsCyclic (G ⧸ center G)) ∧
  (IsCyclic (G ⧸ center G) → ¬ Infinite (G ⧸ center G)) ∧
  (IsCyclic (G ⧸ center G) → Nat.card (G ⧸ center G) = 1)

/-- The reformulations follow from the first clause. -/
theorem claim_of_main {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ center G) →
      (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G)) :
    CyclicCentreQuotient G := by
  refine ⟨h, fun hn hc => hn (h hc).1, fun hc hi => ?_, fun hc => ?_⟩
  · have := (h hc).2.2
    exact not_finite (G ⧸ center G)
  · have := (h hc).2.2
    exact Nat.card_of_subsingleton 1

/-- If `gN` generates `G / N`, every element of `G` is `g ^ i * z` with `z` in `N`. -/
theorem eq_zpow_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {g : G}
    (hg : zpowers (g : G ⧸ N) = ⊤) (x : G) : ∃ i : ℤ, ∃ z ∈ N, x = g ^ i * z := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hg ▸ mem_top (x : G ⧸ N))
  rw [← QuotientGroup.mk_zpow] at hi
  exact ⟨i, (g ^ i)⁻¹ * x, QuotientGroup.eq.mp hi, (mul_inv_cancel_left _ _).symm⟩

/-- `grp.cosets.quotient-by-centre-cyclic.proof-power-times-central`. Write `x = g ^ i * z` and
`y = g ^ j * w` with `z`, `w` central; both products are `g ^ (i + j) * (z * w)`. -/
theorem cyclicCentreQuotient_by_powers (G : Type*) [Group G] : CyclicCentreQuotient G := by
  refine claim_of_main fun hc => ?_
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have comm : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨i, z, hz, rfl⟩ := eq_zpow_mul _ hq x
    obtain ⟨j, w, hw, rfl⟩ := eq_zpow_mul _ hq y
    rw [mem_center_iff] at hz hw
    have h₁ : g ^ i * z * (g ^ j * w) = g ^ (i + j) * (z * w) := by
      rw [mul_assoc, ← mul_assoc z, ← hz (g ^ j), zpow_add]
      simp only [mul_assoc]
    have h₂ : g ^ j * w * (g ^ i * z) = g ^ (i + j) * (z * w) := by
      rw [mul_assoc, ← mul_assoc w, ← hw (g ^ i), add_comm, zpow_add, ← hz w]
      simp only [mul_assoc]
    rw [h₁, h₂]
  have top : center G = ⊤ := eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => comm y x
  exact ⟨comm, top, QuotientGroup.subsingleton_iff.mpr top⟩

/-- `grp.cosets.quotient-by-centre-cyclic.proof-centraliser-is-everything`. The centre and `g` generate `G`
and lie in the centraliser of `g`; so `g` is central, its coset is the identity, and a cyclic group generated
by its identity is trivial. -/
theorem cyclicCentreQuotient_by_centraliser (G : Type*) [Group G] : CyclicCentreQuotient G := by
  refine claim_of_main fun hc => ?_
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have gen : closure ((center G : Set G) ∪ {g}) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨i, z, hz, rfl⟩ := eq_zpow_mul _ hq x
    exact mul_mem (zpow_mem (subset_closure (Or.inr rfl)) i) (subset_closure (Or.inl hz))
  have sandwich : closure ((center G : Set G) ∪ {g}) ≤ centralizer {g} := by
    refine (closure_le _).mpr (Set.union_subset (center_le_centralizer _) ?_)
    rintro _ rfl
    exact mem_centralizer_singleton_iff.mpr rfl
  have whole : centralizer ({g} : Set G) = ⊤ := eq_top_iff.mpr (gen ▸ sandwich)
  have hgZ : g ∈ center G := mem_center_iff.mpr fun x =>
    mem_centralizer_singleton_iff.mp (whole ▸ mem_top x)
  have one : (g : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff g).mpr hgZ
  have triv : ∀ q : G ⧸ center G, q = 1 := fun q => by
    have : q ∈ zpowers (g : G ⧸ center G) := hq ▸ mem_top q
    rwa [one, zpowers_one_eq_bot, mem_bot] at this
  have top : center G = ⊤ :=
    eq_top_iff.mpr fun x _ => (QuotientGroup.eq_one_iff x).mp (triv x)
  exact ⟨fun x y => mem_center_iff.mp (top ▸ mem_top y) x, top, ⟨fun a b => by rw [triv a, triv b]⟩⟩

/-! ## What passes to a quotient -/

section Inherits

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The cosets of generators generate the quotient: the coset of a word is the word in the cosets. -/
theorem closure_cosets {S : Set G} (hS : closure S = ⊤) :
    closure ((fun s : G => (s : G ⧸ N)) '' S) = ⊤ := by
  refine eq_top_iff.mpr fun q _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ (closure S).toSubmonoid := hS ▸ mem_top x
  rw [closure_toSubmonoid] at hx
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  clear hx
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    rw [List.prod_cons, QuotientGroup.mk_mul]
    refine mul_mem ?_ (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (mem_top _))
    rcases hl a List.mem_cons_self with h | h
    · exact subset_closure ⟨a, h, rfl⟩
    · rw [← inv_mem_iff, ← QuotientGroup.mk_inv]
      exact subset_closure ⟨a⁻¹, h, rfl⟩

/-- The coset of a generator generates the quotient. -/
theorem zpowers_coset {g : G} (hg : zpowers g = ⊤) : zpowers (g : G ⧸ N) = ⊤ := by
  have := closure_cosets N (S := {g}) (by rw [← zpowers_eq_closure, hg])
  rwa [Set.image_singleton, ← zpowers_eq_closure] at this

/-- `grp.cosets.quotient-inherits.proof-push-generators-and-identities-down`. Words in the generators, the
commutator criterion by comparing the cosets of `ab` and `ba`, equations between powers, and the count
`|G| = |G/N| |N|`, in the order of the prose. -/
theorem quotient_inherits :
    ((∀ S : Set G, closure S = ⊤ → closure ((fun s : G => (s : G ⧸ N)) '' S) = ⊤) ∧
      (∀ g : G, zpowers g = ⊤ → zpowers (g : G ⧸ N) = ⊤) ∧
      (IsCyclic G → IsCyclic (G ⧸ N)) ∧
      (∀ (k : ℕ) (S : Finset G), S.card = k → closure (S : Set G) = ⊤ →
        ∃ T : Finset (G ⧸ N), T.card ≤ k ∧ closure (T : Set (G ⧸ N)) = ⊤) ∧
      (Group.FG G → Group.FG (G ⧸ N))) ∧
    (((∀ p q : G ⧸ N, p * q = q * p) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N) ∧
      ((∀ a b : G, a * b = b * a) → ∀ p q : G ⧸ N, p * q = q * p)) ∧
    ((∀ g : G, IsOfFinOrder g →
        IsOfFinOrder (g : G ⧸ N) ∧ orderOf (g : G ⧸ N) ∣ orderOf g) ∧
      ((∀ g : G, IsOfFinOrder g) → ∀ q : G ⧸ N, IsOfFinOrder q) ∧
      (∀ m : ℕ, (∀ g : G, g ^ m = 1) → ∀ q : G ⧸ N, q ^ m = 1)) ∧
    (Finite G → Finite (G ⧸ N) ∧ Nat.card (G ⧸ N) ∣ Nat.card G) := by
  classical
  have finset (S : Finset G) (hS : closure (S : Set G) = ⊤) :
      closure ((S.image fun s : G => (s : G ⧸ N) : Finset (G ⧸ N)) : Set (G ⧸ N)) = ⊤ := by
    rw [Finset.coe_image]
    exact closure_cosets N hS
  have power (g : G) (m : ℕ) (h : g ^ m = 1) : (g : G ⧸ N) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, h, QuotientGroup.mk_one]
  have order (g : G) (hg : IsOfFinOrder g) :
      IsOfFinOrder (g : G ⧸ N) ∧ orderOf (g : G ⧸ N) ∣ orderOf g :=
    ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hg.orderOf_pos, power g _ (pow_orderOf_eq_one g)⟩,
      orderOf_dvd_of_pow_eq_one (power g _ (pow_orderOf_eq_one g))⟩
  have abelian : (∀ p q : G ⧸ N, p * q = q * p) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N := by
    have pair (a b : G) : (a : G ⧸ N) * b = b * a ↔ a⁻¹ * b⁻¹ * a * b ∈ N := by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq, mul_inv_rev]
      simp only [mul_assoc]
    constructor
    · intro h a b
      simpa using (pair a⁻¹ b⁻¹).mp (h _ _)
    · intro h p q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      exact (pair a b).mpr (by simpa using h a⁻¹ b⁻¹)
  refine ⟨⟨fun S => closure_cosets N, fun g => zpowers_coset N, ?_, ?_, ?_⟩, ⟨abelian, ?_⟩,
    ⟨order, ?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, zpowers_coset N hg⟩
  · intro k S hk hS
    exact ⟨_, hk ▸ Finset.card_image_le, finset S hS⟩
  · intro h
    obtain ⟨S, hS, fin⟩ := Group.fg_iff.mp h
    exact Group.fg_iff.mpr ⟨_, closure_cosets N hS, fin.image _⟩
  · intro h
    refine abelian.mpr fun a b => ?_
    have : a * b * a⁻¹ * b⁻¹ = 1 := by rw [h a b]; group
    exact this ▸ one_mem N
  · intro h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (order g (h g)).1
  · intro m h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact power g m (h g)
  · intro _
    exact ⟨inferInstance, Nat.card N, card_eq_card_quotient_mul_card_subgroup N⟩

end Inherits

/-! ## Quotients of cyclic groups -/

/-- If `m` divides the order of `g` (order `0` for infinite order), the powers of `g` in `⟨g ^ m⟩` are those
whose exponent is a multiple of `m`. -/
@[to_additive]
theorem zpow_mem_zpowers_pow {G : Type*} [Group G] {g : G} {m : ℕ} (hm : m ∣ orderOf g) (k : ℤ) :
    g ^ k ∈ zpowers (g ^ m) ↔ (m : ℤ) ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
    rw [← zpow_natCast, ← zpow_mul] at hj
    have h₁ : (m : ℤ) ∣ k - m * j :=
      (Int.natCast_dvd_natCast.mpr hm).trans (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr hj.symm)
    exact (dvd_sub_left (dvd_mul_right _ _)).mp h₁
  · rintro ⟨j, rfl⟩
    exact mem_zpowers_iff.mpr ⟨j, by rw [← zpow_natCast, ← zpow_mul]⟩

/-- Every subgroup of a cyclic group is normal, since the group is abelian. -/
@[to_additive addNormal_of_generator]
theorem normal_of_generator {G : Type*} [Group G] {g : G} (hg : zpowers g = ⊤) (N : Subgroup G) :
    N.Normal where
  conj_mem n hn a := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hg ▸ mem_top a)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hg ▸ mem_top n)
    rwa [(Commute.refl g).zpow_zpow i j, mul_inv_cancel_right]

/-- The order of the coset of `g` is the least positive exponent landing in the subgroup, here `m`; and a
cyclic group has as many elements as its generator has order. -/
@[to_additive card_addQuotient_of_exponents]
theorem card_quotient_of_exponents {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {g : G} {m : ℕ}
    (gen : zpowers (g : G ⧸ N) = ⊤) (hm : 0 < m) (h : ∀ k : ℤ, g ^ k ∈ N ↔ (m : ℤ) ∣ k) :
    Nat.card (G ⧸ N) = m := by
  have lands (k : ℕ) : (g : G ⧸ N) ^ k = 1 ↔ m ∣ k := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← zpow_natCast, h, Int.natCast_dvd_natCast]
  rw [← orderOf_eq_card_of_zpowers_eq_top gen, orderOf_eq_iff hm]
  exact ⟨(lands m).mpr dvd_rfl, fun k hk hk0 hk1 => absurd (Nat.le_of_dvd hk0 ((lands k).mp hk1)) hk.not_ge⟩

/-- In a finite cyclic group `⟨g⟩` of order `n`, a subgroup of order `d` is `⟨g ^ (n / d)⟩`. -/
theorem eq_zpowers_of_card {G : Type*} [Group G] [Finite G] {g : G} (hg : zpowers g = ⊤)
    (H : Subgroup G) : H = zpowers (g ^ (Nat.card G / Nat.card H)) := by
  have hn : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
  have hd : Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card
  have hm : Nat.card G / Nat.card H ∣ Nat.card G := Nat.div_dvd_of_dvd hd
  have hpos : 0 < Nat.card G / Nat.card H := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) Nat.card_pos
  have le : H ≤ zpowers (g ^ (Nat.card G / Nat.card H)) := by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg ▸ mem_top x)
    rw [zpow_mem_zpowers_pow (hn ▸ hm)]
    have h₁ : (g ^ k) ^ Nat.card H = 1 := by
      have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨g ^ k, hx⟩ : H)))
      exact this
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hn] at h₁
    have h₂ : ((Nat.card G / Nat.card H : ℕ) : ℤ) * (Nat.card H : ℤ) ∣ k * (Nat.card H : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
      exact h₁
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast Nat.card_pos.ne') h₂
  refine eq_of_le_of_card_ge le ?_
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hpos.ne' (hn ▸ hm), hn, Nat.div_div_self hd Nat.card_pos.ne']

/-- Part 3: the quotient of an infinite cyclic group by the powers of `g ^ m`. -/
@[to_additive add_infinite_part]
theorem infinite_part {G : Type*} [Group G] {g : G} (h0 : orderOf g = 0) {m : ℕ} (hm : 0 < m)
    [(zpowers (g ^ m)).Normal] (gen : zpowers (g : G ⧸ zpowers (g ^ m)) = ⊤) :
    Nat.card (G ⧸ zpowers (g ^ m)) = m :=
  card_quotient_of_exponents gen hm (zpow_mem_zpowers_pow (h0 ▸ dvd_zero m))

/-- `grp.cosets.quotient-of-cyclic.proof-coset-of-a-generator-generates`. Parts 2 and 3 by the least exponent
landing in the subgroup; part 1 from the additive form of part 3, with the list of the elements by division
with remainder and distinctness by counting. -/
theorem quotient_of_cyclic :
    (∀ n : ℕ, (hn : 0 < n) →
      let Z := AddSubgroup.zmultiples (n : ℤ)
      Nat.card (ℤ ⧸ Z) = n ∧ AddSubgroup.zmultiples ((1 : ℤ) : ℤ ⧸ Z) = ⊤ ∧
      (∀ q : ℤ ⧸ Z, ∃ k : ℕ, k < n ∧ q = ((k : ℤ) : ℤ ⧸ Z)) ∧
      (∀ a : ℤ, a +ᵥ (Z : Set ℤ) = {x | ∃ k : ℤ, x = a + k * n} ∧
        {x : ℤ | (x : ℤ ⧸ Z) = (a : ℤ ⧸ Z)} = {x | ∃ k : ℤ, x = a + k * n}) ∧
      (∀ a b : ℤ, (a : ℤ ⧸ Z) + (b : ℤ ⧸ Z) = ((a + b : ℤ) : ℤ ⧸ Z)) ∧
      ∃ f : Fin n ≃ ℤ ⧸ Z, (∀ k : Fin n, f k = ((k.val : ℤ) : ℤ ⧸ Z)) ∧
        ∀ a b : Fin n, f ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩ = f a + f b) ∧
    (∃ e : ℤ ≃+ ℤ ⧸ AddSubgroup.zmultiples ((0 : ℕ) : ℤ),
      ∀ a : ℤ, e a = (a : ℤ ⧸ AddSubgroup.zmultiples ((0 : ℕ) : ℤ))) ∧
    (∀ (G : Type u) [Group G] (g : G), zpowers g = ⊤ → Finite G → ∀ d : ℕ, d ∣ Nat.card G →
      ∃ _ : (zpowers (g ^ (Nat.card G / d))).Normal,
        (∀ H : Subgroup G, Nat.card H = d ↔ H = zpowers (g ^ (Nat.card G / d))) ∧
        Nat.card (G ⧸ zpowers (g ^ (Nat.card G / d))) = Nat.card G / d ∧
        zpowers (g : G ⧸ zpowers (g ^ (Nat.card G / d))) = ⊤) ∧
    (∀ (G : Type u) [Group G] (g : G), zpowers g = ⊤ → Infinite G → ∀ m : ℕ, 0 < m →
      ∃ _ : (zpowers (g ^ m)).Normal,
        Nat.card (G ⧸ zpowers (g ^ m)) = m ∧ zpowers (g : G ⧸ zpowers (g ^ m)) = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn Z
    have gen1 : AddSubgroup.zmultiples (1 : ℤ) = ⊤ :=
      eq_top_iff.mpr fun x _ => AddSubgroup.mem_zmultiples_iff.mpr ⟨x, by simp⟩
    have gen : AddSubgroup.zmultiples ((1 : ℤ) : ℤ ⧸ Z) = ⊤ := by
      refine eq_top_iff.mpr fun q _ => ?_
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨x, ?_⟩
      rw [← QuotientAddGroup.mk_zsmul, smul_eq_mul, mul_one]
    have card : Nat.card (ℤ ⧸ Z) = n := by
      have h0 : addOrderOf (1 : ℤ) = 0 := by
        rw [addOrderOf_eq_card_of_zmultiples_eq_top gen1, Nat.card_eq_zero_of_infinite]
      have e : n • (1 : ℤ) = n := by simp
      have key := add_infinite_part h0 hn
      rw [e] at key
      exact key gen
    have eq_iff (x a : ℤ) : (x : ℤ ⧸ Z) = (a : ℤ ⧸ Z) ↔ ∃ k : ℤ, x = a + k * n := by
      rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine exists_congr fun k => ?_
      rw [smul_eq_mul]
      constructor <;> intro h <;> linarith
    have remainder (x : ℤ) : (x : ℤ ⧸ Z) = ((x % n : ℤ) : ℤ ⧸ Z) :=
      (eq_iff _ _).mpr ⟨x / n, by rw [mul_comm]; exact (Int.emod_add_mul_ediv x n).symm⟩
    have list (q : ℤ ⧸ Z) : ∃ k : ℕ, k < n ∧ q = ((k : ℤ) : ℤ ⧸ Z) := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have h0 : 0 ≤ x % n := Int.emod_nonneg _ (by omega)
      have h1 : x % n < n := Int.emod_lt_of_pos _ (by omega)
      refine ⟨(x % n).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h0]
      exact remainder x
    refine ⟨card, gen, list, fun a => ⟨?_, Set.ext fun x => eq_iff x a⟩, fun a b => rfl, ?_⟩
    · ext x
      rw [Set.mem_vadd_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
        exact ⟨k, by simp⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k * n, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩, rfl⟩
    · have surj : Function.Surjective fun k : Fin n => ((k.val : ℤ) : ℤ ⧸ Z) := fun q => by
        obtain ⟨k, hk, rfl⟩ := list q
        exact ⟨⟨k, hk⟩, rfl⟩
      refine ⟨Equiv.ofBijective _ (surj.bijective_of_nat_card_le (by rw [card, Nat.card_fin])),
        fun _ => rfl, fun a b => ?_⟩
      change ((((a.val + b.val) % n : ℕ) : ℤ) : ℤ ⧸ Z) = ((a.val + b.val : ℤ) : ℤ ⧸ Z)
      rw [remainder (a.val + b.val : ℤ)]
      push_cast
      rfl
  · refine ⟨AddEquiv.ofBijective (QuotientAddGroup.mk' _) ⟨fun a b h => ?_,
      QuotientAddGroup.mk'_surjective _⟩, fun _ => rfl⟩
    have h' : -a + b ∈ AddSubgroup.zmultiples ((0 : ℕ) : ℤ) := QuotientAddGroup.eq.mp h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
    simp at hk
    omega
  · intro G _ g hg _ d hd
    have := normal_of_generator hg (zpowers (g ^ (Nat.card G / d)))
    have hn : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
    have hm : Nat.card G / d ∣ orderOf g := by
      rw [hn]
      exact Nat.div_dvd_of_dvd hd
    have hpos : 0 < Nat.card G / d :=
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) (Nat.pos_of_dvd_of_pos hd Nat.card_pos)
    refine ⟨this, fun H => ⟨?_, ?_⟩, ?_, zpowers_coset _ hg⟩
    · rintro rfl
      exact eq_zpowers_of_card hg H
    · rintro rfl
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hpos.ne' hm, hn, Nat.div_div_self hd Nat.card_pos.ne']
    · exact card_quotient_of_exponents (zpowers_coset _ hg) hpos (zpow_mem_zpowers_pow hm)
  · intro G _ g hg _ m hm
    have := normal_of_generator hg (zpowers (g ^ m))
    have h0 : orderOf g = 0 := by rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_zero_of_infinite]
    exact ⟨this, infinite_part h0 hm (zpowers_coset _ hg), zpowers_coset _ hg⟩

end Arche.Lessons.GroupProofs.Cosets.QuotientsByCentreAndCyclic
