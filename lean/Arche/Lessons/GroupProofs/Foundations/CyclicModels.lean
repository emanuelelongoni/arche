import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic

/-!
# The classification of cyclic groups, and cyclic groups built from symbols

The exponent map is an isomorphism from the integers, or from the residues modulo `n`, onto a cyclic
group: once from the theorem on equal powers, once from the subgroup of the exponents of the identity.
The symbols `a⁰, …, aⁿ⁻¹` with addition of labels modulo `n` form a cyclic group of order `n`, and the
symbols `aⁱ`, for all integers `i`, an infinite cyclic group: once by checking the axioms, once by
transport of structure.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CyclicModels

open Subgroup Multiplicative

/-! ## The exponent map -/

/-- Parts 1 and 2 of the classification for the element `g`: the exponent map is an isomorphism from the
integers if `g` has infinite order, and is well defined and an isomorphism from the residues modulo `n` if
`g` has order `n`. -/
def ExponentMapIso {G : Type*} [Group G] (g : G) : Prop :=
  (orderOf g = 0 → ∃ e : Multiplicative ℤ ≃* G, ∀ k : ℤ, e (ofAdd k) = g ^ k) ∧
  ∀ n : ℕ, 0 < n → orderOf g = n →
    (∀ j k : ℤ, (j : ZMod n) = (k : ZMod n) → g ^ j = g ^ k) ∧
    ∃ e : Multiplicative (ZMod n) ≃* G, ∀ k : ℤ, e (ofAdd (k : ZMod n)) = g ^ k

/-- The first two parts, with injectivity and good definition read off from the theorem on equal
powers. -/
theorem exponentMap_of_distinctPowers {G : Type*} [Group G] {g : G} (hg : zpowers g = ⊤) :
    ExponentMapIso g := by
  have onto : ∀ x : G, ∃ k : ℤ, g ^ k = x := fun x => mem_zpowers_iff.1 (hg ▸ mem_top x)
  constructor
  · intro h0
    have hinj : Function.Injective fun k : ℤ => g ^ k :=
      injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h0)
    let ε : Multiplicative ℤ →* G :=
      { toFun := fun k => g ^ toAdd k
        map_one' := zpow_zero g
        map_mul' := fun j k => zpow_add g (toAdd j) (toAdd k) }
    exact ⟨MulEquiv.ofBijective ε ⟨fun _ _ h => hinj h, fun x => onto x⟩, fun _ => rfl⟩
  · intro n _ hn
    have eq_iff : ∀ j k : ℤ, g ^ j = g ^ k ↔ (j : ZMod n) = (k : ZMod n) := fun j k => by
      rw [zpow_eq_zpow_iff_modEq, hn, ZMod.intCast_eq_intCast_iff]
    refine ⟨fun j k h => (eq_iff j k).2 h, ?_⟩
    let εn : Multiplicative (ZMod n) → G := fun c => g ^ ((toAdd c).cast : ℤ)
    have val : ∀ k : ℤ, εn (ofAdd (k : ZMod n)) = g ^ k := fun k =>
      (eq_iff _ _).2 (ZMod.intCast_zmod_cast _)
    have cls : ∀ c : Multiplicative (ZMod n), ∃ k : ℤ, ofAdd (k : ZMod n) = c := fun c =>
      ⟨((toAdd c).cast : ℤ), congrArg ofAdd (ZMod.intCast_zmod_cast (toAdd c))⟩
    have hmul : ∀ c d, εn (c * d) = εn c * εn d := by
      intro c d
      obtain ⟨j, rfl⟩ := cls c
      obtain ⟨k, rfl⟩ := cls d
      rw [← ofAdd_add, ← Int.cast_add, val, val, val, zpow_add]
    have hbij : Function.Bijective εn := by
      refine ⟨fun c d h => ?_, fun x => ?_⟩
      · obtain ⟨j, rfl⟩ := cls c
        obtain ⟨k, rfl⟩ := cls d
        rw [val, val] at h
        exact congrArg ofAdd ((eq_iff j k).1 h)
      · obtain ⟨k, rfl⟩ := onto x
        exact ⟨_, val k⟩
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' εn hmul) hbij, val⟩

/-- The order of a generator is the order of the group; both are `0` when they are infinite. -/
theorem orderOf_generator {G : Type*} [Group G] {g : G} (hg : zpowers g = ⊤) :
    orderOf g = Nat.card G := by
  rw [← Nat.card_zpowers, hg, Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- Composing one exponent map with the inverse of another gives `g ^ k ↦ h ^ k`. -/
theorem match_generators {G H : Type*} [Group G] [Group H] {g : G} {h : H} (hg : zpowers g = ⊤)
    (hh : zpowers h = ⊤) (hord : orderOf g = orderOf h) :
    ∃ e : G ≃* H, ∀ k : ℤ, e (g ^ k) = h ^ k := by
  have h1 := exponentMap_of_distinctPowers hg
  have h2 := exponentMap_of_distinctPowers hh
  rcases Nat.eq_zero_or_pos (orderOf g) with h0 | hpos
  · obtain ⟨e₁, he₁⟩ := h1.1 h0
    obtain ⟨e₂, he₂⟩ := h2.1 (hord ▸ h0)
    exact ⟨e₁.symm.trans e₂, fun k => by
      rw [← he₁, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, he₂]⟩
  · obtain ⟨-, e₁, he₁⟩ := h1.2 _ hpos rfl
    obtain ⟨-, e₂, he₂⟩ := h2.2 _ hpos hord.symm
    exact ⟨e₁.symm.trans e₂, fun k => by
      rw [← he₁, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, he₂]⟩

/-- `grp.foundations.cyclic-classification.proof-exponent-map`. Parts 1 and 2 come from the laws of
exponents and the theorem on equal powers. Part 3 composes one exponent map with the inverse of another.
Orders are equal when both groups are infinite, or both are finite with the same number of elements. -/
theorem classification {G : Type*} [Group G] :
    (∀ g : G, zpowers g = ⊤ → ExponentMapIso g) ∧
    (IsCyclic G → Infinite G → Nonempty (G ≃* Multiplicative ℤ)) ∧
    (IsCyclic G → ∀ n : ℕ, 0 < n → Nat.card G = n → Nonempty (G ≃* Multiplicative (ZMod n))) ∧
    (∀ {H : Type*} [Group H], IsCyclic G → IsCyclic H →
      (Nonempty (G ≃* H) ↔
        (Infinite G ∧ Infinite H) ∨ (Finite G ∧ Finite H ∧ Nat.card G = Nat.card H))) ∧
    (∀ {H : Type*} [Group H] (g : G) (h : H), zpowers g = ⊤ → zpowers h = ⊤ →
      orderOf g = orderOf h →
      (∀ j k : ℤ, g ^ j = g ^ k → h ^ j = h ^ k) ∧
      ∃ e : G ≃* H, (∀ k : ℤ, e (g ^ k) = h ^ k) ∧ e g = h ∧ ∀ f : G ≃* H, f g = h → f = e) := by
  refine ⟨fun g hg => exponentMap_of_distinctPowers hg, ?_, ?_, ?_, ?_⟩
  · intro hG hinf
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 hG
    obtain ⟨e, -⟩ := (exponentMap_of_distinctPowers hg).1
      ((orderOf_generator hg).trans Nat.card_eq_zero_of_infinite)
    exact ⟨e.symm⟩
  · intro hG n hn hcard
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 hG
    obtain ⟨-, e, -⟩ := (exponentMap_of_distinctPowers hg).2 n hn ((orderOf_generator hg).trans hcard)
    exact ⟨e.symm⟩
  · intro H _ hG hH
    constructor
    · rintro ⟨e⟩
      rcases finite_or_infinite G with hf | hi
      · exact Or.inr ⟨hf, Finite.of_equiv G e.toEquiv, Nat.card_congr e.toEquiv⟩
      · exact Or.inl ⟨hi, Infinite.of_injective e e.injective⟩
    · intro hcard
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 hG
      obtain ⟨h, hh⟩ := isCyclic_iff_exists_zpowers_eq_top.1 hH
      have hord : orderOf g = orderOf h := by
        rw [orderOf_generator hg, orderOf_generator hh]
        rcases hcard with ⟨_, _⟩ | ⟨_, _, h⟩
        · rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
        · exact h
      obtain ⟨e, -⟩ := match_generators hg hh hord
      exact ⟨e⟩
  · intro H _ g h hg hh hord
    obtain ⟨e, he⟩ := match_generators hg hh hord
    refine ⟨fun j k hjk => by rw [← he, hjk, he], e, he, by simpa using he 1, fun f hf => ?_⟩
    ext x
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hg ▸ mem_top x : x ∈ zpowers g)
    rw [map_zpow, hf, he]

/-- `grp.foundations.cyclic-classification.proof-exponents-of-e-form-a-subgroup`. The exponents of the
identity form a subgroup of the integers; its least positive element, or `0`, is a number `m` whose
multiples are the whole subgroup, and `m` is the order of `g`. Equality of powers is then divisibility by
`m`, and one map on the integers modulo `m` serves both cases. -/
theorem exponentsOfIdentity {G : Type*} [Group G] (g : G) (hg : zpowers g = ⊤) :
    ExponentMapIso g := by
  classical
  let E : AddSubgroup ℤ :=
    { carrier := {k | g ^ k = 1}
      zero_mem' := zpow_zero g
      add_mem' := fun {j k} (hj : g ^ j = 1) (hk : g ^ k = 1) => by
        change g ^ (j + k) = 1
        rw [zpow_add, hj, hk, one_mul]
      neg_mem' := fun {k} (hk : g ^ k = 1) => by
        change g ^ (-k) = 1
        rw [zpow_neg, hk, inv_one] }
  have memE : ∀ k, k ∈ E ↔ g ^ k = 1 := fun _ => Iff.rfl
  -- `E` consists of the multiples of the order of `g`
  have hE : ∀ k, k ∈ E ↔ (orderOf g : ℤ) ∣ k := by
    by_cases hpos : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ E
    · obtain ⟨hm0, hmE⟩ := Nat.find_spec hpos
      have hmin : ∀ r : ℕ, r < Nat.find hpos → 0 < r → (r : ℤ) ∉ E := fun r hr h0 hrE =>
        Nat.find_min hpos hr ⟨h0, hrE⟩
      set m := Nat.find hpos
      have hord : orderOf g = m := (orderOf_eq_iff hm0).2
        ⟨by simpa [memE] using hmE, fun r hr h0 h1 => hmin r hr h0 (by simpa [memE] using h1)⟩
      intro k
      rw [hord]
      constructor
      · intro hk
        have hr : k % m ∈ E := by
          rw [Int.emod_def, mul_comm, ← smul_eq_mul]
          exact E.sub_mem hk (E.zsmul_mem hmE _)
        have hr0 : 0 ≤ k % m := Int.emod_nonneg _ (by omega)
        have hrm : k % m < m := Int.emod_lt_of_pos _ (by omega)
        refine Int.dvd_of_emod_eq_zero (by_contra fun hne => ?_)
        refine hmin (k % m).toNat (by omega) (by omega) ?_
        rwa [Int.toNat_of_nonneg hr0]
      · rintro ⟨t, rfl⟩
        rw [mul_comm, ← smul_eq_mul]
        exact E.zsmul_mem hmE _
    · push Not at hpos
      have hord : orderOf g = 0 := orderOf_eq_zero_iff'.2 fun r hr h1 =>
        hpos r hr (by simpa [memE] using h1)
      intro k
      rw [hord, Nat.cast_zero, zero_dvd_iff]
      constructor
      · intro hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · refine hpos (-k).toNat (by omega) ?_
          rw [Int.toNat_of_nonneg (by omega)]
          exact E.neg_mem hk
        · refine hpos k.toNat (by omega) ?_
          rwa [Int.toNat_of_nonneg (by omega)]
      · rintro rfl
        exact E.zero_mem
  -- equal values
  have equal_values : ∀ j k : ℤ, g ^ j = g ^ k ↔ (j : ZMod (orderOf g)) = (k : ZMod (orderOf g)) := by
    intro j k
    rw [eq_comm (a := (j : ZMod (orderOf g))), ZMod.intCast_eq_intCast_iff_dvd_sub, ← hE, memE,
      zpow_sub, mul_inv_eq_one]
  -- one isomorphism for both cases
  have iso : ∃ e : Multiplicative (ZMod (orderOf g)) ≃* G,
      ∀ k : ℤ, e (ofAdd (k : ZMod (orderOf g))) = g ^ k := by
    choose lab hlab using fun c : Multiplicative (ZMod (orderOf g)) =>
      ZMod.intCast_surjective (toAdd c)
    have val : ∀ k : ℤ, g ^ lab (ofAdd (k : ZMod (orderOf g))) = g ^ k := fun k =>
      (equal_values _ _).2 (hlab _)
    let ε : Multiplicative (ZMod (orderOf g)) →* G := MonoidHom.mk' (fun c => g ^ lab c) fun c d => by
      rw [← zpow_add]
      exact (equal_values _ _).2 (by rw [hlab, Int.cast_add, hlab, hlab, toAdd_mul])
    refine ⟨MulEquiv.ofBijective ε ⟨fun c d h => ?_, fun x => ?_⟩, val⟩
    · have := (equal_values _ _).1 h
      rw [hlab, hlab] at this
      exact this
    · obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hg ▸ mem_top x : x ∈ zpowers g)
      exact ⟨_, val k⟩
  refine ⟨fun h0 => ?_, fun n _ hn => ?_⟩
  · rw [h0] at iso
    exact iso
  · rw [hn] at iso equal_values
    exact ⟨fun j k => (equal_values j k).2, iso⟩

/-! ## Symbols -/

/-- The label `k mod n`, an element of `{0, …, n - 1}`. -/
def res {n : ℕ} (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨(k % n).toNat, by have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n); omega⟩

theorem res_coe {n : ℕ} (hn : 0 < n) (k : ℤ) : ((res hn k : ℕ) : ℤ) = k % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- Labels that are congruent modulo `n` are equal. -/
theorem label_ext {n : ℕ} {i j : Fin n} (h : (i : ℤ) ≡ j [ZMOD n]) : i = j := by
  have hi := Int.emod_eq_of_lt (a := i) (b := n) (by omega) (by omega)
  have hj := Int.emod_eq_of_lt (a := j) (b := n) (by omega) (by omega)
  have h : (i : ℤ) % n = j % n := h
  exact Fin.ext (by omega)

theorem res_label {n : ℕ} (hn : 0 < n) (i : Fin n) : res hn i = i :=
  label_ext (by rw [res_coe]; exact Int.mod_modEq _ _)

/-- The rule `aⁱ · aʲ = a^((i + j) mod n)` for labels `0 ≤ i, j ≤ n - 1`. -/
def FiniteRule {n : ℕ} (hn : 0 < n) {C : Type*} (a : Fin n → C) (op : C → C → C) : Prop :=
  ∀ i j : Fin n, op (a i) (a j) = a ⟨((i : ℕ) + j) % n, Nat.mod_lt _ hn⟩

/-- Parts 1 and 2 for an operation `op`: it is the multiplication of a group with the stated identity and
inverses; the `k`-th power of `a¹` is the symbol with label `k mod n`; with the second names the symbols
multiply by adding exponents; and `a¹` generates the group, which is cyclic of order `n`. -/
def FiniteConclusions {n : ℕ} (hn : 0 < n) {C : Type*} (a : Fin n → C) (op : C → C → C) : Prop :=
  ∃ _ : Group C, (∀ x y : C, x * y = op x y) ∧
    (1 : C) = a ⟨0, hn⟩ ∧ (a ⟨0, hn⟩)⁻¹ = a ⟨0, hn⟩ ∧
    (∀ (i : ℕ) (h1 : 1 ≤ i) (hi : i < n), (a ⟨i, hi⟩)⁻¹ = a ⟨n - i, by omega⟩) ∧
    (∀ k : ℤ, a (res hn 1) ^ k = a (res hn k)) ∧
    ((∀ i : Fin n, a (res hn i) = a i) ∧
      ∀ j k : ℤ, a (res hn j) * a (res hn k) = a (res hn (j + k))) ∧
    zpowers (a (res hn 1)) = ⊤ ∧ IsCyclic C ∧ Nat.card C = n

/-- The rule `aⁱ · aʲ = aⁱ⁺ʲ` for all integers. -/
def InfiniteRule {C : Type*} (a : ℤ → C) (op : C → C → C) : Prop :=
  ∀ i j : ℤ, op (a i) (a j) = a (i + j)

/-- Parts 3 and 4 for an operation `op`. -/
def InfiniteConclusions {C : Type*} (a : ℤ → C) (op : C → C → C) : Prop :=
  ∃ _ : Group C, (∀ x y : C, x * y = op x y) ∧ 1 = a 0 ∧ (∀ i, (a i)⁻¹ = a (-i)) ∧
    (∀ k : ℤ, a 1 ^ k = a k) ∧ zpowers (a 1) = ⊤ ∧ IsCyclic C ∧ Infinite C

/-- The theorem on symbols: in both cases the rule defines exactly one operation, and that operation has
all the stated properties. The symbols are the values of a bijective labelling `a`. -/
def SymbolsTheorem.{u} : Prop :=
  (∀ (n : ℕ) (hn : 0 < n) (C : Type u) (a : Fin n → C), Function.Bijective a →
    (∃! op, FiniteRule hn a op) ∧ ∀ op, FiniteRule hn a op → FiniteConclusions hn a op) ∧
  (∀ (C : Type u) (a : ℤ → C), Function.Bijective a →
    (∃! op, InfiniteRule a op) ∧ ∀ op, InfiniteRule a op → InfiniteConclusions a op)

/-- A rule on labels defines exactly one operation on the symbols. -/
theorem existsUnique_op {L C : Type*} {a : L → C} (ha : Function.Bijective a) (add : L → L → L) :
    ∃! op : C → C → C, ∀ i j, op (a i) (a j) = a (add i j) := by
  let e := Equiv.ofBijective a ha
  have he : ∀ i, e.symm (a i) = i := e.symm_apply_apply
  refine ⟨fun x y => a (add (e.symm x) (e.symm y)), fun i j => by simp only [he], fun op hop => ?_⟩
  funext x y
  obtain ⟨i, rfl⟩ := ha.2 x
  obtain ⟨j, rfl⟩ := ha.2 y
  simp only [he, hop]

/-- The rule for arbitrary integers in place of labels. -/
theorem rule_res {n : ℕ} {hn : 0 < n} {C : Type*} {a : Fin n → C} {op : C → C → C}
    (h : FiniteRule hn a op) (j k : ℤ) : op (a (res hn j)) (a (res hn k)) = a (res hn (j + k)) := by
  rw [h]
  refine congrArg a (label_ext ?_)
  rw [res_coe]
  push_cast
  rw [res_coe, res_coe]
  exact (Int.mod_modEq _ _).trans (((Int.mod_modEq _ _).add (Int.mod_modEq _ _)).trans
    (Int.mod_modEq _ _).symm)

/-- The end of part 2, common to both proofs: every symbol is a power of `a¹`. -/
theorem generated {L C : Type*} [Group C] {a : L → C} (ha : Function.Surjective a) (x : C)
    (h : ∀ i, ∃ k : ℤ, x ^ k = a i) : zpowers x = ⊤ :=
  (eq_top_iff' _).2 fun y => by
    obtain ⟨i, rfl⟩ := ha y
    exact mem_zpowers_iff.2 (h i)

/-- `grp.foundations.cyclic-group-on-symbols.proof-check-each-axiom`. Each axiom is checked on labels,
where both sides are congruent modulo `n`; powers of `a¹` are computed by induction for `k ≥ 0` and by the
formula for the inverse for `k < 0`. -/
theorem checkEachAxiom : SymbolsTheorem := by
  constructor
  · intro n hn C a ha
    refine ⟨existsUnique_op ha _, fun op hop => ?_⟩
    let inv : C → C := fun x =>
      a ⟨(n - (Equiv.ofBijective a ha).symm x) % n, Nat.mod_lt _ hn⟩
    have hinv : ∀ i : Fin n, inv (a i) = a ⟨(n - i) % n, Nat.mod_lt _ hn⟩ := fun i => by
      have : (Equiv.ofBijective a ha).symm (a i) = i := Equiv.symm_apply_apply _ i
      simp only [inv, this]
    have one_op : ∀ i, op (a ⟨0, hn⟩) (a i) = a i := fun i => by
      rw [hop]
      exact congrArg a (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
    have op_one : ∀ i, op (a i) (a ⟨0, hn⟩) = a i := fun i => by
      rw [hop]
      exact congrArg a (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
    have assoc : ∀ i j l, op (op (a i) (a j)) (a l) = op (a i) (op (a j) (a l)) := fun i j l => by
      rw [hop, hop, hop, hop]
      refine congrArg a (Fin.ext ?_)
      change (((i : ℕ) + j) % n + l) % n = (i + (j + l) % n) % n
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    have inv_op : ∀ i, op (inv (a i)) (a i) = a ⟨0, hn⟩ := fun i => by
      rw [hinv, hop]
      refine congrArg a (Fin.ext ?_)
      change ((n - (i : ℕ)) % n + i) % n = 0
      rw [Nat.mod_add_mod, Nat.sub_add_cancel i.2.le, Nat.mod_self]
    let G : Group C :=
      { mul := op
        one := a ⟨0, hn⟩
        inv := inv
        mul_assoc := fun x y z => by
          obtain ⟨i, rfl⟩ := ha.2 x
          obtain ⟨j, rfl⟩ := ha.2 y
          obtain ⟨l, rfl⟩ := ha.2 z
          exact assoc i j l
        one_mul := fun x => by obtain ⟨i, rfl⟩ := ha.2 x; exact one_op i
        mul_one := fun x => by obtain ⟨i, rfl⟩ := ha.2 x; exact op_one i
        inv_mul_cancel := fun x => by obtain ⟨i, rfl⟩ := ha.2 x; exact inv_op i }
    have mul_def : ∀ x y : C, x * y = op x y := fun _ _ => rfl
    have one_def : (1 : C) = a ⟨0, hn⟩ := rfl
    have inv0 : (a ⟨0, hn⟩)⁻¹ = a ⟨0, hn⟩ := by rw [← one_def, inv_one]
    have invi : ∀ (i : ℕ) (h1 : 1 ≤ i) (hi : i < n), (a ⟨i, hi⟩)⁻¹ = a ⟨n - i, by omega⟩ := by
      intro i h1 hi
      refine inv_eq_of_mul_eq_one_right ?_
      rw [mul_def, hop, one_def]
      refine congrArg a (Fin.ext ?_)
      change (i + (n - i)) % n = 0
      rw [Nat.add_sub_cancel' hi.le, Nat.mod_self]
    have res0 : res hn 0 = ⟨0, hn⟩ := Fin.ext (by simp [res])
    have pow_nat : ∀ k : ℕ, a (res hn 1) ^ k = a (res hn k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, one_def, Nat.cast_zero, res0]
      | succ k ih => rw [pow_succ, ih, mul_def, rule_res hop, Nat.cast_succ]
    have pow_int : ∀ k : ℤ, a (res hn 1) ^ k = a (res hn k) := by
      intro k
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [zpow_natCast]
        exact pow_nat m
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨(-k).toNat, by omega⟩
        rw [zpow_neg, zpow_natCast, pow_nat]
        have hr := res_coe hn m
        rcases Nat.eq_zero_or_pos (res hn m : ℕ) with h0 | h0
        · have e1 : res hn m = ⟨0, hn⟩ := Fin.ext h0
          have e2 : res hn (-m) = ⟨0, hn⟩ := by
            refine label_ext ?_
            rw [res_coe]
            refine (Int.mod_modEq _ _).trans ?_
            have : (n : ℤ) ∣ m := Int.dvd_of_emod_eq_zero (by omega)
            exact Int.modEq_zero_iff_dvd.2 (dvd_neg.2 this)
          rw [e1, e2, inv0]
        · have := invi (res hn m) h0 (res hn m).2
          rw [Fin.eta] at this
          rw [this]
          refine congrArg a (label_ext ?_)
          have hlt := (res hn m).2
          rw [res_coe]
          change ((n - (res hn m : ℕ) : ℕ) : ℤ) ≡ _ [ZMOD n]
          rw [Nat.cast_sub hlt.le, hr]
          refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
          have h1 : (n : ℤ) - m % n ≡ 0 - m [ZMOD n] :=
            Int.ModEq.sub (Int.modEq_zero_iff_dvd.2 dvd_rfl) (Int.mod_modEq _ _)
          rwa [zero_sub] at h1
    have gen := generated ha.2 (a (res hn 1)) fun i => ⟨i, by rw [pow_int, res_label]⟩
    exact ⟨G, mul_def, one_def, inv0, invi, pow_int,
      ⟨fun i => by rw [res_label], fun j k => rule_res hop j k⟩, gen,
      isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, gen⟩,
      (Nat.card_congr (Equiv.ofBijective a ha)).symm.trans (Nat.card_fin n)⟩
  · intro C a ha
    refine ⟨existsUnique_op ha _, fun op hop => ?_⟩
    let G : Group C :=
      { mul := op
        one := a 0
        inv := fun x => a (-(Equiv.ofBijective a ha).symm x)
        mul_assoc := fun x y z => by
          obtain ⟨i, rfl⟩ := ha.2 x
          obtain ⟨j, rfl⟩ := ha.2 y
          obtain ⟨l, rfl⟩ := ha.2 z
          change op (op _ _) _ = op _ (op _ _)
          rw [hop, hop, hop, hop, add_assoc]
        one_mul := fun x => by
          obtain ⟨i, rfl⟩ := ha.2 x
          exact (hop 0 i).trans (by rw [zero_add])
        mul_one := fun x => by
          obtain ⟨i, rfl⟩ := ha.2 x
          exact (hop i 0).trans (by rw [add_zero])
        inv_mul_cancel := fun x => by
          obtain ⟨i, rfl⟩ := ha.2 x
          have : (Equiv.ofBijective a ha).symm (a i) = i := Equiv.symm_apply_apply _ i
          change op (a (-(Equiv.ofBijective a ha).symm (a i))) (a i) = a 0
          rw [this, hop, neg_add_cancel] }
    have mul_def : ∀ x y : C, x * y = op x y := fun _ _ => rfl
    have one_def : (1 : C) = a 0 := rfl
    have hinv : ∀ i, (a i)⁻¹ = a (-i) := fun i => inv_eq_of_mul_eq_one_right (by
      rw [mul_def, hop, add_neg_cancel, one_def])
    have pow_nat : ∀ k : ℕ, a 1 ^ k = a k := by
      intro k
      induction k with
      | zero => rw [pow_zero, one_def, Nat.cast_zero]
      | succ k ih => rw [pow_succ, ih, mul_def, hop, Nat.cast_succ]
    have pow_int : ∀ k : ℤ, a 1 ^ k = a k := by
      intro k
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [zpow_natCast]
        exact pow_nat m
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨(-k).toNat, by omega⟩
        rw [zpow_neg, zpow_natCast, pow_nat, hinv]
    have gen := generated ha.2 (a 1) fun i => ⟨i, pow_int i⟩
    exact ⟨G, mul_def, one_def, hinv, pow_int, gen, isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, gen⟩,
      Infinite.of_injective a ha.1⟩

/-- `grp.foundations.cyclic-group-on-symbols.proof-transport-from-residues`. The renaming
`[k] ↦ a^(k mod n)` is a bijection from the residues, the group structure is transported along it, the
transported operation is the rule, and the renaming carries the multiples of `[1]` to the powers
of `a¹`. The infinite case renames the integers. -/
theorem transportFromResidues : SymbolsTheorem := by
  constructor
  · intro n hn C a ha
    refine ⟨existsUnique_op ha _, fun op hop => ?_⟩
    have : NeZero n := ⟨hn.ne'⟩
    -- the renaming; it does not depend on the integer that names the class
    let f₀ : Multiplicative (ZMod n) → C := fun c => a ⟨(toAdd c).val, ZMod.val_lt _⟩
    have f₀_val : ∀ k : ℤ, f₀ (ofAdd (k : ZMod n)) = a (res hn k) := fun k =>
      congrArg a (Fin.ext (by
        have h1 := ZMod.val_intCast (n := n) k
        have h2 := res_coe hn k
        change ((k : ZMod n)).val = (res hn k : ℕ)
        omega))
    have f₀_bij : Function.Bijective f₀ := by
      refine ⟨fun c d h => ?_, fun x => ?_⟩
      · exact ZMod.val_injective n (congrArg Fin.val (ha.1 h))
      · obtain ⟨i, rfl⟩ := ha.2 x
        exact ⟨ofAdd ((i : ℤ) : ZMod n), by rw [f₀_val, res_label]⟩
    let e : Multiplicative (ZMod n) ≃ C := Equiv.ofBijective f₀ f₀_bij
    let G : Group C := e.symm.group
    -- the renaming is an isomorphism for the transported structure
    let f : Multiplicative (ZMod n) ≃* C := (e.symm.mulEquiv).symm
    have f_val : ∀ k : ℤ, f (ofAdd (k : ZMod n)) = a (res hn k) := f₀_val
    have f_lab : ∀ i : Fin n, f (ofAdd ((i : ℤ) : ZMod n)) = a i := fun i => by
      rw [f_val, res_label]
    have mul_def : ∀ x y : C, x * y = op x y := by
      intro x y
      obtain ⟨i, rfl⟩ := ha.2 x
      obtain ⟨j, rfl⟩ := ha.2 y
      rw [hop, ← f_lab i, ← f_lab j, ← map_mul, ← ofAdd_add, ← Int.cast_add, f_val]
      refine congrArg a (label_ext ?_)
      rw [res_coe]
      push_cast
      exact Int.ModEq.refl _
    have res0 : res hn 0 = ⟨0, hn⟩ := Fin.ext (by simp [res])
    have one_def : (1 : C) = a ⟨0, hn⟩ := by
      rw [← res0, ← f_val, Int.cast_zero, ofAdd_zero, map_one]
    have hinv : ∀ i : Fin n, (a i)⁻¹ = a (res hn (n - i)) := fun i => by
      rw [← f_lab i, ← map_inv, ← ofAdd_neg, ← f_val]
      simp
    have pow_int : ∀ k : ℤ, a (res hn 1) ^ k = a (res hn k) := fun k => by
      rw [← f_val, ← f_val, ← map_zpow, ← ofAdd_zsmul, Int.cast_one, zsmul_one]
    have gen := generated ha.2 (a (res hn 1)) fun i => ⟨i, by rw [pow_int, res_label]⟩
    refine ⟨G, mul_def, one_def, ?_, ?_, pow_int,
      ⟨fun i => by rw [res_label], fun j k => ?_⟩, gen,
      isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, gen⟩,
      (Nat.card_congr (Equiv.ofBijective a ha)).symm.trans (Nat.card_fin n)⟩
    · rw [← one_def, inv_one]
    · intro i h1 hi
      rw [hinv]
      refine congrArg a (Eq.trans ?_ (res_label hn _))
      congr 1
      push_cast [Nat.cast_sub hi.le]
      rfl
    · rw [← f_val, ← f_val, ← map_mul, ← ofAdd_add, ← Int.cast_add, f_val]
  · intro C a ha
    refine ⟨existsUnique_op ha _, fun op hop => ?_⟩
    let e : Multiplicative ℤ ≃ C := toAdd.trans (Equiv.ofBijective a ha)
    let G : Group C := e.symm.group
    let f : Multiplicative ℤ ≃* C := (e.symm.mulEquiv).symm
    have f_val : ∀ k : ℤ, f (ofAdd k) = a k := fun _ => rfl
    have mul_def : ∀ x y : C, x * y = op x y := by
      intro x y
      obtain ⟨i, rfl⟩ := ha.2 x
      obtain ⟨j, rfl⟩ := ha.2 y
      rw [hop, ← f_val, ← f_val, ← map_mul, ← ofAdd_add, f_val]
    have one_def : (1 : C) = a 0 := by rw [← f_val, ofAdd_zero, map_one]
    have hinv : ∀ i, (a i)⁻¹ = a (-i) := fun i => by rw [← f_val, ← f_val, ofAdd_neg, map_inv]
    have pow_int : ∀ k : ℤ, a 1 ^ k = a k := fun k => by
      rw [← f_val, ← f_val, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
    have gen := generated ha.2 (a 1) fun i => ⟨i, pow_int i⟩
    exact ⟨G, mul_def, one_def, hinv, pow_int, gen, isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, gen⟩,
      Infinite.of_injective a ha.1⟩

end Arche.Lessons.GroupProofs.Foundations.CyclicModels
