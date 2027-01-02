import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Homomorphisms out of a cyclic group

Four proofs: exponents that name one element give one value; factoring `k ↦ h ^ k` through a quotient
of the integers; the graph as a cyclic subgroup of the product; one name for each element, with a
carry.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.SourcesGeneratedByOneElement

open Subgroup

section Theorem

variable {G H : Type*} [Group G] [Group H]

/-- The element `a` as an element of `⟨a⟩`. -/
def gen (a : G) : zpowers a := ⟨a, mem_zpowers a⟩

theorem exists_gen_zpow {a : G} (x : zpowers a) : ∃ k : ℤ, gen a ^ k = x := by
  obtain ⟨x, k, rfl⟩ := x
  exact ⟨k, Subtype.ext (by simp [gen])⟩

/-- The theorem on homomorphisms out of the cyclic group `A = ⟨a⟩` (`orderOf a = 0` means that `a`
has infinite order). In part 3, the element `h` to which `φ` is attached satisfies the condition of
part 1 or 2, `φ` is given by the formula with this `h`, and no other element has that property. -/
def HomsFromCyclic (H : Type*) [Group H] (a : G) : Prop :=
  (orderOf a = 0 → ∀ h : H, (∃! φ : zpowers a →* H, φ (gen a) = h) ∧
    ∀ φ : zpowers a →* H, φ (gen a) = h → ∀ k : ℤ, φ (gen a ^ k) = h ^ k) ∧
  (0 < orderOf a → ∀ h : H,
    ((∃ φ : zpowers a →* H, φ (gen a) = h) ↔ h ^ orderOf a = 1) ∧
    (h ^ orderOf a = 1 ↔ orderOf h ∣ orderOf a) ∧
    (∀ φ ψ : zpowers a →* H, φ (gen a) = h → ψ (gen a) = h → φ = ψ) ∧
    ∀ φ : zpowers a →* H, φ (gen a) = h → ∀ k : ℤ, φ (gen a ^ k) = h ^ k) ∧
  ∀ φ : zpowers a →* H,
    ((0 < orderOf a → φ (gen a) ^ orderOf a = 1) ∧ ∀ k : ℤ, φ (gen a ^ k) = φ (gen a) ^ k) ∧
    ∀ h : H, (∀ k : ℤ, φ (gen a ^ k) = h ^ k) → h = φ (gen a)

theorem gen_pow_orderOf (a : G) : gen a ^ orderOf a = 1 :=
  Subtype.ext (by simp [gen, pow_orderOf_eq_one])

/-- The parts of the theorem that both proofs obtain in the same way: the formula, uniqueness and
necessity. What remains is existence. -/
theorem of_existence (a : G)
    (ex : ∀ h : H, (0 < orderOf a → h ^ orderOf a = 1) →
      ∃ φ : zpowers a →* H, φ (gen a) = h) : HomsFromCyclic H a := by
  have formula : ∀ (φ : zpowers a →* H) (h : H), φ (gen a) = h →
      ∀ k : ℤ, φ (gen a ^ k) = h ^ k := by
    rintro φ h rfl k
    exact map_zpow φ (gen a) k
  have unique : ∀ (h : H) (φ ψ : zpowers a →* H), φ (gen a) = h → ψ (gen a) = h → φ = ψ := by
    intro h φ ψ hφ hψ
    refine MonoidHom.ext fun x => ?_
    obtain ⟨k, rfl⟩ := exists_gen_zpow x
    rw [formula φ h hφ, formula ψ h hψ]
  have necessary : ∀ φ : zpowers a →* H, φ (gen a) ^ orderOf a = 1 := by
    intro φ
    rw [← map_pow, gen_pow_orderOf, map_one]
  refine ⟨fun h0 h => ⟨?_, fun φ hφ => formula φ h hφ⟩, fun _ h => ⟨⟨?_, fun hh => ex h fun _ => hh⟩,
    orderOf_dvd_iff_pow_eq_one.symm, unique h, fun φ hφ => formula φ h hφ⟩,
    fun φ => ⟨⟨fun _ => necessary φ, formula φ _ rfl⟩, fun h hh => ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := ex h fun hpos => absurd h0 hpos.ne'
    exact ⟨φ, hφ, fun ψ hψ => unique h ψ φ hψ hφ⟩
  · rintro ⟨φ, rfl⟩
    exact necessary φ
  · simpa using (hh 1).symm

/-- Two exponents that name one element of `⟨a⟩` give the same power of `h`. -/
theorem consistent (a : G) (h : H) (hh : 0 < orderOf a → h ^ orderOf a = 1) {k l : ℤ}
    (hkl : gen a ^ k = gen a ^ l) : h ^ k = h ^ l := by
  have h1 : a ^ (k - l) = 1 := by
    have : a ^ k = a ^ l := by simpa [gen] using congrArg Subtype.val hkl
    rw [zpow_sub, this, mul_inv_cancel]
  have h2 : (orderOf a : ℤ) ∣ k - l := orderOf_dvd_iff_zpow_eq_one.mpr h1
  rcases Nat.eq_zero_or_pos (orderOf a) with h0 | hpos
  · -- infinite order: the exponents are equal
    rw [h0, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h2
    rw [h2]
  · obtain ⟨q, hq⟩ := h2
    have h3 : h ^ (k - l) = 1 := by rw [hq, zpow_mul, zpow_natCast, hh hpos, one_zpow]
    calc h ^ k = h ^ (k - l) * h ^ l := by rw [← zpow_add, sub_add_cancel]
      _ = h ^ l := by rw [h3, one_mul]

/-- `grp.homs.homs-from-cyclic.proof-exponents-agree`: the rule `a ^ k ↦ h ^ k` does not depend on
the exponent, and the product rule is a law of exponents. -/
theorem homs_from_cyclic_by_exponents (a : G) : HomsFromCyclic H a := by
  refine of_existence a fun h hh => ?_
  choose e he using fun x : zpowers a => exists_gen_zpow x
  have value (k : ℤ) : h ^ e (gen a ^ k) = h ^ k := consistent a h hh (he _)
  refine ⟨MonoidHom.mk' (fun x => h ^ e x) ?_, ?_⟩
  · intro x y
    obtain ⟨k, rfl⟩ := exists_gen_zpow x
    obtain ⟨l, rfl⟩ := exists_gen_zpow y
    rw [← zpow_add, value, value, value, zpow_add]
  · have := value 1
    rwa [zpow_one, zpow_one] at this

/-- `grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n`: `⟨a⟩` is a copy of `ℤ/nℤ`, and
`k ↦ h ^ k` factors through `ℤ/nℤ` because `nℤ` lies in its kernel. (`ℤ` is written
multiplicatively.) -/
theorem homs_from_cyclic_by_quotient (a : G) : HomsFromCyclic H a := by
  refine of_existence a fun h hh => ?_
  -- the subgroup `nℤ`, which is `{0}` when `a` has infinite order
  let N : Subgroup (Multiplicative ℤ) := zpowers (Multiplicative.ofAdd (orderOf a : ℤ))
  let θ : Multiplicative ℤ →* zpowers a := zpowersHom (zpowers a) (gen a)
  have θ_apply (k : ℤ) : θ (Multiplicative.ofAdd k) = gen a ^ k := rfl
  have θ_surj : Function.Surjective θ := fun x => by
    obtain ⟨k, hk⟩ := exists_gen_zpow x
    exact ⟨Multiplicative.ofAdd k, hk⟩
  have θ_ker : N = θ.ker := by
    ext k
    obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective k
    have h1 : Multiplicative.ofAdd k ∈ θ.ker ↔ (orderOf a : ℤ) ∣ k := by
      rw [MonoidHom.mem_ker, θ_apply, orderOf_dvd_iff_zpow_eq_one, Subtype.ext_iff]
      simp [gen]
    rw [h1]
    constructor
    · rintro ⟨q, hq⟩
      have hq' : q * (orderOf a : ℤ) = k := by
        have := congrArg Multiplicative.toAdd hq
        simpa using this
      exact ⟨q, by rw [← hq', mul_comm]⟩
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      apply Multiplicative.toAdd.injective
      simp [mul_comm]
  let θbar : Multiplicative ℤ ⧸ N ≃* zpowers a :=
    (QuotientGroup.quotientMulEquivOfEq θ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ θ_surj)
  have θbar_mk (k : ℤ) : θbar (QuotientGroup.mk (Multiplicative.ofAdd k)) = gen a ^ k := rfl
  -- `k ↦ h ^ k`
  let p : Multiplicative ℤ →* H := zpowersHom H h
  have p_apply (k : ℤ) : p (Multiplicative.ofAdd k) = h ^ k := rfl
  have hN : N ≤ p.ker := by
    refine (zpowers_le).mpr ?_
    rw [MonoidHom.mem_ker, p_apply, zpow_natCast]
    rcases Nat.eq_zero_or_pos (orderOf a) with h0 | hpos
    · rw [h0, pow_zero]
    · exact hh hpos
  let pbar : Multiplicative ℤ ⧸ N →* H := QuotientGroup.lift N p hN
  refine ⟨pbar.comp θbar.symm.toMonoidHom, ?_⟩
  have h1 : θbar.symm (gen a) = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [MulEquiv.symm_apply_eq, θbar_mk, zpow_one]
  change pbar (θbar.symm (gen a)) = h
  rw [h1]
  change p (Multiplicative.ofAdd 1) = h
  rw [p_apply, zpow_one]

end Theorem

section GivenGenerator

variable {A H : Type*} [Group A] [Group H]

/-- `grp.homs.homs-from-cyclic.proof-graph-subgroup`: the cyclic subgroup of `A × H` generated by
`(a, h)` meets every column, and meets `{e} × H` only in `(e, e)` exactly under the stated condition;
it is then the graph of the homomorphism. The first two parts are the existence statements; the third
says that the homomorphism whose graph is `⟨(a, h)⟩` exists as soon as any homomorphism with
`a ↦ h` does, and that it sends `a ^ k` to `h ^ k`. -/
theorem existence_by_graph (a : A) (ha : ∀ x : A, x ∈ zpowers a) (h : H) :
    (Infinite A → ∃ φ : A →* H, φ a = h) ∧
    (∀ n : ℕ, 0 < n → Nat.card A = n → ((∃ φ : A →* H, φ a = h) ↔ h ^ n = 1)) ∧
    ((Infinite A ∨ (Finite A ∧ h ^ Nat.card A = 1)) →
      ∃ φ : A →* H, (∀ x y, φ x = y ↔ (x, y) ∈ zpowers ((a, h) : A × H)) ∧
        φ a = h ∧ ∀ k : ℤ, φ (a ^ k) = h ^ k) := by
  set Γ : Subgroup (A × H) := zpowers ((a, h) : A × H) with hΓ
  have mem (k : ℤ) : (a ^ k, h ^ k) ∈ Γ := ⟨k, by simp⟩
  have form : ∀ p ∈ Γ, ∃ k : ℤ, p = (a ^ k, h ^ k) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  have column (x : A) : ∃ y, (x, y) ∈ Γ := by
    obtain ⟨k, rfl⟩ := ha x
    exact ⟨h ^ k, mem k⟩
  -- a graph that meets `{e} × H` only in `(e, e)` is the graph of a homomorphism
  have build : (∀ z, ((1 : A), z) ∈ Γ → z = 1) →
      ∃ φ : A →* H, (∀ x y, φ x = y ↔ (x, y) ∈ Γ) ∧ φ a = h ∧ ∀ k : ℤ, φ (a ^ k) = h ^ k := by
    intro triv
    have single {x : A} {y y' : H} (hy : (x, y) ∈ Γ) (hy' : (x, y') ∈ Γ) : y = y' := by
      have h1 : ((1 : A), y⁻¹ * y') ∈ Γ := by
        simpa using Γ.mul_mem (Γ.inv_mem hy) hy'
      exact inv_mul_eq_one.mp (triv _ h1)
    choose F hF using column
    let φ : A →* H := MonoidHom.mk' F fun x x' => single (hF (x * x')) (Γ.mul_mem (hF x) (hF x'))
    have graph (x : A) (y : H) : φ x = y ↔ (x, y) ∈ Γ :=
      ⟨fun hy => hy ▸ hF x, fun hy => single (hF x) hy⟩
    exact ⟨φ, graph, (graph a h).mpr (mem_zpowers _), fun k => (graph _ _).mpr (mem k)⟩
  have order : orderOf a = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers ha
  have trivInf : Infinite A → ∀ z, ((1 : A), z) ∈ Γ → z = 1 := by
    intro _ z hz
    obtain ⟨k, hk⟩ := form _ hz
    have h0 : orderOf a = 0 := by rw [order, Nat.card_eq_zero_of_infinite]
    have h1 : (orderOf a : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr (congrArg Prod.fst hk).symm
    rw [h0, Nat.cast_zero, zero_dvd_iff] at h1
    rw [show z = h ^ k from congrArg Prod.snd hk, h1, zpow_zero]
  have trivFin : h ^ Nat.card A = 1 → ∀ z, ((1 : A), z) ∈ Γ → z = 1 := by
    intro hh z hz
    obtain ⟨k, hk⟩ := form _ hz
    obtain ⟨q, hq⟩ : (orderOf a : ℤ) ∣ k :=
      orderOf_dvd_iff_zpow_eq_one.mpr (congrArg Prod.fst hk).symm
    rw [show z = h ^ k from congrArg Prod.snd hk, hq, order, zpow_mul, zpow_natCast, hh, one_zpow]
  refine ⟨fun hinf => ?_, fun n _ hc => ⟨?_, fun hh => ?_⟩, ?_⟩
  · obtain ⟨φ, -, h1, -⟩ := build (trivInf hinf)
    exact ⟨φ, h1⟩
  · rintro ⟨φ, hφ⟩
    -- `(e, h ^ n)` lies in the graph, which is contained in that of `φ`
    have h1 : ((1 : A), h ^ n) ∈ Γ := by
      have := mem (n : ℤ)
      rwa [zpow_natCast, zpow_natCast, ← hc, ← order, pow_orderOf_eq_one, order, hc] at this
    obtain ⟨k, hk⟩ := form _ h1
    have h2 : a ^ k = 1 := (congrArg Prod.fst hk).symm
    rw [show h ^ n = h ^ k from congrArg Prod.snd hk, ← hφ, ← map_zpow, h2, map_one]
  · obtain ⟨φ, -, h1, -⟩ := build (trivFin (by rw [hc]; exact hh))
    exact ⟨φ, h1⟩
  · rintro (hinf | ⟨-, hh⟩)
    · exact build (trivInf hinf)
    · exact build (trivFin hh)

/-- `grp.homs.homs-from-cyclic.proof-normal-form`: each element has one name `a ^ r` with `r < n`, the
map is defined on names, and `h ^ n = 1` pays for the carry in the product rule. -/
theorem homs_from_finite_cyclic_by_names (a : A) (ha : ∀ x : A, x ∈ zpowers a) (n : ℕ)
    (hn : 0 < n) (hc : Nat.card A = n) (h : H) :
    ((∃ φ : A →* H, φ a = h) ↔ h ^ n = 1) ∧ (h ^ n = 1 ↔ orderOf h ∣ n) ∧
    (∀ φ ψ : A →* H, φ a = h → ψ a = h → φ = ψ) ∧
    ∀ φ : A →* H, φ a = h → ∀ k : ℤ, φ (a ^ k) = h ^ k := by
  have order : orderOf a = n := (orderOf_eq_card_of_forall_mem_zpowers ha).trans hc
  have han : a ^ n = 1 := by rw [← order, pow_orderOf_eq_one]
  have formula : ∀ φ : A →* H, φ a = h → ∀ k : ℤ, φ (a ^ k) = h ^ k := by
    rintro φ rfl k
    exact map_zpow φ a k
  refine ⟨⟨?_, fun hh => ?_⟩, orderOf_dvd_iff_pow_eq_one.symm, fun φ ψ hφ hψ => ?_, formula⟩
  · rintro ⟨φ, rfl⟩
    rw [← map_pow, han, map_one]
  · -- every element has exactly one name
    have names (x : A) : ∃ r : ℕ, r < n ∧ a ^ r = x := by
      classical
      have hfin : IsOfFinOrder a := orderOf_pos_iff.mp (order ▸ hn)
      obtain ⟨r, hr, hx⟩ := hfin.mem_zpowers_iff_mem_range_orderOf.mp (ha x) |> Finset.mem_image.mp
      exact ⟨r, order ▸ Finset.mem_range.mp hr, hx⟩
    have one_name {r s : ℕ} (hr : r < n) (hs : s < n) (hrs : a ^ r = a ^ s) : r = s :=
      pow_injOn_Iio_orderOf (by simpa [order] using hr) (by simpa [order] using hs) hrs
    choose name name_lt name_eq using names
    have value {r : ℕ} (hr : r < n) : h ^ name (a ^ r) = h ^ r := by
      rw [one_name (name_lt _) hr (name_eq _)]
    refine ⟨MonoidHom.mk' (fun x => h ^ name x) ?_, ?_⟩
    · intro x y
      have hr := name_lt x
      have hs := name_lt y
      have hxy : x * y = a ^ (name x + name y) := by rw [pow_add, name_eq, name_eq]
      change h ^ name (x * y) = h ^ name x * h ^ name y
      by_cases hlt : name x + name y < n
      · -- no carry
        rw [hxy, value hlt, pow_add]
      · -- carry
        have hle : n ≤ name x + name y := not_lt.mp hlt
        have hred : a ^ (name x + name y) = a ^ (name x + name y - n) := by
          conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, han, mul_one]
        rw [hxy, hred, value (by omega : name x + name y - n < n)]
        calc h ^ (name x + name y - n) = h ^ (name x + name y - n) * h ^ n := by rw [hh, mul_one]
          _ = h ^ name x * h ^ name y := by rw [← pow_add, Nat.sub_add_cancel hle, pow_add]
    · change h ^ name a = h
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · simpa using value h1
      · -- `n = 1`: both `a` and `h` are trivial
        obtain rfl : n = 1 := by omega
        have h0 : h = 1 := by simpa using hh
        rw [h0, one_pow]
  · refine MonoidHom.ext fun x => ?_
    obtain ⟨k, rfl⟩ := ha x
    exact (formula φ hφ k).trans (formula ψ hψ k).symm

end GivenGenerator

end Arche.Lessons.GroupProofs.Homomorphisms.SourcesGeneratedByOneElement
