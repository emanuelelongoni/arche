import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The units modulo a prime

Two proofs that the units modulo a prime `p` form a cyclic group of order `p - 1`, and the
counts and tests for primitive roots that follow.
-/

namespace Arche.Lessons.GroupProofs.Foundations.PrimeUnits

open Subgroup

/-- The claim of the statement atom `grp.foundations.units-mod-prime-cyclic`. -/
def UnitsCyclicOfOrder (p : ℕ) : Prop := IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1

section
variable {p : ℕ} [Fact p.Prime]

private theorem card_units : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units p]

/-- At most `d` units satisfy `x ^ d = 1`: they are roots of a polynomial of degree `d`. -/
private theorem few_roots {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter fun x : (ZMod p)ˣ => x ^ d = 1).card ≤ d := by
  classical
  calc _ ≤ (Polynomial.nthRoots d (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun u => (u : ZMod p)) (fun u hu => ?_)
          (fun u _ v _ h => Units.ext h)
        have h1 : u ^ d = 1 := by simpa using hu
        have h2 : (u : ZMod p) ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
        simpa [Polynomial.mem_nthRoots hd] using h2
    _ ≤ Multiset.card (Polynomial.nthRoots d (1 : ZMod p)) := Multiset.toFinset_card_le _
    _ ≤ d := Polynomial.card_nthRoots d 1

end

/-- Atom `grp.foundations.primitive-root-mod-p.proof-root-bound-then-count`. For every `d ≥ 1` at
most `d` units satisfy `x ^ d = 1`, by the root bound; that is the hypothesis of the counting
criterion for cyclic groups. -/
theorem units_cyclic_by_root_bound (p : ℕ) (hp : p.Prime) : UnitsCyclicOfOrder p := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨isCyclic_of_card_pow_eq_one_le fun d hd => few_roots hd, card_units⟩

/-- Atom `grp.foundations.primitive-root-mod-p.proof-element-of-maximal-order`. Let `a` have the
largest order `m`. An element of order `lcm (m, k)` shows that every order `k` divides `m`; so all
`p - 1` units are roots of `X ^ m - 1`, whence `p - 1 ≤ m`; and the `m` powers of `a` are units,
whence `m ≤ p - 1`. -/
theorem units_cyclic_by_maximal_order (p : ℕ) (hp : p.Prime) : UnitsCyclicOfOrder p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, hmax⟩ := Finite.exists_max fun x : (ZMod p)ˣ => orderOf x
  have hm : 0 < orderOf a := orderOf_pos a
  have hdvd : ∀ b : (ZMod p)ˣ, orderOf b ∣ orderOf a := by
    intro b
    obtain ⟨c, -, hc⟩ := (Commute.all a b).exists_orderOf_eq_lcm
    have hle : Nat.lcm (orderOf a) (orderOf b) ≤ orderOf a := hc ▸ hmax c
    have heq : Nat.lcm (orderOf a) (orderOf b) = orderOf a :=
      le_antisymm hle (Nat.le_of_dvd (Nat.lcm_pos hm (orderOf_pos b)) (Nat.dvd_lcm_left _ _))
    exact heq ▸ Nat.dvd_lcm_right (orderOf a) (orderOf b)
  have hall : (Finset.univ.filter fun x : (ZMod p)ˣ => x ^ orderOf a = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun b _ => orderOf_dvd_iff_pow_eq_one.mp (hdvd b)
  have h1 : p - 1 ≤ orderOf a := by
    have := few_roots (p := p) hm
    rwa [hall, Finset.card_univ, ← Nat.card_eq_fintype_card, card_units] at this
  have h2 : orderOf a ≤ p - 1 := by
    rw [← Nat.card_zpowers, ← card_units (p := p)]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have h3 : Nat.card (zpowers a) = Nat.card (ZMod p)ˣ := by
    rw [Nat.card_zpowers, card_units]; exact le_antisymm h2 h1
  have htop : zpowers a = ⊤ := Subgroup.eq_top_of_card_eq _ h3
  exact ⟨⟨a, fun b => by
    change b ∈ zpowers a
    rw [htop]; exact mem_top b⟩, card_units⟩

/-- An integer `g`, not divisible by `p`, whose class generates the group of units modulo `p`. -/
def IsPrimitiveRootMod (p : ℕ) (g : ℤ) : Prop :=
  ¬ (p : ℤ) ∣ g ∧ ∃ u : (ZMod p)ˣ, (u : ZMod p) = (g : ZMod p) ∧ ∀ v : (ZMod p)ˣ, v ∈ zpowers u

section
variable {p : ℕ} [Fact p.Prime]

private theorem unit_of {g : ℤ} (hg : ¬ (p : ℤ) ∣ g) : ∃ u : (ZMod p)ˣ, (u : ZMod p) = g :=
  ⟨Units.mk0 (g : ZMod p) fun h => hg ((CharP.intCast_eq_zero_iff (ZMod p) p g).mp h), rfl⟩

private theorem not_dvd_of_unit {g : ℤ} {u : (ZMod p)ˣ} (hu : (u : ZMod p) = g) :
    ¬ (p : ℤ) ∣ g := fun h =>
  u.ne_zero (hu.trans ((CharP.intCast_eq_zero_iff (ZMod p) p g).mpr h))

private theorem gen_iff_order (u : (ZMod p)ˣ) : (∀ v, v ∈ zpowers u) ↔ orderOf u = p - 1 := by
  constructor
  · intro h
    rw [orderOf_eq_card_of_forall_mem_zpowers h, card_units]
  · intro h v
    have : zpowers u = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h, card_units])
    rw [this]; exact mem_top v

private theorem prim_iff {g : ℤ} {u : (ZMod p)ˣ} (hu : (u : ZMod p) = g) :
    IsPrimitiveRootMod p g ↔ orderOf u = p - 1 := by
  rw [← gen_iff_order]
  constructor
  · rintro ⟨-, v, hv, h⟩
    rwa [Units.ext (hu.trans hv.symm)]
  · exact fun h => ⟨not_dvd_of_unit hu, u, hu, h⟩

private theorem modEq_pow_iff {g a : ℤ} {u v : (ZMod p)ˣ} (hu : (u : ZMod p) = g)
    (hv : (v : ZMod p) = a) (i : ℕ) : a ≡ g ^ i [ZMOD p] ↔ v = u ^ i := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ← hu, ← hv, ← Units.val_pow_eq_pow_val,
    Units.val_inj]

private theorem prim_iff_enumerates {g : ℤ} (hg : ¬ (p : ℤ) ∣ g) :
    IsPrimitiveRootMod p g ↔
      ∀ a : ℤ, ¬ (p : ℤ) ∣ a → ∃! i : ℕ, i < p - 1 ∧ a ≡ g ^ i [ZMOD p] := by
  obtain ⟨u, hu⟩ := unit_of hg
  rw [prim_iff hu]
  constructor
  · intro hord a ha
    obtain ⟨v, hv⟩ := unit_of ha
    have hmem := (gen_iff_order u).mpr hord v
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
    obtain ⟨i, hi, hiv⟩ := hmem
    rw [Finset.mem_range] at hi
    refine ⟨i, ⟨hord ▸ hi, (modEq_pow_iff hu hv i).mpr hiv.symm⟩, ?_⟩
    rintro j ⟨hj, hja⟩
    have hjv := (modEq_pow_iff hu hv j).mp hja
    exact pow_injOn_Iio_orderOf (hord ▸ hj : j < orderOf u) hi (hjv.symm.trans hiv.symm)
  · intro h
    rw [← gen_iff_order]
    intro v
    have hv : (v : ZMod p) = (((v : ZMod p).val : ℤ) : ZMod p) := by simp
    obtain ⟨i, ⟨-, hi⟩, -⟩ := h _ (not_dvd_of_unit hv)
    rw [(modEq_pow_iff hu hv i).mp hi]
    exact npow_mem_zpowers u i

end

/-- Atom `grp.foundations.primitive-root-mod-p.proof-cyclic-group-consequences`. The conjuncts:
the two reformulations of the definition; cyclicity, order and existence (part 1); the three
counts (part 2); the test by prime divisors (part 3); the case `p = 2`; and the remark that the
units modulo 8 are not cyclic. Everything is read off from cyclicity of the group of units, as in
the prose. -/
theorem primitive_roots_mod_prime (p : ℕ) (hp : p.Prime) :
    (∀ g : ℤ, ¬ (p : ℤ) ∣ g →
      (IsPrimitiveRootMod p g ↔ orderOf (g : ZMod p) = p - 1) ∧
      (IsPrimitiveRootMod p g ↔
        ∀ a : ℤ, ¬ (p : ℤ) ∣ a → ∃! i : ℕ, i < p - 1 ∧ a ≡ g ^ i [ZMOD p])) ∧
    (IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1 ∧ ∃ g : ℤ, IsPrimitiveRootMod p g) ∧
    ({a : ℕ | 1 ≤ a ∧ a ≤ p - 1 ∧ IsPrimitiveRootMod p a}.ncard = Nat.totient (p - 1) ∧
      (∀ d : ℕ, d ∣ p - 1 → {u : (ZMod p)ˣ | orderOf u = d}.ncard = Nat.totient d) ∧
      (∀ d : ℕ, 1 ≤ d → {x : ZMod p | x ^ d = 1}.ncard = Nat.gcd d (p - 1))) ∧
    (∀ g : ℤ, ¬ (p : ℤ) ∣ g → (IsPrimitiveRootMod p g ↔
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → ¬ g ^ ((p - 1) / q) ≡ 1 [ZMOD p])) ∧
    (p = 2 → Subsingleton (ZMod p)ˣ ∧ IsPrimitiveRootMod p 1) ∧
    ¬ IsCyclic (ZMod 8)ˣ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcyc, hcard⟩ := units_cyclic_by_root_bound p hp
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hval : ∀ u : (ZMod p)ˣ, (u : ZMod p) = (((u : ZMod p).val : ℤ) : ZMod p) := by simp
  have count : ∀ d : ℕ, d ∣ p - 1 → {u : (ZMod p)ˣ | orderOf u = d}.ncard = Nat.totient d := by
    intro d hd
    rw [← IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (d := d)
      (by rwa [← Nat.card_eq_fintype_card, hcard]), ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp
  refine ⟨fun g hg => ⟨?_, prim_iff_enumerates hg⟩, ⟨hcyc, hcard, ?_⟩, ⟨?_, count, ?_⟩,
    fun g hg => ?_, ?_, ZMod.not_isCyclic_units_eight⟩
  · obtain ⟨u, hu⟩ := unit_of hg
    rw [prim_iff hu, ← hu, orderOf_units]
  · obtain ⟨u, hu⟩ := hcyc.exists_generator
    exact ⟨_, not_dvd_of_unit (hval u), u, hval u, hu⟩
  · rw [← count (p - 1) dvd_rfl]
    symm
    refine Set.ncard_congr (fun u _ => (u : ZMod p).val) ?_ ?_ ?_
    · intro u hu
      have h0 : (u : ZMod p).val ≠ 0 := fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
      have h1 := ZMod.val_lt (u : ZMod p)
      exact ⟨by omega, by omega, (prim_iff (hval u)).mpr hu⟩
    · intro u v _ _ h
      exact Units.ext (ZMod.val_injective p h)
    · rintro a ⟨h1, h2, hprim⟩
      obtain ⟨u, hu⟩ := unit_of hprim.1
      refine ⟨u, (prim_iff hu).mp hprim, ?_⟩
      have h3 : (u : ZMod p) = (a : ZMod p) := by simpa using hu
      change (u : ZMod p).val = a
      rw [h3, ZMod.val_natCast_of_lt (by omega)]
  · intro d hd
    have hker : Nat.card (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker = Nat.gcd d (p - 1) := by
      rw [IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_comm]
    rw [← hker]
    symm
    refine Set.ncard_congr (s := {u : (ZMod p)ˣ | u ^ d = 1}) (fun u _ => (u : ZMod p)) ?_ ?_ ?_
    · intro u hu
      have hu' : u ^ d = 1 := hu
      change (u : ZMod p) ^ d = 1
      rw [← Units.val_pow_eq_pow_val, hu', Units.val_one]
    · exact fun u v _ _ h => Units.ext h
    · intro x hx
      have hx' : x ^ d = 1 := hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at hx'
        exact zero_ne_one hx'
      exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx'), rfl⟩
  · obtain ⟨u, hu⟩ := unit_of hg
    have tr : ∀ i : ℕ, g ^ i ≡ 1 [ZMOD p] ↔ u ^ i = 1 := by
      intro i
      have h1 : ((1 : (ZMod p)ˣ) : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
      rw [Int.modEq_comm, modEq_pow_iff hu h1, eq_comm]
    simp only [tr]
    rw [prim_iff hu]
    constructor
    · intro hord q hq hqd h1
      have h2 := orderOf_le_of_pow_eq_one (Nat.div_pos (Nat.le_of_dvd hpos hqd) hq.pos) h1
      have h3 := Nat.div_lt_self hpos hq.one_lt
      omega
    · intro h
      have hfull : u ^ (p - 1) = 1 := by rw [← hcard]; exact pow_card_eq_one'
      exact orderOf_eq_of_pow_and_pow_div_prime hfull h
  · rintro rfl
    have hsub : Subsingleton (ZMod 2)ˣ :=
      (Nat.card_eq_one_iff_unique.mp (by rw [hcard])).1
    exact ⟨hsub, by decide, 1, by simp, fun v => by
      rw [Subsingleton.elim v 1]; exact one_mem _⟩

end Arche.Lessons.GroupProofs.Foundations.PrimeUnits
