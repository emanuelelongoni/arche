import Arche.Lessons.CertFour.AbDual.ExtendByOneElement
import Arche.Lessons.CertFour.AbFinite.Exponent
import Arche.Lessons.CertFour.AbFinite.MaximalOrderSplits

/-! In a finite abelian group an element whose order is the exponent splits off, and so the group
is a product of cyclic subgroups whose orders divide one another. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Sums.ExponentSplits

open Subgroup Monoid
open scoped Pointwise
open Arche.Lessons.CertFour.AbFinite.Shared (InternalProduct internal_of)
open Arche.Lessons.CertFour.AbFinite.MaximalOrderSplits (complement_of_retraction)

universe u

/-! ### Step 1: extend the identity of `⟨u⟩` by one element after another -/

/-- The cited lemma `grp.abelian.extend-by-one-element`, written multiplicatively. -/
lemma extend_by_one {G B : Type u} [CommGroup G] [CommGroup B] (H : Subgroup G) (f : H →* B)
    (x : G) (d : ℕ) (hd : ∀ m : ℤ, x ^ m ∈ H ↔ (d : ℤ) ∣ m) (hx : x ^ d ∈ H) (w : B)
    (hw : w ^ d = f ⟨x ^ d, hx⟩) :
    ∃ (K : Subgroup G) (le : H ≤ K) (_ : x ∈ K) (g : K →* B), ∀ h : H, g ⟨h, le h.2⟩ = f h := by
  let H' : AddSubgroup (Additive G) := Subgroup.toAddSubgroup H
  let f' : H' →+ Additive B :=
    { toFun := fun h => Additive.ofMul (f ⟨h.1.toMul, h.2⟩)
      map_zero' := congrArg Additive.ofMul f.map_one
      map_add' := fun a b => congrArg Additive.ofMul
        (f.map_mul ⟨a.1.toMul, a.2⟩ ⟨b.1.toMul, b.2⟩) }
  obtain ⟨I, hI, -, main⟩ :=
    CertFour.AbDual.ExtendByOneElement.extendByOneElement H' f' (Additive.ofMul x)
  have hId : I = AddSubgroup.zmultiples (d : ℤ) := by
    ext m
    rw [hI, Int.mem_zmultiples_iff, ← hd]
    rfl
  have mem : (d : ℤ) • Additive.ofMul x ∈ H' := (hI _).mp (hId ▸ AddSubgroup.mem_zmultiples _)
  have eq : (d : ℤ) • Additive.ofMul w = f' ⟨(d : ℤ) • Additive.ofMul x, mem⟩ := by
    have e : (⟨x ^ (d : ℤ), mem⟩ : H) = ⟨x ^ d, hx⟩ := Subtype.ext (zpow_natCast x d)
    change Additive.ofMul (w ^ (d : ℤ)) = Additive.ofMul (f ⟨x ^ (d : ℤ), mem⟩)
    rw [e, ← hw, zpow_natCast]
  obtain ⟨g', h1, -⟩ := (((main d hId mem).1 (Additive.ofMul w)).1).mpr eq
  let K' := H' ⊔ AddSubgroup.zmultiples (Additive.ofMul x)
  have le : H' ≤ K' := le_sup_left
  refine ⟨AddSubgroup.toSubgroup' K', fun h hh => le hh,
    (le_sup_right : _ ≤ K') (AddSubgroup.mem_zmultiples _),
    { toFun := fun k => (g' ⟨Additive.ofMul k.1, k.2⟩).toMul
      map_one' := congrArg Additive.toMul g'.map_zero
      map_mul' := fun a b => congrArg Additive.toMul
        (g'.map_add ⟨Additive.ofMul a.1, a.2⟩ ⟨Additive.ofMul b.1, b.2⟩) }, fun h => ?_⟩
  exact congrArg Additive.toMul (h1 (Additive.ofMul h.1) h.2 (le h.2))

variable {G : Type u} [CommGroup G]

/-- A homomorphism from `H` to `⟨u⟩` that is the identity at `u`. -/
def Fixes (u : G) (H : Subgroup G) : Prop :=
  ∃ (hu : u ∈ H) (f : H →* zpowers u), (f ⟨u, hu⟩ : G) = u

/-- One element `x` outside `H`. -/
lemma extend_step [Finite G] {u : G} (hu : orderOf u = exponent G) {H : Subgroup G}
    (hH : Fixes u H) {x : G} (hx : x ∉ H) : ∃ K : Subgroup G, H < K ∧ Fixes u K := by
  obtain ⟨huH, f, hf⟩ := hH
  have E0 : 0 < exponent G := exponent_pos.mpr ExponentExists.of_finite
  have kill (y : G) : y ^ exponent G = 1 := pow_exponent_eq_one y
  -- the `m` with `x ^ m ∈ H` are the multiples of some `d ≥ 1`, and `d` divides `E`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ m : ℤ, x ^ m ∈ H ↔ (d : ℤ) ∣ m := by
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
      (AddSubgroup.isAddCyclic (Subgroup.toAddSubgroup' (H.comap (zpowersHom G x))))
    refine ⟨g.natAbs, fun m => ?_⟩
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, hg]
    rfl
  have dE : d ∣ exponent G := by
    have : x ^ (exponent G : ℤ) ∈ H := by rw [zpow_natCast, kill]; exact one_mem _
    exact_mod_cast (hd _).mp this
  obtain ⟨q, hq⟩ := dE
  have q0 : (q : ℤ) ≠ 0 := by
    rintro h; rw [Int.natCast_eq_zero.mp h, mul_zero] at hq; omega
  have hxd : x ^ d ∈ H := by have := (hd d).mpr dvd_rfl; rwa [zpow_natCast] at this
  -- `f (x ^ d) = u ^ j`, and `E` divides `j E / d`
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (f ⟨x ^ d, hxd⟩).2
  have dead : (f ⟨x ^ d, hxd⟩) ^ q = 1 := by
    rw [← map_pow, show (⟨x ^ d, hxd⟩ : H) ^ q = 1 from
      Subtype.ext (by
        change (x ^ d) ^ q = 1
        rw [← pow_mul, ← hq, kill]), map_one]
  have dj : (d : ℤ) ∣ j := by
    have h1 : u ^ (j * q) = 1 := by
      rw [zpow_mul, hj, zpow_natCast]
      exact congrArg Subtype.val dead
    have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hu, hq, Nat.cast_mul] at h2
    exact Int.dvd_of_mul_dvd_mul_right q0 h2
  obtain ⟨i, rfl⟩ := dj
  let w : zpowers u := ⟨u ^ i, zpow_mem (mem_zpowers u) i⟩
  have hw : w ^ d = f ⟨x ^ d, hxd⟩ := Subtype.ext (by
    change (u ^ i) ^ d = _
    rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm])
  obtain ⟨K, le, xK, g, hg⟩ := extend_by_one H f x d hd hxd w hw
  exact ⟨K, lt_of_le_of_ne le fun e => hx (e ▸ xK), le huH, g, by rw [hg ⟨u, huH⟩, hf]⟩

/-- After finitely many steps `f` is defined on all of `G`. -/
lemma reach_top [Finite G] {u : G} (hu : orderOf u = exponent G) (H : Subgroup G)
    (hH : Fixes u H) : Fixes u (⊤ : Subgroup G) := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases top : H = ⊤
    · exact top ▸ hH
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
        by_contra! none
        exact top (eq_top_iff.mpr fun x _ => none x)
      obtain ⟨K, lt, hK⟩ := extend_step hu hH hx
      exact ih K lt hK

/-- Part (a). -/
theorem splits [Finite G] {u : G} (hu : orderOf u = exponent G) :
    ∃ X : Subgroup G, InternalProduct (zpowers u) X := by
  obtain ⟨hu', f, hf⟩ := reach_top hu (zpowers u) ⟨mem_zpowers u, MonoidHom.id _, rfl⟩
  exact ⟨_, complement_of_retraction (f.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom) hf⟩

/-! ### Step 2: the others -/

/-- The elements `c 1, …, c r` have the orders `d 1, …, d r`, all greater than `1`, each order
divides the later ones, the last one is the exponent, and every element of `G` is a product of
powers of the `c i` with powers that are determined. -/
structure Chain (G : Type u) [CommGroup G] {r : ℕ} (d : Fin r → ℕ) (c : Fin r → G) : Prop where
  order : ∀ i, orderOf (c i) = d i
  big : ∀ i, 1 < d i
  dvd : ∀ i j, i ≤ j → d i ∣ d j
  last : ∀ i, (∀ j, j ≤ i) → d i = exponent G
  cover : ∀ g : G, ∃ t : Fin r → ℤ, ∏ i, c i ^ t i = g
  unique : ∀ t : Fin r → ℤ, ∏ i, c i ^ t i = 1 → ∀ i, c i ^ t i = 1

/-- One more factor, of the order `E`. -/
lemma Chain.snoc {u : G} (E1 : 1 < exponent G) (hu : orderOf u = exponent G) {X : Subgroup G}
    (h : InternalProduct (zpowers u) X) {r : ℕ} {d : Fin r → ℕ} {c : Fin r → X}
    (hc : Chain X d c) : Chain G (Fin.snoc (α := fun _ => ℕ) d (exponent G))
      (Fin.snoc (α := fun _ => G) (fun i => (c i : G)) u) := by
  have coe (t : Fin r → ℤ) : ((∏ i, c i ^ t i : X) : G) = ∏ i, (c i : G) ^ t i := by simp
  -- the orders in `X` divide `E`, because `x ^ E = 1` for all `x`
  have divides (i : Fin r) : d i ∣ exponent G := by
    rw [← hc.order i, ← Subgroup.orderOf_coe]; exact order_dvd_exponent _
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i hi => ?_, fun g => ?_, fun t ht => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hu
    · simpa using hc.order i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using E1
    · simpa using hc.big i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact dvd_rfl
      · simpa using divides i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h; exact absurd h (not_le.mpr (Fin.castSucc_lt_last j))
      · intro h; simpa using hc.dvd i j (by simpa using h)
  · obtain rfl : i = Fin.last r := le_antisymm (Fin.le_last i) (hi _)
    simp
  · obtain ⟨⟨⟨y, hy⟩, x⟩, e⟩ := h.bijective.surjective g
    obtain ⟨s, rfl⟩ := mem_zpowers_iff.mp hy
    obtain ⟨t, ht⟩ := hc.cover x
    refine ⟨Fin.snoc (α := fun _ => ℤ) t s, ?_⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← coe, ht, mul_comm]
    exact e
  · rw [Fin.prod_univ_castSucc] at ht
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ht
    rw [← coe, mul_comm] at ht
    have pair := h.bijective.injective
      (a₁ := (⟨u ^ t (Fin.last r), zpow_mem (mem_zpowers u) _⟩, ∏ i, c i ^ t i.castSucc)) (a₂ := 1)
      (by simpa using ht)
    have h0 : u ^ t (Fin.last r) = 1 := congrArg (fun z : zpowers u × X => (z.1 : G)) pair
    have h1 : ∏ i, c i ^ t i.castSucc = 1 := congrArg Prod.snd pair
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h0
    · simpa using congrArg Subtype.val (hc.unique _ h1 j)

/-- The induction on the number of elements. -/
lemma chain (N : ℕ) : ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = N →
    ∃ (r : ℕ) (d : Fin r → ℕ) (c : Fin r → G), Chain G d c := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ hN
    rcases subsingleton_or_nontrivial G with triv | nt
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ i => i.elim0⟩
    · have ex : ExponentExists G := ExponentExists.of_finite
      have E1 : 1 < exponent G := by
        have h0 := exponent_pos.mpr ex
        have h1 : exponent G ≠ 1 := fun h => not_subsingleton G (exp_eq_one_iff.mp h)
        omega
      -- the cited theorem `grp.abelian.exponent`
      obtain ⟨-, -, -, -, u, hu⟩ :=
        (CertFour.AbFinite.Exponent.by_larger_element G).2 ex
      obtain ⟨X, hX⟩ := splits hu
      have small : Nat.card X < N := by
        rw [← hN, ← hX.card, Nat.card_zpowers, hu]
        exact lt_mul_of_one_lt_left Nat.card_pos E1
      obtain ⟨r, d, c, hc⟩ := ih _ small X rfl
      exact ⟨r + 1, _, _, hc.snoc E1 hu hX⟩

/-- `G` is the internal direct product of the cyclic subgroups `⟨c i⟩`: every element is in one
and only one way a product of elements of these subgroups. -/
def IsProductOfCyclic {r : ℕ} (c : Fin r → G) : Prop :=
  Function.Bijective fun s : (i : Fin r) → zpowers (c i) => ∏ i, (s i : G)

lemma Chain.isProduct {r : ℕ} {d : Fin r → ℕ} {c : Fin r → G} (h : Chain G d c) :
    IsProductOfCyclic c := by
  constructor
  · intro s s' e
    choose t ht using fun i => mem_zpowers_iff.mp (s i / s' i).2
    have := h.unique t (by
      simp only [ht, Subgroup.coe_div, Finset.prod_div_distrib]
      exact div_eq_one.mpr e)
    funext i
    have hi := this i
    rw [ht] at hi
    exact div_eq_one.mp (Subtype.ext hi)
  · intro g
    obtain ⟨t, ht⟩ := h.cover g
    exact ⟨fun i => ⟨c i ^ t i, zpow_mem (mem_zpowers _) _⟩, ht⟩

/-! ### The remark on `C₈ × C₂` -/

/-- In `C₈ × C₂` the element `u = (2, 1)` lies in no larger cyclic subgroup, and `⟨u⟩` is not a
direct factor. For `(1, 0) = h x` would give `x ^ 4 = (4, 0) = u ^ 2`. -/
theorem no_larger_root : ∃ u : Multiplicative (ZMod 8 × ZMod 2),
    (∀ y, zpowers u ≤ zpowers y → zpowers y = zpowers u) ∧
      ¬ ∃ X, InternalProduct (zpowers u) X := by
  refine ⟨.ofAdd (2, 1), fun y hy => le_antisymm ?_ hy, ?_⟩
  · have small : ∀ y : Multiplicative (ZMod 8 × ZMod 2),
        (∃ k : Fin 8, y ^ (k : ℕ) = .ofAdd (2, 1)) →
        ∃ k : Fin 8, (Multiplicative.ofAdd ((2, 1) : ZMod 8 × ZMod 2)) ^ (k : ℕ) = y := by decide
    have eight : ∀ y : Multiplicative (ZMod 8 × ZMod 2), y ^ 8 = 1 := by decide
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hy (mem_zpowers _))
    have b := Int.emod_lt_of_pos m (show (0 : ℤ) < 8 by norm_num)
    have a := Int.emod_nonneg m (show (8 : ℤ) ≠ 0 by norm_num)
    obtain ⟨k, hk⟩ := small y ⟨⟨(m % 8).toNat, by omega⟩, by
      rw [← hm, ← zpow_natCast]
      simp only [Int.toNat_of_nonneg a]
      conv_rhs => rw [← Int.emod_add_mul_ediv m 8, zpow_add, zpow_mul]
      rw [show y ^ (8 : ℤ) = 1 from eight y, one_zpow, mul_one]⟩
    rw [zpowers_le, ← hk]
    exact pow_mem (mem_zpowers _) _
  · rintro ⟨X, hX⟩
    have full : (Multiplicative.ofAdd ((1, 0) : ZMod 8 × ZMod 2)) ∈
      ((zpowers (Multiplicative.ofAdd ((2, 1) : ZMod 8 × ZMod 2)) :
        Set (Multiplicative (ZMod 8 × ZMod 2))) * (X : Set (Multiplicative (ZMod 8 × ZMod 2)))) := by
      rw [hX.2.2.1]; trivial
    obtain ⟨h, hh, x, hx, e⟩ := full
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hh
    have four : (Multiplicative.ofAdd ((2, 1) : ZMod 8 × ZMod 2)) ^ 4 = 1 := by decide
    have x4 : x ^ 4 = (Multiplicative.ofAdd ((2, 1) : ZMod 8 × ZMod 2)) ^ 2 := by
      have := congrArg (· ^ 4) e
      simp only [mul_pow] at this
      rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, four, one_zpow,
        one_mul] at this
      rw [this]; decide
    have both : x ^ 4 ∈ zpowers (Multiplicative.ofAdd ((2, 1) : ZMod 8 × ZMod 2)) ⊓ X :=
      ⟨x4 ▸ pow_mem (mem_zpowers _) _, pow_mem hx 4⟩
    rw [hX.2.2.2, mem_bot, x4] at both
    exact absurd both (by decide)

/-- `grp.sums.exponent-splits.proof`: (a), then (b) with the exponent as the last order, then the
remark on `C₈ × C₂`. -/
theorem exponentSplits (G : Type u) [CommGroup G] [Finite G] :
    (∀ u : G, orderOf u = exponent G → ∃ X : Subgroup G, InternalProduct (zpowers u) X) ∧
    (∃ (r : ℕ) (d : Fin r → ℕ) (c : Fin r → G), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      (∀ i, Nat.card (zpowers (c i)) = d i) ∧ IsProductOfCyclic c ∧
      (Subsingleton G ↔ r = 0) ∧ ∀ i, (∀ j, j ≤ i) → d i = exponent G) ∧
    ∃ u : Multiplicative (ZMod 8 × ZMod 2), (∀ y, zpowers u ≤ zpowers y → zpowers y = zpowers u) ∧
      ¬ ∃ X, InternalProduct (zpowers u) X := by
  refine ⟨fun u hu => splits hu, ?_, no_larger_root⟩
  obtain ⟨r, d, c, h⟩ := chain _ G rfl
  refine ⟨r, d, c, h.big, h.dvd, fun i => by rw [Nat.card_zpowers, h.order], h.isProduct,
    ⟨fun triv => ?_, ?_⟩, h.last⟩
  · by_contra r0
    have := h.big ⟨0, Nat.pos_of_ne_zero r0⟩
    rw [← h.order, Subsingleton.elim (c _) 1, orderOf_one] at this
    exact lt_irrefl _ this
  · rintro rfl
    refine ⟨fun a b => ?_⟩
    obtain ⟨s, hs⟩ := h.cover a
    obtain ⟨t, ht⟩ := h.cover b
    rw [← hs, ← ht]; simp

end Arche.Lessons.Next.N2Sums.ExponentSplits
