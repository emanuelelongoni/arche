import Arche.Drills.Items.ConjugationTwist
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.products.semidirect.same-twist`.

The group `C_n` is `ℤ/n`, written multiplicatively as Mathlib's semidirect products require. That the
generator of `C_m` acts on `C_n` by multiplication with `t` is `ConjugationTwist.ActsBy t φ`; it is
proved there that such an action exists if and only if `t ^ m = 1`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.SameTwist

open Multiplicative ConjugationTwist

/-- The cyclic group `C_n`: the residues modulo `n` under addition. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The actions of `C_m` on `C_n` by automorphisms. -/
abbrev Act (n m : ℕ) : Type := C m →* MulAut (C n)

/-- The pair `(x, j)` as an element of the semidirect product. -/
def pair {n m : ℕ} (φ : Act n m) (x : ZMod n) (j : ZMod m) : C n ⋊[φ] C m := ⟨ofAdd x, ofAdd j⟩

/-- Every element is a pair. -/
theorem exists_pair {n m : ℕ} (φ : Act n m) (g : C n ⋊[φ] C m) : ∃ x j, g = pair φ x j :=
  ⟨g.left.toAdd, g.right.toAdd, rfl⟩

/-- Two pairs are equal only if their entries are. -/
theorem pair_inj {n m : ℕ} (φ : Act n m) {x y : ZMod n} {j k : ZMod m} :
    pair φ x j = pair φ y k ↔ x = y ∧ j = k :=
  ⟨fun h => ⟨congrArg (fun g => g.left.toAdd) h, congrArg (fun g => g.right.toAdd) h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- If the generator multiplies by `t`, then `j` multiplies by `t ^ j`. -/
theorem act_pow {n m : ℕ} {t : ZMod n} {φ : Act n m} (h : ActsBy t φ) (j : ℕ) (x : ZMod n) :
    φ (ofAdd (j : ZMod m)) (ofAdd x) = ofAdd (t ^ j * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, ofAdd_add, map_mul, MulAut.mul_apply, h, ih, pow_succ, mul_assoc]

/-- The product of the drills: `(x, j)(y, k) = (x + t ^ j y, j + k)`. -/
theorem pair_mul {n m : ℕ} {t : ZMod n} {φ : Act n m} (h : ActsBy t φ) (x y : ZMod n) (j : ℕ)
    (k : ZMod m) : pair φ x j * pair φ y k = pair φ (x + t ^ j * y) (j + k) := by
  refine SemidirectProduct.ext ?_ rfl
  change ofAdd x * φ (ofAdd (j : ZMod m)) (ofAdd y) = _
  rw [act_pow h]; rfl

/-- Every action of `C_m` on `C_n` is of this kind: the generator multiplies by some `t`. -/
theorem exists_multiplier {n m : ℕ} (φ : Act n m) : ∃ t : ZMod n, ActsBy t φ := by
  let f : ZMod n →+ ZMod n := AddMonoidHom.toMultiplicative.symm (φ (ofAdd 1)).toMonoidHom
  refine ⟨f 1, fun x => ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  change f _ = f 1 * _
  rw [← zsmul_one, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]

/-- The map `(x, j) ↦ (x, k j)` between two semidirect products of `C_n` by `C_m`. -/
def rename {n m : ℕ} (φ ψ : Act n m) (k : ℕ) (g : C n ⋊[φ] C m) : C n ⋊[ψ] C m :=
  pair ψ g.left.toAdd (k * g.right.toAdd)

/-- `(x, j) ↦ (x, k j)` respects products if and only if `t = u ^ k`. -/
theorem rename_mul_iff {n m : ℕ} (hm : 1 ≤ m) {t u : ZMod n} {φ ψ : Act n m} (hφ : ActsBy t φ)
    (hψ : ActsBy u ψ) (k : ℕ) :
    (∀ a b, rename φ ψ k (a * b) = rename φ ψ k a * rename φ ψ k b) ↔ t = u ^ k := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro h
    have h1 := h (pair φ 0 (1 : ℕ)) (pair φ 1 0)
    rw [pair_mul hφ] at h1
    have e : rename φ ψ k (pair φ 0 (1 : ℕ)) = pair ψ 0 (k : ℕ) := by
      change pair ψ 0 (k * ((1 : ℕ) : ZMod m)) = _
      simp
    rw [e] at h1
    change pair ψ (0 + t ^ 1 * 1) _ = pair ψ 0 (k : ℕ) * pair ψ 1 _ at h1
    rw [pair_mul hψ, pair_inj] at h1
    simpa using h1.1
  · rintro rfl a b
    obtain ⟨x, j, rfl⟩ := exists_pair φ a
    obtain ⟨y, l, rfl⟩ := exists_pair φ b
    obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective j
    rw [pair_mul hφ]
    change pair ψ (x + (u ^ k) ^ j * y) (k * (j + l)) = pair ψ x (k * j) * pair ψ y (k * l)
    rw [← Nat.cast_mul, pair_mul hψ, pair_inj, pow_mul]
    exact ⟨rfl, by push_cast; ring⟩

/-- `(x, j) ↦ (x, k j)` is an isomorphism if and only if `t = u ^ k` and `k` is prime to `m`. -/
theorem rename_iso_iff {n m : ℕ} (hm : 1 ≤ m) {t u : ZMod n} {φ ψ : Act n m} (hφ : ActsBy t φ)
    (hψ : ActsBy u ψ) (k : ℕ) :
    (∃ e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m, ∀ g, e g = rename φ ψ k g) ↔
      t = u ^ k ∧ k.Coprime m := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(rename_mul_iff hm hφ hψ k).1 fun a b => by rw [← he, ← he, ← he, map_mul], ?_⟩
    obtain ⟨g, hg⟩ := e.surjective (pair ψ 0 1)
    rw [he] at hg
    exact (ZMod.isUnit_iff_coprime k m).1 (IsUnit.of_mul_eq_one _ ((pair_inj ψ).1 hg).2)
  · rintro ⟨h, hk⟩
    obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime k m).2 hk
    refine ⟨MulEquiv.ofBijective (MonoidHom.mk' (rename φ ψ k)
      ((rename_mul_iff hm hφ hψ k).2 h)) ⟨fun a b hab => ?_, fun g => ?_⟩, fun g => rfl⟩
    · obtain ⟨x, j, rfl⟩ := exists_pair φ a
      obtain ⟨y, l, rfl⟩ := exists_pair φ b
      have := (pair_inj ψ).1 hab
      rw [← hv] at this
      exact (pair_inj φ).2 ⟨this.1, v.isUnit.mul_left_cancel this.2⟩
    · obtain ⟨x, j, rfl⟩ := exists_pair ψ g
      refine ⟨pair φ x (v⁻¹ * j : ZMod m), (pair_inj ψ).2 ⟨rfl, ?_⟩⟩
      change (k : ZMod m) * (_ * j) = j
      rw [← hv, ← mul_assoc]
      simp

/-- `find-the-renaming`: the numbers are `2`, `4`, `3`. For all actions with the multipliers named,
and every `k` with `1 ≤ k < m`, the map `(x, j) ↦ (x, k j)` is an isomorphism if and only if `k` is
that number. In general it respects products if and only if `t = u ^ k`, and is then an isomorphism if
and only if `k` is prime to `m`. The six groups exist, since each multiplier has `t ^ m = 1`. -/
theorem find_the_renaming :
    (∀ φ ψ : Act 13 3, ActsBy 3 φ → ActsBy 9 ψ → ∀ k : ℕ, 1 ≤ k → k < 3 →
      ((∃ e : C 13 ⋊[φ] C 3 ≃* C 13 ⋊[ψ] C 3, ∀ x j, e (pair φ x j) = pair ψ x (k * j)) ↔
        k = 2)) ∧
    (∀ φ ψ : Act 11 5, ActsBy 3 φ → ActsBy 4 ψ → ∀ k : ℕ, 1 ≤ k → k < 5 →
      ((∃ e : C 11 ⋊[φ] C 5 ≃* C 11 ⋊[ψ] C 5, ∀ x j, e (pair φ x j) = pair ψ x (k * j)) ↔
        k = 4)) ∧
    (∀ φ ψ : Act 11 5, ActsBy 3 φ → ActsBy 9 ψ → ∀ k : ℕ, 1 ≤ k → k < 5 →
      ((∃ e : C 11 ⋊[φ] C 5 ≃* C 11 ⋊[ψ] C 5, ∀ x j, e (pair φ x j) = pair ψ x (k * j)) ↔
        k = 3)) ∧
    ((∃ φ : Act 13 3, ActsBy 3 φ) ∧ (∃ φ : Act 13 3, ActsBy 9 φ) ∧ (∃ φ : Act 11 5, ActsBy 3 φ) ∧
      (∃ φ : Act 11 5, ActsBy 4 φ) ∧ ∃ φ : Act 11 5, ActsBy 9 φ) ∧
    (∀ (n m : ℕ), 1 ≤ m → ∀ (t u : ZMod n) (φ ψ : Act n m), ActsBy t φ → ActsBy u ψ → ∀ k : ℕ,
      ((∀ a b, rename φ ψ k (a * b) = rename φ ψ k a * rename φ ψ k b) ↔ t = u ^ k) ∧
      ((∃ e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m, ∀ g, e g = rename φ ψ k g) ↔
        t = u ^ k ∧ k.Coprime m)) := by
  have key : ∀ {n m : ℕ}, 1 ≤ m → ∀ {t u : ZMod n} {φ ψ : Act n m}, ActsBy t φ → ActsBy u ψ →
      ∀ k : ℕ, (∃ e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m, ∀ x j, e (pair φ x j) = pair ψ x (k * j)) ↔
        t = u ^ k ∧ k.Coprime m := fun hm _ _ _ _ hφ hψ k =>
    (exists_congr fun e => ⟨fun h (g : C _ ⋊[_] C _) => h g.left.toAdd g.right.toAdd,
      fun h x j => h (pair _ x j)⟩).trans
      (rename_iso_iff hm hφ hψ k)
  refine ⟨fun φ ψ hφ hψ k h1 h2 => ?_, fun φ ψ hφ hψ k h1 h2 => ?_, fun φ ψ hφ hψ k h1 h2 => ?_,
    ⟨(exists_actsBy_iff (by norm_num) _).2 (by decide),
      (exists_actsBy_iff (by norm_num) _).2 (by decide),
      (exists_actsBy_iff (by norm_num) _).2 (by decide),
      (exists_actsBy_iff (by norm_num) _).2 (by decide),
      (exists_actsBy_iff (by norm_num) _).2 (by decide)⟩,
    fun n m hm t u φ ψ hφ hψ k => ⟨rename_mul_iff hm hφ hψ k, rename_iso_iff hm hφ hψ k⟩⟩
  all_goals
    rw [key (by norm_num) hφ hψ]
    interval_cases k <;> decide

/-- The elements of order two in a group. -/
def involutions (G : Type*) [Group G] : Set G := {g | orderOf g = 2}

/-- Isomorphic groups have equally many elements of order two. -/
theorem ncard_involutions_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (involutions G).ncard = (involutions H).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (MulEquiv.orderOf_eq e g).trans hg
  · intro hh
    exact ⟨e.symm h, (MulEquiv.orderOf_eq e.symm h).trans hh, e.apply_symm_apply h⟩

/-- In `C₁₅ ⋊_t C₂` the elements of order two are the `(x, 1)` with `(1 + t) x = 0`. -/
theorem involutions_eq {t : ZMod 15} {φ : Act 15 2} (h : ActsBy t φ) :
    involutions (C 15 ⋊[φ] C 2) = (fun x => pair φ x 1) '' {x | (1 + t) * x = 0} := by
  have one : (1 : C 15 ⋊[φ] C 2) = pair φ 0 0 := rfl
  ext g
  obtain ⟨x, j, rfl⟩ := exists_pair φ g
  rw [involutions, Set.mem_ofPred_eq, orderOf_eq_prime_iff, pow_two, one, Ne, pair_inj]
  have hj : j = ((0 : ℕ) : ZMod 2) ∨ j = ((1 : ℕ) : ZMod 2) := by revert j; decide
  rcases hj with rfl | rfl
  · rw [pair_mul h, pair_inj]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      rw [pow_zero, one_mul] at h1
      exact absurd ⟨(by decide : ∀ x : ZMod 15, x + x = 0 → x = 0) x h1, by simp⟩ h2
    · rintro ⟨y, -, hy⟩
      exact absurd ((pair_inj φ).1 hy).2 (by decide)
  · rw [pair_mul h, pair_inj, pow_one]
    constructor
    · rintro ⟨⟨h1, -⟩, -⟩
      exact ⟨x, by rw [Set.mem_ofPred_eq, ← h1]; ring, by simp⟩
    · rintro ⟨y, hy, he⟩
      obtain ⟨rfl, -⟩ := (pair_inj φ).1 he
      rw [Set.mem_ofPred_eq] at hy
      exact ⟨⟨by rw [← hy]; ring, by decide⟩, fun h => absurd h.2 (by decide)⟩

/-- `elements-of-order-two`: the numbers are `1`, `5`, `3`, `15`, for every action with the
multiplier named. No `(x, 0)` has order two, `(x, 1)` has order two if and only if `(1 + t) x = 0`,
and the solutions are the ones named. No two of the four groups are isomorphic, and all four exist. -/
theorem elements_of_order_two :
    ((∀ φ : Act 15 2, ActsBy 1 φ → (involutions (C 15 ⋊[φ] C 2)).ncard = 1) ∧
      (∀ φ : Act 15 2, ActsBy 4 φ → (involutions (C 15 ⋊[φ] C 2)).ncard = 5) ∧
      (∀ φ : Act 15 2, ActsBy 11 φ → (involutions (C 15 ⋊[φ] C 2)).ncard = 3) ∧
      (∀ φ : Act 15 2, ActsBy 14 φ → (involutions (C 15 ⋊[φ] C 2)).ncard = 15)) ∧
    (∀ (t : ZMod 15) (φ : Act 15 2), ActsBy t φ → ∀ x : ZMod 15,
      orderOf (pair φ x 0) ≠ 2 ∧ pair φ x 1 * pair φ x 1 = pair φ ((1 + t) * x) 0 ∧
      (orderOf (pair φ x 1) = 2 ↔ (1 + t) * x = 0)) ∧
    ({x : ZMod 15 | (1 + 1) * x = 0} = {0} ∧
      {x : ZMod 15 | (1 + 4) * x = 0} = {0, 3, 6, 9, 12} ∧
      {x : ZMod 15 | (1 + 11) * x = 0} = {0, 5, 10} ∧
      {x : ZMod 15 | (1 + 14) * x = 0} = Set.univ) ∧
    (∀ s ∈ ({1, 4, 11, 14} : Finset (ZMod 15)), ∀ t ∈ ({1, 4, 11, 14} : Finset (ZMod 15)),
      ∀ φ ψ : Act 15 2, ActsBy s φ → ActsBy t ψ →
        Nonempty (C 15 ⋊[φ] C 2 ≃* C 15 ⋊[ψ] C 2) → s = t) ∧
    (∀ t ∈ ({1, 4, 11, 14} : Finset (ZMod 15)), ∃ φ : Act 15 2, ActsBy t φ) := by
  have card : ∀ (t : ZMod 15) (φ : Act 15 2), ActsBy t φ → (involutions (C 15 ⋊[φ] C 2)).ncard =
      (Finset.univ.filter fun x : ZMod 15 => (1 + t) * x = 0).card := by
    intro t φ h
    rw [involutions_eq h, Set.ncard_image_of_injective _ fun x y hxy => ((pair_inj φ).1 hxy).1,
      ← Set.ncard_coe_finset]
    congr 1
    ext x; simp
  refine ⟨⟨fun φ h => (card _ φ h).trans (by decide), fun φ h => (card _ φ h).trans (by decide),
    fun φ h => (card _ φ h).trans (by decide), fun φ h => (card _ φ h).trans (by decide)⟩,
    fun t φ h x => ⟨fun hx => ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun s hs t ht φ ψ hφ hψ ⟨e⟩ => ?_,
    fun t ht => (exists_actsBy_iff (by norm_num) t).2 (by revert t; decide)⟩
  · have : pair φ x 0 ∈ involutions (C 15 ⋊[φ] C 2) := hx
    rw [involutions_eq h] at this
    obtain ⟨y, -, hy⟩ := this
    exact absurd ((pair_inj φ).1 hy).2 (by decide)
  · have := pair_mul h x x 1 1
    rw [Nat.cast_one, pow_one] at this
    rw [this, pair_inj]
    exact ⟨by ring, by decide⟩
  · change pair φ x 1 ∈ involutions (C 15 ⋊[φ] C 2) ↔ _
    rw [involutions_eq h]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨rfl, -⟩ := (pair_inj φ).1 he
      exact hy
    · exact fun hx => ⟨x, hx, rfl⟩
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert x; decide
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; revert x; decide
  · have := ncard_involutions_congr e
    rw [card s φ hφ, card t ψ hψ] at this
    exact (by decide : ∀ s ∈ ({1, 4, 11, 14} : Finset (ZMod 15)),
      ∀ t ∈ ({1, 4, 11, 14} : Finset (ZMod 15)),
      (Finset.univ.filter fun x : ZMod 15 => (1 + s) * x = 0).card =
        (Finset.univ.filter fun x : ZMod 15 => (1 + t) * x = 0).card → s = t) s hs t ht this

/-- Let `H` be a finite cyclic group. Two actions of `H = C_m` on any group `N` with the same image
give isomorphic products. -/
theorem iso_of_range_eq {N : Type*} [Group N] {m : ℕ} (hm : 1 ≤ m) (φ ψ : C m →* MulAut N)
    (h : φ.range = ψ.range) : Nonempty (N ⋊[φ] C m ≃* N ⋊[ψ] C m) := by
  have : NeZero m := ⟨by omega⟩
  have gen : ∀ x : C m, x = (ofAdd (1 : ZMod m)) ^ x.toAdd.val := fun x => by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl
  have rg : ∀ χ : C m →* MulAut N, χ.range = Subgroup.zpowers (χ (ofAdd 1)) := fun χ => by
    refine le_antisymm ?_ ((Subgroup.zpowers_le).2 ⟨_, rfl⟩)
    rintro _ ⟨x, rfl⟩
    rw [gen x, map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hd : orderOf (ψ (ofAdd 1)) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, ← ofAdd_nsmul]; simp
  have hz : Subgroup.zpowers (φ (ofAdd 1)) = Subgroup.zpowers (ψ (ofAdd 1)) := by
    rw [← rg, ← rg, h]
  have hfin : IsOfFinOrder (ψ (ofAdd 1)) :=
    orderOf_pos_iff.1 (Nat.pos_of_dvd_of_pos hd (by omega))
  obtain ⟨k, hk⟩ := hfin.mem_powers_iff_mem_zpowers.2 (hz ▸ Subgroup.mem_zpowers (φ (ofAdd 1)))
  change ψ (ofAdd 1) ^ k = φ (ofAdd 1) at hk
  have hc : k.Coprime (orderOf (ψ (ofAdd 1))) := by
    have ho : orderOf (φ (ofAdd 1)) = orderOf (ψ (ofAdd 1)) := by
      rw [← Nat.card_zpowers, hz, Nat.card_zpowers]
    rw [← hk, hfin.orderOf_pow, Nat.div_eq_self] at ho
    rcases ho with ho | ho
    · exact absurd ho hfin.orderOf_pos.ne'
    · exact (Nat.coprime_comm).1 ho
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime k hc)
  have hvk : ψ (ofAdd (v : ZMod m)) = φ (ofAdd 1) := by
    rw [gen (ofAdd (v : ZMod m)), map_pow, ← hk, pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
    have := congrArg Units.val hv
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_eq_val] at this
    exact this
  refine ⟨SemidirectProduct.congr (MulEquiv.refl N)
    (AddEquiv.toMultiplicative (AddAut.mulLeft v)) fun g => ?_⟩
  have e : φ g = ψ (AddEquiv.toMultiplicative (AddAut.mulLeft v) g) := by
    have : φ = ψ.comp (AddEquiv.toMultiplicative (AddAut.mulLeft v)).toMonoidHom := by
      refine MonoidHom.ext fun x => ?_
      rw [gen x, map_pow, map_pow]
      congr 1
      rw [← hvk]
      exact congrArg ψ (congrArg ofAdd (mul_one (v : ZMod m)).symm)
    exact DFunLike.congr_fun this g
  rw [e]; rfl

/-- A product of two abelian groups is abelian if and only if the action is trivial. -/
theorem comm_iff {n m : ℕ} (φ : Act n m) : (∀ a b : C n ⋊[φ] C m, a * b = b * a) ↔ φ = 1 := by
  constructor
  · intro h
    refine MonoidHom.ext fun j => MulEquiv.ext fun x => ?_
    have := congrArg SemidirectProduct.left (h (SemidirectProduct.inr j) (SemidirectProduct.inl x))
    simpa using this
  · rintro rfl a b
    exact SemidirectProduct.ext (by simp [mul_comm]) (by simp [mul_comm])

/-- The centre of a nonabelian product of `C_q` by `C_m`, for `q` prime: the pairs `(0, j)` for which
`j` acts trivially. -/
theorem mem_center_iff {q m : ℕ} (hq : q.Prime) (φ : Act q m) (h : φ ≠ 1) (g : C q ⋊[φ] C m) :
    g ∈ Subgroup.center (C q ⋊[φ] C m) ↔ g.left = 1 ∧ φ g.right = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    have h2 : φ g.right = 1 := MulEquiv.ext fun x => by
      have := congrArg SemidirectProduct.left (hg (SemidirectProduct.inl x))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at this
      rw [mul_comm] at this
      exact (mul_left_cancel this).symm
    refine ⟨?_, h2⟩
    by_contra hx
    apply h
    obtain ⟨t, ht⟩ := exists_multiplier φ
    have h1 := congrArg SemidirectProduct.left (hg (SemidirectProduct.inr (ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, one_mul, map_one, mul_one] at h1
    have h3 : t * g.left.toAdd = g.left.toAdd := (ht g.left.toAdd).symm.trans h1
    have h4 : t = 1 := mul_right_cancel₀ (b := g.left.toAdd) (fun h => hx h) (by rw [h3, one_mul])
    subst h4
    refine MonoidHom.ext fun j => ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective j.toAdd
    have hj : j = (ofAdd (1 : ZMod m)) ^ k := by rw [← ofAdd_zsmul, zsmul_one, hk]; rfl
    have : φ (ofAdd 1) = 1 := MulEquiv.ext fun x => (ht x.toAdd).trans (by rw [one_mul]; rfl)
    rw [hj, map_zpow, this, one_zpow]; rfl
  · rintro ⟨h1, h2⟩ a
    exact SemidirectProduct.ext (by simp [h1, h2]) (by simp [mul_comm])

/-- If `C_m` acts on `C_q`, `q` prime, and the image has `d ≠ 1` elements, then the centre has `m / d`
elements. -/
theorem card_center {q m : ℕ} (hq : q.Prime) (φ : Act q m) (h : φ ≠ 1) :
    Nat.card (Subgroup.center (C q ⋊[φ] C m)) * Nat.card φ.range = m := by
  have e : Nat.card (Subgroup.center (C q ⋊[φ] C m)) = Nat.card φ.ker := by
    refine Nat.card_congr ⟨fun g => ⟨g.1.right, ((mem_center_iff hq φ h _).1 g.2).2⟩,
      fun j => ⟨⟨1, j.1⟩, (mem_center_iff hq φ h _).2 ⟨rfl, j.2⟩⟩, fun g => ?_, fun j => rfl⟩
    exact Subtype.ext (SemidirectProduct.ext ((mem_center_iff hq φ h _).1 g.2).1.symm rfl)
  rw [e, ← Subgroup.index_ker, Subgroup.card_mul_index]
  exact Nat.card_zmod m

/-- The automorphisms of `C_q`, `q` prime, form a cyclic group with `q - 1` elements. -/
theorem mulAut_cyclic {q : ℕ} (hq : q.Prime) :
    IsCyclic (MulAut (C q)) ∧ Nat.card (MulAut (C q)) = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have c : Nat.card (C q) = q := Nat.card_zmod q
  have : Fact (Nat.card (C q)).Prime := ⟨by rwa [c]⟩
  exact ⟨isCyclic_of_surjective _ (IsCyclic.mulAutMulEquiv (C q)).symm.surjective,
    by rw [IsCyclic.card_mulAut, c, Nat.totient_prime hq]⟩

/-- For `q` prime and `m ≥ 1`, two products of `C_q` by `C_m` are isomorphic if and only if the two
actions have the same image. -/
theorem iso_iff_range_eq {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (φ ψ : Act q m) :
    Nonempty (C q ⋊[φ] C m ≃* C q ⋊[ψ] C m) ↔ φ.range = ψ.range := by
  refine ⟨fun ⟨e⟩ => ?_, iso_of_range_eq hm φ ψ⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have := (mulAut_cyclic hq).1
  have hfin : Finite (MulAut (C q)) :=
    Nat.finite_of_card_ne_zero (by rw [(mulAut_cyclic hq).2]; have := hq.two_le; omega)
  have h1 : φ = 1 ↔ ψ = 1 := by
    rw [← comm_iff, ← comm_iff]
    exact ⟨fun h a b => e.symm.injective (by simp [h]), fun h a b => e.injective (by simp [h])⟩
  by_cases hφ : φ = 1
  · rw [hφ, h1.1 hφ]
  · have a := card_center hq φ hφ
    have b := card_center hq ψ fun h => hφ (h1.2 h)
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv] at a
    refine IsCyclic.subgroup_eq_iff_card_eq.2 (Nat.eq_of_mul_eq_mul_left ?_ (a.trans b.symm))
    exact Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at a; omega

/-- For `q` prime the possible sizes of the image are the common divisors of `q - 1` and `m`. -/
theorem exists_card_range_iff {q m : ℕ} (hq : q.Prime) (d : ℕ) :
    (∃ φ : Act q m, Nat.card φ.range = d) ↔ d ∣ q - 1 ∧ d ∣ m := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨(mulAut_cyclic hq).2 ▸ Subgroup.card_subgroup_dvd_card _, ?_⟩
    have := Subgroup.card_range_dvd φ
    rwa [show Nat.card (C m) = m from Nat.card_zmod m] at this
  · rintro ⟨h1, h2⟩
    have := (mulAut_cyclic hq).1
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := MulAut (C q))
    rw [(mulAut_cyclic hq).2] at hg
    have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
    obtain ⟨c, hc⟩ := h1
    have ho : orderOf (g ^ c) = d := by
      have hc0 : c ≠ 0 := by rintro rfl; exact hq1 (by simpa using hc)
      rw [orderOf_pow_of_dvd hc0 (hg ▸ hc ▸ dvd_mul_left c d), hg, hc,
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)]
    let f : ZMod m →+ Additive (MulAut (C q)) :=
      ZMod.lift m ⟨zmultiplesHom _ (Additive.ofMul (g ^ c)), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow,
          orderOf_dvd_iff_pow_eq_one.1 (ho ▸ h2)]; rfl⟩
    let φ : Act q m := AddMonoidHom.toMultiplicativeLeft f
    refine ⟨φ, ?_⟩
    have f1 : ∀ k : ℤ, φ (ofAdd (k : ZMod m)) = (g ^ c) ^ k := fun k => by
      change (f (k : ZMod m)).toMul = _
      rw [ZMod.lift_coe]; rfl
    rw [← ho, ← Nat.card_zpowers]
    congr 2
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      exact ⟨k, (f1 k).symm.trans (by rw [hk]; rfl)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, f1 k⟩

/-- Two actions of `C_m` on `C_n` are related if their products are isomorphic groups. -/
def isoSetoid (n m : ℕ) : Setoid (Act n m) where
  r φ ψ := Nonempty (C n ⋊[φ] C m ≃* C n ⋊[ψ] C m)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The number of groups `C_n ⋊ C_m`, over all actions, if isomorphic ones are counted once. -/
noncomputable def groupCount (n m : ℕ) : ℕ := Nat.card (Quotient (isoSetoid n m))

/-- For `q` prime there are as many groups `C_q ⋊ C_m` as common divisors of `q - 1` and `m`. -/
theorem groupCount_eq {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) :
    groupCount q m = (Nat.gcd (q - 1) m).divisors.card := by
  have := (mulAut_cyclic hq).1
  have hfin : Finite (MulAut (C q)) :=
    Nat.finite_of_card_ne_zero (by rw [(mulAut_cyclic hq).2]; have := hq.two_le; omega)
  have hg : Nat.gcd (q - 1) m ≠ 0 := fun h => by have := (Nat.gcd_eq_zero_iff.1 h).2; omega
  have hmem : ∀ d, d ∈ (Nat.gcd (q - 1) m).divisors ↔ ∃ φ : Act q m, Nat.card φ.range = d :=
    fun d => by
      rw [exists_card_range_iff hq, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact and_iff_left hg
  let F : Quotient (isoSetoid q m) → (Nat.gcd (q - 1) m).divisors :=
    Quotient.lift (fun φ => ⟨Nat.card φ.range, (hmem _).2 ⟨φ, rfl⟩⟩) fun φ ψ h =>
      Subtype.ext (congrArg (fun K : Subgroup (MulAut (C q)) => Nat.card K)
        ((iso_iff_range_eq hq hm φ ψ).1 h))
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨φ⟩ ⟨ψ⟩ h
      exact Quotient.sound ((iso_iff_range_eq hq hm φ ψ).2
        (IsCyclic.subgroup_eq_iff_card_eq.2 (congrArg Subtype.val h)))
    · rintro ⟨d, hd⟩
      obtain ⟨φ, rfl⟩ := (hmem d).1 hd
      exact ⟨Quotient.mk _ φ, rfl⟩
  rw [groupCount, Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- `how-many-groups`: up to isomorphism there are `2`, `3`, `4`, `1` groups, over all actions. In
general, for `n` prime and `m ≥ 1`: every action is multiplication by some residue `t`; the
automorphisms of `C_n` form a cyclic group with `n - 1` elements; two products are isomorphic if and
only if the images are equal, and this if and only if the images have equally many
elements; the sizes `d` that occur are the common divisors of `n - 1` and `m`, which are the ones
named; the group is abelian if `d = 1`,
and if `d ≠ 1` the centre consists of the `(0, j)` for which `j` acts trivially, `m / d` in number. -/
theorem how_many_groups :
    (groupCount 7 3 = 2 ∧ groupCount 13 4 = 3 ∧ groupCount 7 6 = 4 ∧ groupCount 5 3 = 1) ∧
    (∀ n m : ℕ, n.Prime → 1 ≤ m →
      (IsCyclic (MulAut (C n)) ∧ Nat.card (MulAut (C n)) = n - 1) ∧
      (∀ φ : Act n m, ∃ t : ZMod n, ActsBy t φ) ∧
      (∀ φ ψ : Act n m,
        (Nonempty (C n ⋊[φ] C m ≃* C n ⋊[ψ] C m) ↔ φ.range = ψ.range) ∧
        (φ.range = ψ.range ↔ Nat.card φ.range = Nat.card ψ.range)) ∧
      (∀ d : ℕ, (∃ φ : Act n m, Nat.card φ.range = d) ↔ d ∣ n - 1 ∧ d ∣ m) ∧
      (∀ φ : Act n m, (Nat.card φ.range = 1 → ∀ a b : C n ⋊[φ] C m, a * b = b * a) ∧
        (Nat.card φ.range ≠ 1 →
          (∀ x j, pair φ x j ∈ Subgroup.center (C n ⋊[φ] C m) ↔ x = 0 ∧ φ (ofAdd j) = 1) ∧
          Nat.card (Subgroup.center (C n ⋊[φ] C m)) = m / Nat.card φ.range))) ∧
    ((Nat.gcd (7 - 1) 3).divisors = {1, 3} ∧ (Nat.gcd (13 - 1) 4).divisors = {1, 2, 4} ∧
      (Nat.gcd (7 - 1) 6).divisors = {1, 2, 3, 6} ∧ (Nat.gcd (5 - 1) 3).divisors = {1}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun n m hn hm => ⟨mulAut_cyclic hn, exists_multiplier, fun φ ψ =>
    ⟨iso_iff_range_eq hn hm φ ψ, ?_⟩, exists_card_range_iff hn, fun φ => ⟨fun h => ?_,
      fun h => ?_⟩⟩, by decide⟩
  · rw [groupCount_eq (by norm_num) (by norm_num)]; decide
  · rw [groupCount_eq (by norm_num) (by norm_num)]; decide
  · rw [groupCount_eq (by norm_num) (by norm_num)]; decide
  · rw [groupCount_eq (by norm_num) (by norm_num)]; decide
  · have := (mulAut_cyclic hn).1
    have : Finite (MulAut (C n)) :=
      Nat.finite_of_card_ne_zero (by rw [(mulAut_cyclic hn).2]; have := hn.two_le; omega)
    exact IsCyclic.subgroup_eq_iff_card_eq
  · exact (comm_iff φ).2 (MonoidHom.range_eq_bot_iff.1 (Subgroup.card_eq_one.1 h))
  · have h1 : φ ≠ 1 := by rintro rfl; exact h (by rw [MonoidHom.range_one, Subgroup.card_bot])
    refine ⟨fun x j => mem_center_iff hn φ h1 _, ?_⟩
    have := card_center hn φ h1
    refine (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero fun h0 => ?_) this.symm).symm
    rw [h0, mul_zero] at this; omega

/-- For primes `p` and `q`, some action of `C_p` on `C_q` gives a nonabelian group if and only if `p`
divides `q - 1`. -/
theorem exists_nonabelian_iff {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    (∃ φ : Act q p, ¬ ∀ a b : C q ⋊[φ] C p, a * b = b * a) ↔ p ∣ q - 1 := by
  constructor
  · rintro ⟨φ, h⟩
    rw [comm_iff] at h
    obtain ⟨h1, h2⟩ := (exists_card_range_iff hq _).1 ⟨φ, rfl⟩
    rcases (Nat.dvd_prime hp).1 h2 with h3 | h3
    · exact absurd (MonoidHom.range_eq_bot_iff.1 (Subgroup.card_eq_one.1 h3)) h
    · rwa [h3] at h1
  · intro h
    obtain ⟨φ, hφ⟩ := (exists_card_range_iff hq p).2 ⟨h, dvd_rfl⟩
    refine ⟨φ, fun hc => hp.one_lt.ne' ?_⟩
    rw [← hφ, (comm_iff φ).1 hc, MonoidHom.range_one, Subgroup.card_bot]

/-- There is a semidirect product of two cyclic groups of prime order that has `N` elements and is not
abelian. Either prime may be the one that acts. -/
def HasTwist (N : ℕ) : Prop :=
  ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ ∃ φ : Act q p, Nat.card (C q ⋊[φ] C p) = N ∧
    ¬ ∀ a b : C q ⋊[φ] C p, a * b = b * a

/-- For primes `p < q` there is a twist with `p q` elements if and only if `p` divides `q - 1`. -/
theorem hasTwist_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    HasTwist (p * q) ↔ p ∣ q - 1 := by
  have card : ∀ (a b : ℕ) (φ : Act a b), Nat.card (C a ⋊[φ] C b) = a * b := fun a b φ => by
    rw [SemidirectProduct.card]
    exact congrArg₂ _ (Nat.card_zmod a) (Nat.card_zmod b)
  constructor
  · rintro ⟨a, b, ha, hb, φ, hN, hc⟩
    rw [card] at hN
    have hd := (exists_nonabelian_iff ha hb).1 ⟨φ, hc⟩
    have hba : b ≤ a - 1 := Nat.le_of_dvd (by have := ha.two_le; omega) hd
    have hqa : q = a := by
      rcases (hq.dvd_mul).1 (hN ▸ dvd_mul_left q p : q ∣ a * b) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hq ha).1 h
      · have := (Nat.prime_dvd_prime_iff_eq hq hb).1 h
        subst this
        have : a = p := Nat.eq_of_mul_eq_mul_right hq.pos hN
        omega
    subst hqa
    have : b = p := Nat.eq_of_mul_eq_mul_left hq.pos (hN.trans (mul_comm _ _))
    rwa [this] at hd
  · intro h
    obtain ⟨φ, hφ⟩ := (exists_nonabelian_iff hq hp).2 h
    exact ⟨q, p, hq, hp, φ, (card _ _ φ).trans (mul_comm _ _), hφ⟩

/-- `orders-with-a-twist`: such a group exists with `21`, `39` and `55` elements and not with `15` or
`33`, whichever of the two primes acts. For primes `p < q` the group `C_p` has a nontrivial action on
`C_q` if and only if `p` divides `q - 1`, and `C_q` has none on `C_p`; the product is nonabelian if
and only if the action is not trivial. -/
theorem orders_with_a_twist :
    (¬ HasTwist 15 ∧ HasTwist 21 ∧ ¬ HasTwist 33 ∧ HasTwist 39 ∧ HasTwist 55) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (HasTwist (p * q) ↔ p ∣ q - 1) ∧ ((∃ φ : Act q p, φ ≠ 1) ↔ p ∣ q - 1) ∧
      ¬ q ∣ p - 1 ∧ ∀ φ : Act p q, φ = 1) ∧
    (∀ (n m : ℕ) (φ : Act n m), (∀ a b : C n ⋊[φ] C m, a * b = b * a) ↔ φ = 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun p q hp hq h => ⟨hasTwist_iff hp hq h, ?_, ?_⟩,
    fun n m => comm_iff⟩
  · rw [show 15 = 3 * 5 from rfl, hasTwist_iff (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [show 21 = 3 * 7 from rfl, hasTwist_iff (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [show 33 = 3 * 11 from rfl, hasTwist_iff (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [show 39 = 3 * 13 from rfl, hasTwist_iff (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [show 55 = 5 * 11 from rfl, hasTwist_iff (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [← exists_nonabelian_iff hq hp]
    exact exists_congr fun φ => (not_congr (comm_iff φ)).symm
  · have h1 : ¬ q ∣ p - 1 := fun hd => by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hd
      omega
    refine ⟨h1, fun φ => ?_⟩
    by_contra hφ
    exact h1 ((exists_nonabelian_iff hp hq).1 ⟨φ, fun hc => hφ ((comm_iff φ).1 hc)⟩)

/-- If `n` and `m` are coprime, `C_n` consists in every product `C_n ⋊ C_m` of the elements `g` with
`g ^ n = e`. -/
theorem pow_eq_one_iff {n m : ℕ} (h : n.Coprime m) (φ : Act n m) (g : C n ⋊[φ] C m) :
    g ^ n = 1 ↔ ∃ x, g = SemidirectProduct.inl x := by
  constructor
  · intro hg
    have h1 : g.right ^ n = 1 := by
      have := congrArg SemidirectProduct.rightHom hg
      rwa [map_pow, map_one] at this
    have h2 : (n : ZMod m) * g.right.toAdd = 0 := by
      rw [← nsmul_eq_mul]; exact h1
    have h3 : g.right = 1 := ((ZMod.isUnit_iff_coprime n m).2 h).mul_right_eq_zero.1 h2
    exact ⟨g.left, SemidirectProduct.ext rfl h3⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow]
    have : x ^ n = 1 := by
      change ofAdd (n • x.toAdd) = 1
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    rw [this, map_one]

/-- Any two automorphisms of a cyclic group commute, infinite cyclic groups included. -/
theorem mulAut_comm {G : Type*} [Group G] [IsCyclic G] (α β : MulAut G) : α * β = β * α :=
  (IsCyclic.mulAutMulEquiv G).injective (by rw [map_mul, map_mul, mul_comm])

/-- `recover-the-image`: yes. If `n` and `m` are coprime and the products of `C_n` by `C_m` for two
actions are isomorphic, the same automorphisms occur in both. Also the steps: `C_n` consists of the
`g` with `g ^ n = e`; every isomorphism restricts to an automorphism `α` of `C_n`; conjugation by
`(x, j)` is on `C_n` the automorphism by which `j` acts; if `g` acts as `β`, its image acts as
`α β α⁻¹`; and two automorphisms of a cyclic group commute. The condition can be met by different
actions, as by the multipliers `2` and `4` for `C₇` and `C₃`. -/
theorem recover_the_image :
    (∀ n m : ℕ, n.Coprime m → ∀ φ ψ : Act n m, Nonempty (C n ⋊[φ] C m ≃* C n ⋊[ψ] C m) →
      Set.range φ = Set.range ψ) ∧
    (∀ n m : ℕ, n.Coprime m → ∀ φ ψ : Act n m,
      (∀ g : C n ⋊[φ] C m, g ^ n = 1 ↔ ∃ x, g = SemidirectProduct.inl x) ∧
      ∀ e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m, ∃ α : MulAut (C n),
        (∀ x, e (SemidirectProduct.inl x) = SemidirectProduct.inl (α x)) ∧
        ∀ g, ψ (e g).right = α * φ g.right * α⁻¹) ∧
    (∀ (n m : ℕ) (φ : Act n m) (g : C n ⋊[φ] C m) (x : C n),
      g * SemidirectProduct.inl x * g⁻¹ = SemidirectProduct.inl (φ g.right x)) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] (α β : MulAut G), α * β = β * α) ∧
    (∃ φ ψ : Act 7 3, ActsBy 2 φ ∧ ActsBy 4 ψ ∧ φ ≠ ψ ∧
      Nonempty (C 7 ⋊[φ] C 3 ≃* C 7 ⋊[ψ] C 3)) := by
  have conj : ∀ (n m : ℕ) (φ : Act n m) (g : C n ⋊[φ] C m) (x : C n),
      g * SemidirectProduct.inl x * g⁻¹ = SemidirectProduct.inl (φ g.right x) := by
    intro n m φ g x
    rw [mul_inv_eq_iff_eq_mul]
    exact SemidirectProduct.ext (by simp [mul_comm]) (by simp)
  have restr : ∀ n m : ℕ, n.Coprime m → ∀ (φ ψ : Act n m) (e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m),
      ∃ α : MulAut (C n), (∀ x, e (SemidirectProduct.inl x) = SemidirectProduct.inl (α x)) ∧
        ∀ g, ψ (e g).right = α * φ g.right * α⁻¹ := by
    intro n m h φ ψ e
    have into : ∀ (φ ψ : Act n m) (e : C n ⋊[φ] C m ≃* C n ⋊[ψ] C m) (x : C n),
        SemidirectProduct.inl (e (SemidirectProduct.inl x)).left = e (SemidirectProduct.inl x) := by
      intro φ ψ e x
      obtain ⟨y, hy⟩ := (pow_eq_one_iff h ψ (e (SemidirectProduct.inl x))).1
        (by rw [← map_pow, (pow_eq_one_iff h φ _).2 ⟨x, rfl⟩, map_one])
      rw [hy]; rfl
    let α : MulAut (C n) :=
      { toFun := fun x => (e (SemidirectProduct.inl x)).left
        invFun := fun x => (e.symm (SemidirectProduct.inl x)).left
        left_inv := fun x => by
          change (e.symm (SemidirectProduct.inl (e (SemidirectProduct.inl x)).left)).left = x
          rw [into φ ψ e, e.symm_apply_apply]; rfl
        right_inv := fun x => by
          change (e (SemidirectProduct.inl (e.symm (SemidirectProduct.inl x)).left)).left = x
          rw [into ψ φ e.symm, e.apply_symm_apply]; rfl
        map_mul' := fun x y => SemidirectProduct.inl_injective (φ := ψ) (by
          rw [into φ ψ e, map_mul, map_mul, map_mul, into φ ψ e, into φ ψ e]) }
    have hα : ∀ x, e (SemidirectProduct.inl x) = SemidirectProduct.inl (α x) :=
      fun x => (into φ ψ e x).symm
    refine ⟨α, hα, fun g => ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    refine MulEquiv.ext fun x => SemidirectProduct.inl_injective (φ := ψ) ?_
    rw [MulAut.mul_apply, MulAut.mul_apply, ← conj, ← hα, ← hα, ← conj, map_mul, map_mul, map_inv]
  have sub : ∀ n m : ℕ, n.Coprime m → ∀ φ ψ : Act n m, (C n ⋊[φ] C m ≃* C n ⋊[ψ] C m) →
      Set.range φ ⊆ Set.range ψ := by
    rintro n m h φ ψ e _ ⟨j, rfl⟩
    obtain ⟨α, -, hα⟩ := restr n m h φ ψ e
    refine ⟨(e (SemidirectProduct.inr j)).right, ?_⟩
    rw [hα, mulAut_comm α, mul_inv_cancel_right, SemidirectProduct.right_inr]
  refine ⟨fun n m h φ ψ ⟨e⟩ => (sub n m h φ ψ e).antisymm (sub n m h ψ φ e.symm),
    fun n m h φ ψ => ⟨pow_eq_one_iff h φ, restr n m h φ ψ⟩, conj, fun G _ _ => mulAut_comm, ?_⟩
  obtain ⟨φ, hφ⟩ := (exists_actsBy_iff (m := 3) (by norm_num) (2 : ZMod 7)).2 (by decide)
  obtain ⟨ψ, hψ⟩ := (exists_actsBy_iff (m := 3) (by norm_num) (4 : ZMod 7)).2 (by decide)
  obtain ⟨e, -⟩ := (rename_iso_iff (by norm_num) hφ hψ 2).2 (by decide)
  refine ⟨φ, ψ, hφ, hψ, ?_, ⟨e⟩⟩
  rintro rfl
  exact absurd (ofAdd.injective ((hφ 1).symm.trans (hψ 1))) (by decide)

end Arche.Drills.Items.SameTwist
