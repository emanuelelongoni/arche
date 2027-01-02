import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Euler's theorem and Fermat's little theorem

Two proofs: by the order of the group of units modulo `n`, and by multiplying all the units together.
-/

namespace Arche.Lessons.GroupProofs.Cosets.EulerTheorem

/-- Euler's theorem for integers. -/
def Euler : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ, Int.gcd a n = 1 → a ^ n.totient ≡ 1 [ZMOD n]

/-- The claim of the statement atom `grp.cosets.fermat-euler`. -/
def FermatEuler : Prop :=
  Euler ∧
  (∀ p : ℕ, p.Prime → ∀ a : ℤ, ¬ (p : ℤ) ∣ a → a ^ (p - 1) ≡ 1 [ZMOD p]) ∧
  (∀ p : ℕ, p.Prime → ∀ a : ℤ, a ^ p ≡ a [ZMOD p])

/-- Both forms of Fermat's little theorem from Euler's theorem, as in the first proof atom. -/
private theorem fermat_of_euler (h : Euler) : FermatEuler := by
  have little (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD p] := by
    have hc : Int.gcd a p = 1 := Int.isCoprime_iff_gcd_eq_one.mp
      (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).symm)
    simpa only [Nat.totient_prime hp] using h p hp.one_le a hc
  refine ⟨h, little, fun p hp a => ?_⟩
  by_cases ha : (p : ℤ) ∣ a
  · exact (Int.modEq_zero_iff_dvd.mpr (dvd_pow ha hp.ne_zero)).trans
      (Int.modEq_zero_iff_dvd.mpr ha).symm
  · have := (little p hp a ha).mul_right a
    rwa [← pow_succ, Nat.sub_add_cancel hp.one_le, one_mul] at this

/-- Atom `grp.cosets.fermat-euler.proof-order-in-the-unit-group`. The residue of `a` lies in the group
of units modulo `n`, which has `φ(n)` elements, so its `φ(n)`-th power is `1`; reduction modulo `n`
respects products. Fermat's theorem is the case of a prime modulus. -/
theorem fermat_euler_by_unit_group : FermatEuler := by
  refine fermat_of_euler fun n hn a ha => ?_
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.mpr ha)
  have card : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hu : u ^ n.totient = 1 := card ▸ pow_card_eq_one'
  have hval : (a : ZMod n) ^ n.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfIsCoprime] using
      congrArg (Units.val (α := ZMod n)) hu
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact hval)

/-- Multiply by an inverse of `c` modulo `n`. -/
private theorem cancel {n c x y : ℤ} (hc : IsCoprime c n) (h : c * x ≡ c * y [ZMOD n]) :
    x ≡ y [ZMOD n] := by
  obtain ⟨d, e, hd⟩ := hc
  have inv : d * c ≡ 1 [ZMOD n] := (Int.modEq_iff_dvd.mpr ⟨e, by linarith⟩)
  calc x = 1 * x := (one_mul x).symm
    _ ≡ d * c * x [ZMOD n] := (inv.mul_right x).symm
    _ = d * (c * x) := mul_assoc _ _ _
    _ ≡ d * (c * y) [ZMOD n] := h.mul_left d
    _ = d * c * y := (mul_assoc _ _ _).symm
    _ ≡ 1 * y [ZMOD n] := inv.mul_right y
    _ = y := one_mul y

private theorem prod_congr_mod {n : ℤ} (s : Finset ℕ) {f g : ℕ → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) : ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Int.ModEq.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Atom `grp.cosets.fermat-euler.proof-multiply-all-units`. Let `U` be the set of integers from `1`
to `n` coprime to `n`. Each `a u` is congruent to some `σ u` in `U`; `σ` is injective, hence a
bijection of `U`; the product of all `a u` is `a ^ φ(n) P` and is congruent to `P`, which has an
inverse modulo `n`. -/
theorem fermat_euler_by_product : FermatEuler := by
  refine fermat_of_euler fun n hn a ha => ?_
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hac : IsCoprime a (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
  let U : Finset ℕ := (Finset.Ico 1 (1 + n)).filter n.Coprime
  have cardU : U.card = n.totient := Nat.filter_coprime_Ico_eq_totient n 1
  have memU {u : ℕ} : u ∈ U ↔ (1 ≤ u ∧ u ≤ n) ∧ IsCoprime (u : ℤ) (n : ℤ) := by
    rw [Finset.mem_filter, Finset.mem_Ico, Nat.isCoprime_iff_coprime, Nat.coprime_comm]
    exact and_congr_left fun _ => and_congr_right fun _ => by omega
  -- two members of `U` that are congruent are equal
  have distinct {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (h : (u : ℤ) ≡ v [ZMOD n]) : u = v := by
    have h1 := (memU.mp hu).1
    have h2 := (memU.mp hv).1
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
    have c1 : c < 1 := by by_contra hcon; nlinarith
    have c2 : -1 < c := by by_contra hcon; nlinarith
    obtain rfl : c = 0 := by omega
    omega
  have rep (u : ℕ) (hu : u ∈ U) : ∃ v ∈ U, a * u ≡ v [ZMOD n] := by
    have r0 := Int.emod_nonneg (a * u - 1) hn'.ne'
    have r1 := Int.emod_lt_of_pos (a * u - 1) hn'
    have hcast : (((a * u - 1) % n + 1).toNat : ℤ) = (a * u - 1) % n + 1 :=
      Int.toNat_of_nonneg (by omega)
    have hcong : a * u ≡ (((a * u - 1) % n + 1).toNat : ℤ) [ZMOD n] := by
      rw [hcast]
      have := ((Int.mod_modEq (a * u - 1) n).add_right 1).symm
      rwa [sub_add_cancel] at this
    refine ⟨_, memU.mpr ⟨by omega, ?_⟩, hcong⟩
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hcong
    have hau : IsCoprime (a * u) (n : ℤ) := hac.mul_left (memU.mp hu).2
    rw [show (((a * u - 1) % n + 1).toNat : ℤ) = a * u + n * c by linarith]
    exact hau.add_mul_left_left c
  choose! σ hσU hσ using rep
  have inj : Set.InjOn σ U := fun u hu v hv h =>
    distinct hu hv (cancel hac ((hσ u hu).trans ((h ▸ (hσ v hv).symm))))
  have image : U.image σ = U :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hσU)
      (Finset.card_image_of_injOn inj).ge
  let P : ℤ := ∏ u ∈ U, (u : ℤ)
  have reorder : ∏ u ∈ U, (σ u : ℤ) = P := by
    rw [← Finset.prod_image (f := fun v : ℕ => (v : ℤ)) inj, image]
  have first : ∏ u ∈ U, a * (u : ℤ) = a ^ n.totient * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, cardU]
  have key : P * a ^ n.totient ≡ P * 1 [ZMOD n] := by
    rw [mul_comm, ← first, mul_one, ← reorder]
    exact prod_congr_mod U hσ
  exact cancel (IsCoprime.prod_left fun u hu => (memU.mp hu).2) key

end Arche.Lessons.GroupProofs.Cosets.EulerTheorem
