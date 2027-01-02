import Arche.Lessons.Next.N3Equation.Resolvent
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# How many values the power of Lagrange's sum has

Certifies `fld.radical.resolvent-values.proof`. The variables are numbered `0, …, n - 1`, so the
variable `i` has the coefficient `ζ ^ i`. The polynomial `πP` is `rename π P`.
-/

namespace Arche.Lessons.Next.N3Radicals.ResolventValues

open MvPolynomial Arche.Lessons.Next.N3Equation.Resolvent

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Lagrange's sum `x₁ + ζx₂ + ⋯ + ζⁿ⁻¹x_n`. -/
def lagrange (n : ℕ) (ζ : K) : MvPolynomial (Fin n) K := ∑ i : Fin n, C (ζ ^ (i : ℕ)) * X i

/-- The coefficient of `x_j`. -/
def co (j : Fin n) (P : MvPolynomial (Fin n) K) : K := P.coeff (Finsupp.single j 1)

theorem co_lagrange (ζ : K) (j : Fin n) : co j (lagrange n ζ) = ζ ^ (j : ℕ) := by
  classical
  have term (i : Fin n) : (C (ζ ^ (i : ℕ)) * X i : MvPolynomial (Fin n) K).coeff
      (Finsupp.single j 1) = if i = j then ζ ^ (i : ℕ) else 0 := by
    rw [coeff_C_mul, coeff_X]
    simp [Finsupp.single_left_inj, eq_comm]
  rw [co, lagrange, coeff_sum, Finset.sum_congr rfl fun i _ => term i]
  simp

/-- The coefficient of `x_{π(i)}` in `πS` is that of `x_i` in `S`. -/
theorem co_rename (ζ : K) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    co (π i) (rename π (lagrange n ζ)) = ζ ^ (i : ℕ) := by
  rw [co, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ π.injective]
  exact co_lagrange ζ i

theorem lagrange_ne_zero (hn : 0 < n) (ζ : K) : lagrange n ζ ≠ 0 := fun h => by
  have := co_lagrange ζ (⟨0, hn⟩ : Fin n)
  rw [h] at this
  simp [co] at this

variable [NeZero n] {ζ : K}

/-- An `n`-th power in the field of rational functions: the quotient is a root of `yⁿ - 1`. -/
theorem quotient (hζ : IsPrimitiveRoot ζ n) {S T : MvPolynomial (Fin n) K} (hS : S ≠ 0)
    (h : T ^ n = S ^ n) : ∃ k < n, T = C (ζ ^ k) * S := by
  let F := FractionRing (MvPolynomial (Fin n) K)
  let j : MvPolynomial (Fin n) K →+* F := algebraMap _ F
  have ij : Function.Injective j := IsFractionRing.injective _ F
  have hS' : j S ≠ 0 := fun e => hS (ij (by rw [e, map_zero]))
  have prim : IsPrimitiveRoot (j (C ζ)) n :=
    hζ.map_of_injective (f := j.comp C) (ij.comp (C_injective _ _))
  have root : (j T / j S) ^ n = 1 := by
    rw [div_pow, ← map_pow, h, map_pow, div_self (pow_ne_zero n hS')]
  obtain ⟨k, hk, e⟩ := prim.eq_pow_of_pow_eq_one root
  refine ⟨k, hk, ij ?_⟩
  rw [map_mul, map_pow, map_pow, e, div_mul_cancel₀ _ hS']

/-- `ζ^i = ζ^(k + π(i))` for all `i` means `π(i) = i - k` modulo `n`. -/
theorem exponents (hζ : IsPrimitiveRoot ζ n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    rename π (lagrange n ζ) = C (ζ ^ (k : ℕ)) * lagrange n ζ ↔ ∀ i, π i = i - k := by
  have pow (i : Fin n) : ζ ^ (i : ℕ) = ζ ^ ((k : ℕ) + (π i : ℕ)) ↔ π i = i - k := by
    rw [eq_sub_iff_add_eq, pow_eq_pow_mod ((k : ℕ) + _) hζ.pow_eq_one, add_comm (k : ℕ),
      ← Fin.val_add]
    constructor
    · intro e
      exact Fin.ext (hζ.pow_inj (π i + k).isLt i.isLt e.symm)
    · intro e
      rw [e]
  constructor
  · intro h i
    refine (pow i).mp ?_
    have := congrArg (co (π i)) h
    rw [co_rename] at this
    rw [this, pow_add, ← co_lagrange ζ (π i)]
    exact coeff_C_mul _ _ _
  · intro h
    rw [lagrange, map_sum, Finset.mul_sum, ← Equiv.sum_comp π fun i =>
      C (ζ ^ (k : ℕ)) * (C (ζ ^ (i : ℕ)) * X i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, rename_C, rename_X, (pow i).mpr (h i), pow_add, C_mul, mul_assoc]

/-- Step 1. The permutations that keep `R` are the `n` maps `i ↦ i - k` modulo `n`. -/
theorem keep (hζ : IsPrimitiveRoot ζ n) (π : Equiv.Perm (Fin n)) :
    rename π (lagrange n ζ ^ n) = lagrange n ζ ^ n ↔ ∃ k : Fin n, ∀ i, π i = i - k := by
  rw [map_pow]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := quotient hζ (lagrange_ne_zero (NeZero.pos n) ζ) h
    exact ⟨⟨k, hk⟩, (exponents hζ π ⟨k, hk⟩).mp e⟩
  · rintro ⟨k, h⟩
    rw [(exponents hζ π k).mpr h, mul_pow, ← C_pow, ← pow_mul, mul_comm (k : ℕ), pow_mul,
      hζ.pow_eq_one, one_pow, C_1, one_mul]

theorem card_keeps (hζ : IsPrimitiveRoot ζ n) : Nat.card (keeps (lagrange n ζ ^ n)) = n := by
  let e : Fin n → keeps (lagrange n ζ ^ n) := fun k =>
    ⟨Equiv.subRight k, (keep hζ _).mpr ⟨k, fun _ => rfl⟩⟩
  have bij : Function.Bijective e := by
    constructor
    · intro a b h
      have := DFunLike.congr_fun (congrArg Subtype.val h) (0 : Fin n)
      exact sub_right_injective (show 0 - a = 0 - b from this)
    · rintro ⟨π, hπ⟩
      obtain ⟨k, hk⟩ := (keep hζ π).mp hπ
      exact ⟨k, Subtype.ext (Equiv.ext fun i => (hk i).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective e bij), Nat.card_fin]

/-- Step 2. The number of the values is the index of the subgroup of these permutations. -/
theorem values (hζ : IsPrimitiveRoot ζ n) :
    (Set.range fun π : Equiv.Perm (Fin n) => rename π (lagrange n ζ ^ n)).ncard =
      (n - 1).factorial := by
  let V := Set.range fun π : Equiv.Perm (Fin n) => rename π (lagrange n ζ ^ n)
  have : Finite V := (Set.finite_range _).to_subtype
  let Q : Fin (Nat.card V) → MvPolynomial (Fin n) K := fun j => ((Finite.equivFin V).symm j).val
  have hQ : Lists (lagrange n ζ ^ n) Q := by
    refine ⟨Subtype.val_injective.comp (Equiv.injective _), ?_⟩
    have := (Finite.equivFin V).symm.surjective.range_comp (Subtype.val : V → _)
    exact this.trans Subtype.range_val
  have ix : V.ncard = (keeps (lagrange n ζ ^ n)).index := hQ.index
  have prod := (keeps (lagrange n ζ ^ n)).index_mul_card
  rw [card_keeps hζ, ← ix, Nat.card_perm, Nat.card_fin,
    ← Nat.mul_factorial_pred (NeZero.ne n), mul_comm] at prod
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) prod

end

/-- `fld.radical.resolvent-values.proof`. `ζ` has the order `n` in the group `Kˣ`, and the number of
the values is the number of the elements of `{πR : π ∈ S_n}`. The first part is Step 1 of the proof;
the last one gives the numbers for `n = 3`, `4` and `5`. -/
theorem main {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n) (ζ : Kˣ) (hζ : orderOf ζ = n)
    (R : MvPolynomial (Fin n) K) (hR : R = (∑ i : Fin n, C ((ζ : K) ^ (i : ℕ)) * X i) ^ n) :
    {π : Equiv.Perm (Fin n) | rename π R = R}.ncard = n ∧
    (Set.range fun π : Equiv.Perm (Fin n) => rename π R).ncard = (n - 1).factorial ∧
    (n = 3 → (Set.range fun π : Equiv.Perm (Fin n) => rename π R).ncard = 2) ∧
    (n = 4 → (Set.range fun π : Equiv.Perm (Fin n) => rename π R).ncard = 6) ∧
    (n = 5 → (Set.range fun π : Equiv.Perm (Fin n) => rename π R).ncard = 24) := by
  have : NeZero n := ⟨by omega⟩
  have prim : IsPrimitiveRoot (ζ : K) n :=
    IsPrimitiveRoot.coe_units_iff.mpr (hζ ▸ IsPrimitiveRoot.orderOf ζ)
  have v := values prim
  subst hR
  refine ⟨card_keeps prim, v, ?_, ?_, ?_⟩ <;> (intro e; refine v.trans ?_; rw [e]; rfl)

end Arche.Lessons.Next.N3Radicals.ResolventValues
