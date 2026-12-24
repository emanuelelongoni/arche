import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! A homomorphism from a number field to `ℂ` is continued to a larger number field one element
at a time: each root of the moved minimal polynomial gives one continuation. Mathlib's count of
the embeddings of a separable extension is not used. -/

namespace Arche.Lessons.First.W8Whole.Embeddings

open Polynomial IntermediateField Module

universe u

/-- The homomorphisms `K → ℂ` that continue `τ : F → ℂ`. -/
abbrev Continuations {F K : Type*} [Field F] [Field K] [Algebra F K] (τ : F →+* ℂ) :=
  {σ : K →+* ℂ // ∀ x, σ (algebraMap F K x) = τ x}

section OneStep
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (τ : F →+* ℂ)

/-- A continuation sends `f(b)` to `f^τ(σ(b))`. -/
theorem moved {L : Type*} [Field L] [Algebra F L] (σ : L →+* ℂ)
    (hσ : ∀ x, σ (algebraMap F L x) = τ x) (b : L) (f : F[X]) :
    σ (aeval b f) = (f.map τ).eval (σ b) := by
  have : σ.comp (algebraMap F L) = τ := RingHom.ext hσ
  rw [aeval_def, hom_eval₂, this, eval_map]

/-- `F(b)` consists of the `f(b)`. -/
theorem polynomials (b : K) (hb : IsIntegral F b) :
    Function.Surjective (aeval (AdjoinSimple.gen F b) : F[X] →ₐ[F] F⟮b⟯) := by
  intro x
  have hx : (x : K) ∈ F⟮b⟯.toSubalgebra := x.2
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hb.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, hf⟩ := hx
  refine ⟨f, Subtype.ext ?_⟩
  have := aeval_algHom_apply F⟮b⟯.val (AdjoinSimple.gen F b) f
  simp only [coe_val, AdjoinSimple.coe_gen] at this
  exact this.symm.trans hf

/-- Step 1. The continuations of `τ` to `F(b)` correspond to the complex roots of `m^τ`,
by `σ ↦ σ(b)`. -/
theorem step1 (b : K) (hb : IsIntegral F b) :
    ∃ e : Continuations (K := F⟮b⟯) τ ≃ {r : ℂ // ((minpoly F b).map τ).eval r = 0},
      ∀ σ, (e σ : ℂ) = σ.1 (AdjoinSimple.gen F b) := by
  have root : aeval (AdjoinSimple.gen F b) (minpoly F b) = 0 := by
    apply Subtype.ext
    have := aeval_algHom_apply F⟮b⟯.val (AdjoinSimple.gen F b) (minpoly F b)
    simp only [coe_val, AdjoinSimple.coe_gen] at this
    exact this.symm.trans (minpoly.aeval F b)
  let g : Continuations (K := F⟮b⟯) τ → {r : ℂ // ((minpoly F b).map τ).eval r = 0} :=
    fun σ => ⟨σ.1 (AdjoinSimple.gen F b), by rw [← moved τ σ.1 σ.2, root, map_zero]⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, fun _ => rfl⟩
  · -- `σ` is determined by `σ(b)`
    intro σ ρ h
    have h' : σ.1 (AdjoinSimple.gen F b) = ρ.1 (AdjoinSimple.gen F b) := congrArg Subtype.val h
    refine Subtype.ext (RingHom.ext fun x => ?_)
    obtain ⟨f, rfl⟩ := polynomials b hb x
    rw [moved τ σ.1 σ.2, moved τ ρ.1 ρ.2, h']
  · -- the map `f(b) ↦ f^τ(r)`
    rintro ⟨r, hr⟩
    have well : ∀ f g : F[X], aeval (AdjoinSimple.gen F b) f = aeval (AdjoinSimple.gen F b) g →
        (f.map τ).eval r = (g.map τ).eval r := by
      intro f g h
      have zero : aeval b (f - g) = 0 := by
        have := congrArg F⟮b⟯.val h
        rw [← aeval_algHom_apply, ← aeval_algHom_apply] at this
        simpa [sub_eq_zero] using this
      obtain ⟨q, hq⟩ := minpoly.dvd F b zero
      have : ((f - g).map τ).eval r = 0 := by rw [hq, Polynomial.map_mul, eval_mul, hr, zero_mul]
      rwa [Polynomial.map_sub, eval_sub, sub_eq_zero] at this
    choose p hp using polynomials b hb
    let σ : F⟮b⟯ →+* ℂ :=
      { toFun := fun x => ((p x).map τ).eval r
        map_one' := by rw [well (p 1) 1 (by rw [hp, map_one])]; simp
        map_zero' := by rw [well (p 0) 0 (by rw [hp, map_zero])]; simp
        map_mul' := fun x y => by
          rw [well (p (x * y)) (p x * p y) (by rw [hp, map_mul, hp, hp])]; simp
        map_add' := fun x y => by
          rw [well (p (x + y)) (p x + p y) (by rw [hp, map_add, hp, hp])]; simp }
    refine ⟨⟨σ, fun x => ?_⟩, Subtype.ext ?_⟩
    · change ((p _).map τ).eval r = _
      rw [well (p _) (C x) (by rw [hp, aeval_C])]; simp
    · change ((p _).map τ).eval r = r
      rw [well (p _) X (by rw [hp, aeval_X])]; simp

/-- Step 2. For an irreducible monic `m` over a field of characteristic `0` the polynomial `m^τ`
has only simple roots, and has as many as its degree. -/
theorem step2 [CharZero F] (m : F[X]) (irr : Irreducible m) (monic : m.Monic) :
    Nat.card {r : ℂ // (m.map τ).eval r = 0} = m.natDegree := by
  have pos : 0 < m.natDegree := irr.natDegree_pos
  -- the derivative has the leading coefficient `d`
  have lead : m.derivative.coeff (m.natDegree - 1) = m.natDegree := by
    rw [coeff_derivative, Nat.sub_add_cancel pos, monic.coeff_natDegree, one_mul]
    exact_mod_cast congrArg (Nat.cast (R := F)) (Nat.sub_add_cancel pos)
  have nonzero : m.derivative ≠ 0 := by
    intro h
    rw [h, coeff_zero] at lead
    exact pos.ne' (by exact_mod_cast lead.symm)
  have smaller : ¬ m ∣ m.derivative := fun h =>
    absurd (natDegree_le_of_dvd h nonzero) (not_le.mpr (natDegree_derivative_lt pos.ne'))
  -- `u m + v m' = 1`, moved by `τ`
  obtain ⟨u, v, huv⟩ := (irr.coprime_iff_not_dvd).mpr smaller
  have huv' : u.map τ * m.map τ + v.map τ * (m.map τ).derivative = 1 := by
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]
  have ne : m.map τ ≠ 0 := (monic.map τ).ne_zero
  have simple : (m.map τ).roots.Nodup := by
    classical
    refine Multiset.nodup_iff_count_le_one.mpr fun r => ?_
    by_contra two
    rw [not_le, count_roots, one_lt_rootMultiplicity_iff_isRoot ne] at two
    have := congrArg (eval r) huv'
    rw [eval_add, eval_mul, eval_mul, two.1.eq_zero, two.2.eq_zero] at this
    simp at this
  classical
  have set : ∀ r, r ∈ (m.map τ).roots.toFinset ↔ (m.map τ).eval r = 0 := fun r => by
    rw [Multiset.mem_toFinset, mem_roots ne, IsRoot]
  rw [← Nat.card_congr (Equiv.subtypeEquivRight set), Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup simple, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

end OneStep

/-- Restriction to `F(b)` sorts the continuations of `τ` to `K`. -/
def restriction {F K : Type*} [Field F] [Field K] [Algebra F K] (τ : F →+* ℂ)
    (M : IntermediateField F K) :
    Continuations (K := K) τ ≃ Σ ρ : Continuations (K := M) τ, Continuations (K := K) ρ.1 where
  toFun σ := ⟨⟨σ.1.comp (algebraMap M K), fun x => σ.2 x⟩, ⟨σ.1, fun _ => rfl⟩⟩
  invFun s := ⟨s.2.1, fun x => (s.2.2 (algebraMap F M x)).trans (s.1.2 x)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩
    obtain rfl : σ.comp (algebraMap M K) = ρ := RingHom.ext hσ
    rfl

/-- Step 3. Induction on the degree. -/
theorem step3 (n : ℕ) : ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F]
    [FiniteDimensional F K] (τ : F →+* ℂ), finrank F K = n →
    Nat.card (Continuations (K := K) τ) = finrank F K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F K _ _ _ _ _ τ hn
  by_cases all : ∀ b : K, b ∈ (⊥ : IntermediateField F K)
  · -- `K = F`
    have top : (⊥ : IntermediateField F K) = ⊤ := eq_top_iff.mpr fun b _ => all b
    have one : finrank F K = 1 := by
      rw [← IntermediateField.finrank_top', ← top, IntermediateField.finrank_bot]
    have surj : Function.Surjective (algebraMap F K) := fun b => mem_bot.mp (all b)
    let e : F ≃+* K := RingEquiv.ofBijective _ ⟨(algebraMap F K).injective, surj⟩
    rw [one, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun σ ρ => Subtype.ext (RingHom.ext fun x => ?_)⟩,
      ⟨⟨τ.comp e.symm.toRingHom, fun x => ?_⟩⟩⟩
    · obtain ⟨y, rfl⟩ := surj x
      rw [σ.2, ρ.2]
    · exact congrArg τ (e.symm_apply_apply x)
  · push Not at all
    obtain ⟨b, hb⟩ := all
    have ib : IsIntegral F b := IsIntegral.of_finite F b
    have : CharZero F⟮b⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮b⟯).injective
    have deg : finrank F F⟮b⟯ = (minpoly F b).natDegree := adjoin.finrank ib
    have big : 1 < finrank F F⟮b⟯ := by
      refine lt_of_le_of_ne finrank_pos fun h => hb ?_
      exact finrank_adjoin_simple_eq_one_iff.mp h.symm
    have tower : finrank F F⟮b⟯ * finrank F⟮b⟯ K = finrank F K := finrank_mul_finrank F F⟮b⟯ K
    have less : finrank F⟮b⟯ K < n := by
      rw [← hn, ← tower]
      exact lt_mul_of_one_lt_left finrank_pos big
    -- `d` continuations to `F(b)`
    have first : Nat.card (Continuations (K := F⟮b⟯) τ) = finrank F F⟮b⟯ := by
      obtain ⟨e, -⟩ := step1 τ b ib
      rw [Nat.card_congr e, step2 τ _ (minpoly.irreducible ib) (minpoly.monic ib), deg]
    -- each of them has `[K : F(b)]` continuations to `K`
    have second (ρ : Continuations (K := F⟮b⟯) τ) :
        Nat.card (Continuations (K := K) ρ.1) = finrank F⟮b⟯ K := ih _ less F⟮b⟯ K ρ.1 rfl
    have : Finite (Continuations (K := F⟮b⟯) τ) :=
      Nat.finite_of_card_ne_zero (by rw [first]; exact finrank_pos.ne')
    have (ρ : Continuations (K := F⟮b⟯) τ) : Finite (Continuations (K := K) ρ.1) :=
      Nat.finite_of_card_ne_zero (by rw [second]; exact finrank_pos.ne')
    have := Fintype.ofFinite (Continuations (K := F⟮b⟯) τ)
    rw [Nat.card_congr (restriction τ F⟮b⟯), Nat.card_sigma, Finset.sum_congr rfl fun ρ _ => second ρ,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, first, smul_eq_mul, tower]

/-- `nt.whole.embeddings.proof`. A homomorphism `τ` from a number field `F` to `ℂ` has exactly
`[K : F]` continuations to a larger number field `K`. -/
theorem embeddings (F K : Type u) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (τ : F →+* ℂ) :
    Nat.card {σ : K →+* ℂ // ∀ x, σ (algebraMap F K x) = τ x} = finrank F K := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  exact step3 _ F K τ rfl

/-- The second paragraph of the statement: `ℚ` has only one homomorphism to `ℂ`, a
number field of degree `n` has exactly `n`, and they are injective. -/
theorem absolute (K : Type) [Field K] [NumberField K] :
    Nat.card (ℚ →+* ℂ) = 1 ∧ Nat.card (K →+* ℂ) = finrank ℚ K ∧
      ∀ σ : K →+* ℂ, Function.Injective σ := by
  refine ⟨?_, ?_, fun σ => σ.injective⟩
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨algebraMap ℚ ℂ⟩⟩
  · rw [← embeddings ℚ K (algebraMap ℚ ℂ)]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun σ x => by simp).symm

end Arche.Lessons.First.W8Whole.Embeddings
