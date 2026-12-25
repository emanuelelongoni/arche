import Arche.Lessons.First.W7Embeddings.FourthRoot
import Arche.Lessons.First.W7Embeddings.NormalLattice
import Arche.Lessons.First.W7Symmetry.LargerBase
import Arche.Lessons.Galois.Cubics

/-! The possible numbers of automorphisms of a finite extension. -/

namespace Arche.Lessons.First.W7Symmetry.HowMany

open Polynomial IntermediateField Module
open W7Symmetry.Torsor

section General
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

variable (L) in
/-- Step 1. `G` is finite, `[L : L^G] = |G|` by Artin's theorem, and the degrees multiply. -/
theorem step1 [FiniteDimensional K L] : Finite (L ≃ₐ[K] L) ∧
    finrank (fixed K L) L = Nat.card (L ≃ₐ[K] L) ∧
    Nat.card (L ≃ₐ[K] L) * finrank K (fixed K L) = finrank K L ∧
    Nat.card (L ≃ₐ[K] L) ∣ finrank K L := by
  have fin := (card_aut_le K L).1
  have := Fintype.ofFinite (L ≃ₐ[K] L)
  have h : finrank (fixed K L) L = Nat.card (L ≃ₐ[K] L) := by
    rw [Nat.card_eq_fintype_card]
    exact (Arche.Lessons.Galois.Artin.orbits (L ≃ₐ[K] L) L).2.1
  have h2 : Nat.card (L ≃ₐ[K] L) * finrank K (fixed K L) = finrank K L := by
    rw [← h, mul_comm, finrank_mul_finrank]
  exact ⟨fin, h, h2, ⟨_, h2.symm⟩⟩

/-- An automorphism of `K(a)` is determined by the image of `a`, which is a root in `K(a)` of the
minimal polynomial. Each such root occurs. -/
theorem card_roots {a : L} (ha : IsIntegral K a) :
    Nat.card (K⟮a⟯ ≃ₐ[K] K⟮a⟯) = Nat.card {x : K⟮a⟯ // aeval x (minpoly K a) = 0} := by
  have := adjoin.finiteDimensional ha
  refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨σ (AdjoinSimple.gen K a), ?_⟩) ⟨?_, ?_⟩)
  · rw [aeval_algHom_apply, ← minpoly_gen, minpoly.aeval, map_zero]
  · intro σ τ h
    have h' : σ.toAlgHom = τ.toAlgHom := by
      refine adjoin_algHom_ext K fun x hx => ?_
      obtain rfl : x = a := hx
      exact congrArg Subtype.val h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x
  · rintro ⟨x, hx⟩
    obtain ⟨ρ, hρ⟩ := W7Embeddings.Normal.send ha hx
    exact ⟨AlgEquiv.ofBijective ρ (Algebra.IsAlgebraic.algHom_bijective ρ), Subtype.ext hρ⟩

end General

/-! ### Step 2 -/

/-- The real cube root of 2. -/
noncomputable abbrev r : ℝ := W7Extensions.CubeRoots.root

/-- An automorphism of `ℚ(∛2)` sends `∛2` to a real cube root of 2, so it is the identity. -/
theorem step2_one : finrank ℚ ℚ⟮r⟯ = 3 ∧ Nat.card (ℚ⟮r⟯ ≃ₐ[ℚ] ℚ⟮r⟯) = 1 := by
  have hr : r ^ 3 = 2 := W7Extensions.CubeRoots.root_cube
  obtain ⟨hi, hd⟩ := W7Extensions.FalseFinite.finrank_root (n := 3) Nat.prime_two (by norm_num)
    (x := r) (by exact_mod_cast hr)
  refine ⟨hd, ?_⟩
  have hm : minpoly ℚ r = X ^ 3 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic W7Embeddings.NormalLattice.cubic_irreducible
      (by simp [W7Embeddings.NormalLattice.cubic, hr]) (monic_X_pow_sub_C _ (by norm_num))).symm
  rw [card_roots ℚ hi, hm, Nat.card_eq_one_iff_unique]
  have h (x : ℚ⟮r⟯) (hx : aeval x (X ^ 3 - C 2 : ℚ[X]) = 0) : (x : ℝ) = r := by
    have h1 : x ^ 3 = 2 := by simpa [sub_eq_zero] using hx
    have h2 : (x : ℝ) ^ 3 = 2 := congrArg Subtype.val h1
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective (h2.trans hr.symm)
  refine ⟨⟨fun x y => Subtype.ext (Subtype.ext ((h _ x.2).trans (h _ y.2).symm))⟩,
    ⟨⟨AdjoinSimple.gen ℚ r, ?_⟩⟩⟩
  have : AdjoinSimple.gen ℚ r ^ 3 = 2 := Subtype.ext hr
  simp [this]

open Arche.Lessons.Galois.Cubics (poly) in
theorem val {E : Type*} [Field E] [Algebra ℚ E] (x : E) :
    aeval x (poly (-3 : ℚ) 1) = x ^ 3 - 3 * x + 1 := by
  simp [poly]
  ring

open Arche.Lessons.Galois.Cubics (poly firstIrr degree3 firstExample angles) in
/-- If `α³ - 3α + 1 = 0`, then `α² - 2` is another root in `ℚ(α)`. So there is an automorphism that
is not the identity, and `|G| = 3`. -/
theorem step2_three {F : Type*} [Field F] [CharZero F] {α : F} (h : α ^ 3 - 3 * α + 1 = 0) :
    finrank ℚ ℚ⟮α⟯ = 3 ∧ Nat.card (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) = 3 := by
  have mon : (poly (-3 : ℚ) 1).Monic := by unfold poly; monicity!
  have root : aeval α (poly (-3 : ℚ) 1) = 0 := (val α).trans h
  have hi : IsIntegral ℚ α := ⟨_, mon, root⟩
  have hm : minpoly ℚ α = poly (-3) 1 :=
    (minpoly.eq_of_irreducible_of_monic firstIrr root mon).symm
  have hd : finrank ℚ ℚ⟮α⟯ = 3 := by rw [adjoin.finrank hi, hm, degree3]
  have := adjoin.finiteDimensional hi
  refine ⟨hd, ?_⟩
  obtain ⟨fin, -, -, dvd⟩ := step1 ℚ ℚ⟮α⟯
  rw [hd] at dvd
  refine ((Nat.dvd_prime Nat.prime_three).mp dvd).resolve_left fun h1 => ?_
  rw [card_roots ℚ hi, Nat.card_eq_one_iff_unique, hm] at h1
  have sub := h1.1
  let g := AdjoinSimple.gen ℚ α
  have hg : g ^ 3 - 3 * g + 1 = 0 := Subtype.ext h
  -- two different roots
  have e : g ^ 2 - 2 = g := congrArg Subtype.val (Subsingleton.elim
    (⟨g ^ 2 - 2, (val _).trans (firstExample.2 g hg)⟩ :
      {x : ℚ⟮α⟯ // aeval x (poly (-3 : ℚ) 1) = 0}) ⟨g, (val _).trans hg⟩)
  have e' : α ^ 2 - 2 = α := congrArg Subtype.val e
  -- `α` is not a root of a polynomial of degree 2
  have hq : (X ^ 2 - X - C 2 : ℚ[X]).Monic := by monicity!
  have hq2 : (X ^ 2 - X - C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have := natDegree_le_natDegree (minpoly.min ℚ α hq (by
    simp only [map_sub, map_pow, aeval_X, map_ofNat]
    linear_combination e'))
  rw [hm, degree3, hq2] at this
  omega

/-! ### Step 3 -/

/-- Only `±∜2` are roots of `X⁴ - 2` in the real field `ℚ(∜2)`. -/
theorem step3 {c : ℝ} (hc : c ^ 4 = 2) :
    finrank ℚ ℚ⟮c⟯ = 4 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 := by
  obtain ⟨hi, hd⟩ := W7Extensions.FalseFinite.finrank_root (n := 4) Nat.prime_two (by norm_num)
    (x := c) (by exact_mod_cast hc)
  refine ⟨hd, ?_⟩
  have hm : minpoly ℚ c = X ^ 4 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic W7Embeddings.FourthRoot.quartic_irreducible
      (by simp [W7Embeddings.FourthRoot.quartic, hc]) W7Embeddings.FourthRoot.quartic_monic).symm
  let g := AdjoinSimple.gen ℚ c
  have hg : g ^ 4 = 2 := Subtype.ext hc
  have hne : g ≠ -g := fun h => by
    have h' : c = -c := congrArg Subtype.val h
    have : c = 0 := by linarith
    rw [this] at hc
    norm_num at hc
  have hset : {x : ℚ⟮c⟯ | aeval x (X ^ 4 - C 2 : ℚ[X]) = 0} = {g, -g} := by
    ext x
    have h1 : aeval x (X ^ 4 - C 2 : ℚ[X]) = x ^ 4 - 2 := by simp
    rw [Set.mem_ofPred_eq, h1, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h2 : (x : ℝ) ^ 4 = 2 := congrArg Subtype.val (sub_eq_zero.mp hx)
      have h3 : ((x : ℝ) - c) * (x + c) * (x ^ 2 + c ^ 2) = 0 := by linear_combination h2 - hc
      have h4 : (x : ℝ) ^ 2 + c ^ 2 ≠ 0 := fun h0 => by
        have h5 : c ^ 2 = 0 := by nlinarith [sq_nonneg (x : ℝ), sq_nonneg c]
        have : c ^ 4 = 0 := by linear_combination c ^ 2 * h5
        rw [hc] at this
        norm_num at this
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h4) with h | h
      · exact Or.inl (Subtype.ext (sub_eq_zero.mp h))
      · exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl)
      · rw [hg, sub_self]
      · linear_combination hg
  rw [card_roots ℚ hi, hm]
  change Set.ncard {x : ℚ⟮c⟯ | aeval x (X ^ 4 - C 2 : ℚ[X]) = 0} = 2
  rw [hset, Set.ncard_pair hne]

/-- `x.fld.symmetry.how-many.solution`. (a) `|G| = [L : L^G]` divides `[L : K]`. (b) In degree 3 the
number is 1 or 3; `ℚ(∛2)` has one automorphism and `ℚ(α)` with `α³ - 3α + 1 = 0` has three, and there
is such a real number `α`. (c) `ℚ(∜2)` has degree 4 and two automorphisms. -/
theorem how_many :
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      Finite (L ≃ₐ[K] L) ∧ (∀ a : L, a ∈ fixed K L ↔ ∀ g : L ≃ₐ[K] L, g a = a) ∧
      Nat.card (L ≃ₐ[K] L) = finrank (fixed K L) L ∧ Nat.card (L ≃ₐ[K] L) ∣ finrank K L ∧
      (finrank K L = 3 → Nat.card (L ≃ₐ[K] L) = 1 ∨ Nat.card (L ≃ₐ[K] L) = 3)) ∧
    (r ^ 3 = 2 ∧ finrank ℚ ℚ⟮r⟯ = 3 ∧ Nat.card (ℚ⟮r⟯ ≃ₐ[ℚ] ℚ⟮r⟯) = 1) ∧
    ((∃ α : ℝ, α ^ 3 - 3 * α + 1 = 0) ∧
      ∀ (F : Type*) [Field F] [CharZero F] (α : F), α ^ 3 - 3 * α + 1 = 0 →
        finrank ℚ ℚ⟮α⟯ = 3 ∧ Nat.card (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) = 3) ∧
    (√√2 : ℝ) ^ 4 = 2 ∧ finrank ℚ ℚ⟮(√√2 : ℝ)⟯ = 4 ∧
      Nat.card (ℚ⟮(√√2 : ℝ)⟯ ≃ₐ[ℚ] ℚ⟮(√√2 : ℝ)⟯) = 2 := by
  have hc : (√√2 : ℝ) ^ 4 = 2 := by
    rw [show (√√2 : ℝ) ^ 4 = (√√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]
  refine ⟨fun K L _ _ _ _ => ?_, ⟨W7Extensions.CubeRoots.root_cube, step2_one⟩,
    ⟨⟨_, Arche.Lessons.Galois.Cubics.angles.2 (2 * Real.pi / 9) (by simp)⟩,
      fun F _ _ α h => step2_three h⟩, hc, step3 hc⟩
  obtain ⟨fin, h, -, dvd⟩ := step1 K L
  exact ⟨fin, fun _ => mem_fixed, h.symm, dvd, fun h3 =>
    (Nat.dvd_prime Nat.prime_three).mp (h3 ▸ dvd)⟩

end Arche.Lessons.First.W7Symmetry.HowMany
