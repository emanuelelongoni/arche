import Arche.Lessons.InverseGalois.Resolvent
import Arche.Lessons.Next.N3Adjoin.FullPrice
import Arche.Lessons.Next.N3Equation.Patterns
import Arche.Lessons.Next.N3Radicals.RealByReal

/-!
# Three equations with only real roots

Certifies `x.fld.radical.three-equations.solution`. The least subfield `⊥` of `ℝ` is the field of the
rational numbers.
-/

namespace Arche.Lessons.Next.N3Radicals.ThreeEquations

open Polynomial IntermediateField Module
open Arche.Lessons.InverseGalois Arche.Lessons.InverseGalois.Casus RealByReal
open Arche.Lessons.InverseGalois.PrimeDegree (SolvableByRadicals)

noncomputable section

/-- Some root can be written with real radicals. -/
def SomeRootReal (f : ℚ[X]) : Prop := ∃ m F, RealChain ⊥ m F ∧ ∃ x ∈ F m, aeval x f = 0

/-- All complex roots are real. -/
def AllReal (f : ℚ[X]) : Prop := ∀ z : ℂ, aeval z f = 0 → ∃ x : ℝ, (x : ℂ) = z

/-- A polynomial with as many real roots as its degree has no other complex roots. -/
theorem allReal_of_card {f : ℚ[X]} (f0 : f ≠ 0) (h : f.natDegree ≤ (f.rootSet ℝ).ncard) :
    AllReal f := by
  intro z hz
  have sub : (fun x : ℝ => (x : ℂ)) '' f.rootSet ℝ ⊆ f.rootSet ℂ := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_rootSet.mpr ⟨f0, ?_⟩
    have := aeval_algebraMap_apply ℂ x f
    rw [(mem_rootSet.mp hx).2, map_zero] at this
    exact this
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_image_of_injective _ Complex.ofReal_injective]
    exact (ncard_rootSet_le f ℂ).trans h) (rootSet_finite f ℂ)
  obtain ⟨x, -, hx⟩ := eq.symm.subset (mem_rootSet.mpr ⟨f0, hz⟩)
  exact ⟨x, hx⟩

/-! ### Degree 4 -/

/-- The symmetric group on three letters is solvable: the even permutations form a group of order 3. -/
theorem solvable_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s := Equiv.Perm.sign (α := Fin 3)
  have card : Nat.card s.ker = 3 := by
    change Nat.card (alternatingGroup (Fin 3)) = 3
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have : Group.IsNilpotent s.ker := (IsPGroup.of_card (card.trans (pow_one 3).symm)).isNilpotent
  exact Group.isSolvable_of_ker_le_range s.ker.subtype s fun g hg => ⟨⟨g, hg⟩, rfl⟩

/-- `grp.solvable.eg-derived-series-of-s4`: the symmetric group on four letters is solvable. The kernel of
the action on the three pairings has order 4. -/
theorem solvable_four : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := Resolvent.toThree
  have card : Nat.card s.ker = 2 ^ 2 := by
    rw [Resolvent.ker_eq, Resolvent.card_V]; norm_num
  have : Group.IsNilpotent s.ker := (IsPGroup.of_card card).isNilpotent
  have := solvable_three
  exact Group.isSolvable_of_ker_le_range s.ker.subtype s fun g hg => ⟨⟨g, hg⟩, rfl⟩

/-- The group of a polynomial of degree at most 4 is a subgroup of `S₄`, so the equation is solvable by
radicals. -/
theorem solvable_of_degree {f : ℚ[X]} (pos : 0 < f.degree) (h : f.natDegree ≤ 4) :
    SolvableByRadicals f := by
  classical
  rw [PrimeDegree.radicals_iff (L := f.SplittingField) pos]
  have card : Fintype.card (f.rootSet f.SplittingField) ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (ncard_rootSet_le f _).trans h
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le card
  have := solvable_four
  exact Group.isSolvable_of_isSolvable_injective
    (f := (Equiv.Perm.viaEmbeddingHom ι).comp (Shared.toPerm (PrimeDegree.roots f)))
    ((Equiv.Perm.viaEmbeddingHom_injective ι).comp (Shared.faithful (PrimeDegree.roots f)))

/-! ### Part (a) -/

/-- The first polynomial. -/
def a : ℚ[X] := X ^ 4 - 4 * X ^ 2 + 2

lemma a_natDegree : a.natDegree = 4 := by unfold a; compute_degree!
lemma a_ne : a ≠ 0 := by intro h; have := a_natDegree; rw [h] at this; simp at this

lemma a_value {A : Type*} [Field A] [Algebra ℚ A] (z : A) : aeval z a = z ^ 4 - 4 * z ^ 2 + 2 := by
  simp [a, map_ofNat]

lemma radicand_pos {s : ℝ} (hs : s = 1 ∨ s = -1) : 0 < 2 + s * √2 := by
  have h1 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg 2
  rcases hs with rfl | rfl <;> linarith

/-- Step 1. Solve the quadratic equation for `z²`. -/
theorem a_roots (z : ℂ) : aeval z a = 0 ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (z = ((√(2 + s * √2) : ℝ) : ℂ) ∨ z = ((-√(2 + s * √2) : ℝ) : ℂ)) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have sq {s : ℝ} (hs : s = 1 ∨ s = -1) :
      ((√(2 + s * √2) : ℝ) : ℂ) ^ 2 = 2 + s * ((√2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (radicand_pos hs).le]; push_cast; ring
  rw [a_value]
  constructor
  · intro h
    have : (z ^ 2 - 2 - ((√2 : ℝ) : ℂ)) * (z ^ 2 - 2 + ((√2 : ℝ) : ℂ)) = 0 := by
      linear_combination h - h2
    rcases mul_eq_zero.mp this with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [Complex.ofReal_neg]
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      rw [sq (Or.inl rfl)]; push_cast; linear_combination h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [Complex.ofReal_neg]
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      rw [sq (Or.inr rfl)]; push_cast; linear_combination h
  · rintro ⟨s, hs, hz⟩
    have hz2 : z ^ 2 = 2 + s * ((√2 : ℝ) : ℂ) := by
      rw [← sq hs]
      rcases hz with rfl | rfl
      · rfl
      · push_cast; ring
    have s2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    linear_combination (z ^ 2 - 2 + s * ((√2 : ℝ) : ℂ)) * hz2 + (s : ℂ) ^ 2 * h2 + 2 * s2

/-- Step 1. Two square roots of positive numbers, one after the other, reach each of the roots. -/
theorem a_chain {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ L k F, SquareRootChain ⊥ L k F ∧ √(2 + s * √2) ∈ L := by
  let F1 := adj ⊥ (√2)
  let F2 := adj F1 (√(2 + s * √2))
  have two (E : Subfield ℝ) : (2 : ℝ) ∈ E := ofNat_mem E 2
  have hs1 : s ∈ F1 := by
    rcases hs with rfl | rfl
    · exact one_mem _
    · exact neg_mem (one_mem _)
  refine ⟨F2, 2, fun i => if i = 0 then ⊥ else if i = 1 then F1 else F2, ⟨rfl, rfl, ?_⟩,
    mem_adj _ _⟩
  intro i hi
  interval_cases i
  · exact ⟨2, two _, by norm_num, rfl⟩
  · exact ⟨2 + s * √2, add_mem (two F1) (mul_mem hs1 (mem_adj _ _)), radicand_pos hs, rfl⟩

lemma chain_of_squares {L : Subfield ℝ} {k : ℕ} {F : ℕ → Subfield ℝ} (h : SquareRootChain ⊥ L k F) :
    RealChain ⊥ k F := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨d, hd, pos, eq⟩ := h.2.2 i hi
  exact ⟨√d, 2, by norm_num, by rwa [Real.sq_sqrt pos.le], eq⟩

/-! ### Part (b) -/

/-- The second polynomial, with whole coefficients. -/
def bZ : ℤ[X] := X ^ 4 - 4 * X ^ 2 + X + 1

/-- The second polynomial. -/
def b : ℚ[X] := X ^ 4 - 4 * X ^ 2 + X + 1

lemma b_natDegree : b.natDegree = 4 := by unfold b; compute_degree!

lemma b_value {A : Type*} [Field A] [Algebra ℚ A] (z : A) :
    aeval z b = z ^ 4 - 4 * z ^ 2 + z + 1 := by simp [b, map_ofNat]

/-- Step 2. Modulo 2 the polynomial is `x⁴ + x + 1`, which is irreducible. -/
theorem b_irreducible : Irreducible b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := N3Equation.SharedE.irreducibleQ (f := bZ) (by unfold bZ; monicity!) 2 (by
    have e : N3Equation.SharedE.modulo bZ 2 = X ^ 4 + X + 1 := by
      have four : (4 : (ZMod 2)[X]) = 0 := by
        have h : (4 : ZMod 2) = 0 := rfl
        rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 4, h, C_0]
      simp [N3Equation.SharedE.modulo, bZ, four]
    rw [e]; exact N3Equation.Patterns.r_irreducible2)
  have e : N3Equation.SharedE.overQ bZ = b := by simp [N3Equation.SharedE.overQ, bZ, b]
  exact e ▸ h

/-- The four changes of sign show four real roots. -/
theorem b_real : AllReal b := by
  refine allReal_of_card b_irreducible.ne_zero ?_
  let F := fun x : ℝ => x ^ 4 - 4 * x ^ 2 + x + 1
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨r, hr, er⟩ := intermediate_value_Ioo' (by norm_num : (-3 : ℝ) ≤ -2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F (-2)) (F (-3)) by norm_num [F])
  obtain ⟨s, hs, es⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F (-1)) (F 0) by norm_num [F])
  obtain ⟨t, ht, et⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F 1) (F 0) by norm_num [F])
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F 1) (F 2) by norm_num [F])
  have rs : r < s := by linarith [hr.2, hs.1]
  have st : s < t := hs.2.trans ht.1
  have tu : t < u := ht.2.trans hu.1
  have sub : (({r, s, t, u} : Finset ℝ) : Set ℝ) ⊆ b.rootSet ℝ := by
    intro x hx
    refine mem_rootSet.mpr ⟨b_irreducible.ne_zero, (b_value x).trans ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have card : ({r, s, t, u} : Finset ℝ).card = 4 := by
    simp [rs.ne, st.ne, tu.ne, (rs.trans st).ne, (st.trans tu).ne, (rs.trans (st.trans tu)).ne]
  rw [b_natDegree, ← card, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard sub (rootSet_finite b ℝ)

/-- The resolvent. -/
def r3 : ℚ[X] := X ^ 3 + 4 * X ^ 2 - 4 * X - 17

lemma r3_natDegree : r3.natDegree = 3 := by unfold r3; compute_degree!

/-- Step 2. The values at `1, -1, 17, -17` are not 0, so there is no rational root. -/
theorem r3_irreducible : Irreducible r3 := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [r3_natDegree]; decide)
  intro x hx
  let g : ℤ[X] := X ^ 3 + 4 * X ^ 2 - 4 * X - 17
  have hx' : x ^ 3 + 4 * x ^ 2 - 4 * x - 17 = 0 := by simpa [IsRoot, r3] using hx
  obtain ⟨z, rfl, hz⟩ := exists_integer_of_is_root_of_monic (p := g) (by unfold g; monicity!)
    (show aeval x g = 0 by simpa [g, map_ofNat] using hx')
  have e : z ^ 3 + 4 * z ^ 2 - 4 * z - 17 = 0 := by
    have : (z : ℚ) ^ 3 + 4 * z ^ 2 - 4 * z - 17 = 0 := by simpa using hx'
    exact_mod_cast this
  have dv : z ∣ 17 := ⟨z ^ 2 + 4 * z - 4, by linear_combination -e⟩
  have abs : z.natAbs ∣ 17 := by simpa using Int.natAbs_dvd_natAbs.mpr dv
  rcases (Nat.dvd_prime (by norm_num)).mp abs with h | h <;>
    rcases Int.natAbs_eq z with h' | h' <;> rw [h] at h' <;> subst h' <;> norm_num at e

/-- Step 2. The splitting field contains a root of the resolvent, so 3 divides its degree. -/
theorem three_dvd (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L b] : 3 ∣ finrank ℚ L := by
  have sep := b_irreducible.separable
  obtain ⟨α, hα⟩ := Shared.numbering (L := L) b sep b_natDegree
  have h := (Resolvent.resolvent 0 (-4) 1 1 b (by simp [b, map_ofNat]; ring) b_irreducible sep α hα).1
  have root : aeval (Resolvent.beta α 0) r3 = 0 := by
    have h' := congrArg (eval (Resolvent.beta α 0)) h
    rw [eval_map_algebraMap, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp)] at h'
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_neg, map_one, map_zero,
      map_ofNat] at h'
    simp only [r3, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination h'
  have mon : r3.Monic := by unfold r3; monicity!
  have : finrank ℚ ℚ⟮Resolvent.beta α 0⟯ = 3 := by
    rw [adjoin.finrank ⟨r3, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic r3_irreducible root mon,
      r3_natDegree]
  exact this ▸ ⟨_, (finrank_mul_finrank ℚ ℚ⟮Resolvent.beta α 0⟯ L).symm⟩

/-- Step 2. No root can be written with real radicals. -/
theorem b_not : ¬ SomeRootReal b := by
  intro h
  obtain ⟨⟨n, hn⟩, -⟩ := rational b b_irreducible b_real h
  have : IsSplittingField ℚ (adjoin ℚ (b.rootSet ℝ)) b :=
    adjoin_rootSet_isSplittingField (splits_real b_real)
  have dv := three_dvd (adjoin ℚ (b.rootSet ℝ))
  rw [hn] at dv
  exact absurd (Nat.prime_three.dvd_of_dvd_pow dv) (by decide)

/-! ### Part (c) -/

open N3Adjoin (FullPrice.f)

/-- The third polynomial. -/
abbrev c : ℚ[X] := FullPrice.f

/-- The numbers `ζ ^ k + ζ ^ (-k)`. -/
theorem cosine (k : ℕ) : ((2 * Real.cos (2 * Real.pi * k / 11) : ℝ) : ℂ) =
    Complex.exp (2 * Real.pi * Complex.I / 11) ^ k +
      (Complex.exp (2 * Real.pi * Complex.I / 11) ^ k)⁻¹ := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]
  push_cast [Complex.cos]
  ring_nf

theorem c_real : AllReal c := by
  refine allReal_of_card N3Adjoin.FullPrice.f_monic.ne_zero ?_
  have root := N3Adjoin.FullPrice.cosine_root 1 (by norm_num) (by norm_num)
  rw [(N3Adjoin.FullPrice.all_roots root).2, N3Adjoin.FullPrice.f_natDegree]

/-- Step 3. The degree 5 is not a power of 2. -/
theorem c_not : ¬ SomeRootReal c := by
  intro h
  obtain ⟨-, n, hn⟩ := rational c N3Adjoin.FullPrice.f_irreducible c_real h
  rw [N3Adjoin.FullPrice.f_natDegree] at hn
  have : 5 ∣ 2 ^ n := ⟨1, by omega⟩
  exact absurd ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow this) (by decide)

/-- Step 3. One step with the radical `ζ`, where `ζ ^ 11 = 1`, gives a field with all roots. -/
theorem c_solvable : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 11 ∧
    Galois.Radicals.Tower (K := ℚ) ℚ⟮ζ⟯ ∧
    adjoin ℚ (c.rootSet (AlgebraicClosure ℚ)) ≤ ℚ⟮ζ⟯ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 11
  have h1 : ζ ^ 11 = 1 := hζ.pow_eq_one
  have h0 : ζ ≠ 0 := hζ.ne_zero (by decide)
  have ne : ζ ≠ 1 := hζ.ne_one (by decide)
  refine ⟨ζ, hζ, ?_, ?_⟩
  · have := Galois.Radicals.Tower.step (K := ℚ) .start ζ 11 (by decide) (by rw [h1]; exact one_mem _)
    rwa [bot_sup_eq] at this
  · have sum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 + ζ ^ 10 = 0 := by
      refine (mul_eq_zero.mp (?_ : (ζ - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr ne)
      linear_combination h1
    have root : aeval (ζ + ζ⁻¹) c = 0 := by
      rw [N3Adjoin.FullPrice.aeval_f]
      field_simp
      linear_combination sum
    have mem : ζ ∈ ℚ⟮ζ⟯ := mem_adjoin_simple_self ℚ ζ
    -- the other roots are `ζ ^ k + ζ ^ (-k)` for `k = 2, 4, 8, 16`
    have iter (k : ℕ) : N3Adjoin.FullPrice.φ^[k] (ζ + ζ⁻¹) = ζ ^ 2 ^ k + (ζ ^ 2 ^ k)⁻¹ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, N3Adjoin.FullPrice.φ, pow_succ 2 k, pow_mul]
        have : ζ ^ 2 ^ k ≠ 0 := pow_ne_zero _ h0
        field_simp
        ring
    rw [adjoin_le_iff, (N3Adjoin.FullPrice.all_roots root).1]
    rintro _ ⟨k, -, rfl⟩
    change N3Adjoin.FullPrice.φ^[k] (ζ + ζ⁻¹) ∈ ℚ⟮ζ⟯
    rw [iter]
    exact add_mem (pow_mem mem _) (inv_mem (pow_mem mem _))

/-- `x.fld.radical.three-equations.solution`. The complex roots of the three polynomials are real.
(a) The roots are `±√(2 ± √2)`, each lies at the end of a chain of square roots of positive numbers, and
the polynomial is solvable by radicals. (b) The polynomial is irreducible, no root can be written with
real radicals, and it is solvable by radicals. (c) The polynomial is the minimal polynomial of
`2 cos (2π/11)` with the five roots `2 cos (2πk/11) = ζ ^ k + ζ ^ (-k)`; no root can be written with real
radicals, and it is solvable by radicals. -/
theorem main :
    (AllReal (X ^ 4 - 4 * X ^ 2 + 2) ∧
      (X ^ 4 - 4 * X ^ 2 + 2 : ℚ[X]).rootSet ℝ =
        {√(2 + √2), -√(2 + √2), √(2 - √2), -√(2 - √2)} ∧
      (∀ x : ℝ, aeval x (X ^ 4 - 4 * X ^ 2 + 2 : ℚ[X]) = 0 →
        ∃ L k F, SquareRootChain ⊥ L k F ∧ x ∈ L) ∧
      SomeRootReal (X ^ 4 - 4 * X ^ 2 + 2) ∧ SolvableByRadicals (X ^ 4 - 4 * X ^ 2 + 2 : ℚ[X])) ∧
    (AllReal (X ^ 4 - 4 * X ^ 2 + X + 1) ∧ Irreducible (X ^ 4 - 4 * X ^ 2 + X + 1 : ℚ[X]) ∧
      ¬ SomeRootReal (X ^ 4 - 4 * X ^ 2 + X + 1) ∧
      SolvableByRadicals (X ^ 4 - 4 * X ^ 2 + X + 1 : ℚ[X])) ∧
    (AllReal (X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1) ∧
      minpoly ℚ (2 * Real.cos (2 * Real.pi / 11)) =
        X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 ∧
      (X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 : ℚ[X]).rootSet ℝ =
        (fun k : ℕ => 2 * Real.cos (2 * Real.pi * k / 11)) '' Set.Icc 1 5 ∧
      (∀ k : ℕ, ((2 * Real.cos (2 * Real.pi * k / 11) : ℝ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / 11) ^ k +
          (Complex.exp (2 * Real.pi * Complex.I / 11) ^ k)⁻¹) ∧
      ¬ SomeRootReal (X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1) ∧
      SolvableByRadicals (X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 : ℚ[X])) := by
  have up (x : ℝ) : aeval (x : ℂ) a = ((aeval x a : ℝ) : ℂ) := aeval_algebraMap_apply ℂ x a
  have aroots (x : ℝ) : aeval x a = 0 ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (x = √(2 + s * √2) ∨ x = -√(2 + s * √2)) := by
    rw [← Complex.ofReal_eq_zero, ← up, a_roots]
    simp only [Complex.ofReal_inj]
  have achain (x : ℝ) (hx : aeval x a = 0) : ∃ L k F, SquareRootChain ⊥ L k F ∧ x ∈ L := by
    obtain ⟨s, hs, h⟩ := (aroots x).mp hx
    obtain ⟨L, k, F, chain, mem⟩ := a_chain hs
    refine ⟨L, k, F, chain, ?_⟩
    rcases h with rfl | rfl
    · exact mem
    · exact neg_mem mem
  refine ⟨⟨?_, ?_, achain, ?_, ?_⟩, ⟨b_real, b_irreducible, b_not, ?_⟩,
    ⟨c_real, ?_, N3Adjoin.FullPrice.cosines, cosine, c_not, ?_⟩⟩
  · intro z hz
    obtain ⟨s, -, h | h⟩ := (a_roots z).mp hz
    · exact ⟨_, h.symm⟩
    · exact ⟨_, h.symm⟩
  · ext x
    refine (mem_rootSet.trans (and_iff_right a_ne)).trans ((aroots x).trans ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left,
      one_mul, neg_mul, ← sub_eq_add_neg, or_assoc]
  · have h := (aroots (√(2 + 1 * √2))).mpr ⟨1, Or.inl rfl, Or.inl rfl⟩
    obtain ⟨L, k, F, chain, mem⟩ := achain _ h
    exact ⟨k, F, chain_of_squares chain, _, by rw [chain.2.1]; exact mem, h⟩
  · exact solvable_of_degree (f := a) (natDegree_pos_iff_degree_pos.mp (by rw [a_natDegree]; norm_num))
      a_natDegree.le
  · exact solvable_of_degree (f := b) (natDegree_pos_iff_degree_pos.mp (by rw [b_natDegree]; norm_num))
      b_natDegree.le
  · have h := N3Adjoin.FullPrice.minpoly_eq
      (N3Adjoin.FullPrice.cosine_root 1 (by norm_num) (by norm_num))
    rw [Nat.cast_one, mul_one] at h
    exact h
  · obtain ⟨ζ, -, tower, le⟩ := c_solvable
    exact ⟨_, tower, le⟩

end

end Arche.Lessons.Next.N3Radicals.ThreeEquations
