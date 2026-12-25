import Arche.Developments.AsManyAsDegree.Claim1
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
problem "Seven corners and seventeen".

The fields `ℚ(b)` and `ℚ(c)` are fields of real numbers, and `gen ℚ b` is `b` as an element of
`ℚ(b)`. `Subgroup.zpowers σ` is the group of the powers of `σ`. What the problem lets the reader
use about the minimal polynomial of `c` is proved here (`supposition`), not assumed.
-/

open Polynomial IntermediateField Module Arche.Lessons.First
open IntermediateField.AdjoinSimple (gen)
open Real (cos)
open Claim1 (double determined exists_aut pow_val)

/-- The `N`-th part of a turn. -/
noncomputable def turn (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- With `z = e^{iφ}`, `φ = k · 2π/N`, one has `2 cos φ · z = z² + 1`. -/
theorem two_cos_mul (N k : ℕ) :
    ((2 * cos (k * (2 * Real.pi / N)) : ℝ) : ℂ) * turn N ^ k = (turn N ^ k) ^ 2 + 1 := by
  have e : turn N ^ k = Complex.exp ((k * (2 * Real.pi / N) : ℂ) * Complex.I) := by
    rw [turn, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have h : Complex.exp (-(k * (2 * Real.pi / N) : ℂ) * Complex.I) *
      Complex.exp ((k * (2 * Real.pi / N) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [e]
  push_cast
  rw [Complex.two_cos]
  linear_combination h

/-- If a real number `a` generates a field of degree `n` and an automorphism has the order `n`, then
there are `n` automorphisms, and they are its powers. -/
theorem all_powers {a : ℝ} {n : ℕ} (hpos : 0 < n) (hn : finrank ℚ ℚ⟮a⟯ = n)
    {σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯} (hσ : orderOf σ = n) :
    Nat.card (ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯) = n ∧ ∀ ρ, ρ ∈ Subgroup.zpowers σ := by
  have : FiniteDimensional ℚ ℚ⟮a⟯ := FiniteDimensional.of_finrank_pos (by rw [hn]; exact hpos)
  obtain ⟨_, le⟩ := W7Symmetry.Torsor.card_aut_le ℚ ℚ⟮a⟯
  have hz : Nat.card (Subgroup.zpowers σ) = n := (Nat.card_zpowers σ).trans hσ
  have hc : Nat.card (ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯) = n :=
    le_antisymm (le.trans hn.le) (hz ▸ Subgroup.card_le_card_group _)
  refine ⟨hc, fun ρ => ?_⟩
  rw [Subgroup.eq_top_of_card_eq _ (hz.trans hc.symm)]
  trivial

/-! ### Seven corners -/

/-- `1` and `-1` are no roots, so there is no rational root. -/
theorem irreducible : Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) := by
  have hd : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).natDegree = 3 := by
    rw [show (2 : ℚ[X]) = C 2 from rfl]; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro x hx
  let g : ℤ[X] := X ^ 3 + X ^ 2 - C 2 * X - 1
  have h : aeval x g = 0 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one] at hx
    simp only [g, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
    norm_num
    linear_combination hx
  obtain ⟨z, rfl, hz⟩ := exists_integer_of_is_root_of_monic (p := g) (by unfold g; monicity!) h
  have d : z ∣ 1 := by simpa [g, coeff_add, coeff_sub, coeff_X_pow] using hz
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with rfl | rfl <;> norm_num [IsRoot] at hx

/-- `b = 2 cos (2π/7)` is a root: this is the sum of the seven roots of unity, which is 0. -/
theorem root7 {b : ℝ} (hb : b = 2 * cos (2 * Real.pi / 7)) : b ^ 3 + b ^ 2 - 2 * b - 1 = 0 := by
  have hz : IsPrimitiveRoot (turn 7) 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hs := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have h := two_cos_mul 7 1
  rw [show ((1 : ℕ) : ℝ) * (2 * Real.pi / (7 : ℕ)) = 2 * Real.pi / 7 by push_cast; ring, ← hb,
    pow_one] at h
  have h0 : turn 7 ^ 3 ≠ 0 := pow_ne_zero _ (hz.ne_zero (by norm_num))
  have key : ((b : ℂ) ^ 3 + b ^ 2 - 2 * b - 1) * turn 7 ^ 3 = 0 := by
    calc _ = ((b : ℂ) * turn 7) ^ 3 + (b * turn 7) ^ 2 * turn 7 - 2 * (b * turn 7) * turn 7 ^ 2
          - turn 7 ^ 3 := by ring
      _ = 0 := by rw [h]; linear_combination hs
  exact_mod_cast (mul_eq_zero.mp key).resolve_right h0

/-! ### Seventeen corners -/

/-- `2 cos (k · 2π/17)` is made from the powers `ζ^k` and `ζ^{16k} = ζ^{-k}`. -/
theorem split17 (k : ℕ) : ((2 * cos (k * (2 * Real.pi / 17)) : ℝ) : ℂ) =
    turn 17 ^ k + (turn 17 ^ k) ^ 16 := by
  have hz : IsPrimitiveRoot (turn 17) 17 := Complex.isPrimitiveRoot_exp 17 (by norm_num)
  have h0 : turn 17 ^ k ≠ 0 := pow_ne_zero _ (hz.ne_zero (by norm_num))
  have h1 : (turn 17 ^ k) ^ 17 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have h := two_cos_mul 17 k
  rw [show ((17 : ℕ) : ℝ) = 17 from Nat.cast_ofNat] at h
  apply mul_right_cancel₀ h0
  rw [h]
  linear_combination -h1

/-- The eight numbers `2 cos (k · 2π/17)`, `k = 1, …, 8`, are different. -/
theorem injective17 : Set.InjOn (fun k : ℕ => 2 * cos (k * (2 * Real.pi / 17)))
    (Finset.Icc 1 8 : Finset ℕ) := by
  have hπ := Real.pi_pos
  have mem (k : ℕ) (hk : k ∈ (Finset.Icc 1 8 : Finset ℕ)) :
      (k : ℝ) * (2 * Real.pi / 17) ∈ Set.Icc 0 Real.pi := by
    have h8 : (k : ℝ) ≤ 8 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact ⟨by positivity, by nlinarith⟩
  intro k hk l hl h
  have h1 := Real.injOn_cos (mem k hk) (mem l hl) (mul_left_cancel₀ two_ne_zero h)
  exact_mod_cast mul_right_cancel₀ (by positivity) h1

/-- What the problem lets the reader use: the minimal polynomial of `c = 2 cos (2π/17)` has degree 8
and exactly the roots `2 cos (k · 2π/17)` with `k = 1, …, 8`. -/
theorem supposition {c : ℝ} (hc : c = 2 * cos (2 * Real.pi / 17)) :
    IsIntegral ℚ c ∧ (minpoly ℚ c).natDegree = 8 ∧ ∀ x : ℝ, aeval x (minpoly ℚ c) = 0 ↔
      ∃ k : ℕ, k ∈ Finset.Icc 1 8 ∧ x = 2 * cos (k * (2 * Real.pi / 17)) := by
  have hz : IsPrimitiveRoot (turn 17) 17 := Complex.isPrimitiveRoot_exp 17 (by norm_num)
  have hs := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have hc1 : c = 2 * cos ((1 : ℕ) * (2 * Real.pi / 17)) := by rw [hc, Nat.cast_one, one_mul]
  -- a polynomial of degree 8 with the root `c`
  let q : ℚ[X] := X ^ 8 + X ^ 7 - C 7 * X ^ 6 - C 6 * X ^ 5 + C 15 * X ^ 4 + C 10 * X ^ 3
    - C 10 * X ^ 2 - C 4 * X + 1
  have qm : q.Monic := by unfold q; monicity!
  have qd : q.natDegree = 8 := by unfold q; compute_degree!
  have hq : aeval c q = 0 := by
    have h := two_cos_mul 17 1
    rw [show ((17 : ℕ) : ℝ) = 17 from Nat.cast_ofNat, ← hc1, pow_one] at h
    have h0 : turn 17 ^ 8 ≠ 0 := pow_ne_zero _ (hz.ne_zero (by norm_num))
    have key : ((c : ℂ) ^ 8 + c ^ 7 - 7 * c ^ 6 - 6 * c ^ 5 + 15 * c ^ 4 + 10 * c ^ 3 - 10 * c ^ 2
        - 4 * c + 1) * turn 17 ^ 8 = 0 := by
      generalize turn 17 = z at *
      calc _ = (c * z) ^ 8 + (c * z) ^ 7 * z - 7 * (c * z) ^ 6 * z ^ 2 - 6 * (c * z) ^ 5 * z ^ 3
            + 15 * (c * z) ^ 4 * z ^ 4 + 10 * (c * z) ^ 3 * z ^ 5 - 10 * (c * z) ^ 2 * z ^ 6
            - 4 * (c * z) * z ^ 7 + z ^ 8 := by ring
        _ = 0 := by rw [h]; linear_combination hs
    have h1 := (mul_eq_zero.mp key).resolve_right h0
    have h2 : c ^ 8 + c ^ 7 - 7 * c ^ 6 - 6 * c ^ 5 + 15 * c ^ 4 + 10 * c ^ 3 - 10 * c ^ 2
        - 4 * c + 1 = 0 := by exact_mod_cast h1
    simpa [q] using h2
  have hi : IsIntegral ℚ c := ⟨q, qm, hq⟩
  have le : (minpoly ℚ c).natDegree ≤ 8 := qd ▸ natDegree_le_natDegree (minpoly.min ℚ c qm hq)
  -- each of the eight numbers is a root, because `ζ` and `ζ^k` have the same minimal polynomial
  have root (k : ℕ) (hk : k ∈ Finset.Icc 1 8) :
      aeval (2 * cos (k * (2 * Real.pi / 17))) (minpoly ℚ c) = 0 := by
    have value (j : ℕ) : aeval (turn 17 ^ j) ((minpoly ℚ c).comp (X + X ^ 16)) =
        ((aeval (2 * cos (j * (2 * Real.pi / 17))) (minpoly ℚ c) : ℝ) : ℂ) := by
      rw [aeval_comp, map_add, map_pow, aeval_X, ← split17]
      exact aeval_algebraMap_apply ℂ (2 * cos (j * (2 * Real.pi / 17))) (minpoly ℚ c)
    have h1 : aeval (turn 17) ((minpoly ℚ c).comp (X + X ^ 16)) = 0 := by
      have := value 1
      rwa [pow_one, ← hc1, minpoly.aeval, Complex.ofReal_zero] at this
    have cop : k.Coprime 17 := by revert k; decide
    have h2 := (hz.pow_of_coprime k cop).isRoot_cyclotomic (by norm_num)
    rw [← map_cyclotomic 17 (algebraMap ℚ ℂ), IsRoot, eval_map_algebraMap,
      cyclotomic_eq_minpoly_rat hz (by norm_num)] at h2
    have h3 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ _ h1) h2
    rw [value] at h3
    exact_mod_cast h3
  -- more than eight roots are too many
  let S : Finset ℝ := (Finset.Icc 1 8).image fun k : ℕ => 2 * cos (k * (2 * Real.pi / 17))
  have hS : S.card = 8 := Finset.card_image_of_injOn injective17
  have hm : (minpoly ℚ c).map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have bound (T : Finset ℝ) (hT : ∀ x ∈ T, aeval x (minpoly ℚ c) = 0) :
      T.card ≤ (minpoly ℚ c).natDegree := by
    rw [← natDegree_map (algebraMap ℚ ℝ)]
    exact card_le_degree_of_subset_roots fun x hx =>
      (mem_roots hm).mpr ((eval_map_algebraMap _ _).trans (hT x hx))
  have rootS : ∀ x ∈ S, aeval x (minpoly ℚ c) = 0 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact root k hk
  refine ⟨hi, le_antisymm le (hS ▸ bound S rootS), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra hn
    have hxS : x ∉ S := fun h => by
      obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
      exact hn ⟨k, hk, e.symm⟩
    have := bound (insert x S) fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy
      exacts [hx, rootS y hy]
    rw [Finset.card_insert_of_notMem hxS, hS] at this
    omega
  · rintro ⟨k, hk, rfl⟩
    exact root k hk

/-- The claim `m5`. -/
theorem certificate :
    -- seven corners
    (∀ b : ℝ, b = 2 * cos (2 * Real.pi / 7) →
      b ^ 3 + b ^ 2 - 2 * b - 1 = 0 ∧ Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) ∧
      finrank ℚ ℚ⟮b⟯ = 3 ∧ Nat.card (ℚ⟮b⟯ ≃ₐ[ℚ] ℚ⟮b⟯) = 3 ∧
      -- the automorphism with `b ↦ b² - 2` generates the group
      ∃ σ : ℚ⟮b⟯ ≃ₐ[ℚ] ℚ⟮b⟯, σ (gen ℚ b) = gen ℚ b ^ 2 - 2 ∧
        ∀ ρ, ρ ∈ Subgroup.zpowers σ) ∧
    -- seventeen corners
    (∀ c : ℝ, c = 2 * cos (2 * Real.pi / 17) →
      -- what the problem allows to use is true
      (minpoly ℚ c).natDegree = 8 ∧
      (∀ x : ℝ, aeval x (minpoly ℚ c) = 0 ↔
        ∃ k : ℕ, k ∈ Finset.Icc 1 8 ∧ x = 2 * cos (k * (2 * Real.pi / 17))) ∧
      finrank ℚ ℚ⟮c⟯ = 8 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 8 ∧
      -- the powers of the automorphism with `c ↦ c² - 2` are four automorphisms
      (∃ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ (gen ℚ c) = gen ℚ c ^ 2 - 2 ∧
        Nat.card (Subgroup.zpowers σ) = 4) ∧
      -- the powers of the automorphism with `c ↦ c³ - 3c` are all eight
      ∃ τ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, τ (gen ℚ c) = gen ℚ c ^ 3 - 3 * gen ℚ c ∧
        ∀ ρ, ρ ∈ Subgroup.zpowers τ) := by
  have hπ := Real.pi_pos
  constructor
  · intro b hb
    have hr := root7 hb
    have mon : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).Monic := by
      rw [show (2 : ℚ[X]) = C 2 from rfl]; monicity!
    have val (x : ℚ⟮b⟯) : aeval x (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) =
        x ^ 3 + x ^ 2 - 2 * x - 1 := by
      have two : aeval x (2 : ℚ[X]) = 2 := map_ofNat _ 2
      simp [two]
    have hroot : aeval b (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
      have two : aeval b (2 : ℚ[X]) = 2 := map_ofNat _ 2
      simpa [two] using hr
    have hi : IsIntegral ℚ b := ⟨_, mon, hroot⟩
    have hm := minpoly.eq_of_irreducible_of_monic irreducible hroot mon
    have deg : finrank ℚ ℚ⟮b⟯ = 3 := by
      rw [adjoin.finrank hi, ← hm, show (2 : ℚ[X]) = C 2 from rfl]
      compute_degree!
    have hg : gen ℚ b ^ 3 + gen ℚ b ^ 2 - 2 * gen ℚ b - 1 = 0 := Subtype.ext hr
    obtain ⟨σ, hσ⟩ := exists_aut hi (y := gen ℚ b ^ 2 - 2) (by
      rw [← hm, val]
      linear_combination (gen ℚ b ^ 3 - gen ℚ b ^ 2 - 2 * gen ℚ b + 1) * hg)
    have hv : (σ (gen ℚ b) : ℝ) = 2 * cos ((2 : ℕ) * (2 * Real.pi / 7)) := by
      rw [hσ]
      change b ^ 2 - 2 = _
      rw [hb, double]
      norm_num
    have ord : orderOf σ = 3 := by
      have := Fact.mk Nat.prime_three
      refine orderOf_eq_prime (determined (Subtype.ext ?_)) ?_
      · rw [pow_val σ (g := gen ℚ b) hb hv]
        change _ = b
        rw [hb, ← Real.cos_add_two_pi (2 * Real.pi / 7)]
        congr 2
        push_cast
        ring
      · rintro rfl
        have h : b = 2 * cos ((2 : ℕ) * (2 * Real.pi / 7)) := hv
        have lt : cos ((2 : ℕ) * (2 * Real.pi / 7)) < cos (2 * Real.pi / 7) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by push_cast; linarith)
            (by push_cast; linarith)
        linarith
    obtain ⟨card, all⟩ := all_powers (by norm_num) deg ord
    exact ⟨hr, irreducible, deg, card, σ, hσ, all⟩
  · intro c hc
    obtain ⟨hi, hd, hroots⟩ := supposition hc
    have deg : finrank ℚ ℚ⟮c⟯ = 8 := (adjoin.finrank hi).trans hd
    -- an element of `ℚ(c)` that is one of the eight numbers is the image of `c`
    have ex (y : ℚ⟮c⟯) (k : ℕ) (hk : k ∈ Finset.Icc 1 8)
        (hy : (y : ℝ) = 2 * cos (k * (2 * Real.pi / 17))) :
        ∃ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ (gen ℚ c) = y := by
      refine exists_aut hi (Subtype.ext ?_)
      exact (aeval_algebraMap_apply ℝ y (minpoly ℚ c)).symm.trans ((hroots _).mpr ⟨k, hk, hy⟩)
    have v2 : ((gen ℚ c ^ 2 - 2 : ℚ⟮c⟯) : ℝ) = 2 * cos ((2 : ℕ) * (2 * Real.pi / 17)) := by
      change c ^ 2 - 2 = _
      rw [hc, double]
      norm_num
    have v3 : ((gen ℚ c ^ 3 - 3 * gen ℚ c : ℚ⟮c⟯) : ℝ) =
        2 * cos ((3 : ℕ) * (2 * Real.pi / 17)) := by
      change c ^ 3 - 3 * c = _
      rw [hc, Nat.cast_ofNat, Real.cos_three_mul]
      ring
    -- `2 cos 4θ` is not `2 cos θ`
    have ne : 2 * cos ((4 : ℕ) * (2 * Real.pi / 17)) ≠ c := by
      rw [hc]
      have lt : cos ((4 : ℕ) * (2 * Real.pi / 17)) < cos (2 * Real.pi / 17) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by push_cast; linarith)
          (by push_cast; linarith)
      linarith
    obtain ⟨σ, hσ⟩ := ex _ 2 (by decide) v2
    obtain ⟨τ, hτ⟩ := ex _ 3 (by decide) v3
    have pσ := pow_val σ (g := gen ℚ c) hc ((congrArg Subtype.val hσ).trans v2)
    have pτ := pow_val τ (g := gen ℚ c) hc ((congrArg Subtype.val hτ).trans v3)
    have two := Fact.mk Nat.prime_two
    have oσ : orderOf σ = 2 ^ (1 + 1) := by
      refine orderOf_eq_prime_pow (fun h => ne ?_) (determined (Subtype.ext ?_))
      · have := pσ (2 ^ 1)
        rw [h] at this
        exact this.symm
      · rw [pσ]
        change _ = c
        rw [hc, ← Real.cos_two_pi_sub (2 * Real.pi / 17)]
        congr 2
        push_cast
        ring
    have oτ : orderOf τ = 2 ^ (2 + 1) := by
      refine orderOf_eq_prime_pow (fun h => ne ?_) (determined (Subtype.ext ?_))
      · -- `81 = 5 · 17 - 4`
        have := pτ (2 ^ 2)
        rw [h] at this
        change c = _ at this
        rw [this, ← Real.cos_nat_mul_two_pi_sub ((4 : ℕ) * (2 * Real.pi / 17)) 5]
        congr 2
        push_cast
        ring
      · -- `6561 = 386 · 17 - 1`
        rw [pτ]
        change _ = c
        rw [hc, ← Real.cos_nat_mul_two_pi_sub (2 * Real.pi / 17) 386]
        congr 2
        push_cast
        ring
    obtain ⟨card, all⟩ := all_powers (by norm_num) deg oτ
    exact ⟨hd, hroots, deg, card, ⟨σ, hσ, (Nat.card_zpowers σ).trans oσ⟩, τ, hτ, all⟩

end Arche.Developments.AsManyAsDegree.Claim5
