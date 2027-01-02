import Arche.Lessons.Next.N3Layers.FalseBelow
import Mathlib.Tactic

/-!
# The layers of a sixth root

`K = 𝔽₃(t)` and `L = K(a)` with `a⁶ = t`.
-/

namespace Arche.Lessons.Next.N3Layers.SixthRoot

open Polynomial IntermediateField Module

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The field `𝔽₃(t)`. -/
abbrev Base : Type := RatFunc (ZMod 3)

/-- The variable. -/
noncomputable abbrev t : Base := RatFunc.X

instance : CharP Base 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) Base).injective 3

theorem three : (3 : Base) = 0 := CharP.cast_eq_zero Base 3

theorem two_ne : (2 : Base) ≠ 0 := fun h => one_ne_zero (α := Base) (by
  linear_combination three - h)

/-- `X⁶ - t` has degree 1 in `t`, so it is irreducible. -/
theorem irreducible : Irreducible (X ^ 6 - C t : Base[X]) := by
  let F : (ZMod 3)[X][X] := X ^ 6 - C X
  have hF : F.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hs : Bivariate.swap F = -(X - C (X ^ 6)) := by
    simp [F, Bivariate.swap_Y, Bivariate.swap_C, map_pow]
  have h : Irreducible (Bivariate.swap F) := by
    rw [hs]
    exact (Associated.neg_left (Associated.refl _)).irreducible_iff.mpr (irreducible_X_sub_C _)
  have := SharedRoots.irreducible_of_swap hF h
  simpa [F, RatFunc.algebraMap_X] using this

variable {L : Type*} [Field L] [Algebra Base L] {a : L}

theorem root (h : a ^ 6 = algebraMap Base L t) : aeval a (X ^ 6 - C t : Base[X]) = 0 := by
  simp [h]

theorem basics (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) :
    minpoly Base a = X ^ 6 - C t ∧ finrank Base L = 6 ∧ FiniteDimensional Base L := by
  have := SharedRoots.finrank_eq_of_root irreducible (monic_X_pow_sub_C _ (by norm_num)) (root h) gen
  rwa [natDegree_X_pow_sub_C] at this

theorem t_ne : t ≠ 0 := RatFunc.X_ne_zero

/-- Step 1. `a³` is separable of degree 2, `[L : S]` is a power of 3, and `a` is not separable. So
`S = K(a³)`. -/
theorem step1 (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) :
    separableClosure Base L = Base⟮a ^ 3⟯ ∧ finrank Base Base⟮a ^ 3⟯ = 2 := by
  obtain ⟨hmin, h6, _⟩ := basics h gen
  have hg : aeval (a ^ 3) (X ^ 2 - C t : Base[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, ← h]; ring
  obtain ⟨d, -⟩ := SharedRoots.degrees gen three_pos two_pos h6
    (monic_X_pow_sub_C t two_ne_zero) (natDegree_X_pow_sub_C _) hg
  have sep : IsSeparable Base (a ^ 3) :=
    (separable_X_pow_sub_C t (by exact_mod_cast two_ne) t_ne).of_dvd (minpoly.dvd _ _ hg)
  have nsep : ¬ IsSeparable Base a := by
    have d : derivative (X ^ 6 - C t : Base[X]) = 0 := by
      have three : (3 : Base[X]) = 0 := CharP.cast_eq_zero Base[X] 3
      simp only [derivative_sub, derivative_X_pow, derivative_C, Nat.cast_ofNat, map_ofNat, sub_zero]
      linear_combination 2 * X ^ (6 - 1) * three
    rw [IsSeparable, hmin, Polynomial.Separable, d, isCoprime_zero_right]
    exact irreducible.not_isUnit
  have le : Base⟮a ^ 3⟯ ≤ separableClosure Base L :=
    adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr sep)
  refine ⟨(eq_of_le_of_finrank_le le ?_).symm, d⟩
  rw [d]
  -- `[S : K] · 3^n = 6` with `n ≠ 0`.
  obtain ⟨n, hn⟩ := (TwoLayers.twoLayers.{0, _, 0} Base L 3).2.2.2
  have mul := finrank_mul_finrank Base (separableClosure Base L) L
  have ne : n ≠ 0 := by
    rintro rfl
    exact nsep (mem_separableClosure_iff.mp (finrank_eq_one_iff_eq_top.mp hn ▸ mem_top))
  have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right three_pos (by omega)
  rw [h6, hn] at mul
  nlinarith

/-- Step 1. There are two embeddings. -/
theorem embeddings (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) (Ω : Type*) [Field Ω]
    [Algebra Base Ω] (hΩ : ((X ^ 6 - C t : Base[X]).map (algebraMap Base Ω)).Splits) :
    Nat.card (L →ₐ[Base] Ω) = 2 := by
  obtain ⟨hmin, -, _⟩ := basics h gen
  obtain ⟨hS, d⟩ := step1 h gen
  rw [((TwoLayers.twoLayers Base L 3).2.2.1 Ω {a} gen fun x hx => by
    rw [Set.mem_singleton_iff.mp hx, hmin]; exact hΩ).2, hS, d]

/-- Step 2. `K(a²) ⊆ P` has degree 3. If `P` were larger, it would contain `a³`, but
`(a³)^(3^k) = a³ t^((3^k-1)/2)` is not in `K`. -/
theorem step2 (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) :
    perfectClosure Base L = Base⟮a ^ 2⟯ := by
  obtain ⟨hmin, h6, _⟩ := basics h gen
  have hg : aeval (a ^ 2) (X ^ 3 - C t : Base[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, ← h]; ring
  obtain ⟨-, d⟩ := SharedRoots.degrees gen two_pos three_pos h6
    (monic_X_pow_sub_C t three_ne_zero) (natDegree_X_pow_sub_C _) hg
  have le : Base⟮a ^ 2⟯ ≤ perfectClosure Base L := adjoin_simple_le_iff.mpr
    ((mem_perfectClosure_iff_pow_mem 3).mpr ⟨1, t, by rw [← h]; ring⟩)
  by_contra hne
  -- `[L : K(a²)] = 2` is prime, so a larger `P` is `L`.
  have top : perfectClosure Base L = ⊤ := by
    have lt : Base⟮a ^ 2⟯ < perfectClosure Base L := lt_of_le_of_ne le (Ne.symm hne)
    have m1 := finrank_mul_finrank Base Base⟮a ^ 2⟯ L
    have m2 := finrank_mul_finrank Base (perfectClosure Base L) L
    have pos : 0 < finrank (perfectClosure Base L) L := finrank_pos
    have big : finrank Base Base⟮a ^ 2⟯ < finrank Base (perfectClosure Base L) := by
      by_contra hle
      exact lt.ne (eq_of_le_of_finrank_le le (not_lt.mp hle))
    rw [h6, d] at m1
    rw [h6] at m2
    refine finrank_eq_one_iff_eq_top.mp ?_
    have : finrank Base Base⟮a ^ 2⟯ = 3 := by omega
    rw [this] at big
    nlinarith
  obtain ⟨k, y, hy⟩ := (mem_perfectClosure_iff_pow_mem 3).mp
    (top ▸ mem_top : a ^ 3 ∈ perfectClosure Base L)
  obtain ⟨m, hm⟩ : Odd (3 ^ k) := (by decide : Odd 3).pow
  have e : (a ^ 3) ^ 3 ^ k = a ^ 3 * algebraMap Base L (t ^ m) := by
    rw [hm, map_pow, ← h]; ring
  have ht : algebraMap Base L (t ^ m) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (pow_ne_zero m t_ne)
  have mem : a ^ 3 ∈ (⊥ : IntermediateField Base L) := mem_bot.mpr ⟨y / t ^ m, by
    rw [map_div₀, hy, e, mul_div_cancel_right₀ _ ht]⟩
  have one : finrank Base Base⟮a ^ 3⟯ = 1 :=
    finrank_eq_one_iff.mpr (adjoin_simple_eq_bot_iff.mpr mem)
  rw [(step1 h gen).2] at one
  omega

/-- Step 2. Over `P = K(a²)` the element `a` is a root of `X² - a²`, which has two different
roots. -/
theorem separable (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) :
    Algebra.IsSeparable Base⟮a ^ 2⟯ L := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact (_root_.map_ne_zero (algebraMap Base L)).mpr t_ne (by rw [← h]; simp)
  let c : Base⟮a ^ 2⟯ := AdjoinSimple.gen Base (a ^ 2)
  have hc : c ≠ 0 := fun e => pow_ne_zero 2 ha (congrArg Subtype.val e)
  have two : ((2 : ℕ) : Base⟮a ^ 2⟯) ≠ 0 := fun e => two_ne (by
    refine (map_eq_zero (algebraMap Base Base⟮a ^ 2⟯)).mp ?_
    rw [map_ofNat]; exact_mod_cast e)
  have rt : aeval a (X ^ 2 - C c) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self (a ^ 2)
  have sep : IsSeparable Base⟮a ^ 2⟯ a :=
    (separable_X_pow_sub_C c two hc).of_dvd (minpoly.dvd _ _ rt)
  refine (separableClosure.eq_top_iff Base⟮a ^ 2⟯ L).mp (eq_top_iff.mpr ?_)
  rw [← SharedRoots.adjoin_middle gen Base⟮a ^ 2⟯]
  exact adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr sep)

/-- Step 2. `a = a³ / a²`, so `S` and `P` generate `L`. -/
theorem generate (h : a ^ 6 = algebraMap Base L t) (gen : Base⟮a⟯ = ⊤) :
    Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯ = ⊤ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact (_root_.map_ne_zero (algebraMap Base L)).mpr t_ne (by rw [← h]; simp)
  have h3 : a ^ 3 ∈ Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯ :=
    (le_sup_left : Base⟮a ^ 3⟯ ≤ Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯) (mem_adjoin_simple_self Base (a ^ 3))
  have h2 : a ^ 2 ∈ Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯ :=
    (le_sup_right : Base⟮a ^ 2⟯ ≤ Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯) (mem_adjoin_simple_self Base (a ^ 2))
  have e : a ^ 3 / a ^ 2 = a := by field_simp
  have h1 : a ∈ Base⟮a ^ 3⟯ ⊔ Base⟮a ^ 2⟯ := by
    have := div_mem h3 h2
    rwa [e] at this
  rw [eq_top_iff, ← gen]
  exact adjoin_simple_le_iff.mpr h1

/-- `x.fld.layers.sixth-root.solution`. Here `S = separableClosure K L`, and `P = perfectClosure K L`
is the field of the elements with an iterated `p`-th power in `K`.
(a), (b) For `K = 𝔽₃(t)` and `L = K(a)` with `a⁶ = t`: `S = K(a³)`, there are two embeddings,
`P = K(a²)`, `L/P` is separable, and `S` and `P` generate `L`. Such an `L` exists.
(c) For `K = 𝔽₂(s, t)` and `L = K(a)` with `a⁴ + sa² + t = 0`: `S = K(a²)`, there are two
embeddings, `P = K`, `L/P` is not separable, and `S` and `P` generate only `S ≠ L`. -/
theorem sixthRoot :
    (∃ (L : Type) (_ : Field L) (_ : Algebra Base L) (a : L),
      a ^ 6 = algebraMap Base L t ∧ Base⟮a⟯ = ⊤) ∧
    (∀ (L : Type) [Field L] [Algebra Base L] (a : L), a ^ 6 = algebraMap Base L t → Base⟮a⟯ = ⊤ →
      (∀ x : L, x ∈ separableClosure Base L ↔ IsSeparable Base x) ∧
      (∀ x : L, x ∈ perfectClosure Base L ↔
        ∃ k : ℕ, x ^ 3 ^ k ∈ (⊥ : IntermediateField Base L)) ∧
      (separableClosure Base L = Base⟮a ^ 3⟯ ∧
        ∀ (Ω : Type) [Field Ω] [Algebra Base Ω],
          ((X ^ 6 - C t : Base[X]).map (algebraMap Base Ω)).Splits →
          Nat.card (L →ₐ[Base] Ω) = 2) ∧
      perfectClosure Base L = Base⟮a ^ 2⟯ ∧
      Algebra.IsSeparable (perfectClosure Base L) L ∧
      separableClosure Base L ⊔ perfectClosure Base L = ⊤) ∧
    ∀ (L : Type) [Field L] [Algebra FalseBelow.Base L] (a : L),
      a ^ 4 + algebraMap FalseBelow.Base L FalseBelow.s * a ^ 2 +
        algebraMap FalseBelow.Base L FalseBelow.t = 0 → FalseBelow.Base⟮a⟯ = ⊤ →
      (separableClosure FalseBelow.Base L = FalseBelow.Base⟮a ^ 2⟯ ∧
        ∀ (Ω : Type) [Field Ω] [Algebra FalseBelow.Base Ω],
          (FalseBelow.f.map (algebraMap FalseBelow.Base Ω)).Splits →
          Nat.card (L →ₐ[FalseBelow.Base] Ω) = 2) ∧
      perfectClosure FalseBelow.Base L = ⊥ ∧
      ¬ Algebra.IsSeparable (perfectClosure FalseBelow.Base L) L ∧
      separableClosure FalseBelow.Base L ⊔ perfectClosure FalseBelow.Base L =
        separableClosure FalseBelow.Base L ∧
      separableClosure FalseBelow.Base L ⊔ perfectClosure FalseBelow.Base L ≠ ⊤ := by
  refine ⟨?_, fun L _ _ a h gen => ?_, fun L _ _ a h gen => ?_⟩
  · obtain ⟨L, _, _, a, ha, gen⟩ := SharedRoots.exists_root irreducible
    exact ⟨L, _, _, a, by simpa [sub_eq_zero] using ha, gen⟩
  · have hP := step2 h gen
    refine ⟨fun _ => mem_separableClosure_iff, fun x => ?_,
      ⟨(step1 h gen).1, fun Ω _ _ => embeddings h gen Ω⟩, hP, hP ▸ separable h gen, ?_⟩
    · rw [mem_perfectClosure_iff_pow_mem 3]; rfl
    · rw [(step1 h gen).1, hP, generate h gen]
  · obtain ⟨-, -, -, hS, ne, hΩ, hP, hn⟩ := FalseBelow.layers.{0, 0} L a h gen
    have e : separableClosure FalseBelow.Base L ⊔ perfectClosure FalseBelow.Base L =
        separableClosure FalseBelow.Base L := by rw [hP, sup_bot_eq]
    exact ⟨⟨hS, hΩ⟩, hP, hn, e, fun top => ne (e.symm.trans top)⟩

end Arche.Lessons.Next.N3Layers.SixthRoot
