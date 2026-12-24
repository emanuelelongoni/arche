import Arche.Lessons.First.W7Extensions.SamePolynomial
import Arche.Lessons.First.W7Extensions.Quadratic
import Arche.Lessons.First.W7Extensions.ProductBasis

/-!
# An embedding is chosen by choosing a root

Certifies `fld.embeddings.one-root.proof`. The map `f(a) ↦ f^σ(b)` is written out; Mathlib's
theorems on homomorphisms from `K(a)` or `K[X]/(m)` are not used.
-/

namespace Arche.Lessons.First.W7Embeddings.OneRoot

open Polynomial IntermediateField W7Extensions.OneElement W7Extensions.MinimalPolynomial

variable {K E Ω : Type*} [Field K] [Field E] [Field Ω] [Algebra K E]

/-- The embeddings of `K(a)` into `Ω` that extend `σ`. -/
abbrev Ext (σ : K →+* Ω) (a : E) : Type _ :=
  {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c}

/-- The generator `a` as an element of `K(a)`. -/
abbrev gen (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (a : E) : K⟮a⟯ :=
  ⟨a, mem_adjoin_simple_self K a⟩

/-- The value `f(a)` as an element of `K(a)`. -/
noncomputable abbrev val (a : E) (f : K[X]) : K⟮a⟯ := ⟨aeval a f, eval_mem a f⟩

theorem val_eq (a : E) (f : K[X]) : val a f = f.eval₂ (algebraMap K K⟮a⟯) (gen K a) := by
  apply Subtype.ext
  change aeval a f = K⟮a⟯.val.toRingHom _
  rw [hom_eval₂]
  rfl

/-- Step 1, the formula `τ(f(a)) = f^σ(τ(a))`. -/
theorem formula {σ : K →+* Ω} {a : E} (τ : Ext σ a) (f : K[X]) :
    τ.1 (val a f) = (f.map σ).eval (τ.1 (gen K a)) := by
  rw [val_eq, hom_eval₂, eval_map]
  congr 1
  exact RingHom.ext τ.2

/-- Step 1. The image of the generator is a root. -/
theorem image_root {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) (τ : Ext σ a) :
    ((minpoly K a).map σ).eval (τ.1 (gen K a)) = 0 := by
  rw [← formula]
  have : val a (minpoly K a) = 0 := Subtype.ext (root (generates_minpoly ha))
  rw [this, map_zero]

/-- Every element of `K(a)` is `f(a)` for some `f`. -/
theorem exists_val {a : E} (ha : IsAlgebraic K a) (y : K⟮a⟯) : ∃ f : K[X], val a f = y := by
  have h : (y : E) ∈ ring K a := by rw [ring_eq_field (generates_minpoly ha)]; exact y.2
  obtain ⟨f, hf⟩ := h
  exact ⟨f, Subtype.ext hf⟩

/-- Step 2. The image of the generator determines the embedding. -/
theorem determined {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) {τ τ' : Ext σ a}
    (h : τ.1 (gen K a) = τ'.1 (gen K a)) : τ = τ' := by
  refine Subtype.ext (RingHom.ext fun y => ?_)
  obtain ⟨f, rfl⟩ := exists_val ha y
  rw [formula, h, formula]

section Step3

variable {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) {b : Ω}
  (hb : ((minpoly K a).map σ).eval b = 0)
include ha hb

/-- Step 3. The value `f^σ(b)` depends only on `f(a)`. -/
theorem well_defined {f g : K[X]} (h : val a f = val a g) :
    (f.map σ).eval b = (g.map σ).eval b := by
  have h0 : aeval a (f - g) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  obtain ⟨q, hq⟩ := ((generates_minpoly ha).2 _).1 h0
  rw [← sub_eq_zero, ← eval_sub, ← Polynomial.map_sub, hq, Polynomial.map_mul, eval_mul, hb,
    zero_mul]

omit hb in
/-- The rule `f(a) ↦ f^σ(b)`, with a chosen `f` for each element. -/
noncomputable def rule (σ : K →+* Ω) (b : Ω) (y : K⟮a⟯) : Ω :=
  ((exists_val ha y).choose.map σ).eval b

theorem rule_val (f : K[X]) : rule ha σ b (val a f) = (f.map σ).eval b :=
  well_defined ha hb (exists_val ha (val a f)).choose_spec

/-- Step 3. The rule respects sums, products and `1`. -/
noncomputable def hom : K⟮a⟯ →+* Ω where
  toFun := rule ha σ b
  map_one' := by
    have : (1 : K⟮a⟯) = val a 1 := Subtype.ext (by simp)
    rw [this, rule_val ha hb]; simp
  map_zero' := by
    have : (0 : K⟮a⟯) = val a 0 := Subtype.ext (by simp)
    rw [this, rule_val ha hb]; simp
  map_add' y z := by
    obtain ⟨f, rfl⟩ := exists_val ha y
    obtain ⟨g, rfl⟩ := exists_val ha z
    have : val a f + val a g = val a (f + g) := Subtype.ext (by simp)
    rw [this, rule_val ha hb, rule_val ha hb, rule_val ha hb, Polynomial.map_add, eval_add]
  map_mul' y z := by
    obtain ⟨f, rfl⟩ := exists_val ha y
    obtain ⟨g, rfl⟩ := exists_val ha z
    have : val a f * val a g = val a (f * g) := Subtype.ext (by simp)
    rw [this, rule_val ha hb, rule_val ha hb, rule_val ha hb, Polynomial.map_mul, eval_mul]

/-- Step 3. Every root occurs. -/
theorem occurs : ∃ τ : Ext σ a, τ.1 (gen K a) = b := by
  refine ⟨⟨hom ha hb, fun c => ?_⟩, ?_⟩
  · have : algebraMap K K⟮a⟯ c = val a (C c) := Subtype.ext (by simp)
    rw [this]
    exact (rule_val ha hb _).trans (by simp)
  · have : gen K a = val a X := Subtype.ext (by simp)
    rw [this]
    exact (rule_val ha hb _).trans (by simp)

end Step3

/-- The map `τ ↦ τ(a)` from the embeddings to the roots. -/
def toRoot {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) (τ : Ext σ a) :
    {b : Ω // ((minpoly K a).map σ).eval b = 0} := ⟨τ.1 (gen K a), image_root ha τ⟩

theorem toRoot_bijective {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) :
    Function.Bijective (toRoot (σ := σ) ha) :=
  ⟨fun _ _ h => determined ha (congrArg Subtype.val h), fun b => by
    obtain ⟨τ, hτ⟩ := occurs ha b.2
    exact ⟨τ, Subtype.ext hτ⟩⟩

/-- A polynomial of degree `n` has at most `n` roots. -/
theorem count {σ : K →+* Ω} {a : E} (ha : IsAlgebraic K a) :
    Finite (Ext σ a) ∧ Nat.card (Ext σ a) ≤ Module.finrank K K⟮a⟯ := by
  classical
  have h0 : (minpoly K a).map σ ≠ 0 := ((generates_minpoly ha).1.map σ).ne_zero
  have key : {b : Ω | ((minpoly K a).map σ).eval b = 0} =
      ((minpoly K a).map σ).roots.toFinset := by
    ext b
    simp [mem_roots h0, IsRoot]
  have fin : Finite {b : Ω // ((minpoly K a).map σ).eval b = 0} :=
    Set.Finite.to_subtype (s := {b : Ω | ((minpoly K a).map σ).eval b = 0})
      (key ▸ Finset.finite_toSet _)
  refine ⟨Finite.of_injective _ (toRoot_bijective ha).1, ?_⟩
  rw [Nat.card_eq_of_bijective _ (toRoot_bijective ha), finrank_eq ha,
    ← natDegree_map (p := minpoly K a) σ]
  change Nat.card ({b : Ω | ((minpoly K a).map σ).eval b = 0} : Set Ω) ≤ _
  rw [key, Nat.card_eq_card_toFinset, Finset.toFinset_coe]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

/-- The statement for an extension `E` that is generated by `a`, for later use. -/
theorem generated (σ : K →+* Ω) {a : E} (ha : IsAlgebraic K a) (top : K⟮a⟯ = ⊤) {b : Ω}
    (hb : ((minpoly K a).map σ).eval b = 0) :
    ∃! τ : E →+* Ω, (∀ c, τ (algebraMap K E c) = σ c) ∧ τ a = b := by
  obtain ⟨τ, hτ⟩ := occurs ha hb
  have mem (y : E) : y ∈ K⟮a⟯ := top ▸ mem_top
  let i : E →+* K⟮a⟯ := (RingHom.id E).codRestrict K⟮a⟯ mem
  refine ⟨τ.1.comp i, ⟨τ.2, hτ⟩, fun ρ hρ => ?_⟩
  have : (⟨ρ.comp K⟮a⟯.val.toRingHom, hρ.1⟩ : Ext σ a) = τ := determined ha (hρ.2.trans hτ.symm)
  rw [← this]
  rfl

/-! ### Square roots and cube roots, for later use -/

/-- A square root of a non-square `d` has degree 2 and the minimal polynomial `X² - d`. -/
theorem square {d : K} (hd : ¬ IsSquare d) {s : E} (hs : s ^ 2 = algebraMap K E d) :
    IsAlgebraic K s ∧ minpoly K s = X ^ 2 - C d ∧ Module.finrank K K⟮s⟯ = 2 := by
  obtain ⟨B, -⟩ := W7Extensions.Quadratic.step2 hd hs
  have two : Module.finrank K K⟮s⟯ = 2 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hm : (X ^ 2 - C d : K[X]).Monic := monic_X_pow_sub_C d two_ne_zero
  have h0 : aeval s (X ^ 2 - C d : K[X]) = 0 := by simp [hs]
  have ha : IsAlgebraic K s := ⟨_, hm.ne_zero, h0⟩
  exact ⟨ha, (eq_of_degree hm h0 (generates_minpoly ha)
    (by rw [two, natDegree_X_pow_sub_C])).symm, two⟩

open W7Extensions in
/-- An element with the cube 2 has degree 3 and the minimal polynomial `X³ - 2` over `ℚ`. -/
theorem cubic {E : Type*} [Field E] [Algebra ℚ E] {b : E} (hb : b ^ 3 = 2) :
    IsAlgebraic ℚ b ∧ minpoly ℚ b = X ^ 3 - C 2 ∧ Module.finrank ℚ ℚ⟮b⟯ = 3 := by
  have h0 : aeval b (X ^ 3 - C 2 : ℚ[X]) = 0 := by simp [hb]
  have ha : IsAlgebraic ℚ b := ⟨_, SamePolynomial.monic.ne_zero, h0⟩
  have hm := eq_of_irreducible SamePolynomial.monic h0 (generates_minpoly ha) SamePolynomial.irred
  exact ⟨ha, hm.symm, by rw [finrank_eq ha, ← hm, natDegree_X_pow_sub_C]⟩

/-! ### The example `∛2` -/

open W7Extensions in
/-- The embeddings of `ℚ(∛2)` correspond to the elements with the cube 2. -/
theorem cube (Ω : Type*) [Field Ω] [CharZero Ω] :
    Nat.card (ℚ⟮SamePolynomial.a⟯ →+* Ω) = Nat.card {b : Ω // b ^ 3 = 2} := by
  have ha : IsAlgebraic ℚ SamePolynomial.a :=
    ⟨_, SamePolynomial.monic.ne_zero, by simp [SamePolynomial.a_cube]⟩
  let e : (ℚ⟮SamePolynomial.a⟯ →+* Ω) ≃ Ext (algebraMap ℚ Ω) SamePolynomial.a :=
    (Equiv.subtypeUnivEquiv fun τ c => by simp).symm
  rw [Nat.card_congr e, Nat.card_eq_of_bijective _ (toRoot_bijective ha),
    ← SamePolynomial.minpoly_eq SamePolynomial.a_cube]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp [sub_eq_zero])

open W7Extensions in
theorem cube_complex : Nat.card {b : ℂ // b ^ 3 = 2} = 3 := by
  classical
  have h := SamePolynomial.ω_primitive.card_nthRoots 2
  rw [ite_eq_left ⟨_, SamePolynomial.a_cube⟩] at h
  have hn := SamePolynomial.ω_primitive.nthRoots_nodup (a := (2 : ℂ)) two_ne_zero
  have key : {b : ℂ | b ^ 3 = 2} = (nthRoots 3 (2 : ℂ)).toFinset := by
    ext b
    simp [mem_nthRoots]
  change Nat.card ({b : ℂ | b ^ 3 = 2} : Set ℂ) = 3
  rw [key, Nat.card_eq_card_toFinset, Finset.toFinset_coe, Multiset.toFinset_card_of_nodup hn, h]

theorem cube_real : Nat.card {b : ℝ // b ^ 3 = 2} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨(2 : ℝ) ^ (1 / 3 : ℝ), ?_⟩⟩⟩
  · exact (show Odd 3 by decide).strictMono_pow.injective (x.2.trans y.2.symm)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

open W7Extensions in
/-- An element with the cube 2 has degree 3, and 3 does not divide 2. -/
theorem cube_quadratic : IsEmpty {b : ℚ⟮√(2 : ℝ)⟯ // b ^ 3 = 2} := by
  refine ⟨fun ⟨b, hb⟩ => ?_⟩
  have two : Module.finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 :=
    (square (K := ℚ) (d := 2) (by norm_num) (by rw [Real.sq_sqrt (by norm_num), map_ofNat])).2.2
  have hd := (cubic hb).2.2
  have : FiniteDimensional ℚ ℚ⟮√(2 : ℝ)⟯ := Module.finite_of_finrank_pos (by omega)
  have ht := (ProductBasis.product_basis (K := ℚ) (M := ℚ⟮b⟯) (L := ℚ⟮√(2 : ℝ)⟯)).2.2 inferInstance
  rw [two, hd] at ht
  omega

open W7Extensions in
/-- `fld.embeddings.one-root.proof`. The bijection `τ ↦ τ(a)`, the bound for the number of the
embeddings, and the example of the cube root of 2. -/
theorem one_root :
    (∀ {K E Ω : Type*} [Field K] [Field E] [Field Ω] [Algebra K E] (σ : K →+* Ω) (a : E)
      (_ : IsAlgebraic K a),
      (∃ Φ : {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c} →
          {b : Ω // ((minpoly K a).map σ).eval b = 0},
        (∀ τ, (Φ τ : Ω) = τ.1 ⟨a, mem_adjoin_simple_self K a⟩) ∧ Function.Bijective Φ) ∧
      Finite {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c} ∧
      Nat.card {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c}
        ≤ Module.finrank K K⟮a⟯ ∧
      ((∀ b, ((minpoly K a).map σ).eval b ≠ 0) →
        Nat.card {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c} = 0)) ∧
    (SamePolynomial.a ^ 3 = 2 ∧ Nat.card (ℚ⟮SamePolynomial.a⟯ →+* ℂ) = 3 ∧
      Nat.card (ℚ⟮SamePolynomial.a⟯ →+* ℝ) = 1 ∧
      Nat.card (ℚ⟮SamePolynomial.a⟯ →+* ℚ⟮√(2 : ℝ)⟯) = 0) := by
  refine ⟨fun {K E Ω} _ _ _ _ σ a ha => ⟨⟨toRoot ha, fun _ => rfl, toRoot_bijective ha⟩,
    (count ha).1, (count ha).2, fun h => ?_⟩, SamePolynomial.a_cube, ?_, ?_, ?_⟩
  · have : IsEmpty (Ext σ a) := ⟨fun τ => h _ (image_root ha τ)⟩
    exact Nat.card_of_isEmpty
  · rw [cube, cube_complex]
  · rw [cube, cube_real]
  · have := cube_quadratic
    rw [cube, Nat.card_of_isEmpty]

end Arche.Lessons.First.W7Embeddings.OneRoot
