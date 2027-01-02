import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.coords.basis`: `separate`, `neighbours`, `fourth-wish`,
`new-second` and `fibonacci`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.BasisPageB

universe u v w x

/-- A basis, in the words of the page: every vector can be written in exactly one way as a sum of
multiples of members of the family, with only finitely many coefficients that are not `0`. -/
def IsBasis (R : Type u) {M : Type v} {ι : Type w} [Ring R] [AddCommGroup M] [Module R M]
    (b : ι → M) : Prop :=
  ∀ m : M, ∃! c : ι →₀ R, (c.sum fun i a => a • b i) = m

section general

variable {R : Type u} {M : Type v} {ι : Type w} [Ring R] [AddCommGroup M] [Module R M]

/-- A basis in the words of the page is the same as an independent family that spans. -/
theorem isBasis_iff {b : ι → M} :
    IsBasis R b ↔ LinearIndependent R b ∧ Submodule.span R (Set.range b) = ⊤ := by
  rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
  exact (Function.bijective_iff_existsUnique (Finsupp.linearCombination R b)).symm

/-- A family of two is a basis exactly when every vector is `p • a + q • b` for exactly one pair
of scalars. -/
theorem isBasis_pair {a b : M} :
    IsBasis R ![a, b] ↔ ∀ m : M, ∃! p : R × R, p.1 • a + p.2 • b = m := by
  let e : (Fin 2 →₀ R) ≃ R × R := (Finsupp.linearEquivFunOnFinite R R (Fin 2)).toEquiv.trans
    (finTwoArrowEquiv R)
  refine forall_congr' fun m => e.existsUnique_congr fun {c} => ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  rfl

/-- If any values in the scalars belong to a linear map, the family is independent. -/
theorem independent_of_exists {b : ι → M}
    (h : ∀ (Y : Type (max u v x)) [AddCommGroup Y] [Module R Y] (y : ι → Y),
      ∃ T : M →ₗ[R] Y, ∀ i, T (b i) = y i) : LinearIndependent R b := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  ext j
  obtain ⟨T, hT⟩ := h (ULift.{max v x} R) fun i => ⟨if i = j then 1 else 0⟩
  let S : M →ₗ[R] R := ULift.moduleEquiv.toLinearMap ∘ₗ T
  have hS : ∀ i, S (b i) = if i = j then 1 else 0 := fun i => congrArg ULift.down (hT i)
  have := congrArg S hc
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, hS] using this

/-- At most one linear map has given values at the family exactly when the family spans. -/
theorem atMostOne_iff_spans {b : ι → M} :
    (∀ (Y : Type (max u v x)) [AddCommGroup Y] [Module R Y] (y : ι → Y) (S T : M →ₗ[R] Y),
      (∀ i, S (b i) = y i) → (∀ i, T (b i) = y i) → S = T) ↔
    Submodule.span R (Set.range b) = ⊤ := by
  constructor
  · intro h
    let q := ULift.moduleEquiv.{u, v, max u x}.symm.toLinearMap ∘ₗ
      (Submodule.span R (Set.range b)).mkQ
    have hq : q = 0 := h _ (fun _ => 0) q 0 (fun i => by
      have : (Submodule.span R (Set.range b)).mkQ (b i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
      simp only [q, LinearMap.comp_apply, this, map_zero]) fun _ => rfl
    refine (Submodule.eq_top_iff').2 fun m => (Submodule.Quotient.mk_eq_zero _).1 ?_
    exact congrArg ULift.down (LinearMap.congr_fun hq m)
  · intro h Y _ _ y S T hS hT
    exact LinearMap.ext_on_range h fun i => (hS i).trans (hT i).symm

end general

/-- `lin.coords.basis#separate`: for a vector `v` outside a subspace `U` there is a linear map to the
scalars that is `0` on `U` and `1` at `v`. For `v` in `U` there is none. -/
theorem separate {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (v : V) :
    (v ∉ U → ∃ f : V →ₗ[K] K, (∀ u ∈ U, f u = 0) ∧ f v = 1) ∧
    (v ∈ U → ¬ ∃ f : V →ₗ[K] K, (∀ u ∈ U, f u = 0) ∧ f v = 1) := by
  constructor
  · intro hv
    obtain ⟨f, hf, hU⟩ := U.exists_le_ker_of_notMem hv
    exact ⟨(f v)⁻¹ • f, fun u hu => by simp [LinearMap.mem_ker.1 (hU hu)], by simp [hf]⟩
  · rintro hv ⟨f, h0, h1⟩
    exact zero_ne_one ((h0 v hv).symm.trans h1)

/-- `lin.coords.basis#fourth-wish`: over any ring, commutative or not, a family in a module is a basis
exactly when every choice of values at the family, in every module, belongs to exactly one linear
map. -/
theorem fourth_wish {R : Type u} {M : Type v} {ι : Type w} [Ring R] [AddCommGroup M] [Module R M]
    (b : ι → M) :
    IsBasis R b ↔ ∀ (Y : Type (max u v x)) [AddCommGroup Y] [Module R Y] (y : ι → Y),
      ∃! T : M →ₗ[R] Y, ∀ i, T (b i) = y i := by
  rw [isBasis_iff]
  constructor
  · rintro ⟨li, sp⟩ Y _ _ y
    let B := Module.Basis.mk li sp.ge
    refine ⟨B.constr ℕ y, fun i => ?_, fun T hT => LinearMap.ext_on_range sp fun i => ?_⟩
    · have := B.constr_basis ℕ y i
      rwa [Module.Basis.mk_apply] at this
    · have := B.constr_basis ℕ y i
      rw [Module.Basis.mk_apply] at this
      exact (hT i).trans this.symm
  · intro h
    exact ⟨independent_of_exists.{u, v, w, x} fun Y _ _ y => (h Y y).exists,
      atMostOne_iff_spans.{u, v, w, x}.1 fun Y _ _ y S T hS hT => (h Y y).unique hS hT⟩

/-- The points `P₀, …, Pₙ` are affinely independent and span the affine space exactly when the
differences `Pᵢ - P₀` with `i ≥ 1` are a basis of the shifts. -/
theorem frame_iff {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V A] (n : ℕ)
    (P : Fin (n + 1) → A) :
    (AffineIndependent K P ∧ affineSpan K (Set.range P) = ⊤) ↔
      IsBasis K fun i : Fin n => P i.succ -ᵥ P 0 := by
  rw [isBasis_iff, affineIndependent_iff_linearIndependent_vsub K P 0,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty K V A (Set.range_nonempty P),
    vectorSpan_range_eq_span_range_vsub_right_ne K P 0]
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} := finSuccAboveEquiv 0
  have he : (fun i : Fin n => P i.succ -ᵥ P 0) =
      (fun i : {i : Fin (n + 1) // i ≠ 0} => P i -ᵥ P 0) ∘ e := by
    ext i
    simp [e, finSuccAboveEquiv_apply]
  rw [he, linearIndependent_equiv, e.surjective.range_comp]

/-- An infinite orthonormal family in a Hilbert space never spans it by finite sums: the sum of
`(1/2)ⁿ` times the `n`-th of infinitely many members is not reached. -/
theorem orthonormal_not_span {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Infinite ι] (b : ι → E) (hb : Orthonormal 𝕜 b) :
    Submodule.span 𝕜 (Set.range b) ≠ ⊤ := by
  classical
  intro h
  let e := Infinite.natEmbedding ι
  have hs : Summable fun n : ℕ => ((1 / 2 : 𝕜) ^ n) • b (e n) := by
    refine Summable.of_norm ?_
    simpa [norm_smul, hb.1] using summable_geometric_two
  obtain ⟨c, hc⟩ : ∃ c : ι →₀ 𝕜, Finsupp.linearCombination 𝕜 b c =
      ∑' n : ℕ, ((1 / 2 : 𝕜) ^ n) • b (e n) := by
    rw [← LinearMap.mem_range, Finsupp.range_linearCombination, h]
    trivial
  have key : ∀ m : ℕ, c (e m) = (1 / 2 : 𝕜) ^ m := by
    intro m
    rw [← hb.inner_right_finsupp c (e m), hc, ← innerSL_apply_apply 𝕜,
      (innerSL 𝕜 (b (e m))).map_tsum hs, tsum_eq_single m]
    · simp [inner_self_eq_norm_sq_to_K, hb.1]
    · intro n hn
      have : inner 𝕜 (b (e m)) (b (e n)) = 0 := hb.2 fun q => hn (e.injective q).symm
      simp [this]
  refine Set.infinite_of_injective_forall_mem e.injective (s := (c.support : Set ι)) (fun m => ?_)
    c.support.finite_toSet
  simp [key]

/-- The group `ℤ/2` has no basis over the whole numbers. -/
theorem zmod_two {ι : Type*} (b : ι → ZMod 2) : ¬ IsBasis ℤ b := by
  intro h
  obtain ⟨c, hc, -⟩ := h 1
  have hi : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [Subsingleton.elim c 0, Finsupp.sum_zero_index] at hc
    exact absurd hc (by decide)
  obtain ⟨i⟩ := hi
  have h2 : Finsupp.single i (2 : ℤ) = 0 := (h 0).unique
    (by rw [Finsupp.sum_single_index (by simp)]; generalize b i = z; revert z; decide) (by simp)
  simp at h2

/-- The positive rational numbers under multiplication, written as an additive group, so that a
multiple `n • q` is the power `q ^ n`. -/
abbrev PosRat : Type := Additive {q : ℚ // 0 < q}

/-- A prime as a positive rational number. -/
def prime (p : Nat.Primes) : PosRat :=
  Additive.ofMul ⟨(p : ℕ), Nat.cast_pos.2 p.2.pos⟩

/-- The exponent of the prime `p` in a positive rational number. -/
noncomputable def expo (p : Nat.Primes) : PosRat →ₗ[ℤ] ℤ :=
  haveI := Fact.mk p.2
  AddMonoidHom.toIntLinearMap
    { toFun := fun q => padicValRat p (q.toMul : ℚ)
      map_zero' := by simp
      map_add' := fun q r => padicValRat.mul (Additive.toMul q).2.ne' (Additive.toMul r).2.ne' }

theorem expo_prime (p q : Nat.Primes) : expo p (prime q) = if q = p then 1 else 0 := by
  have := Fact.mk p.2
  have := Fact.mk q.2
  change padicValRat p ((q : ℕ) : ℚ) = _
  rw [padicValRat.of_nat]
  split_ifs with h
  · subst h; simp
  · rw [multiplicity_primes fun e => h (Subtype.ext e.symm)]; rfl

/-- The primes are a basis of the positive rational numbers under multiplication, over the whole
numbers. -/
theorem primes_basis : IsBasis ℤ prime := by
  classical
  refine isBasis_iff.2 ⟨linearIndependent_iff.2 fun c hc => ?_, Submodule.eq_top_iff'.2 fun q => ?_⟩
  · ext p
    have := congrArg (expo p) hc
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, expo_prime] using this
  · have nat : ∀ n : ℕ, ∀ hn : 0 < (n : ℚ),
        (Additive.ofMul ⟨(n : ℚ), hn⟩ : PosRat) ∈ Submodule.span ℤ (Set.range prime) := by
      intro n
      induction n using Nat.recOnMul with
      | zero => intro hn; simp at hn
      | one =>
        intro hn
        have : (Additive.ofMul ⟨((1 : ℕ) : ℚ), hn⟩ : PosRat) = 0 :=
          congrArg Additive.ofMul (Subtype.ext (by simp))
        rw [this]
        exact Submodule.zero_mem _
      | prime p hp => intro hn; exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
      | mul a b ha hb =>
        intro hn
        have hab : a * b ≠ 0 := by exact_mod_cast hn.ne'
        have ha' : 0 < (a : ℚ) := by
          exact_mod_cast Nat.pos_of_ne_zero (left_ne_zero_of_mul hab)
        have hb' : 0 < (b : ℚ) := by
          exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul hab)
        convert Submodule.add_mem _ (ha ha') (hb hb')
        exact congrArg Additive.ofMul (Subtype.ext (by simp))
    have hq : 0 < (q.toMul : ℚ) := q.toMul.2
    have h1 : 0 < ((q.toMul : ℚ).num.natAbs : ℚ) := by
      exact_mod_cast Int.natAbs_pos.2 (Rat.num_pos.2 hq).ne'
    have h2 : 0 < ((q.toMul : ℚ).den : ℚ) := by exact_mod_cast (q.toMul : ℚ).pos
    convert Submodule.sub_mem _ (nat _ h1) (nat _ h2)
    refine congrArg Additive.ofMul (Subtype.ext ?_)
    change (q.toMul : ℚ) = ((q.toMul : ℚ).num.natAbs : ℚ) / ((q.toMul : ℚ).den : ℚ)
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hq), Rat.num_div_den]

/-- `lin.coords.basis#neighbours`, in the order of the claim. For a family over a field, values can
always be prescribed exactly when it is independent, and at most one linear map has given values
exactly when it spans. Of `(1,0)`, `(0,1)`, `(1,1)` none is a multiple of another, and they are
dependent, over any field. Points are a frame exactly when their differences from the first are a basis
of the shifts. The columns of the matrix of ones are dependent as a family; the set of them has one
member and is independent. An infinite orthonormal family with dense span in a Hilbert space does not
span it by finite sums. `ℤ/2` has no basis over the whole numbers, and the primes are one of the
positive rational numbers under multiplication. -/
theorem neighbours :
    (∀ {K : Type u} {V : Type v} {ι : Type w} [Field K] [AddCommGroup V] [Module K V] (b : ι → V),
      ((∀ (Y : Type (max u v x)) [AddCommGroup Y] [Module K Y] (y : ι → Y),
        ∃ T : V →ₗ[K] Y, ∀ i, T (b i) = y i) ↔ LinearIndependent K b) ∧
      ((∀ (Y : Type (max u v x)) [AddCommGroup Y] [Module K Y] (y : ι → Y) (S T : V →ₗ[K] Y),
        (∀ i, S (b i) = y i) → (∀ i, T (b i) = y i) → S = T) ↔
        Submodule.span K (Set.range b) = ⊤)) ∧
    (∀ (K : Type u) [Field K],
      (∀ i j : Fin 3, i ≠ j → ∀ a : K,
        (![(1, 0), (0, 1), (1, 1)] : Fin 3 → K × K) i ≠ a • ![(1, 0), (0, 1), (1, 1)] j) ∧
      ¬ LinearIndependent K (![(1, 0), (0, 1), (1, 1)] : Fin 3 → K × K)) ∧
    (∀ {K : Type u} {V : Type v} {A : Type w} [Field K] [AddCommGroup V] [Module K V]
      [AddTorsor V A] (n : ℕ) (P : Fin (n + 1) → A),
      (AffineIndependent K P ∧ affineSpan K (Set.range P) = ⊤) ↔
        IsBasis K fun i : Fin n => P i.succ -ᵥ P 0) ∧
    (∀ (K : Type u) [Field K],
      ¬ LinearIndependent K (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).col ∧
      (Set.range (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).col).ncard = 1 ∧
      LinearIndependent K
        ((↑) : Set.range (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).col → Fin 2 → K)) ∧
    (∀ {𝕜 : Type u} {E : Type v} {ι : Type w} [RCLike 𝕜] [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] [CompleteSpace E] [Infinite ι] (b : ι → E), Orthonormal 𝕜 b →
      Dense (Submodule.span 𝕜 (Set.range b) : Set E) → Submodule.span 𝕜 (Set.range b) ≠ ⊤) ∧
    (∀ {ι : Type w} (b : ι → ZMod 2), ¬ IsBasis ℤ b) ∧
    IsBasis ℤ prime := by
  refine ⟨fun {K V ι} _ _ _ b => ⟨⟨independent_of_exists.{u, v, w, x}, fun h Y _ _ y => ?_⟩,
    atMostOne_iff_spans.{u, v, w, x}⟩, fun K _ => ⟨?_, fun h => ?_⟩, fun n P => frame_iff n P,
    fun K _ => ?_, fun b hb _ => orthonormal_not_span b hb, fun b => zmod_two b, primes_basis⟩
  · obtain ⟨T, hT⟩ := LinearMap.exists_extend ((Module.Basis.span h).constr K y)
    refine ⟨T, fun i => ?_⟩
    have := LinearMap.congr_fun hT (Module.Basis.span h i)
    rwa [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
  · intro i j hij a
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff] <;> grind
  · have := Fintype.linearIndependent_iff.1 h ![1, 1, -1] (by simp [Fin.sum_univ_three]) 0
    simp at this
  · have hc : ∀ j, (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).col j = fun _ => 1 := by
      intro j
      ext i
      fin_cases i <;> fin_cases j <;> rfl
    have hr : Set.range (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).col = {fun _ => 1} := by
      rw [funext hc, Set.range_const]
    refine ⟨fun h => ?_, by rw [hr, Set.ncard_singleton], ?_⟩
    · exact absurd (h.injective ((hc 0).trans (hc 1).symm)) (by decide)
    · rw [hr]
      exact LinearIndepOn.singleton (R := K) (v := id) fun h => one_ne_zero (congrFun h 0)

/-- `lin.coords.basis#new-second`: if `b₁, b₂` is a basis, so is `b₁ + b₂, b₂`. The vector
`c₁b₁ + c₂b₂` has in it the coordinates `c₁` and `c₂ - c₁`, and only these. -/
theorem new_second {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] (b₁ b₂ : V)
    (h : IsBasis K ![b₁, b₂]) :
    IsBasis K ![b₁ + b₂, b₂] ∧
    ∀ c₁ c₂ d₁ d₂ : K, c₁ • b₁ + c₂ • b₂ = d₁ • (b₁ + b₂) + d₂ • b₂ ↔ d₁ = c₁ ∧ d₂ = c₂ - c₁ := by
  rw [isBasis_pair] at h ⊢
  have key : ∀ c₁ c₂ d₁ d₂ : K,
      c₁ • b₁ + c₂ • b₂ = d₁ • (b₁ + b₂) + d₂ • b₂ ↔ d₁ = c₁ ∧ d₂ = c₂ - c₁ := by
    intro c₁ c₂ d₁ d₂
    constructor
    · intro e
      have := (h (c₁ • b₁ + c₂ • b₂)).unique (y₁ := (c₁, c₂)) (y₂ := (d₁, d₁ + d₂)) rfl
        (by rw [e]; module)
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, by rw [this.1, this.2]; ring⟩
    · rintro ⟨rfl, rfl⟩
      module
  refine ⟨fun m => ?_, key⟩
  obtain ⟨⟨c₁, c₂⟩, hc, -⟩ := h m
  simp only at hc
  refine ⟨(c₁, c₂ - c₁), hc ▸ ((key c₁ c₂ _ _).2 ⟨rfl, rfl⟩).symm, fun d hd => ?_⟩
  exact Prod.ext_iff.2 ((key c₁ c₂ d.1 d.2).1 (hc.trans hd.symm))

/-- The space of the real sequences with `f (n + 2) = f (n + 1) + f n`. -/
def FibSpace : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∀ n, f (n + 2) = f (n + 1) + f n}
  zero_mem' := fun n => by simp
  add_mem' := fun {f g} hf hg n => by simp only [Pi.add_apply, hf n, hg n]; ring
  smul_mem' := fun c f hf n => by simp only [Pi.smul_apply, smul_eq_mul, hf n]; ring

/-- Two sequences of the space that agree in the first two terms are equal. -/
theorem fib_ext {f g : ℕ → ℝ} (hf : f ∈ FibSpace) (hg : g ∈ FibSpace) (h0 : f 0 = g 0)
    (h1 : f 1 = g 1) : ∀ n, f n = g n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n h h' => rw [hf n, hg n, h, h']

/-- `lin.coords.basis#fibonacci`: the sequence of the powers of `r` is in the space exactly when
`r² = r + 1`, and the solutions are the two numbers `r` and `s` with the root of five, which are
different. The two sequences are a basis of the space, the coordinates of `f` are the two fractions and
only these, and the sequence that begins `0, 1` is `(rⁿ - sⁿ)/√5`. -/
theorem fibonacci :
    (∀ t : ℝ, (fun n => t ^ n) ∈ FibSpace ↔ t ^ 2 = t + 1) ∧
    ∀ r s : ℝ, r = (1 + √5) / 2 → s = (1 - √5) / 2 →
      (∀ t : ℝ, t ^ 2 = t + 1 ↔ t = r ∨ t = s) ∧ r ≠ s ∧
      (∃ p q : FibSpace, (∀ n, (p : ℕ → ℝ) n = r ^ n) ∧ (∀ n, (q : ℕ → ℝ) n = s ^ n) ∧
        IsBasis ℝ ![p, q] ∧
        ∀ (f : FibSpace) (c d : ℝ), f = c • p + d • q ↔
          c = ((f : ℕ → ℝ) 1 - s * (f : ℕ → ℝ) 0) / (r - s) ∧
          d = (r * (f : ℕ → ℝ) 0 - (f : ℕ → ℝ) 1) / (r - s)) ∧
      ∀ f ∈ FibSpace, f 0 = 0 → f 1 = 1 → ∀ n, f n = (r ^ n - s ^ n) / √5 := by
  have pow : ∀ t : ℝ, (fun n => t ^ n) ∈ FibSpace ↔ t ^ 2 = t + 1 := by
    refine fun t => ⟨fun h => by simpa using h 0, fun h n => ?_⟩
    change t ^ (n + 2) = t ^ (n + 1) + t ^ n
    rw [pow_add, h]
    ring
  refine ⟨pow, fun r s hr hs => ?_⟩
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have p5 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have hd : r - s = √5 := by rw [hr, hs]; ring
  have hn : r - s ≠ 0 := hd ▸ p5.ne'
  have sol : ∀ t : ℝ, t ^ 2 = t + 1 ↔ t = r ∨ t = s := by
    intro t
    rw [← sub_eq_zero (a := t) (b := r), ← sub_eq_zero (a := t) (b := s), ← mul_eq_zero, hr, hs]
    constructor <;> intro h
    · linear_combination h - (1 / 4) * h5
    · linear_combination h + (1 / 4) * h5
  have hp := (pow r).2 ((sol r).2 (.inl rfl))
  have hq := (pow s).2 ((sol s).2 (.inr rfl))
  let p : FibSpace := ⟨_, hp⟩
  let q : FibSpace := ⟨_, hq⟩
  have key : ∀ (f : FibSpace) (c d : ℝ), f = c • p + d • q ↔
      c = ((f : ℕ → ℝ) 1 - s * (f : ℕ → ℝ) 0) / (r - s) ∧
      d = (r * (f : ℕ → ℝ) 0 - (f : ℕ → ℝ) 1) / (r - s) := by
    intro f c d
    have two : f = c • p + d • q ↔
        (f : ℕ → ℝ) 0 = c + d ∧ (f : ℕ → ℝ) 1 = c * r + d * s := by
      constructor
      · intro h
        rw [h]
        simp [p, q]
      · rintro ⟨h0, h1⟩
        exact Subtype.ext (funext (fib_ext f.2 (c • p + d • q).2 (by simp [p, q, h0])
          (by simp [p, q, h1])))
    rw [two, eq_div_iff hn, eq_div_iff hn]
    constructor
    · rintro ⟨h0, h1⟩
      rw [h0, h1]
      constructor <;> ring
    · rintro ⟨h0, h1⟩
      constructor <;> refine mul_right_cancel₀ hn ?_
      · linear_combination -h0 - h1
      · linear_combination -r * h0 - s * h1
  refine ⟨sol, sub_ne_zero.1 hn, ⟨p, q, fun _ => rfl, fun _ => rfl, isBasis_pair.2 fun f => ?_, key⟩,
    fun f hf h0 h1 n => ?_⟩
  · exact ⟨(_, _), ((key f _ _).2 ⟨rfl, rfl⟩).symm, fun e he =>
      Prod.ext_iff.2 ((key f e.1 e.2).1 he.symm)⟩
  · have := congrFun (congrArg Subtype.val ((key ⟨f, hf⟩ _ _).2 ⟨rfl, rfl⟩)) n
    simp only [h0, h1, hd] at this
    rw [this]
    simp [p, q]
    ring

end Arche.Drills.Claims.BasisPageB
