import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneName

/-!
Certificates for the drills of `library/drills/dev.lin.bases.basis.one-name.yaml`.

A *name* of `v` in a finite family `b` is a choice of scalars `c` with `∑ i, c i • b i = v`.
-/

open Polynomial Submodule

/-- The family `b` is a basis of the subspace `W`: it is linearly independent, and the combinations of its
members are exactly the vectors of `W`. -/
def IsBasisOf {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    (b : ι → V) : Prop :=
  LinearIndependent K b ∧ span K (Set.range b) = W

/-- For a finite family this says that its combinations lie in `W` and every vector of `W` has exactly one
name. -/
theorem isBasisOf_iff {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (W : Submodule K V) (b : ι → V) :
    IsBasisOf W b ↔ (∀ i, b i ∈ W) ∧ ∀ v ∈ W, ∃! c : ι → K, ∑ i, c i • b i = v := by
  constructor
  · rintro ⟨hi, rfl⟩
    refine ⟨fun i => subset_span ⟨i, rfl⟩, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).1 hv
    refine ⟨c, hc, fun d hd => ?_⟩
    have h : ∑ i, (d i - c i) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hd, hc, sub_self]
    exact funext fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hi _ h i)
  · rintro ⟨hb, h⟩
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i => ?_, le_antisymm ?_ fun v hv => ?_⟩
    · exact congrFun ((h 0 W.zero_mem).unique hc (by simp : ∑ i, (0 : ι → K) i • b i = 0)) i
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact hb i
    · exact (mem_span_range_iff_exists_fun K).2 (h v hv).exists

/-- A nontrivial name of zero shows that a finite family is not independent. -/
theorem dependent_of {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {b : ι → V} (c : ι → K) (i : ι) (hi : c i ≠ 0) (h : ∑ j, c j • b j = 0) :
    ¬ LinearIndependent K b := fun hb => hi (Fintype.linearIndependent_iff.1 hb c h i)

/-! ### Exactly one name? -/

/-- Drill `dev.lin.bases.basis.one-name/bases-of-the-plane`. Over the rational numbers `(1,1), (1,-1)` and
`(5,0), (3,7)` are bases of the plane. The other three families are not. For `(2,4), (3,6)` there is the
relation `3(2,4) - 2(3,6) = 0`, and it reaches only the multiples of `(1,2)`, so it fails at both
questions. `(1,0), (0,1), (1,1)` reaches everything and has the relation `(1,0) + (0,1) - (1,1) = 0`; the
vector `(1,1)` has infinitely many names. `(1,2)` alone is independent and reaches only the multiples of
itself, for example not `(1,0)`. -/
theorem bases_of_the_plane :
    IsBasisOf (⊤ : Submodule ℚ (ℚ × ℚ)) ![((1, 1) : ℚ × ℚ), (1, -1)] ∧
    ¬ IsBasisOf (⊤ : Submodule ℚ (ℚ × ℚ)) ![((2, 4) : ℚ × ℚ), (3, 6)] ∧
    ¬ IsBasisOf (⊤ : Submodule ℚ (ℚ × ℚ)) ![((1, 0) : ℚ × ℚ), (0, 1), (1, 1)] ∧
    ¬ IsBasisOf (⊤ : Submodule ℚ (ℚ × ℚ)) ![((1, 2) : ℚ × ℚ)] ∧
    IsBasisOf (⊤ : Submodule ℚ (ℚ × ℚ)) ![((5, 0) : ℚ × ℚ), (3, 7)] ∧
    ((3 : ℚ) • ((2, 4) : ℚ × ℚ) - (2 : ℚ) • ((3, 6) : ℚ × ℚ) = 0 ∧
      span ℚ (Set.range ![((2, 4) : ℚ × ℚ), (3, 6)]) = span ℚ {((1, 2) : ℚ × ℚ)}) ∧
    (((1, 0) : ℚ × ℚ) + (0, 1) - (1, 1) = 0 ∧
      span ℚ (Set.range ![((1, 0) : ℚ × ℚ), (0, 1), (1, 1)]) = ⊤ ∧
      {c : Fin 3 → ℚ | ∑ i, c i • ![((1, 0) : ℚ × ℚ), (0, 1), (1, 1)] i = (1, 1)}.Infinite) ∧
    (LinearIndependent ℚ ![((1, 2) : ℚ × ℚ)] ∧
      span ℚ (Set.range ![((1, 2) : ℚ × ℚ)]) = span ℚ {((1, 2) : ℚ × ℚ)} ∧
      ((1, 0) : ℚ × ℚ) ∉ span ℚ {((1, 2) : ℚ × ℚ)}) := by
  have r2 : (3 : ℚ) • ((2, 4) : ℚ × ℚ) - (2 : ℚ) • ((3, 6) : ℚ × ℚ) = 0 := by ext <;> norm_num
  have out : ((1, 0) : ℚ × ℚ) ∉ span ℚ {((1, 2) : ℚ × ℚ)} := by
    rw [mem_span_singleton]
    rintro ⟨a, ha⟩
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp at h1 h2
    linarith
  have s4 : span ℚ (Set.range ![((1, 2) : ℚ × ℚ)]) = span ℚ {((1, 2) : ℚ × ℚ)} := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨r2, ?_⟩, ⟨by ext <;> norm_num, ?_, ?_⟩, ?_, s4, out⟩
  · rw [isBasisOf_iff]
    refine ⟨fun _ => mem_top, fun v _ => ⟨![(v.1 + v.2) / 2, (v.1 - v.2) / 2], ?_, fun c hc => ?_⟩⟩
    · ext <;> simp [Fin.sum_univ_two] <;> ring
    · have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      simp [Fin.sum_univ_two] at h1 h2
      ext i
      fin_cases i <;> simp <;> linarith
  · exact fun h => dependent_of ![3, -2] 0 (by simp)
      (by ext <;> norm_num [Fin.sum_univ_two]) h.1
  · exact fun h => dependent_of ![1, 1, -1] 0 (by simp)
      (by ext <;> simp [Fin.sum_univ_three]) h.1
  · rintro ⟨-, h⟩
    rw [s4] at h
    exact out (h ▸ mem_top)
  · rw [isBasisOf_iff]
    refine ⟨fun _ => mem_top, fun v _ => ⟨![(v.1 - 3 * (v.2 / 7)) / 5, v.2 / 7], ?_, fun c hc => ?_⟩⟩
    · ext
      · simp [Fin.sum_univ_two]
        ring
      · simp [Fin.sum_univ_two]
    · have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      simp [Fin.sum_univ_two] at h1 h2
      ext i
      fin_cases i <;> simp <;> linarith
  · refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      refine mem_span_singleton.2 ?_
      fin_cases i
      · exact ⟨2, by ext <;> norm_num⟩
      · exact ⟨3, by ext <;> norm_num⟩
    · rintro _ rfl
      exact (mem_span_range_iff_exists_fun ℚ).2
        ⟨![1 / 2, 0], by ext <;> norm_num [Fin.sum_univ_two]⟩
  · refine eq_top_iff.2 fun v _ => (mem_span_range_iff_exists_fun ℚ).2 ⟨![v.1, v.2, 0], ?_⟩
    ext <;> simp [Fin.sum_univ_three]
  · refine Set.infinite_of_injective_forall_mem (f := fun t : ℚ => ![1 - t, 1 - t, t]) ?_ fun t => ?_
    · intro s t h
      simpa using congrFun h 2
    · change ∑ i, _ = _
      ext <;> simp [Fin.sum_univ_three]
  · refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h1 := congrArg Prod.fst hc
    simp at h1
    fin_cases i
    exact h1

/-- Drill `dev.lin.bases.basis.one-name/find-the-name`. In every field of characteristic zero, so for
rational, real and complex numbers, `(1,1), (1,-1)` is a basis of the plane, and
`c (1,1) + d (1,-1) = (7,1)` holds exactly for `c = 4` and `d = 3`. It says the same as `c + d = 7` and
`c - d = 1`. -/
theorem find_the_name (K : Type*) [Field K] [CharZero K] :
    IsBasisOf (⊤ : Submodule K (K × K)) ![((1, 1) : K × K), (1, -1)] ∧
    (∀ c d : K, c • ((1, 1) : K × K) + d • ((1, -1) : K × K) = (7, 1) ↔ c = 4 ∧ d = 3) ∧
    (∀ c d : K, c • ((1, 1) : K × K) + d • ((1, -1) : K × K) = (7, 1) ↔ c + d = 7 ∧ c - d = 1) := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have eqs : ∀ c d x y : K, c • ((1, 1) : K × K) + d • ((1, -1) : K × K) = (x, y) ↔
      c + d = x ∧ c - d = y := fun c d x y => by simp [Prod.ext_iff, sub_eq_add_neg]
  refine ⟨?_, fun c d => ?_, fun c d => eqs c d 7 1⟩
  · rw [isBasisOf_iff]
    refine ⟨fun _ => mem_top, fun v _ => ⟨![(v.1 + v.2) / 2, (v.1 - v.2) / 2], ?_, fun c hc => ?_⟩⟩
    · simp only [Fin.sum_univ_two]
      refine (eqs _ _ v.1 v.2).2 ⟨?_, ?_⟩ <;> simp <;> field_simp <;> ring
    · simp only [Fin.sum_univ_two] at hc
      obtain ⟨h1, h2⟩ := (eqs _ _ v.1 v.2).1 hc
      ext i
      fin_cases i
      · change c 0 = (v.1 + v.2) / 2
        rw [eq_div_iff two]
        linear_combination h1 + h2
      · change c 1 = (v.1 - v.2) / 2
        rw [eq_div_iff two]
        linear_combination h1 - h2
  · rw [eqs]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> apply mul_left_cancel₀ two
      · linear_combination h1 + h2
      · linear_combination h1 - h2
    · rintro ⟨rfl, rfl⟩
      norm_num

/-! ### How many names? -/

/-- Drill `dev.lin.bases.basis.one-name/several-names`. The scalars are `0` and `1` with `1 + 1 = 0`. If a
space with `8` vectors is spanned by a family of `5` vectors, then there are `32` names, each is the name of
exactly one vector, and each vector has `4` names. There is such a space with such a family. The reason, for
every field and every family, also an infinite one: from one name `c` of `v` one gets all names of `v` by
adding the names of `0`, each once; so any two vectors that have a name have equally many. -/
theorem several_names :
    (∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (b : Fin 5 → V), Nat.card V = 8 →
      span (ZMod 2) (Set.range b) = ⊤ →
      Nat.card (Fin 5 → ZMod 2) = 32 ∧ (∀ c : Fin 5 → ZMod 2, ∃! v : V, ∑ i, c i • b i = v) ∧
      ∀ v : V, Nat.card {c : Fin 5 → ZMod 2 // ∑ i, c i • b i = v} = 4) ∧
    (∃ b : Fin 5 → Fin 3 → ZMod 2, Nat.card (Fin 3 → ZMod 2) = 8 ∧
      span (ZMod 2) (Set.range b) = ⊤) ∧
    (∀ (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] (b : ι → V),
      (∀ (v : V) (c : ι →₀ K), Finsupp.linearCombination K b c = v →
        {d | Finsupp.linearCombination K b d = v} =
          (fun k => c + k) '' {k | Finsupp.linearCombination K b k = 0}) ∧
      ∀ v w : V, (∃ c, Finsupp.linearCombination K b c = v) →
        (∃ c, Finsupp.linearCombination K b c = w) →
        Nonempty ({c // Finsupp.linearCombination K b c = v} ≃
          {c // Finsupp.linearCombination K b c = w})) := by
  refine ⟨fun V _ _ b hV hb => ?_, ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], 0, 0], ?_, ?_⟩,
    fun K V ι _ _ _ b => ⟨fun v c hc => ?_, ?_⟩⟩
  · have h32 : Nat.card (Fin 5 → ZMod 2) = 32 := by simp
    let S : (Fin 5 → ZMod 2) →+ V := (Fintype.linearCombination (ZMod 2) b).toAddMonoidHom
    have hS : ∀ c, S c = ∑ i, c i • b i := fun c =>
      Fintype.linearCombination_apply (ZMod 2) b c
    have sur : Function.Surjective S := fun v => by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 (hb ▸ mem_top : v ∈ _)
      exact ⟨c, (hS c).trans hc⟩
    have hk : Nat.card S.ker = 4 := by
      have h := AddSubgroup.card_ker_mul_card_of_surjective sur
      rw [hV, h32] at h
      omega
    refine ⟨h32, fun c => ⟨_, rfl, fun _ h => h.symm⟩, fun v => ?_⟩
    obtain ⟨c, hc⟩ := sur v
    rw [← hk]
    refine Nat.card_congr ⟨fun d => ⟨d.1 - c, ?_⟩, fun k => ⟨k.1 + c, ?_⟩, fun d => ?_, fun k => ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hc, hS, d.2, sub_self]
    · rw [← hS, map_add, hc, AddMonoidHom.mem_ker.1 k.2, zero_add]
    · simp
    · simp
  · simp
  · refine eq_top_iff.2 fun v _ =>
      (mem_span_range_iff_exists_fun (ZMod 2)).2 ⟨![v 0, v 1, v 2, 0, 0], ?_⟩
    ext i
    fin_cases i <;> simp [Fin.sum_univ_five]
  · ext d
    constructor
    · intro hd
      refine ⟨d - c, ?_, by simp⟩
      change Finsupp.linearCombination K b (d - c) = 0
      rw [map_sub, hc, show Finsupp.linearCombination K b d = v from hd, sub_self]
    · rintro ⟨k, hk, rfl⟩
      change Finsupp.linearCombination K b (c + k) = v
      rw [map_add, hc, show Finsupp.linearCombination K b k = 0 from hk, add_zero]
  · rintro v w ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨⟨fun a => ⟨a.1 - c + d, by rw [map_add, map_sub, a.2, hc, hd, sub_self, zero_add]⟩,
      fun a => ⟨a.1 - d + c, by rw [map_add, map_sub, a.2, hc, hd, sub_self, zero_add]⟩,
      fun a => by simp, fun a => by simp⟩⟩

/-! ### Other building blocks -/

/-- Drill `dev.lin.bases.basis.one-name/new-coordinates`. In every field of characteristic zero, so for
rational, real and complex numbers, `3x² - x + 2 = c₀ + c₁ x + c₂ x(x - 1)/2` holds exactly for `c₀ = 2`,
`c₁ = 2`, `c₂ = 6`. The steps of the explanation: `6 · x(x - 1)/2 = 3x² - 3x`, and taking this away leaves
`2x + 2`. The values at `0, 1, 2` are `2, 4, 12`, their differences are `2, 8`, and the difference of these
is `6`. -/
theorem new_coordinates (K : Type*) [Field K] [CharZero K] :
    (∀ c₀ c₁ c₂ : K, (3 * X ^ 2 - X + 2 : K[X]) = C c₀ + C c₁ * X + C c₂ * (C (1 / 2) * (X * (X - 1))) ↔
      c₀ = 2 ∧ c₁ = 2 ∧ c₂ = 6) ∧
    (6 * (C (1 / 2) * (X * (X - 1))) : K[X]) = 3 * X ^ 2 - 3 * X ∧
    (3 * X ^ 2 - X + 2 - (3 * X ^ 2 - 3 * X) : K[X]) = 2 * X + 2 ∧
    ((3 * X ^ 2 - X + 2 : K[X]).eval 0 = 2 ∧ (3 * X ^ 2 - X + 2 : K[X]).eval 1 = 4 ∧
      (3 * X ^ 2 - X + 2 : K[X]).eval 2 = 12) ∧
    ((4 : K) - 2 = 2 ∧ (12 : K) - 4 = 8 ∧ (8 : K) - 2 = 6) := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have six : (6 * (C (1 / 2) * (X * (X - 1))) : K[X]) = 3 * X ^ 2 - 3 * X := by
    have h : (2 * C (1 / 2) : K[X]) = 1 := by
      rw [← C_ofNat, ← C_mul, mul_one_div_cancel two, C_1]
    linear_combination (3 * (X * (X - 1))) * h
  refine ⟨fun c₀ c₁ c₂ => ⟨fun h => ?_, ?_⟩, six, by ring, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    have h2 := congrArg (eval 2) h
    simp at h0 h1 h2
    have e0 : c₀ = 2 := h0.symm
    have e1 : c₁ = 2 := by linear_combination -h1 - e0
    refine ⟨e0, e1, ?_⟩
    have h2' : (3 * 2 ^ 2 - 2 + 2 : K) = c₀ + c₁ * 2 + c₂ := by
      rw [h2]
      field_simp
      ring
    linear_combination -h2' - e0 - 2 * e1
  · rintro ⟨rfl, rfl, rfl⟩
    have e2 : (C 2 : K[X]) = 2 := rfl
    have e6 : (C 6 : K[X]) = 6 := rfl
    rw [e2, e6, six]
    ring
  all_goals norm_num

/-- The space of all polynomials `a + b x + c x²` with rational coefficients. -/
noncomputable def Quadratics : Submodule ℚ ℚ[X] where
  carrier := {p | ∃ a b c : ℚ, p = C a + C b * X + C c * X ^ 2}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by simp only [C_add]; ring⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, rfl⟩
    exact ⟨r * a, r * b, r * c, by simp only [smul_eq_C_mul, C_mul]; ring⟩

/-- Two polynomials `a + b x + c x²` are equal only if their coefficients are. -/
theorem quad_ext {a b c a' b' c' : ℚ}
    (h : C a + C b * X + C c * X ^ 2 = C a' + C b' * X + C c' * X ^ 2) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  have h2 := congrArg (eval (-1)) h
  simp at h0 h1 h2
  exact ⟨h0, by linarith, by linarith⟩

/-- Drill `dev.lin.bases.basis.one-name/bases-of-quadratics`. Of the five families of polynomials
`a + bx + cx²` with rational coefficients the first two are bases of the space of all of them, and the other
three are not. The first has the degrees `0, 1, 2`. In the second all have the degree `2`, and the
differences of neighbours are `x` and `1`. The third does not reach `1`. In the fourth
`(1 + x) - (x + x²) - (1 - x²) = 0`, and in the last `x² + 1` is the sum of `x²` and `1`, so these two are
dependent. -/
theorem bases_of_quadratics :
    IsBasisOf Quadratics ![(1 : ℚ[X]), X + 1, X ^ 2 + X] ∧
    IsBasisOf Quadratics ![(X ^ 2 : ℚ[X]), X ^ 2 + X, X ^ 2 + X + 1] ∧
    ¬ IsBasisOf Quadratics ![(X : ℚ[X]), X ^ 2] ∧
    ¬ IsBasisOf Quadratics ![(1 + X : ℚ[X]), X + X ^ 2, 1 - X ^ 2] ∧
    ¬ IsBasisOf Quadratics ![(1 : ℚ[X]), X, X ^ 2, X ^ 2 + 1] ∧
    ((1 : ℚ[X]).degree = 0 ∧ (X + 1 : ℚ[X]).degree = 1 ∧ (X ^ 2 + X : ℚ[X]).degree = 2) ∧
    ((X ^ 2 : ℚ[X]).degree = 2 ∧ (X ^ 2 + X : ℚ[X]).degree = 2 ∧ (X ^ 2 + X + 1 : ℚ[X]).degree = 2 ∧
      (X ^ 2 + X - X ^ 2 : ℚ[X]) = X ∧ (X ^ 2 + X + 1 - (X ^ 2 + X) : ℚ[X]) = 1) ∧
    ((1 : ℚ[X]) ∈ Quadratics ∧ (1 : ℚ[X]) ∉ span ℚ (Set.range ![(X : ℚ[X]), X ^ 2])) ∧
    ((1 + X) - (X + X ^ 2) - (1 - X ^ 2) = (0 : ℚ[X]) ∧
      ¬ LinearIndependent ℚ ![(1 + X : ℚ[X]), X + X ^ 2, 1 - X ^ 2]) ∧
    ¬ LinearIndependent ℚ ![(1 : ℚ[X]), X, X ^ 2, X ^ 2 + 1] := by
  have one_mem : (1 : ℚ[X]) ∈ Quadratics := ⟨1, 0, 0, by simp⟩
  have one_out : (1 : ℚ[X]) ∉ span ℚ (Set.range ![(X : ℚ[X]), X ^ 2]) := by
    rw [mem_span_range_iff_exists_fun]
    rintro ⟨c, hc⟩
    have h := congrArg (eval 0) hc
    simp [Fin.sum_univ_two] at h
  have d4 : ¬ LinearIndependent ℚ ![(1 + X : ℚ[X]), X + X ^ 2, 1 - X ^ 2] :=
    dependent_of ![1, -1, -1] 0 (by simp) (by simp [Fin.sum_univ_three]; ring)
  have d5 : ¬ LinearIndependent ℚ ![(1 : ℚ[X]), X, X ^ 2, X ^ 2 + 1] :=
    dependent_of ![1, 0, 1, -1] 0 (by simp) (by simp [Fin.sum_univ_four])
  refine ⟨?_, ?_, fun h => one_out (h.2 ▸ one_mem), fun h => d4 h.1, fun h => d5 h.1,
    ⟨degree_one, ?_, ?_⟩, ⟨degree_X_pow 2, ?_, ?_, by ring, by ring⟩, ⟨one_mem, one_out⟩,
    ⟨by ring, d4⟩, d5⟩
  · rw [isBasisOf_iff]
    constructor
    · intro i
      fin_cases i
      · exact one_mem
      · exact ⟨1, 1, 0, by simp; ring⟩
      · exact ⟨0, 1, 1, by simp; ring⟩
    · rintro _ ⟨a, b, c, rfl⟩
      have e : ∀ d : Fin 3 → ℚ, ∑ i, d i • ![(1 : ℚ[X]), X + 1, X ^ 2 + X] i =
          C (d 0 + d 1) + C (d 1 + d 2) * X + C (d 2) * X ^ 2 := fun d => by
        simp [Fin.sum_univ_three, smul_eq_C_mul]
        ring
      refine ⟨![a - (b - c), b - c, c], ?_, fun d hd => ?_⟩
      · change ∑ i, _ = _
        rw [e]
        simp
      · obtain ⟨h0, h1, h2⟩ := quad_ext ((e d).symm.trans hd)
        ext i
        fin_cases i <;> simp <;> linarith
  · rw [isBasisOf_iff]
    constructor
    · intro i
      fin_cases i
      · exact ⟨0, 0, 1, by simp⟩
      · exact ⟨0, 1, 1, by simp; ring⟩
      · exact ⟨1, 1, 1, by simp; ring⟩
    · rintro _ ⟨a, b, c, rfl⟩
      have e : ∀ d : Fin 3 → ℚ, ∑ i, d i • ![(X ^ 2 : ℚ[X]), X ^ 2 + X, X ^ 2 + X + 1] i =
          C (d 2) + C (d 1 + d 2) * X + C (d 0 + d 1 + d 2) * X ^ 2 := fun d => by
        simp [Fin.sum_univ_three, smul_eq_C_mul]
        ring
      refine ⟨![c - b, b - a, a], ?_, fun d hd => ?_⟩
      · change ∑ i, _ = _
        rw [e]
        simp
      · obtain ⟨h0, h1, h2⟩ := quad_ext ((e d).symm.trans hd)
        ext i
        fin_cases i <;> simp <;> linarith
  all_goals compute_degree!

/-! ### Reached or not? -/

/-- The sequence that has `1` at the place `i` and `0` at all others. -/
def unit (K : Type*) [Field K] (i : ℕ) : ℕ → K := fun n => if n = i then 1 else 0

/-- Drill `dev.lin.bases.basis.one-name/finite-sums-of-units`. For sequences with entries in any field, the
combinations of the `eᵢ` are exactly the sequences that are `0` from some place on. So `0, 0, 0, …` (the
empty sum), `5, -2, 3, 0, 0, …` and the sequence with `7` at the first million places and then `0` are
combinations. `1, 1, 1, …` and `1, 0, 1, 0, …` are not: they have entries different from `0` arbitrarily
far out. -/
theorem finite_sums_of_units (K : Type*) [Field K] :
    (0 : ℕ → K) ∈ span K (Set.range (unit K)) ∧
    (fun _ => 1 : ℕ → K) ∉ span K (Set.range (unit K)) ∧
    (fun n => if n = 0 then 5 else if n = 1 then -2 else if n = 2 then 3 else 0 : ℕ → K) ∈
      span K (Set.range (unit K)) ∧
    (fun n => if n % 2 = 0 then 1 else 0 : ℕ → K) ∉ span K (Set.range (unit K)) ∧
    (fun n => if n < 1000000 then 7 else 0 : ℕ → K) ∈ span K (Set.range (unit K)) ∧
    (∀ a : ℕ → K, a ∈ span K (Set.range (unit K)) ↔ ∃ N, ∀ n ≥ N, a n = 0) ∧
    (∀ (a : ℕ → K) (N : ℕ), (∀ n ≥ N, a n = 0) → a = ∑ i ∈ Finset.range N, a i • unit K i) ∧
    ∑ i ∈ (∅ : Finset ℕ), unit K i = 0 ∧
    (∀ N : ℕ, ∃ n ≥ N, (if n % 2 = 0 then 1 else 0 : K) ≠ 0) := by
  have sum : ∀ (a : ℕ → K) (N : ℕ), (∀ n ≥ N, a n = 0) →
      a = ∑ i ∈ Finset.range N, a i • unit K i := by
    intro a N h
    ext n
    by_cases hn : n < N
    · simp [unit, Finset.sum_apply, hn]
    · simp [unit, Finset.sum_apply, hn, h n (not_lt.1 hn)]
  have key : ∀ a : ℕ → K, a ∈ span K (Set.range (unit K)) ↔ ∃ N, ∀ n ≥ N, a n = 0 := by
    intro a
    constructor
    · intro h
      induction h using span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨i + 1, fun n hn => ite_eq_right (by omega)⟩
      | zero => exact ⟨0, fun _ _ => rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨N, hN⟩ := hx
        obtain ⟨M, hM⟩ := hy
        exact ⟨max N M, fun n hn => by
          rw [Pi.add_apply, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), add_zero]⟩
      | smul r x _ hx =>
        obtain ⟨N, hN⟩ := hx
        exact ⟨N, fun n hn => by rw [Pi.smul_apply, hN n hn, smul_zero]⟩
    · rintro ⟨N, hN⟩
      rw [sum a N hN]
      exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have far : ∀ N : ℕ, ∃ n ≥ N, (if n % 2 = 0 then 1 else 0 : K) ≠ 0 := fun N =>
    ⟨2 * N, by omega, by simp⟩
  refine ⟨zero_mem _, ?_, ?_, ?_, ?_, key, sum, by simp, far⟩
  · rw [key]
    rintro ⟨N, hN⟩
    exact one_ne_zero (hN N le_rfl)
  · rw [key]
    exact ⟨3, fun n hn => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  · rw [key]
    rintro ⟨N, hN⟩
    obtain ⟨n, hn, h⟩ := far N
    exact h (hN n hn)
  · rw [key]
    exact ⟨1000000, fun n hn => ite_eq_right (not_lt.2 hn)⟩

end Arche.Drills.Items.OneName
