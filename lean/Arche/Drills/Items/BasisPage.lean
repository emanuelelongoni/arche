import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.BasisPage

/-!
Certificates for the drills of `library/drills/lin.coords.basis.yaml`.

`LinearIndependent K b` says that a family is independent, `Spans K b` that every vector is a
combination of it, and `IsBasis K b` that both hold. `isBasis_iff_existsUnique` shows that this is the
definition of the page: every vector is a combination in exactly one way.
-/

open Submodule

section General

variable {K V ι : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- Every vector is a combination of the family `b`. -/
def Spans (K : Type*) {V ι : Type*} [Ring K] [AddCommGroup V] [Module K V] (b : ι → V) : Prop :=
  span K (Set.range b) = ⊤

/-- The family `b` is independent, and every vector is a combination of it. -/
def IsBasis (K : Type*) {V ι : Type*} [Ring K] [AddCommGroup V] [Module K V] (b : ι → V) : Prop :=
  LinearIndependent K b ∧ Spans K b

/-- A family is a basis exactly when every vector is a combination of it in exactly one way. The
coefficients are a function `c` that is `0` outside a finite set. -/
theorem isBasis_iff_existsUnique (b : ι → V) :
    IsBasis K b ↔ ∀ v, ∃! c : ι →₀ K, Finsupp.linearCombination K b c = v := by
  rw [← Function.bijective_iff_existsUnique]
  refine and_congr Iff.rfl ?_
  rw [Spans, ← Finsupp.range_linearCombination, LinearMap.range_eq_top]

/-- For a finite family: independent if only the zero coefficients give `0`, spanning if every vector
is reached. -/
theorem isBasis_of {n : ℕ} {b : Fin n → V} (h0 : ∀ c : Fin n → K, ∑ i, c i • b i = 0 → ∀ i, c i = 0)
    (h1 : ∀ v, ∃ c : Fin n → K, ∑ i, c i • b i = v) : IsBasis K b :=
  ⟨Fintype.linearIndependent_iff.2 h0,
    eq_top_iff'.2 fun v => (mem_span_range_iff_exists_fun K).2 (h1 v)⟩

/-- The coordinates in a basis with two members can be compared. -/
theorem pair_inj (b : Module.Basis (Fin 2) K V) {c d c' d' : K}
    (h : c • b 0 + d • b 1 = c' • b 0 + d' • b 1) : c = c' ∧ d = d' := by
  have h0 := congrArg (fun v => b.repr v 0) h
  have h1 := congrArg (fun v => b.repr v 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- In a basis with two members every vector is a combination of the two. -/
theorem pair_exists (b : Module.Basis (Fin 2) K V) (v : V) : ∃ c d : K, v = c • b 0 + d • b 1 :=
  ⟨b.repr v 0, b.repr v 1, by rw [← Fin.sum_univ_two (fun i => b.repr v i • b i), b.sum_repr]⟩

end General

/-- On an independent family the values of a linear map can be chosen freely. -/
theorem exists_map {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] {v : ι → V} (hv : LinearIndependent K v) (w : ι → Y) :
    ∃ T : V →ₗ[K] Y, ∀ i, T (v i) = w i := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr K w)
  refine ⟨T, fun i => ?_⟩
  have h := LinearMap.congr_fun hT (Module.Basis.span hv i)
  rw [Module.Basis.constr_basis] at h
  simpa [Module.Basis.span_apply] using h

/-! ### Name them -/

/-- Drill `lin.coords.basis/white-with-red`. `R, Y, W` is a basis of the space of triples, and
`(0, 1, 1)` is `c₀R + c₁Y + c₂W` exactly for `c₀ = -1`, `c₁ = 0`, `c₂ = 1`. Also `W - R = (0, 1, 1)`. -/
theorem white_with_red :
    IsBasis ℝ ![![(1 : ℝ), 0, 0], ![1, 1, 0], ![1, 1, 1]] ∧
    (∀ c₀ c₁ c₂ : ℝ, c₀ • ![(1 : ℝ), 0, 0] + c₁ • ![1, 1, 0] + c₂ • ![1, 1, 1] = ![0, 1, 1] ↔
      c₀ = -1 ∧ c₁ = 0 ∧ c₂ = 1) ∧
    ![(1 : ℝ), 1, 1] - ![1, 0, 0] = ![0, 1, 1] := by
  refine ⟨isBasis_of (fun c h => ?_) fun v => ⟨![v 0 - v 1, v 1 - v 2, v 2], ?_⟩,
    fun c₀ c₁ c₂ => ?_, ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    intro i; fin_cases i <;> simp <;> linarith
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three]
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl⟩
      ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- The triples `(1,1,0), (0,1,1), (1,0,1)` are a basis over the real numbers. -/
theorem isBasis_pairs : IsBasis ℝ ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![1, 0, 1]] := by
  refine isBasis_of (fun c h => ?_) fun v =>
    ⟨![(v 0 + v 1 - v 2) / 2, (v 1 + v 2 - v 0) / 2, (v 0 + v 2 - v 1) / 2], ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    intro i; fin_cases i <;> simp <;> linarith
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Drill `lin.coords.basis/which-are-bases`. Lists 1 and 2 are bases of the space of real triples,
lists 0 and 3 are not. In list 0 the third is the sum of the first two, all have `0` at the end, and
`(0,0,1)` is not reached. In list 3 the fourth is the sum of the first three; the list reaches
everything, and `(1,1,1)` is a combination with two different lists of coefficients. -/
theorem which_are_bases :
    (¬ IsBasis ℝ ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![1, 1, 0]] ∧
      IsBasis ℝ ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![1, 0, 1]] ∧
      IsBasis ℝ ![![(1 : ℝ), 0, 0], ![1, 1, 0], ![1, 1, 1]] ∧
      ¬ IsBasis ℝ ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]) ∧
    (![(1 : ℝ), 1, 0] = ![1, 0, 0] + ![0, 1, 0] ∧
      (∀ i, ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![1, 1, 0]] i 2 = 0) ∧
      ![(0 : ℝ), 0, 1] ∉ span ℝ (Set.range ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![1, 1, 0]])) ∧
    (![(1 : ℝ), 1, 1] = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] ∧
      Spans ℝ ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]] ∧
      ∃ c d : Fin 4 → ℝ, c ≠ d ∧
        ∑ i, c i • ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]] i = ![1, 1, 1] ∧
        ∑ i, d i • ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]] i = ![1, 1, 1]) := by
  have hn : ![(0 : ℝ), 0, 1] ∉ span ℝ (Set.range ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![1, 1, 0]]) := by
    rw [mem_span_range_iff_exists_fun]
    rintro ⟨c, h⟩
    have h2 := congrFun h 2
    simp [Fin.sum_univ_three] at h2
  refine ⟨⟨fun h => hn (h.2 ▸ mem_top), isBasis_pairs, white_with_red.1, fun h => ?_⟩,
    ⟨?_, ?_, hn⟩, ?_, ?_, ![1, 1, 1, 0], ![0, 0, 0, 1], ?_, ?_, ?_⟩
  · have h' := Fintype.linearIndependent_iff.1 h.1 ![1, 1, 1, -1] (by
      ext i; fin_cases i <;> simp [Fin.sum_univ_four]) 0
    simp at h'
  · ext i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · refine eq_top_iff'.2 fun v => (mem_span_range_iff_exists_fun ℝ).2 ⟨![v 0, v 1, v 2, 0], ?_⟩
    ext i; fin_cases i <;> simp [Fin.sum_univ_four]
  · intro h
    have := congrFun h 0
    simp at this
  · ext i; fin_cases i <;> simp [Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [Fin.sum_univ_four]

/-- Drill `lin.coords.basis/two-elements`. Over the field with two elements the three triples are not a
basis: their sum is `0`. Over the real numbers their sum is `(2,2,2)`, and they are a basis. -/
theorem two_elements :
    ¬ IsBasis (ZMod 2) ![![(1 : ZMod 2), 1, 0], ![0, 1, 1], ![1, 0, 1]] ∧
    (1 + 1 : ZMod 2) = 0 ∧
    ![(1 : ZMod 2), 1, 0] + ![0, 1, 1] + ![1, 0, 1] = 0 ∧
    ![(1 : ℝ), 1, 0] + ![0, 1, 1] + ![1, 0, 1] = ![2, 2, 2] ∧
    IsBasis ℝ ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![1, 0, 1]] := by
  have hs : ![(1 : ZMod 2), 1, 0] + ![0, 1, 1] + ![1, 0, 1] = 0 := by decide
  refine ⟨fun h => ?_, by decide, hs, ?_, isBasis_pairs⟩
  · have h' := Fintype.linearIndependent_iff.1 h.1 (fun _ => 1) (by
      simpa [Fin.sum_univ_three] using hs) 0
    exact one_ne_zero h'
  · ext i; fin_cases i <;> norm_num

/-! ### What stays, what changes -/

/-- Drill `lin.coords.basis/turn-the-second`, over any field. If `b₁, b₂` is a basis, so is
`b₁, b₁ + b₂`, and `5b₁ + 3b₂ = c b₁ + d (b₁ + b₂)` exactly for `c = 2`, `d = 3`. The coordinate at `b₁`
is then another one than before, `5 ≠ 2`, exactly if `3 ≠ 0` in the field. -/
theorem turn_the_second {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V) :
    IsBasis K ![b 0, b 0 + b 1] ∧
    (∀ c d : K, (5 : K) • b 0 + (3 : K) • b 1 = c • b 0 + d • (b 0 + b 1) ↔ c = 2 ∧ d = 3) ∧
    ((5 : K) ≠ 2 ↔ (3 : K) ≠ 0) := by
  refine ⟨isBasis_of (fun c h => ?_) fun v => ?_, fun c d => ⟨fun h => ?_, ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨h0, h1⟩ := pair_inj b (c := c 0 + c 1) (d := c 1) (c' := 0) (d' := 0) (by
      rw [zero_smul, zero_smul, add_zero, ← h]; module)
    rw [h1, add_zero] at h0
    intro i; fin_cases i <;> assumption
  · obtain ⟨c, d, rfl⟩ := pair_exists b v
    refine ⟨![c - d, d], ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  · obtain ⟨h0, h1⟩ := pair_inj b (c' := c + d) (d' := d) (h.trans (by module))
    exact ⟨by linear_combination -h0 + h1, h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    module
  · rw [← sub_ne_zero, show (5 : K) - 2 = 3 by norm_num]

/-- `v` has the same coordinate at `b₁` in every basis that contains `b₁`. A basis can be indexed by
the set of its members, so it is enough to let the index sets lie in the universe of `V`. -/
def SameCoordinate (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (b₁ v : V) :
    Prop :=
  ∃ c : K, ∀ (s : Set V) (b : Module.Basis s K V), (∀ x, b x = x) →
    ∀ i : s, (i : V) = b₁ → b.repr v i = c

/-- Every independent family is contained in a basis (a set, taken as the family of its members). -/
theorem exists_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {f : ι → V}
    (hf : LinearIndependent K f) :
    ∃ (s : Set V) (b : Module.Basis s K V), (∀ x, b x = x) ∧ ∀ i, f i ∈ s :=
  ⟨_, Module.Basis.extend hf.linearIndepOn_id, fun x => Module.Basis.extend_apply_self _ x,
    fun i => hf.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩⟩

/-- `c b₁` has the coordinate `c` in every basis that contains `b₁`. -/
theorem repr_multiple {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {b₁ : V} (c : K)
    (b : Module.Basis ι K V) (i : ι) (hi : b i = b₁) : b.repr (c • b₁) i = c := by
  subst hi
  simp

/-- In a basis that contains `b₁` and `v - a b₁`, the vector `v` has the coordinate `a` at `b₁`. -/
theorem repr_of_mem {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {b₁ v : V}
    (hv : ¬ ∃ c : K, v = c • b₁) (a : K) (b : Module.Basis ι K V) (i j : ι) (hi : b i = b₁)
    (hj : b j = v - a • b₁) : b.repr v i = a := by
  have hij : j ≠ i := by
    rintro rfl
    exact hv ⟨1 + a, by rw [add_smul, one_smul]; exact sub_eq_iff_eq_add.1 (hj.symm.trans hi)⟩
  have e : v = a • b i + b j := by rw [hi, hj]; abel
  rw [e]
  simp [hij]

/-- Drill `lin.coords.basis/same-in-every-basis`, over any field and in any dimension from `2` on,
infinite ones included. The vectors with the same coordinate at `b₁` in every basis that contains `b₁`
are the multiples of `b₁`. They are not only `0`, not the vectors that are no multiples of `b₁`, and not
all vectors. Then the explanation: `c b₁` has the coordinate `c` in every basis, with any index set, that
contains `b₁`. If `v` is not a multiple of `b₁`, then for every `a` the vectors `b₁, v - a b₁` are
independent, some basis contains both, and in every basis that contains both `v` has the coordinate `a`
at `b₁`. -/
theorem same_in_every_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : 2 ≤ Module.rank K V) {b₁ : V} (hb : b₁ ≠ 0) :
    ({v | SameCoordinate K b₁ v} ≠ {0} ∧
      {v | SameCoordinate K b₁ v} = {v | ∃ c : K, v = c • b₁} ∧
      {v | SameCoordinate K b₁ v} ≠ {v | ¬ ∃ c : K, v = c • b₁} ∧
      {v | SameCoordinate K b₁ v} ≠ Set.univ) ∧
    (∀ (c : K) {ι : Type*} (b : Module.Basis ι K V) (i : ι), b i = b₁ → b.repr (c • b₁) i = c) ∧
    (∀ v, (¬ ∃ c : K, v = c • b₁) → ∀ a : K,
      LinearIndependent K ![b₁, v - a • b₁] ∧
      (∃ (s : Set V) (b : Module.Basis s K V), (∀ x, b x = x) ∧ b₁ ∈ s ∧ v - a • b₁ ∈ s) ∧
      ∀ {ι : Type*} (b : Module.Basis ι K V) (i j : ι), b i = b₁ → b j = v - a • b₁ →
        b.repr v i = a) := by
  have hli : ∀ v, (¬ ∃ c : K, v = c • b₁) → ∀ a : K, LinearIndependent K ![b₁, v - a • b₁] := by
    intro v hv a
    rw [LinearIndependent.pair_iff' hb]
    intro c hc
    exact hv ⟨c + a, by rw [add_smul, hc, sub_add_cancel]⟩
  have hex : ∀ v, (¬ ∃ c : K, v = c • b₁) → ∀ a : K,
      ∃ (s : Set V) (b : Module.Basis s K V), (∀ x, b x = x) ∧ b₁ ∈ s ∧ v - a • b₁ ∈ s := by
    intro v hv a
    obtain ⟨s, b, h1, h2⟩ := exists_basis (hli v hv a)
    exact ⟨s, b, h1, h2 0, h2 1⟩
  have key : {v | SameCoordinate K b₁ v} = {v | ∃ c : K, v = c • b₁} := by
    ext v
    constructor
    · rintro ⟨c, hc⟩
      by_contra hv
      obtain ⟨s, b, h1, h2, h3⟩ := hex v hv (c + 1)
      have h4 := repr_of_mem hv (c + 1) b ⟨_, h2⟩ ⟨_, h3⟩ (h1 _) (h1 _)
      rw [hc s b h1 ⟨_, h2⟩ rfl] at h4
      simp at h4
    · rintro ⟨c, rfl⟩
      exact ⟨c, fun s b h i hi => repr_multiple c b i ((h i).trans hi)⟩
  have h1 : b₁ ∈ {v : V | ∃ c : K, v = c • b₁} := ⟨1, (one_smul _ _).symm⟩
  refine ⟨⟨?_, key, ?_, ?_⟩, fun c _ b i => repr_multiple c b i, fun v hv a =>
    ⟨hli v hv a, hex v hv a, fun b => repr_of_mem hv a b⟩⟩
  · rw [key]
    intro h
    rw [h] at h1
    exact hb h1
  · rw [key]
    intro h
    have h2 := h1
    rw [h] at h2
    exact h2 h1
  · rw [key]
    intro h
    have h2 : Module.rank K V ≤ 1 := rank_le_one_iff.2 ⟨b₁, fun v => by
      obtain ⟨c, hc⟩ : v ∈ {v : V | ∃ c : K, v = c • b₁} := h ▸ Set.mem_univ v
      exact ⟨c, hc.symm⟩⟩
    exact absurd (hV.trans h2) (by norm_num)

/-- Drill `lin.coords.basis/scale-the-second`. `b₁, 7b₂` is again a basis, and no vector gets another
coordinate at `b₁`. The calculation is `c₁b₁ + c₂b₂ = c₁b₁ + (c₂/7)(7b₂)`. The reason: `c₁` is the only
number `c` for which `v - c b₁` lies on the line of `b₂`, and `7b₂` spans the same line. -/
theorem scale_the_second {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) :
    IsBasis ℝ ![b 0, (7 : ℝ) • b 1] ∧
    (¬ ∃ (v : V) (c₁ c₂ d₁ d₂ : ℝ), v = c₁ • b 0 + c₂ • b 1 ∧
      v = d₁ • b 0 + d₂ • ((7 : ℝ) • b 1) ∧ d₁ ≠ c₁) ∧
    (∀ c₁ c₂ : ℝ, c₁ • b 0 + c₂ • b 1 = c₁ • b 0 + (c₂ / 7) • ((7 : ℝ) • b 1)) ∧
    (∀ c₁ c₂ c : ℝ, c₁ • b 0 + c₂ • b 1 - c • b 0 ∈ span ℝ {b 1} ↔ c = c₁) ∧
    span ℝ {(7 : ℝ) • b 1} = span ℝ {b 1} := by
  have e : ∀ c₁ c₂ : ℝ, c₁ • b 0 + c₂ • b 1 = c₁ • b 0 + (c₂ / 7) • ((7 : ℝ) • b 1) := by
    intro c₁ c₂
    module
  refine ⟨isBasis_of (fun c h => ?_) fun v => ?_, ?_, e, fun c₁ c₂ c => ?_,
    span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) _⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨h0, h1⟩ := pair_inj b (c := c 0) (d := c 1 * 7) (c' := 0) (d' := 0) (by
      rw [zero_smul, zero_smul, add_zero, ← h]; module)
    have h1' : c 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  · obtain ⟨c, d, rfl⟩ := pair_exists b v
    refine ⟨![c, d / 7], ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (e c d).symm
  · rintro ⟨v, c₁, c₂, d₁, d₂, h, h', hne⟩
    exact hne (pair_inj b (d := d₂ * 7) (d' := c₂) (by rw [← h, h']; module)).1
  · rw [mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact (pair_inj b (d := a) (d' := c₂) (by rw [ha]; abel)).1
    · rintro rfl
      exact ⟨c₂, by abel⟩

/-! ### Prescribe the values -/

/-- Drill `lin.coords.basis/how-many-maps`. If `V` has a basis of three vectors over the field with two
elements and `Y` has four elements, there are `4³ = 64` linear maps, `V` has `2³ = 8` elements, and
there are `4⁸ = 65536` maps in all. A linear map is a free choice of the three images. There are such
spaces. -/
theorem how_many_maps :
    (∀ {V Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y] [Module (ZMod 2) Y]
      (b : Module.Basis (Fin 3) (ZMod 2) V), Nat.card Y = 4 →
      Nat.card (V →ₗ[ZMod 2] Y) = 64 ∧ Nat.card V = 8 ∧ Nat.card (V → Y) = 65536 ∧
      ∀ w : Fin 3 → Y, ∃! T : V →ₗ[ZMod 2] Y, ∀ i, T (b i) = w i) ∧
    (4 ^ 3 = 64 ∧ 2 ^ 3 = 8 ∧ 4 ^ 8 = 65536) ∧
    (Nonempty (Module.Basis (Fin 3) (ZMod 2) (Fin 3 → ZMod 2)) ∧
      Nat.card (Fin 2 → ZMod 2) = 4) := by
  refine ⟨fun {V Y} _ _ _ _ b hY => ?_, by norm_num, ⟨Pi.basisFun _ _⟩, by simp⟩
  have hV : Nat.card V = 8 := by
    rw [Nat.card_congr b.equivFun.toEquiv]
    simp
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨?_, hV, ?_, fun w => ⟨b.constr (ZMod 2) w, fun i => b.constr_basis _ w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩⟩
  · rw [← Nat.card_congr (b.constr (ZMod 2) (M' := Y)).toEquiv, Nat.card_fun, hY]
    simp
  · rw [Nat.card_fun, hY, hV]
    norm_num

/-- Drill `lin.coords.basis/exactly-one-map`. Infinitely many linear maps of the plane meet the first
demands, exactly one the second, none the third. The first demand of option 0 implies the second. The
first two of option 2 force `T(1,1) = (1,1)`. The vectors `(1,0), (1,1)` are a basis, any two values may
be chosen there and decide `T`, and the map of option 1 is `T(x,y) = (3y, y)`. -/
theorem exactly_one_map :
    ({T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ | T (1, 0) = (1, 2) ∧ T (2, 0) = (2, 4)}.Infinite ∧
      (∃! T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (0, 0) ∧ T (1, 1) = (3, 1)) ∧
      ¬ ∃ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (1, 0) ∧ T (0, 1) = (0, 1) ∧ T (1, 1) = (1, 0)) ∧
    (∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (1, 2) → T (2, 0) = (2, 4)) ∧
    (∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (1, 0) → T (0, 1) = (0, 1) → T (1, 1) = (1, 1)) ∧
    IsBasis ℝ ![((1, 0) : ℝ × ℝ), (1, 1)] ∧
    (∀ p q : ℝ × ℝ, ∃! T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = p ∧ T (1, 1) = q) ∧
    (∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (0, 0) → T (1, 1) = (3, 1) →
      ∀ x y, T (x, y) = (3 * y, y)) := by
  have h2 : ∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (1, 2) → T (2, 0) = (2, 4) := by
    intro T h
    rw [show ((2, 0) : ℝ × ℝ) = (2 : ℝ) • (1, 0) by ext <;> simp, map_smul, h]
    ext <;> norm_num
  have h3 : ∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (1, 0) → T (0, 1) = (0, 1) → T (1, 1) = (1, 1) := by
    intro T h h'
    rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp, map_add, h, h']
  have form : ∀ (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (x y : ℝ),
      T (x, y) = (x - y) • T (1, 0) + y • T (1, 1) := by
    intro T x y
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hb : IsBasis ℝ ![((1, 0) : ℝ × ℝ), (1, 1)] := by
    refine isBasis_of (fun c h => ?_) fun v => ⟨![v.1 - v.2, v.2], ?_⟩
    · have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      simp [Fin.sum_univ_two] at h0 h1
      intro i; fin_cases i <;> simp <;> linarith
    · ext <;> simp [Fin.sum_univ_two]
  have hu : ∀ p q : ℝ × ℝ, ∃! T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = p ∧ T (1, 1) = q := by
    intro p q
    obtain ⟨T, hT⟩ := exists_map hb.1 ![p, q]
    refine ⟨T, ⟨hT 0, hT 1⟩, fun S hS => LinearMap.ext fun v => ?_⟩
    have h0 : T (1, 0) = p := hT 0
    have h1 : T (1, 1) = q := hT 1
    rw [← Prod.mk.eta (p := v), form S, form T, hS.1, hS.2, h0, h1]
  refine ⟨⟨?_, hu _ _, ?_⟩, h2, h3, hb, hu, fun T h h' x y => ?_⟩
  · choose F hF _ using fun a : ℝ => hu (1, 2) (a, 0)
    refine Set.infinite_of_injective_forall_mem (f := F) (fun a a' h => ?_)
      fun a => ⟨(hF a).1, h2 _ (hF a).1⟩
    have := (hF a).2.symm.trans (h ▸ (hF a').2)
    exact congrArg Prod.fst this
  · rintro ⟨T, h, h', h''⟩
    have := congrArg Prod.snd ((h3 T h h').symm.trans h'')
    simp at this
  · rw [form, h, h']
    ext <;> simp [mul_comm]

/-- Drill `lin.coords.basis/zero-on-a-line`, for independent `u, v` in any real vector space, of finite
or infinite dimension. There is always a linear map with `T(u) = 0` and `T(v) = 1`, and exactly one if
`u, v` span the space; in fact only then. For a vector `w` outside the span the value can still be
chosen. Option 1 fails in the space of triples. Option 2 fails: there is a space of infinite dimension
with such `u, v`, and a map. Option 3 fails: `(1,0)` and `(1,1)` are independent and not
perpendicular, and there is a map. Every independent family can be completed to a basis, and on a basis
every choice of values belongs to exactly one linear map. -/
theorem zero_on_a_line :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] {u v : V}, LinearIndependent ℝ ![u, v] →
      (∃ T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1) ∧
      ((∃! T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1) ↔ span ℝ {u, v} = ⊤) ∧
      (∀ w ∉ span ℝ {u, v}, ∀ a : ℝ, ∃ T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1 ∧ T w = a)) ∧
    (∃ u v : Fin 3 → ℝ, LinearIndependent ℝ ![u, v] ∧
      ¬ ∃! T : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1) ∧
    (¬ FiniteDimensional ℝ (ℕ →₀ ℝ) ∧ ∃ u v : ℕ →₀ ℝ, LinearIndependent ℝ ![u, v] ∧
      ∃ T : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1) ∧
    (LinearIndependent ℝ ![((1, 0) : ℝ × ℝ), (1, 1)] ∧ (1 * 1 + 0 * 1 : ℝ) ≠ 0 ∧
      ∃ T : ℝ × ℝ →ₗ[ℝ] ℝ, T (1, 0) = 0 ∧ T (1, 1) = 1) ∧
    (∀ {V ι : Type*} [AddCommGroup V] [Module ℝ V] {f : ι → V}, LinearIndependent ℝ f →
      ∃ (s : Set V) (b : Module.Basis s ℝ V), (∀ x, b x = x) ∧ ∀ i, f i ∈ s) ∧
    (∀ {V ι : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) (w : ι → ℝ),
      ∃! T : V →ₗ[ℝ] ℝ, ∀ i, T (b i) = w i) := by
  have ex : ∀ {V : Type _} [AddCommGroup V] [Module ℝ V] {u v : V}, LinearIndependent ℝ ![u, v] →
      ∃ T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1 := by
    intro V _ _ u v h
    obtain ⟨T, hT⟩ := exists_map h ![(0 : ℝ), 1]
    exact ⟨T, hT 0, hT 1⟩
  have ex0 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {u v : V}, LinearIndependent ℝ ![u, v] →
      ∃ T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1 := by
    intro V _ _ u v h
    obtain ⟨T, hT⟩ := exists_map h ![(0 : ℝ), 1]
    exact ⟨T, hT 0, hT 1⟩
  have h11 : LinearIndependent ℝ ![((1, 0) : ℝ × ℝ), (1, 1)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    simp at h0 h1
    exact ⟨by linarith, h1⟩
  refine ⟨fun {V} _ _ {u v} h => ?_, ?_, ⟨?_, ?_⟩, ⟨h11, by norm_num, ex0 h11⟩,
    fun hf => exists_basis hf, fun b w => ⟨b.constr ℝ w, fun i => b.constr_basis _ w i,
      fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩⟩
  · have hw : ∀ w ∉ span ℝ {u, v}, ∀ a : ℝ, ∃ T : V →ₗ[ℝ] ℝ, T u = 0 ∧ T v = 1 ∧ T w = a := by
      intro w hw a
      have h3 : LinearIndependent ℝ (Fin.cons w ![u, v] : Fin 3 → V) :=
        linearIndependent_finCons.2 ⟨h, by simpa [Matrix.range_cons, Set.pair_comm] using hw⟩
      obtain ⟨T, hT⟩ := exists_map h3 ![a, 0, 1]
      exact ⟨T, hT 1, hT 2, hT 0⟩
    refine ⟨ex h, ⟨fun hu => ?_, fun hs => ?_⟩, hw⟩
    · rw [eq_top_iff']
      by_contra hne
      push Not at hne
      obtain ⟨w, hw'⟩ := hne
      obtain ⟨S, h1, h2, h3⟩ := hw w hw' 0
      obtain ⟨T, h4, h5, h6⟩ := hw w hw' 1
      have := hu.unique ⟨h1, h2⟩ ⟨h4, h5⟩
      rw [this, h6] at h3
      exact one_ne_zero h3
    · obtain ⟨T, hT⟩ := ex h
      refine ⟨T, hT, fun S hS => LinearMap.ext_on hs ?_⟩
      rintro x (rfl | rfl)
      · rw [hS.1, hT.1]
      · rw [hS.2, hT.2]
  · refine ⟨![1, 0, 0], ![0, 1, 0], ?_, fun h => ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · let P (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
      have := h.unique (y₁ := P 1) (y₂ := P 1 + P 2) ⟨by simp [P], by simp [P]⟩
        ⟨by simp [P], by simp [P]⟩
      have := LinearMap.congr_fun this ![0, 0, 1]
      simp [P] at this
  · intro h
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ))
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)))
  · have h : LinearIndependent ℝ ![(Finsupp.single 0 1 : ℕ →₀ ℝ), Finsupp.single 1 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    exact ⟨_, _, h, ex0 h⟩

/-! ### Which word is missing? -/

/-- Drill `lin.coords.basis/no-multiples`, over any field.
Line 0 follows: a dependent finite family has a relation with some `c_k ≠ 0`.
Line 1 follows: then `b_k` is a combination of the other vectors.
Line 2 does not follow, and the claim is false: `(1,0), (0,1), (1,1)` has the relation with the
coefficients `1, 1, -1`, the third is the sum of the first two, and no vector is a multiple of another.
Line 3 would follow from line 2. -/
theorem no_multiples (K : Type*) [Field K] :
    (∀ {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (b : Fin n → V),
      (¬ LinearIndependent K b → ∃ c : Fin n → K, ∑ i, c i • b i = 0 ∧ ∃ k, c k ≠ 0) ∧
      (∀ (c : Fin n → K) (k : Fin n), ∑ i, c i • b i = 0 → c k ≠ 0 →
        b k = ∑ i ∈ Finset.univ.erase k, (-(c i / c k)) • b i) ∧
      ((∃ k j, j ≠ k ∧ ∃ a : K, b k = a • b j) →
        ¬ ∀ k j, j ≠ k → ¬ ∃ a : K, b k = a • b j)) ∧
    (let b : Fin 3 → K × K := ![(1, 0), (0, 1), (1, 1)];
      ¬ LinearIndependent K b ∧ (∀ k j, j ≠ k → ¬ ∃ a : K, b k = a • b j) ∧
      ∑ i, (![1, 1, -1] : Fin 3 → K) i • b i = 0 ∧ (![1, 1, -1] : Fin 3 → K) 2 ≠ 0 ∧
      b 2 = b 0 + b 1) := by
  refine ⟨fun {V} _ _ {n} b => ⟨Fintype.not_linearIndependent_iff.1, fun c k h hk => ?_, ?_⟩, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
    have h' : c k • b k = -∑ i ∈ Finset.univ.erase k, c i • b i := eq_neg_of_add_eq_zero_left h
    rw [← inv_smul_smul₀ hk (b k), h', smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, neg_smul, div_eq_inv_mul]
  · rintro ⟨k, j, hj, ha⟩ h
    exact h k j hj ha
  · intro b
    have hr : ∑ i, (![1, 1, -1] : Fin 3 → K) i • b i = 0 := by
      simp [b, Fin.sum_univ_three]
    refine ⟨fun h => ?_, ?_, hr, by simp, by simp [b]⟩
    · have := Fintype.linearIndependent_iff.1 h _ hr 0
      simp at this
    · rintro k j hj ⟨a, ha⟩
      have h0 := congrArg Prod.fst ha
      have h1 := congrArg Prod.snd ha
      fin_cases k <;> fin_cases j <;> simp [b] at hj h0 h1
      all_goals simp [← h0] at h1

/-- The sequence that is `1` at the place `i` and `0` at all others. -/
def e (i : ℕ) : ℕ → ℝ := fun n => if n = i then 1 else 0

/-- Drill `lin.coords.basis/sequences`. The family of all `eᵢ` is independent and does not span the space
of all real sequences, and the three other options are false. A combination `∑ cᵢeᵢ` has `cᵢ` at the place
`i`, every combination is `0` from some place on, and `1, 1, 1, …` is not reached. -/
theorem sequences :
    (¬ IsBasis ℝ e ∧ (LinearIndependent ℝ e ∧ ¬ Spans ℝ e) ∧
      ¬ (Spans ℝ e ∧ ¬ LinearIndependent ℝ e) ∧ ¬ (¬ LinearIndependent ℝ e ∧ ¬ Spans ℝ e)) ∧
    (∀ (c : ℕ →₀ ℝ) (i : ℕ), Finsupp.linearCombination ℝ e c i = c i) ∧
    (∀ f ∈ span ℝ (Set.range e), ∃ N, ∀ n ≥ N, f n = 0) ∧
    (fun _ => 1) ∉ span ℝ (Set.range e) := by
  have hc : ∀ (c : ℕ →₀ ℝ) (i : ℕ), Finsupp.linearCombination ℝ e c i = c i := by
    intro c i
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    simp [e, eq_comm]
  have hz : ∀ f ∈ span ℝ (Set.range e), ∃ N, ∀ n ≥ N, f n = 0 := by
    intro f hf
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hf
    refine ⟨c.support.sup id + 1, fun n hn => ?_⟩
    change Finsupp.linearCombination ℝ e c n = 0
    rw [hc]
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this
    omega
  have h1 : (fun _ => 1) ∉ span ℝ (Set.range e) := by
    intro h
    obtain ⟨N, hN⟩ := hz _ h
    exact one_ne_zero (hN N le_rfl)
  have hi : LinearIndependent ℝ e := by
    rw [linearIndependent_iff]
    intro c h
    ext i
    rw [← hc, h]
    rfl
  have hs : ¬ Spans ℝ e := fun h => h1 (h ▸ mem_top)
  exact ⟨⟨fun h => hs h.2, ⟨hi, hs⟩, fun h => hs h.1, fun h => h.1 hi⟩, hc, hz, h1⟩

/-- Drill `lin.coords.basis/whole-number-pairs`. With whole numbers as scalars the family
`(1,1), (1,-1)` is independent and does not span the pairs of whole numbers, and the three other options
are false. `a(1,1) + b(1,-1) = (a + b, a - b)`, which is `0` only for `a = b = 0`; the two entries are
both even or both odd, so `(1,0)` is not reached. With rational scalars it is, with the coefficients
`½, ½`. -/
theorem whole_number_pairs :
    (let f : Fin 2 → ℤ × ℤ := ![(1, 1), (1, -1)];
      ¬ IsBasis ℤ f ∧ (LinearIndependent ℤ f ∧ ¬ Spans ℤ f) ∧
      ¬ (Spans ℤ f ∧ ¬ LinearIndependent ℤ f) ∧ ¬ (¬ LinearIndependent ℤ f ∧ ¬ Spans ℤ f) ∧
      ((1, 0) : ℤ × ℤ) ∉ span ℤ (Set.range f)) ∧
    (∀ a b : ℤ, a • ((1, 1) : ℤ × ℤ) + b • ((1, -1) : ℤ × ℤ) = (a + b, a - b)) ∧
    (∀ a b : ℤ, (a + b, a - b) = ((0, 0) : ℤ × ℤ) ↔ a = 0 ∧ b = 0) ∧
    (∀ a b : ℤ, Even (a + b) ↔ Even (a - b)) ∧
    (1 / 2 : ℚ) • ((1, 1) : ℚ × ℚ) + (1 / 2 : ℚ) • ((1, -1) : ℚ × ℚ) = (1, 0) := by
  have hf : ∀ a b : ℤ, a • ((1, 1) : ℤ × ℤ) + b • ((1, -1) : ℤ × ℤ) = (a + b, a - b) := by
    intro a b
    ext <;> simp [sub_eq_add_neg]
  have h0 : ∀ a b : ℤ, (a + b, a - b) = ((0, 0) : ℤ × ℤ) ↔ a = 0 ∧ b = 0 := by
    intro a b
    rw [Prod.mk.injEq]
    omega
  have hi : LinearIndependent ℤ ![((1, 1) : ℤ × ℤ), (1, -1)] :=
    LinearIndependent.pair_iff.2 fun s t h => (h0 s t).1 ((hf s t).symm.trans h)
  have hn : ((1, 0) : ℤ × ℤ) ∉ span ℤ (Set.range ![((1, 1) : ℤ × ℤ), (1, -1)]) := by
    rw [mem_span_range_iff_exists_fun]
    rintro ⟨c, h⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hf,
      Prod.mk.injEq] at h
    omega
  have hs : ¬ Spans ℤ ![((1, 1) : ℤ × ℤ), (1, -1)] := fun h => hn (h ▸ mem_top)
  refine ⟨⟨fun h => hs h.2, ⟨hi, hs⟩, fun h => hs h.1, fun h => h.1 hi, hn⟩, hf, h0,
    fun a b => ?_, ?_⟩
  · rw [Int.even_add, Int.even_sub]
  · ext <;> norm_num

end Arche.Drills.Items.BasisPage
