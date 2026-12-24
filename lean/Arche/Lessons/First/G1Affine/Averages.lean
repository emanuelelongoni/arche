import Mathlib.Algebra.Torsor.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

/-!
Averages of points in an affine space, and the maps that respect them.

An affine space `X` over the field `K` with the direction `V` is Mathlib's `AddTorsor V X`: a
non-empty set on which `V` acts, with exactly one shift between any two points. Mathlib writes the
shift on the left: `v +ᵥ P` is the point `P + v` of the prose, and `Q -ᵥ P` is the vector `Q - P`.
-/

namespace Arche.Lessons.First.G1Affine.Averages

open Finset

section Definitions
variable {K V X ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The vector `v(O) = ∑ l_i (P_i - O)`, where `i` runs through the finite set `s` of indices. -/
def vectorFrom (s : Finset ι) (l : ι → K) (P : ι → X) (O : X) : V := ∑ i ∈ s, l i • (P i -ᵥ O)

/-- The point `S(O) = O + ∑ l_i (P_i - O)`, computed from the origin `O`. -/
def pointFrom (s : Finset ι) (l : ι → K) (P : ι → X) (O : X) : X := vectorFrom s l P O +ᵥ O

/-- The average of the points `P_i`, `i ∈ s`, with the weights `l_i`: the point `S(O)` for some
origin `O`. It is used only for weights with the sum 1. Then every origin gives the same point, by
`average_eq`. -/
noncomputable def average (s : Finset ι) (l : ι → K) (P : ι → X) : X :=
  pointFrom s l P (Classical.arbitrary X)

end Definitions

section Combination
variable {K V X ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `P - (O + c) = (P - O) - c`, because adding the right side to `O + c` gives `P`. -/
theorem sub_new_origin (P O : X) (c : V) : P -ᵥ (c +ᵥ O) = (P -ᵥ O) - c := by
  have h : ((P -ᵥ O) - c) +ᵥ (c +ᵥ O) = P := by rw [vadd_vadd, sub_add_cancel, vsub_vadd]
  rw [← eq_vadd_iff_vsub_eq, h]

/-- Step 1, first formula: `v(O + c) = v(O) - s c`, where `s` is the sum of the numbers. -/
theorem vectorFrom_move (s : Finset ι) (l : ι → K) (P : ι → X) (O : X) (c : V) :
    vectorFrom s l P (c +ᵥ O) = vectorFrom s l P O - (∑ i ∈ s, l i) • c := by
  simp only [vectorFrom, sub_new_origin, smul_sub, sum_sub_distrib, sum_smul]

/-- Step 1, second formula: `S(O + c) = S(O) + (1 - s) c`. -/
theorem pointFrom_move (s : Finset ι) (l : ι → K) (P : ι → X) (O : X) (c : V) :
    pointFrom s l P (c +ᵥ O) = ((1 - ∑ i ∈ s, l i) • c) +ᵥ pointFrom s l P O := by
  rw [pointFrom, vectorFrom_move, pointFrom, vadd_vadd, vadd_vadd]
  congr 1
  module

/-- Step 2, the direction from `s = 1`. It holds also if `X` has only one point. -/
theorem pointFrom_indep {s : Finset ι} {l : ι → K} (h : ∑ i ∈ s, l i = 1) (P : ι → X)
    (O O' : X) : pointFrom s l P O' = pointFrom s l P O := by
  rw [← vsub_vadd O' O, pointFrom_move, h, sub_self, zero_smul, zero_vadd]

/-- Step 2, the direction from `s = 0`. -/
theorem vectorFrom_indep {s : Finset ι} {l : ι → K} (h : ∑ i ∈ s, l i = 0) (P : ι → X)
    (O O' : X) : vectorFrom s l P O' = vectorFrom s l P O := by
  rw [← vsub_vadd O' O, vectorFrom_move, h, zero_smul, sub_zero]

/-- Certifies `geo.affine.combination.proof`. The space has two different points. -/
theorem combination (hX : ∃ A B : X, A ≠ B) {n : ℕ} (P : Fin n → X) (l : Fin n → K) :
    ((∀ O O' : X, pointFrom univ l P O = pointFrom univ l P O') ↔ ∑ i, l i = 1) ∧
    ((∀ O O' : X, vectorFrom univ l P O = vectorFrom univ l P O') ↔ ∑ i, l i = 0) := by
  -- there is a vector `c ≠ 0`
  obtain ⟨A, B, hAB⟩ := hX
  have hc : (A -ᵥ B : V) ≠ 0 := fun h => hAB (vsub_eq_zero_iff_eq.1 h)
  refine ⟨⟨fun h => ?_, fun h O O' => pointFrom_indep h P O' O⟩,
    ⟨fun h => ?_, fun h O O' => vectorFrom_indep h P O' O⟩⟩
  · have h1 := pointFrom_move univ l P B (A -ᵥ B)
    rw [h _ B] at h1
    have h2 : (1 - ∑ i, l i) • (A -ᵥ B : V) = 0 := by
      have h3 := congrArg (· -ᵥ pointFrom univ l P B) h1
      simpa only [vsub_self, vadd_vsub] using h3.symm
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hc)).symm
  · have h1 := vectorFrom_move univ l P B (A -ᵥ B)
    rw [h _ B, eq_comm, sub_eq_self] at h1
    exact (smul_eq_zero.1 h1).resolve_right hc

/-- If the weights have the sum 1, the average can be computed from every origin. -/
theorem average_eq {s : Finset ι} {l : ι → K} (h : ∑ i ∈ s, l i = 1) (P : ι → X) (O : X) :
    average s l P = pointFrom s l P O := pointFrom_indep h P _ _

/-- The average of the two points `P`, `Q` with the weights `a`, `b`, computed from `O`. -/
theorem average_two {a b : K} (h : a + b = 1) (P Q O : X) :
    average univ ![a, b] ![P, Q] = (a • (P -ᵥ O) + b • (Q -ᵥ O)) +ᵥ O := by
  rw [average_eq (by simpa [Fin.sum_univ_two] using h) _ O]
  simp [pointFrom, vectorFrom, Fin.sum_univ_two]

/-- The average of the three points `P`, `Q`, `R` with the weights `a`, `b`, `c`. -/
theorem average_three {a b c : K} (h : a + b + c = 1) (P Q R O : X) :
    average univ ![a, b, c] ![P, Q, R] =
      (a • (P -ᵥ O) + b • (Q -ᵥ O) + c • (R -ᵥ O)) +ᵥ O := by
  rw [average_eq (by simpa [Fin.sum_univ_three] using h) _ O]
  simp [pointFrom, vectorFrom, Fin.sum_univ_three]

end Combination

section Grouping
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- A sum over all indices can be taken group by group, because each index lies in exactly one of the
sets `I_j`. -/
theorem sum_groups {A : Type*} [AddCommMonoid A] {n k : ℕ} (I : Fin k → Finset (Fin n))
    (hdis : ∀ j j', j ≠ j' → Disjoint (I j) (I j')) (hcov : ∀ i, ∃ j, i ∈ I j) (g : Fin n → A) :
    ∑ j, ∑ i ∈ I j, g i = ∑ i, g i := by
  rw [← sum_biUnion fun j _ j' _ h => hdis j j' h]
  congr 1
  ext i
  simpa using hcov i

/-- Certifies `geo.affine.grouping.proof`. The sets `I_1, ..., I_k` are non-empty and disjoint, and
together they contain all indices. The first two conclusions are Step 1: the averages `M_j` and the
average of the `M_j` have weights with the sum 1. The third one is Step 2. -/
theorem grouping {n k : ℕ} (P : Fin n → X) (l : Fin n → K) (hl : ∑ i, l i = 1)
    (I : Fin k → Finset (Fin n)) (_hne : ∀ j, (I j).Nonempty)
    (hdis : ∀ j j', j ≠ j' → Disjoint (I j) (I j')) (hcov : ∀ i, ∃ j, i ∈ I j)
    (m : Fin k → K) (hm : ∀ j, m j = ∑ i ∈ I j, l i) (hm0 : ∀ j, m j ≠ 0)
    (M : Fin k → X) (hM : ∀ j, M j = average (I j) (fun i => l i / m j) P) :
    (∀ j, ∑ i ∈ I j, l i / m j = 1) ∧ ∑ j, m j = 1 ∧
      average univ l P = average univ m M := by
  have h1 : ∀ j, ∑ i ∈ I j, l i / m j = 1 := fun j => by
    rw [← sum_div, ← hm j, div_self (hm0 j)]
  have h2 : ∑ j, m j = 1 := by
    simp only [hm]
    rw [sum_groups I hdis hcov, hl]
  refine ⟨h1, h2, ?_⟩
  -- one origin `O` for all averages
  let O : X := Classical.arbitrary X
  have h3 : ∀ j, m j • (M j -ᵥ O) = ∑ i ∈ I j, l i • (P i -ᵥ O) := fun j => by
    have h4 : M j -ᵥ O = ∑ i ∈ I j, (l i / m j) • (P i -ᵥ O) := by
      rw [hM j, average_eq (h1 j) P O, pointFrom, vadd_vsub, vectorFrom]
    rw [h4, smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, mul_div_cancel₀ _ (hm0 j)]
  have h5 : ∑ j, m j • (M j -ᵥ O) = ∑ i, l i • (P i -ᵥ O) := by
    simp only [h3]
    exact sum_groups I hdis hcov _
  rw [average_eq hl P O, average_eq h2 M O, pointFrom, pointFrom, vectorFrom, vectorFrom, h5]

end Grouping

section Maps
variable (K : Type*) {V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y]

/-- `f` is affine: there is a linear map `L` with `f(P + v) = f(P) + L(v)` for all `P` and `v`. -/
def IsAffine (f : X → Y) : Prop := ∃ L : V →ₗ[K] W, ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P

/-- `f` respects the averages of `n` points: `f(∑ l_i P_i) = ∑ l_i f(P_i)` if `∑ l_i = 1`. For
`n = 0` this says nothing, since the empty sum is not 1. -/
def RespectsAverages (n : ℕ) (f : X → Y) : Prop :=
  ∀ (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 →
    f (average univ l P) = average univ l fun i => f (P i)

variable {K}

/-- A field with more than two elements has an element different from 0 and 1. -/
theorem exists_ne_zero_one (hK : 2 < ENat.card K) : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  by_contra h
  push Not at h
  have h1 : (Set.univ : Set K) ⊆ {0, 1} := fun a _ => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (h a ha)
  have h2 := (Set.encard_le_encard h1).trans ((Set.encard_insert_le {1} 0).trans_eq (by
    rw [Set.encard_singleton]; rfl : _ = (2 : ℕ∞)))
  rw [Set.encard_univ] at h2
  exact absurd hK (not_lt.2 h2)

/-- Step 1. An affine map respects all averages. -/
theorem IsAffine.respects {f : X → Y} (hf : IsAffine K f) (n : ℕ) : RespectsAverages K n f := by
  obtain ⟨L, hL⟩ := hf
  intro l P hl
  let O : X := Classical.arbitrary X
  have h1 : ∀ i, L (P i -ᵥ O) = f (P i) -ᵥ f O := fun i => by
    have h := hL O (P i -ᵥ O)
    rw [vsub_vadd] at h
    rw [h, vadd_vsub]
  rw [average_eq hl P O, average_eq hl _ (f O), pointFrom, hL, pointFrom, vectorFrom, vectorFrom,
    map_sum]
  simp only [map_smul, h1]

/-- Step 2. If `L(v) = f(O + v) - f(O)` respects sums and multiples, then `f` is affine. -/
theorem isAffine_of_origin {f : X → Y} (O : X)
    (hadd : ∀ v w : V, f ((v + w) +ᵥ O) -ᵥ f O = (f (v +ᵥ O) -ᵥ f O) + (f (w +ᵥ O) -ᵥ f O))
    (hsmul : ∀ (a : K) (v : V), f ((a • v) +ᵥ O) -ᵥ f O = a • (f (v +ᵥ O) -ᵥ f O)) :
    IsAffine K f := by
  let L : V →ₗ[K] W :=
    { toFun := fun v => f (v +ᵥ O) -ᵥ f O
      map_add' := hadd
      map_smul' := hsmul }
  have hO : ∀ v, f (v +ᵥ O) = L v +ᵥ f O := fun v => (vsub_vadd _ _).symm
  refine ⟨L, fun P v => ?_⟩
  -- `P = O + u`
  obtain ⟨u, rfl⟩ : ∃ u : V, P = u +ᵥ O := ⟨P -ᵥ O, (vsub_vadd P O).symm⟩
  rw [vadd_vadd, hO, hO, map_add, vadd_vadd]

/-- The second equation of Step 3: averages of two points give `L(a v) = a L(v)`. -/
theorem smul_of_two {f : X → Y} (hf : RespectsAverages K 2 f) (O : X) (a : K) (v : V) :
    f ((a • v) +ᵥ O) -ᵥ f O = a • (f (v +ᵥ O) -ᵥ f O) := by
  have hs : a + (1 - a) = 1 := by ring
  have h1 : average univ ![a, 1 - a] ![v +ᵥ O, O] = (a • v) +ᵥ O := by
    rw [average_two hs _ _ O]; simp
  have h2 := hf ![a, 1 - a] ![v +ᵥ O, O] (by simp [Fin.sum_univ_two])
  have h3 : (fun i => f ((![v +ᵥ O, O] : Fin 2 → X) i)) = ![f (v +ᵥ O), f O] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h3, average_two hs _ _ (f O)] at h2
  rw [h2, vadd_vsub]; simp

/-- Step 3. A map that respects all averages is affine. Averages of two and of three points are
used. -/
theorem isAffine_of_all {f : X → Y} (hf : ∀ n, RespectsAverages K n f) : IsAffine K f := by
  let O : X := Classical.arbitrary X
  refine isAffine_of_origin O (fun v w => ?_) (smul_of_two (hf 2) O)
  have hs : (1 : K) + 1 + -1 = 1 := by ring
  have h1 : average univ ![(1 : K), 1, -1] ![v +ᵥ O, w +ᵥ O, O] = (v + w) +ᵥ O := by
    rw [average_three hs _ _ _ O]; simp
  have h2 := hf 3 ![(1 : K), 1, -1] ![v +ᵥ O, w +ᵥ O, O] (by simp [Fin.sum_univ_three])
  have h3 : (fun i => f ((![v +ᵥ O, w +ᵥ O, O] : Fin 3 → X) i)) =
      ![f (v +ᵥ O), f (w +ᵥ O), f O] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h3, average_three hs _ _ _ (f O)] at h2
  rw [h2, vadd_vsub]; simp

/-- Step 4. If `K` has more than two elements, averages of two points are enough. -/
theorem isAffine_of_two (hK : 2 < ENat.card K) {f : X → Y} (hf : RespectsAverages K 2 f) :
    IsAffine K f := by
  let O : X := Classical.arbitrary X
  refine isAffine_of_origin O (fun v w => ?_) (smul_of_two hf O)
  obtain ⟨m, h0, h1⟩ := exists_ne_zero_one hK
  have h1' : 1 - m ≠ 0 := sub_ne_zero.2 h1.symm
  have hs : m + (1 - m) = 1 := by ring
  let P' : X := (m⁻¹ • v) +ᵥ O
  let Q' : X := ((1 - m)⁻¹ • w) +ᵥ O
  have h2 : average univ ![m, 1 - m] ![P', Q'] = (v + w) +ᵥ O := by
    rw [average_two hs _ _ O, vadd_vsub, vadd_vsub, smul_inv_smul₀ h0, smul_inv_smul₀ h1']
  have h3 := hf ![m, 1 - m] ![P', Q'] (by simp [Fin.sum_univ_two])
  have h4 : (fun i => f ((![P', Q'] : Fin 2 → X) i)) = ![f P', f Q'] := by
    ext i; fin_cases i <;> rfl
  rw [h2, h4, average_two hs _ _ (f O)] at h3
  -- `L(v + w) = m L(v / m) + (1 - m) L(w / (1 - m))`
  rw [h3, vadd_vsub, smul_of_two hf O, smul_of_two hf O, smul_inv_smul₀ h0, smul_inv_smul₀ h1']

/-- Certifies `geo.affine.map-averages.proof`, parts (a) and (b). -/
theorem map_averages (f : X → Y) :
    (IsAffine K f ↔ ∀ n, RespectsAverages K n f) ∧
    (2 < ENat.card K → (IsAffine K f ↔ RespectsAverages K 2 f)) :=
  ⟨⟨fun h n => h.respects n, isAffine_of_all⟩,
    fun hK => ⟨fun h => h.respects 2, isAffine_of_two hK⟩⟩

end Maps

end Arche.Lessons.First.G1Affine.Averages
