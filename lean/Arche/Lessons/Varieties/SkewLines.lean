import Arche.Lessons.Varieties.Grassmannian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Lines in `ℙ³` that meet given lines. A line is a two-dimensional subspace of `K⁴`. -/

namespace Arche.Lessons.Varieties.SkewLines

open MvPolynomial LinearAlgebra.Projectivization Arche.Lessons.Varieties.Shared
open Arche.Lessons.Varieties.Grassmannian

variable {K : Type*} [Field K]

/-- The coordinate `p₁₂, …, p₃₄` with the indices `a < b`, counted from `0`. -/
abbrev co (x : (Fin 2 ↪o Fin 4) → K) (a b : Fin 4) (h : a < b := by decide) : K := x (pair a b h)

/-- The expression of part (a). -/
def polar (x y : (Fin 2 ↪o Fin 4) → K) : K :=
  co x 0 1 * co y 2 3 - co x 0 2 * co y 1 3 + co x 0 3 * co y 1 2 +
    co x 1 2 * co y 0 3 - co x 1 3 * co y 0 2 + co x 2 3 * co y 0 1

/-- The quadratic form of the Plücker relation. -/
def quad (x : (Fin 2 ↪o Fin 4) → K) : K :=
  co x 0 1 * co x 2 3 - co x 0 2 * co x 1 3 + co x 0 3 * co x 1 2

/-- Two lines meet: they have a common point in `ℙ³`. -/
def Meet (L M : Submodule K (Fin 4 → K)) : Prop :=
  ∃ P : ℙ K (Fin 4 → K), P.submodule ≤ L ∧ P.submodule ≤ M

theorem meet_iff {L M : Submodule K (Fin 4 → K)} : Meet L M ↔ ∃ x, x ≠ 0 ∧ x ∈ L ∧ x ∈ M := by
  constructor
  · rintro ⟨P, h, h'⟩
    have : P.rep ∈ P.submodule := by
      rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
    exact ⟨P.rep, P.rep_ne_zero, h this, h' this⟩
  · rintro ⟨x, h0, h, h'⟩
    refine ⟨Projectivization.mk K x h0, ?_, ?_⟩ <;>
      rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

theorem coords_pair (A : Matrix (Fin 2) (Fin 4) K) (a b : Fin 4) (h : a < b) :
    coords A (pair a b h) = A 0 a * A 1 b - A 0 b * A 1 a := by
  have e0 : pair a b h 0 = a := rfl
  have e1 : pair a b h 1 = b := rfl
  simp [coords, minor, Matrix.det_fin_two, e0, e1]

/-- The determinant with the rows `u, v, u', v'`, expanded by the minors of the first two rows. -/
theorem expansion (A B : Matrix (Fin 2) (Fin 4) K) :
    (Matrix.of ![A 0, A 1, B 0, B 1]).det = polar (coords A) (coords B) := by
  simp only [polar, co, coords_pair]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem mem_iff {A : Matrix (Fin 2) (Fin 4) K} {L : Submodule K (Fin 4 → K)}
    (h : IsBasisMatrix A L) (x : Fin 4 → K) : x ∈ L ↔ ∃ a b : K, a • A 0 + b • A 1 = x := by
  rw [← h.2, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; rfl⟩
  · rintro ⟨a, b, e⟩; exact ⟨![a, b], by rw [← e, Fin.sum_univ_two]; rfl⟩

theorem basis_zero {A : Matrix (Fin 2) (Fin 4) K} {L : Submodule K (Fin 4 → K)}
    (h : IsBasisMatrix A L) {a b : K} (e : a • A 0 + b • A 1 = 0) : a = 0 ∧ b = 0 := by
  have := Fintype.linearIndependent_iff.1 h.1 ![a, b] (by rw [Fin.sum_univ_two]; exact e)
  exact ⟨this 0, this 1⟩

/-- Part (a). -/
theorem meet {L M : Submodule K (Fin 4 → K)} {A B : Matrix (Fin 2) (Fin 4) K}
    (hA : IsBasisMatrix A L) (hB : IsBasisMatrix B M) :
    Meet L M ↔ polar (coords A) (coords B) = 0 := by
  rw [meet_iff, ← expansion, ← Matrix.exists_vecMul_eq_zero_iff]
  have row : ∀ c : Fin 4 → K, Matrix.vecMul c (Matrix.of ![A 0, A 1, B 0, B 1]) =
      (c 0 • A 0 + c 1 • A 1) + (c 2 • B 0 + c 3 • B 1) := fun c => by
    ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; ring
  constructor
  · rintro ⟨x, h0, h, h'⟩
    obtain ⟨a, b, e⟩ := (mem_iff hA x).1 h
    obtain ⟨a', b', e'⟩ := (mem_iff hB x).1 h'
    refine ⟨![a, b, -a', -b'], fun z => h0 ?_, ?_⟩
    · have z0 : a = 0 := congrFun z 0
      have z1 : b = 0 := congrFun z 1
      rw [← e, z0, z1]; simp
    · rw [row]
      change (a • A 0 + b • A 1) + (-a' • B 0 + -b' • B 1) = 0
      rw [e, ← e', neg_smul, neg_smul]; abel
  · rintro ⟨c, c0, hc⟩
    rw [row] at hc
    refine ⟨c 0 • A 0 + c 1 • A 1, fun z => c0 ?_, (mem_iff hA _).2 ⟨_, _, rfl⟩, ?_⟩
    · rw [z, zero_add] at hc
      obtain ⟨e0, e1⟩ := basis_zero hA z
      obtain ⟨e2, e3⟩ := basis_zero hB hc
      ext i; fin_cases i <;> assumption
    · rw [eq_neg_of_add_eq_zero_left hc]
      exact neg_mem ((mem_iff hB _).2 ⟨_, _, rfl⟩)

/-- `polar x` as a linear form in the second argument. -/
def polarMap : ((Fin 2 ↪o Fin 4) → K) →ₗ[K] ((Fin 2 ↪o Fin 4) → K) →ₗ[K] K :=
  LinearMap.mk₂ K polar (fun x x' y => by simp only [polar, co, Pi.add_apply]; ring)
    (fun c x y => by simp only [polar, co, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [polar, co, Pi.add_apply]; ring)
    (fun c x y => by simp only [polar, co, Pi.smul_apply, smul_eq_mul]; ring)

theorem all_pairs (J : Fin 2 ↪o Fin 4) : J = pair 0 1 (by decide) ∨ J = pair 0 2 (by decide) ∨
    J = pair 0 3 (by decide) ∨ J = pair 1 2 (by decide) ∨ J = pair 1 3 (by decide) ∨
    J = pair 2 3 (by decide) := by
  have lt : J 0 < J 1 := J.strictMono (by decide)
  have e : J = pair (J 0) (J 1) lt := by ext i; fin_cases i <;> rfl
  rw [e]
  generalize J 0 = a at lt
  generalize J 1 = b at lt
  clear e
  fin_cases a <;> fin_cases b <;> first | exact absurd lt (by decide) | simp

/-- The linear forms of independent vectors are independent. -/
theorem polarMap_injective : Function.Injective (polarMap (K := K)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x h
  have key : ∀ y, polar x y = 0 := fun y => LinearMap.congr_fun h y
  have ne : ∀ {a b c d : Fin 4} (h : a < b) (h' : c < d), (a, b) ≠ (c, d) →
      pair a b h ≠ pair c d h' := fun h h' n e => n (Prod.ext
        (DFunLike.congr_fun e 0) (DFunLike.congr_fun e 1))
  funext J
  have k1 := key (Pi.single (pair 0 1 (by decide)) 1)
  have k2 := key (Pi.single (pair 0 2 (by decide)) 1)
  have k3 := key (Pi.single (pair 0 3 (by decide)) 1)
  have k4 := key (Pi.single (pair 1 2 (by decide)) 1)
  have k5 := key (Pi.single (pair 1 3 (by decide)) 1)
  have k6 := key (Pi.single (pair 2 3 (by decide)) 1)
  simp [polar, co, ne] at k1 k2 k3 k4 k5 k6
  rcases all_pairs J with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Four independent linear equations in six unknowns define a space of dimension two. -/
theorem solutions {p : Fin 4 → (Fin 2 ↪o Fin 4) → K} (hp : LinearIndependent K p) :
    ∃ u v : (Fin 2 ↪o Fin 4) → K, (∀ s t : K, s • u + t • v = 0 → s = 0 ∧ t = 0) ∧
      ∀ x, (∀ i, polar (p i) x = 0) ↔ ∃ s t : K, s • u + t • v = x := by
  let T : ((Fin 2 ↪o Fin 4) → K) →ₗ[K] Fin 4 → K := LinearMap.pi fun i => polarMap (p i)
  have li : LinearIndependent K fun i => polarMap (p i) :=
    hp.map' polarMap (LinearMap.ker_eq_bot.2 polarMap_injective)
  have surj : LinearMap.range T = ⊤ := by
    by_contra hn
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hn)
    have z := Fintype.linearIndependent_iff.1 li (fun i => f (Pi.single i 1)) (by
      ext1 x
      have : f (T x) = 0 := hf ⟨x, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ f] at this
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm])
    refine f0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using z i
  have dim := LinearMap.finrank_range_add_finrank_ker T
  rw [surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
    card_increasing] at dim
  have dim2 : Module.finrank K (LinearMap.ker T) = 2 := by
    have : Nat.choose 4 2 = 6 := rfl
    omega
  let b := Module.finBasisOfFinrankEq K _ dim2
  refine ⟨b 0, b 1, fun s t h => ?_, fun x => ?_⟩
  · have := Fintype.linearIndependent_iff.1 b.linearIndependent ![s, t]
      (by rw [Fin.sum_univ_two]; exact Subtype.ext h)
    exact ⟨this 0, this 1⟩
  · have mem : (∀ i, polar (p i) x = 0) ↔ x ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [mem]
    constructor
    · intro hx
      have := b.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at this
      exact ⟨_, _, congrArg Subtype.val this⟩
    · rintro ⟨s, t, rfl⟩
      exact add_mem (Submodule.smul_mem _ _ (b 0).2) (Submodule.smul_mem _ _ (b 1).2)

theorem quad_line (u v : (Fin 2 ↪o Fin 4) → K) (s t : K) :
    quad (s • u + t • v) = quad u * s ^ 2 + polar u v * (s * t) + quad v * t ^ 2 := by
  simp only [quad, polar, co, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- A form of degree two in two variables has a zero. -/
theorem exists_zero [IsAlgClosed K] (a b c : K) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ a * s ^ 2 + b * (s * t) + c * t ^ 2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, .inl one_ne_zero, by simp [ha]⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_root
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
      (by rw [Polynomial.degree_quadratic ha]; decide)
    refine ⟨s, 1, .inr one_ne_zero, ?_⟩
    simpa [Polynomial.IsRoot] using hs

/-- If it has three different zeros, it is `0`. -/
theorem three_zeros {a b c : K} {s t : Fin 3 → K}
    (h : ∀ i, a * s i ^ 2 + b * (s i * t i) + c * t i ^ 2 = 0)
    (d : ∀ i j, i ≠ j → s i * t j - s j * t i ≠ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have D : (s 0 * t 1 - s 1 * t 0) * (s 0 * t 2 - s 2 * t 0) * (s 1 * t 2 - s 2 * t 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (d 0 1 (by decide)) (d 0 2 (by decide))) (d 1 2 (by decide))
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  refine ⟨(mul_eq_zero.1 (b := _) ?_).resolve_right D, (mul_eq_zero.1 (b := _) ?_).resolve_right D,
    (mul_eq_zero.1 (b := _) ?_).resolve_right D⟩
  · linear_combination (s 1 * t 1 * t 2 ^ 2 - s 2 * t 2 * t 1 ^ 2) * h0 -
      (s 0 * t 0 * t 2 ^ 2 - s 2 * t 2 * t 0 ^ 2) * h1 +
      (s 0 * t 0 * t 1 ^ 2 - s 1 * t 1 * t 0 ^ 2) * h2
  · linear_combination -(s 1 ^ 2 * t 2 ^ 2 - s 2 ^ 2 * t 1 ^ 2) * h0 +
      (s 0 ^ 2 * t 2 ^ 2 - s 2 ^ 2 * t 0 ^ 2) * h1 - (s 0 ^ 2 * t 1 ^ 2 - s 1 ^ 2 * t 0 ^ 2) * h2
  · linear_combination (s 1 ^ 2 * (s 2 * t 2) - s 2 ^ 2 * (s 1 * t 1)) * h0 -
      (s 0 ^ 2 * (s 2 * t 2) - s 2 ^ 2 * (s 0 * t 0)) * h1 +
      (s 0 ^ 2 * (s 1 * t 1) - s 1 ^ 2 * (s 0 * t 0)) * h2

/-- The lines that meet all four. -/
def transversals (L : Fin 4 → Subspaces K 2 4) : Set (Subspaces K 2 4) :=
  {M | ∀ i, Meet (L i).1 M.1}

/-- Part (b). -/
theorem count [IsAlgClosed K] (L : Fin 4 → Subspaces K 2 4) (A : Fin 4 → Matrix (Fin 2) (Fin 4) K)
    (hA : ∀ i, IsBasisMatrix (A i) (L i).1) (li : LinearIndependent K fun i => coords (A i)) :
    (transversals L).Nonempty ∧
      ((transversals L).Infinite ∨ (transversals L).ncard = 1 ∨ (transversals L).ncard = 2) := by
  obtain ⟨u, v, ind, sol⟩ := solutions li
  -- the solutions are the points of the line on the quadric
  have get : ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) → quad (s • u + t • v) = 0 →
      ∃ M ∈ transversals L, ∃ B, IsBasisMatrix B M.1 ∧ coords B = s • u + t • v := by
    intro s t h0 hq
    have ne : s • u + t • v ≠ 0 := fun e => by
      obtain ⟨e1, e2⟩ := ind s t e
      exact h0.elim (fun h => h e1) fun h => h e2
    obtain ⟨M, B, hB, e⟩ := (quadric_iff ne).1 (by simpa [quadricForm, quad, co] using hq)
    exact ⟨⟨M, hB.finrank⟩, fun i => (meet (hA i) hB).2 (by rw [← e]; exact (sol _).2 ⟨s, t, rfl⟩ i),
      B, hB, e.symm⟩
  have param : ∀ M ∈ transversals L, ∃ s t : K, ∃ B, IsBasisMatrix B M.1 ∧
      coords B = s • u + t • v ∧ quad (s • u + t • v) = 0 := by
    intro M hM
    obtain ⟨B, hB⟩ := isBasisMatrix_exists M.2
    obtain ⟨s, t, e⟩ := (sol (coords B)).1 fun i => (meet (hA i) hB).1 (hM i)
    refine ⟨s, t, B, hB, e.symm, ?_⟩
    rw [e]
    simpa [quadricForm, quad, co] using (quadric_iff (coords_ne_zero hB.1)).2 ⟨_, B, hB, rfl⟩
  have same : ∀ {M M' : Subspaces K 2 4} {B B' : Matrix (Fin 2) (Fin 4) K}, IsBasisMatrix B M.1 → IsBasisMatrix B' M'.1 →
      ∀ c : K, coords B' = c • coords B → M = M' := by
    intro M M' B B' hB hB' c e
    refine Subtype.ext (determines hB hB' (c := c) ?_ fun J => congrFun e J)
    rintro rfl
    exact coords_ne_zero hB'.1 (by rw [e, zero_smul])
  have nonempty : (transversals L).Nonempty := by
    obtain ⟨s, t, h0, h⟩ := exists_zero (quad u) (polar u v) (quad v)
    obtain ⟨M, hM, -⟩ := get s t h0 (by rw [quad_line, h])
    exact ⟨M, hM⟩
  refine ⟨nonempty, ?_⟩
  by_cases inf : (transversals L).Infinite
  · exact .inl inf
  right
  have fin := Set.not_infinite.1 inf
  have pos := (Set.ncard_pos fin).2 nonempty
  suffices (transversals L).ncard ≤ 2 by omega
  by_contra! three
  obtain ⟨M0, h0, M1, h1, M2, h2, n01, n02, n12⟩ := (Set.two_lt_ncard fin).1 three
  let M : Fin 3 → Subspaces K 2 4 := ![M0, M1, M2]
  have hM : ∀ i, M i ∈ transversals L := fun i => by fin_cases i <;> assumption
  have nM : ∀ i j, i ≠ j → M i ≠ M j := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | assumption | exact Ne.symm ‹_›
  choose s t B hB eB qB using fun i => param (M i) (hM i)
  -- then the form is zero, and all points of the line are solutions
  obtain ⟨q0, q1, q2⟩ := three_zeros (a := quad u) (b := polar u v) (c := quad v) (s := s) (t := t)
    (fun i => by rw [← quad_line]; exact qB i) (fun i j ne e => by
      have nz : s i ≠ 0 ∨ t i ≠ 0 := by
        by_contra! h
        exact coords_ne_zero (hB i).1 (by rw [eB, h.1, h.2]; simp)
      rcases nz with h | h
      · refine nM i j ne (same (hB i) (hB j) (s j / s i) ?_)
        have : t j = s j / s i * t i := by field_simp; linear_combination e
        rw [eB, eB, smul_add, smul_smul, smul_smul, ← this, div_mul_cancel₀ _ h]
      · refine nM i j ne (same (hB i) (hB j) (t j / t i) ?_)
        have : s j = t j / t i * s i := by field_simp; linear_combination -e
        rw [eB, eB, smul_add, smul_smul, smul_smul, ← this, div_mul_cancel₀ _ h])
  choose N hN C hC eC using fun t : K => get 1 t (.inl one_ne_zero)
    (by rw [quad_line, q0, q1, q2]; ring)
  refine inf (Set.infinite_of_injective_forall_mem (f := N) (fun a b e => ?_) hN)
  obtain ⟨c, -, hc⟩ := change (hC a) (e ▸ hC b)
  have hc : coords (C b) = c • coords (C a) := funext fun J => hc J
  rw [eC, eC] at hc
  have := ind (1 - c) (b - c * a) (by
    have e : (1 - c) • u + (b - c * a) • v =
        ((1 : K) • u + b • v) - c • ((1 : K) • u + a • v) := by module
    rw [e, hc, sub_self])
  linear_combination -this.2 + a * this.1

/-- x.geo.varieties.skew-lines.solution. Part (a) for lines with any bases, and part (b): the
number of lines that meet all four is `1`, `2` or infinite. -/
theorem skewLines (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ (L M : Subspaces K 2 4) (A B : Matrix (Fin 2) (Fin 4) K), IsBasisMatrix A L.1 →
      IsBasisMatrix B M.1 → (Meet L.1 M.1 ↔ polar (coords A) (coords B) = 0)) ∧
    ∀ (L : Fin 4 → Subspaces K 2 4) (A : Fin 4 → Matrix (Fin 2) (Fin 4) K),
      (∀ i, IsBasisMatrix (A i) (L i).1) → (LinearIndependent K fun i => coords (A i)) →
      (transversals L).Nonempty ∧
        ((transversals L).Infinite ∨ (transversals L).ncard = 1 ∨ (transversals L).ncard = 2) :=
  ⟨fun _ _ _ _ => meet, count⟩

end Arche.Lessons.Varieties.SkewLines
