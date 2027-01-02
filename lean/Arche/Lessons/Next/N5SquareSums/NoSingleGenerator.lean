import Arche.Lessons.Quaternions.HurwitzFourSquares
import Mathlib

/-! A left ideal of the quaternions with integer coordinates that has no single generator. -/

namespace Arche.Lessons.Next.N5SquareSums.NoSingleGenerator

open Quaternion Matrix

/-- The ring of the quaternions with integer coordinates. -/
abbrev Λ : Type := ℍ[ℤ]

/-- `ω = 1 + i + j + k`. -/
def ω : Λ := ⟨1, 1, 1, 1⟩

/-- All four coordinates are even, or all are odd. -/
def Same (q : Λ) : Prop :=
  (Even q.re ∧ Even q.imI ∧ Even q.imJ ∧ Even q.imK) ∨
  (Odd q.re ∧ Odd q.imI ∧ Odd q.imJ ∧ Odd q.imK)

lemma same_iff (q : Λ) : Same q ↔
    q.re % 2 = q.imI % 2 ∧ q.re % 2 = q.imJ % 2 ∧ q.re % 2 = q.imK % 2 := by
  simp only [Same, Int.even_iff, Int.odd_iff]
  omega

/-- The products `iω`, `jω`, `kω`. -/
lemma products : (⟨0,1,0,0⟩ : Λ) * ω = ⟨-1,1,-1,1⟩ ∧ (⟨0,0,1,0⟩ : Λ) * ω = ⟨-1,1,1,-1⟩ ∧
    (⟨0,0,0,1⟩ : Λ) * ω = ⟨-1,-1,1,1⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [ω]

lemma same_add {p q : Λ} (hp : Same p) (hq : Same q) : Same (p+q) := by
  rw [same_iff] at *
  simp only [re_add, imI_add, imJ_add, imK_add]
  omega

lemma same_smul (n : ℤ) {q : Λ} (hq : Same q) : Same ((n:Λ)*q) := by
  rcases hq with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · left; simp [a, b, c, d]
  · rcases Int.even_or_odd n with h | h
    · left; simp [h]
    · right; simp [h, a, b, c, d]

/-- `qω ∈ I` for all `q ∈ Λ`. -/
lemma mul_ω (q : Λ) : Same (q*ω) := by
  have e : q*ω = (q.re:Λ)*ω + (q.imI:Λ)*((⟨0,1,0,0⟩:Λ)*ω) + (q.imJ:Λ)*((⟨0,0,1,0⟩:Λ)*ω) +
      (q.imK:Λ)*((⟨0,0,0,1⟩:Λ)*ω) := by
    ext <;> simp [ω] <;> ring
  rw [e, products.1, products.2.1, products.2.2]
  refine same_add (same_add (same_add ?_ ?_) ?_) ?_ <;> apply same_smul <;> right <;>
    simp [ω]

lemma mul_two (q : Λ) : Same (q*2) := by
  have e : q*2 = q+q := _root_.mul_two q
  left
  rw [e]
  simp

/-- The elements of `I` are the elements `p·2 + q·ω`. -/
lemma same_iff_exists (x : Λ) : Same x ↔ ∃ p q : Λ, x = p*2 + q*ω := by
  constructor
  · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩)
    · refine ⟨⟨a,b,c,d⟩, 0, ?_⟩
      rw [_root_.mul_two]
      ext <;> simp [ha, hb, hc, hd]
    · refine ⟨⟨a,b,c,d⟩, 1, ?_⟩
      rw [_root_.mul_two]
      ext <;> simp [ha, hb, hc, hd, ω] <;> ring
  · rintro ⟨p, q, rfl⟩
    exact same_add (mul_two p) (mul_ω q)

/-- The left ideal `I`. -/
def I : Ideal Λ where
  carrier := {q | Same q}
  add_mem' := same_add
  zero_mem' := by left; simp
  smul_mem' := by
    intro r x hx
    obtain ⟨p, q, rfl⟩ := (same_iff_exists x).mp hx
    exact (same_iff_exists _).mpr ⟨r*p, r*q, by rw [smul_eq_mul, mul_add, mul_assoc, mul_assoc]⟩

lemma I_eq : I = Ideal.span {2, ω} := by
  ext x
  rw [Ideal.mem_span_pair]
  exact (same_iff_exists x).trans (by simp only [eq_comm])

/-! ### Indices -/

/-- The map `q ↦ qδ`. -/
def right (δ : Λ) : Λ →ₗ[ℤ] Λ := LinearMap.mulRight ℤ δ

/-- The basis `1, i, j, k`. -/
noncomputable def B : Module.Basis (Fin 4) ℤ Λ := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

/-- The matrix of `q ↦ qδ`. -/
def M (δ : Λ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![δ.re, -δ.imI, -δ.imJ, -δ.imK;
     δ.imI, δ.re, δ.imK, -δ.imJ;
     δ.imJ, -δ.imK, δ.re, δ.imI;
     δ.imK, δ.imJ, -δ.imI, δ.re]

lemma B_apply (j : Fin 4) : B j = ⟨(Pi.single j 1 : Fin 4 → ℤ) 0, (Pi.single j 1 : Fin 4 → ℤ) 1,
    (Pi.single j 1 : Fin 4 → ℤ) 2, (Pi.single j 1 : Fin 4 → ℤ) 3⟩ := by
  rw [B, QuaternionAlgebra.basisOneIJK, Module.Basis.coe_ofEquivFun]
  rfl

lemma matrix (δ : Λ) : LinearMap.toMatrix B B (right δ) = M δ := by
  ext i j
  rw [LinearMap.toMatrix_apply, B_apply]
  fin_cases j <;> fin_cases i <;> simp [B, right, M]

/-- The map multiplies all lengths by `√N(δ)`. -/
lemma lengths (δ : Λ) : (M δ)ᵀ * M δ = normSq δ • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_four, normSq_def'] <;> ring

/-- So it multiplies volumes by `N(δ)²`. -/
lemma volumes (δ : Λ) : (LinearMap.det (right δ)).natAbs = (normSq δ).natAbs^2 := by
  rw [← LinearMap.det_toMatrix B, matrix]
  have h := congrArg Matrix.det (lengths δ)
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at h
  have h := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_pow, ← sq] at h
  exact Nat.pow_left_injective two_ne_zero (h.trans (pow_mul _ 2 2))

/-- `Λδ` has the index `N(δ)²` in `Λ`. -/
theorem index_span {δ : Λ} (hδ : δ ≠ 0) :
    (Ideal.span {δ}).toAddSubgroup.index = (normSq δ).natAbs^2 := by
  have inj : Function.Injective (right δ) := fun p q h => mul_right_cancel₀ hδ h
  have e := Submodule.natAbs_det_equiv (LinearMap.range (right δ))
    (LinearEquiv.ofInjective (right δ) inj)
  have same : (LinearMap.range (right δ)).toAddSubgroup = (Ideal.span {δ}).toAddSubgroup := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Ideal.mem_span_singleton']
    rfl
  rw [← volumes, ← same]
  exact e.symm

lemma two_eq : (2:Λ) = ⟨2,0,0,0⟩ := by
  rw [← one_add_one_eq_two]
  ext <;> simp

lemma two_ne : (2:Λ) ≠ 0 := by
  rw [two_eq]
  intro h
  simpa using congrArg QuaternionAlgebra.re h

/-- `2Λ` has the index `16`. -/
lemma index_two : (Ideal.span {(2:Λ)}).toAddSubgroup.index = 16 := by
  rw [index_span two_ne]
  have : normSq (2:Λ) = 4 := by
    rw [two_eq, normSq_def']; norm_num
  rw [this]; rfl

lemma mem_two (x : Λ) : x ∈ Ideal.span {(2:Λ)} ↔
    x.re % 2 = 0 ∧ x.imI % 2 = 0 ∧ x.imJ % 2 = 0 ∧ x.imK % 2 = 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [_root_.mul_two]
    simp only [re_add, imI_add, imJ_add, imK_add]
    omega
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨x.re/2, x.imI/2, x.imJ/2, x.imK/2⟩, ?_⟩
    rw [_root_.mul_two]
    ext <;> simp only [re_add, imI_add, imJ_add, imK_add] <;> omega

lemma two_le : Ideal.span {(2:Λ)} ≤ I := by
  intro x hx
  rw [mem_two] at hx
  exact (same_iff x).mpr (by omega)

/-- `2Λ` has the index `2` in `I`: an element of `I` or its sum with `ω` is a multiple of `2`. -/
lemma index_in : (Ideal.span {(2:Λ)}).toAddSubgroup.relIndex I.toAddSubgroup = 2 := by
  refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨ω, ?_, ?_, fun x hx => ?_⟩
  · exact (same_iff ω).mpr (by decide)
  · intro h
    exact absurd ((mem_two ω).mp h).1 (by decide)
  · have hx := (same_iff x).mp hx
    simp only [Submodule.mem_toAddSubgroup, mem_two, re_add, imI_add, imJ_add, imK_add,
      show ω.re = 1 from rfl, show ω.imI = 1 from rfl, show ω.imJ = 1 from rfl,
      show ω.imK = 1 from rfl]
    omega

/-- `I` has the index `8`. -/
lemma index_I : I.toAddSubgroup.index = 8 := by
  have h := AddSubgroup.relIndex_mul_index (H := (Ideal.span {(2:Λ)}).toAddSubgroup)
    (K := I.toAddSubgroup) two_le
  rw [index_in, index_two] at h
  omega

/-- `I` has no single generator, because `8` is not a square. -/
theorem noGenerator : ¬ ∃ δ : Λ, I = Ideal.span {δ} := by
  rintro ⟨δ, h⟩
  have ne : δ ≠ 0 := by
    rintro rfl
    have two : (2:Λ) ∈ I := two_le (Ideal.mem_span_singleton_self _)
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at two
    exact two_ne two
  have e := index_span ne
  rw [← h, index_I] at e
  have : (normSq δ).natAbs ≤ 2 := by nlinarith
  interval_cases (normSq δ).natAbs <;> omega

/-! ### What the halves change -/

open Arche.Lessons.Quaternions.HurwitzFourSquares (H mulH addH) in
/-- In `𝓗` the number `ω` is `2·½(1+i+j+k)`, and `2` alone generates the left ideal that belongs to
`2` and `ω`. -/
theorem halves : H (⟨1/2,1/2,1/2,1/2⟩ : ℍ) ∧
    (⟨1,1,1,1⟩ : ℍ) = 2*⟨1/2,1/2,1/2,1/2⟩ ∧ (⟨1,1,1,1⟩ : ℍ) = ⟨1/2,1/2,1/2,1/2⟩*2 ∧
    ∀ x : ℍ, (∃ p q, H p ∧ H q ∧ x = p*2 + q*⟨1,1,1,1⟩) ↔ ∃ p, H p ∧ x = p*2 := by
  have h : H (⟨1/2,1/2,1/2,1/2⟩ : ℍ) := ⟨1, 0, 0, 0, by ext <;> simp⟩
  have a : (⟨1,1,1,1⟩ : ℍ) = 2*⟨1/2,1/2,1/2,1/2⟩ := by
    rw [_root_.two_mul]; ext <;> simp <;> norm_num
  have b : (⟨1,1,1,1⟩ : ℍ) = ⟨1/2,1/2,1/2,1/2⟩*2 := by
    rw [_root_.mul_two]; ext <;> simp <;> norm_num
  refine ⟨h, a, b, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p + q*⟨1/2,1/2,1/2,1/2⟩, addH hp (mulH hq h), by rw [b, add_mul, mul_assoc]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, 0, hp, ⟨0, 0, 0, 0, by ext <;> simp⟩, by simp⟩

/-- nt.counting-squares.eg-no-single-generator. The quaternions with integer coordinates that are all
even or all odd form the left ideal `Λ·2 + Λ·ω`; the products `iω`, `jω`, `kω` are as stated. It has
the index `8` in `Λ`, since `2Λ` has the index `16` and the index `2` in it; `Λδ` has the index
`N(δ)²` for `δ ≠ 0`; so no single element generates it. In the ring with the halves `2` generates the
left ideal that belongs to `2` and `ω`. -/
theorem noSingleGenerator :
    ((∀ q : Λ, q ∈ I ↔ Same q) ∧ I = Ideal.span {2, ω} ∧
      (∀ q : Λ, Same q ↔ ∃ a b : Λ, q = a*2 + b*ω) ∧
      ((⟨0,1,0,0⟩ : Λ) * ω = ⟨-1,1,-1,1⟩ ∧ (⟨0,0,1,0⟩ : Λ) * ω = ⟨-1,1,1,-1⟩ ∧
        (⟨0,0,0,1⟩ : Λ) * ω = ⟨-1,-1,1,1⟩)) ∧
    (I.toAddSubgroup.index = 8 ∧ (Ideal.span {(2:Λ)}).toAddSubgroup.index = 16 ∧
      Ideal.span {(2:Λ)} ≤ I ∧
      (Ideal.span {(2:Λ)}).toAddSubgroup.relIndex I.toAddSubgroup = 2 ∧
      (∀ δ : Λ, δ ≠ 0 →
        (Ideal.span {δ}).toAddSubgroup.index = (normSq δ).natAbs^2) ∧
      ¬ ∃ δ : Λ, I = Ideal.span {δ}) ∧
    ((⟨1,1,1,1⟩ : ℍ) = 2*⟨1/2,1/2,1/2,1/2⟩ ∧
      ∀ x : ℍ, (∃ p q, Quaternions.HurwitzFourSquares.H p ∧ Quaternions.HurwitzFourSquares.H q ∧
        x = p*2 + q*⟨1,1,1,1⟩) ↔ ∃ p, Quaternions.HurwitzFourSquares.H p ∧ x = p*2) :=
  ⟨⟨fun _ => Iff.rfl, I_eq, same_iff_exists, products⟩,
    ⟨index_I, index_two, two_le, index_in, fun _ => index_span, noGenerator⟩,
    halves.2.1, halves.2.2.2⟩

end Arche.Lessons.Next.N5SquareSums.NoSingleGenerator
