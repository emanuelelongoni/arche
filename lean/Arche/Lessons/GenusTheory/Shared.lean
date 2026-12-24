import Mathlib
import Arche.Lessons.QuadraticIdeals.Forms

/-! Ideals of the ring of integers of an imaginary quadratic field and their forms, for the
certificates of the family `nt-genus`. The ring is `ℤ[ω]` with `ω² = dω - k`, of discriminant
`D = d² - 4k`; it is the ring of integers of `ℚ(√D)` if `D` is a fundamental discriminant. -/

namespace Arche.Lessons.GenusTheory.Shared
open QuadraticAlgebra Ideal Module
open Arche.Lessons.QuadraticIdeals
open Arche.Lessons.QuadraticIdeals.Forms (Form eval)
noncomputable section

/-- The ring `ℤ[ω]` with `ω² = dω - k`. -/
abbrev R (d k : ℤ) := QuadraticAlgebra ℤ (-k) d

/-- `D = d² - 4k` is the discriminant of an imaginary quadratic field. -/
class Disc (d k : ℤ) : Prop where
  fund : Int.IsFundamentalDiscr (d ^ 2 - 4 * k)
  neg : d ^ 2 - 4 * k < 0

variable {d k : ℤ}

lemma discr_eq : discr (-k) d = d ^ 2 - 4 * k := by rw [discr_def]; ring

instance [h : Disc d k] : Fact (Int.IsFundamentalDiscr (discr (-k) d)) := ⟨discr_eq ▸ h.fund⟩

instance [h : Disc d k] : Fact (¬ IsSquare (discr (-k) d)) := ⟨fun s => by
  have := s.nonneg
  rw [discr_eq] at this
  exact absurd h.neg (not_lt.mpr this)⟩

instance [Disc d k] : IsDedekindDomain (R d k) := by
  let : Ring.DimensionLEOne (R d k) := Ring.DimensionLEOne.of_isIntegral ℤ (R d k)
  let : IsNoetherianRing (R d k) := IsNoetherianRing.of_finite ℤ (R d k)
  exact {}

instance [Disc d k] : Ring.HasFiniteQuotients (R d k) :=
  ⟨fun {I} => finiteQuotientOfFreeOfNeBot I⟩

/-- The norm of an element, an integer. -/
abbrev nm (z : R d k) : ℤ := QuadraticAlgebra.norm z

/-- The norm of an element in coordinates. -/
lemma norm_coord (z : R d k) : nm z = Forms.N d k z.re z.im := by
  rw [nm, norm_def, Forms.N]; ring

lemma norm_pos [h : Disc d k] {z : R d k} (hz : z ≠ 0) : 0 < nm z := by
  rw [norm_coord, Forms.N]
  have := h.neg
  by_cases y : z.im = 0
  · have : z.re ≠ 0 := fun e => hz (QuadraticAlgebra.ext e y)
    rw [y]; have := sq_pos_of_ne_zero this; nlinarith
  · have := sq_pos_of_ne_zero y
    nlinarith [sq_nonneg (2 * z.re + d * z.im), mul_pos (neg_pos.mpr h.neg) this]

lemma absNorm_elem [Disc d k] (z : R d k) : (absNorm (span {z}) : ℤ) = nm z := by
  rw [absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]
  by_cases h : z = 0
  · simp [h]
  · exact Int.natAbs_of_nonneg (norm_pos h).le

lemma absNorm_pos [Disc d k] {I : Ideal (R d k)} (h : I ≠ ⊥) : 0 < absNorm I :=
  Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr h)

/-- `α, β` is a basis of the ideal `I` over `ℤ` with `Im(β/α) > 0`; the imaginary part of `β/α`
has the sign of the coordinate of `β ᾱ` at `ω`. -/
def IsBasis (I : Ideal (R d k)) (α β : R d k) : Prop :=
  (∀ z, z ∈ I ↔ ∃ x y : ℤ, z = x * α + y * β) ∧ 0 < (β * star α).im

/-- `f` is the form `N(αx+βy)/N(I)` for an oriented basis `α, β` of `I`. -/
def Belongs [Disc d k] {D : ℤ} (f : Form D) (I : Ideal (R d k)) : Prop :=
  ∃ α β, IsBasis I α β ∧ ∀ x y : ℤ, nm ((x : R d k) * α + (y : R d k) * β) = absNorm I * eval f x y

/-- The coordinates of a pair of elements. -/
def pair (α β : R d k) : Forms.Pair := ⟨α.re, α.im, β.re, β.im⟩

lemma orient (α β : R d k) : (β * star α).im = Forms.det (pair α β) := by
  simp [Forms.det, pair]; ring

/-- The index of the lattice of a basis is its determinant. -/
lemma IsBasis.det [Disc d k] {I : Ideal (R d k)} {α β : R d k} (h : IsBasis I α β) :
    Forms.det (pair α β) = absNorm I := by
  have ho := h.2
  rw [orient] at ho
  have mα : α ∈ I := (h.1 α).mpr ⟨1, 0, by simp⟩
  have mβ : β ∈ I := (h.1 β).mpr ⟨0, 1, by simp⟩
  let v : Fin 2 → I := ![⟨α, mα⟩, ⟨β, mβ⟩]
  have li : LinearIndependent ℤ v := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e' : (s : R d k) * α + t * β = 0 := by
      have := congrArg (Subtype.val) e
      simpa [v, zsmul_eq_mul] using this
    have e1 := congrArg re e'
    have e2 := congrArg im e'
    simp at e1 e2
    simp only [Forms.det, pair] at ho
    constructor
    · apply mul_right_cancel₀ ho.ne'
      linear_combination β.im * e1 - β.re * e2
    · apply mul_right_cancel₀ ho.ne'
      linear_combination α.re * e2 - α.im * e1
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨z, hz⟩ -
    obtain ⟨x, y, e⟩ := (h.1 z).mp hz
    have : (⟨z, hz⟩ : I) = x • v 0 + y • v 1 := by
      apply Subtype.ext
      simpa [v, zsmul_eq_mul] using e
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have key := natAbs_det_basis_change (QuadraticAlgebra.basis (-k) d) I (Basis.mk li sp)
  rw [Basis.det_apply, Matrix.det_fin_two] at key
  simp only [Basis.toMatrix_apply, Function.comp, Basis.mk_apply, v, basis_repr_apply] at key
  simp at key
  rw [← key, Int.natAbs_of_nonneg]
  · simp only [Forms.det, pair]; ring
  · simp only [Forms.det, pair] at ho; linarith

/-- Every nonzero ideal has an oriented basis. -/
lemma exists_basis [Disc d k] (I : Ideal (R d k)) (h : I ≠ ⊥) : ∃ α β, IsBasis I α β := by
  let b := I.selfBasis (QuadraticAlgebra.basis (-k) d) h
  have mem (z : R d k) : z ∈ I ↔ ∃ x y : ℤ, z = x * (b 0 : R d k) + y * (b 1 : R d k) := by
    constructor
    · intro hz
      have := b.sum_repr ⟨z, hz⟩
      rw [Fin.sum_univ_two] at this
      refine ⟨b.repr ⟨z, hz⟩ 0, b.repr ⟨z, hz⟩ 1, ?_⟩
      have := congrArg Subtype.val this
      simpa [zsmul_eq_mul] using this.symm
    · rintro ⟨x, y, rfl⟩
      exact I.add_mem (I.mul_mem_left _ (b 0).2) (I.mul_mem_left _ (b 1).2)
  have key := natAbs_det_basis_change (QuadraticAlgebra.basis (-k) d) I b
  rw [Basis.det_apply, Matrix.det_fin_two] at key
  simp only [Basis.toMatrix_apply, Function.comp, basis_repr_apply] at key
  simp at key
  have ne := (absNorm_pos h).ne'
  rcases lt_trichotomy ((b 1 : R d k) * star (b 0 : R d k)).im 0 with s | s | s
  · refine ⟨b 1, b 0, fun z => (mem z).trans ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, y, e⟩; exact ⟨y, x, by rw [e, add_comm]⟩
    · rintro ⟨x, y, e⟩; exact ⟨y, x, by rw [e, add_comm]⟩
    · rw [orient] at s ⊢; simp only [Forms.det, pair] at s ⊢; linarith
  · rw [orient] at s; simp only [Forms.det, pair] at s
    exact absurd (key ▸ by rw [Int.natAbs_eq_zero]; linarith) ne
  · exact ⟨b 0, b 1, mem, s⟩

/-- The lattice of an ideal is stable under multiplication by `ω`. -/
lemma IsBasis.stable {I : Ideal (R d k)} {α β : R d k} (h : IsBasis I α β) :
    Forms.Stable d k (pair α β) := by
  have aux (z : R d k) (hz : z ∈ I) :
      Forms.det (pair α β) ∣ (-k * z.im) * β.im - (z.re + d * z.im) * β.re ∧
      Forms.det (pair α β) ∣ α.re * (z.re + d * z.im) - α.im * (-k * z.im) := by
    obtain ⟨x, y, e⟩ := (h.1 _).mp (I.mul_mem_left ⟨0, 1⟩ hz)
    have e1 := congrArg re e
    have e2 := congrArg im e
    simp at e1 e2
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩ <;> simp only [Forms.det, pair]
    · linear_combination β.im * e1 - β.re * e2
    · linear_combination α.re * e2 - α.im * e1
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact aux α ((h.1 α).mpr ⟨1, 0, by simp⟩)
  · exact aux β ((h.1 β).mpr ⟨0, 1, by simp⟩)

lemma norm_comb (α β : R d k) (x y : ℤ) : nm ((x : R d k) * α + (y : R d k) * β) =
    Forms.N d k ((pair α β).x * x + (pair α β).z * y) ((pair α β).y * x + (pair α β).w * y) := by
  rw [norm_coord]; simp [pair, mul_comm]

/-- The quotient `N(αx+βy)/N(I)` is a form (cited from `nt.ideals.forms`). -/
lemma IsBasis.form [h : Disc d k] {I : Ideal (R d k)} {α β : R d k} (hb : IsBasis I α β) :
    ∃ f : Form (d ^ 2 - 4 * k), Forms.Gives d k (pair α β) f ∧
      ∀ x y : ℤ, nm ((x : R d k) * α + (y : R d k) * β) = absNorm I * eval f x y := by
  obtain ⟨f, hf⟩ := Forms.integralForm h.neg (pair α β) (by rw [← orient]; exact hb.2) hb.stable
  exact ⟨f, hf, fun x y => by rw [norm_comb, Forms.value hf, hb.det]⟩

lemma exists_form [Disc d k] (I : Ideal (R d k)) (h : I ≠ ⊥) :
    ∃ f : Form (d ^ 2 - 4 * k), Belongs f I := by
  obtain ⟨α, β, hb⟩ := exists_basis I h
  obtain ⟨f, -, hf⟩ := hb.form
  exact ⟨f, α, β, hb, hf⟩

lemma Belongs.ne_bot [Disc d k] {D : ℤ} {f : Form D} {I : Ideal (R d k)} (h : Belongs f I) :
    I ≠ ⊥ := by
  rintro rfl
  obtain ⟨α, β, ⟨h1, h2⟩, -⟩ := h
  have : α = 0 := by simpa using (h1 α).mpr ⟨1, 0, by simp⟩
  simp [this] at h2

/-- For `β² = bβ - am` the lattice `ℤa + ℤβ` is an ideal of norm `a`, and its form is
`(a, b, m)`; this is the ideal that the proof of `nt.ideals.forms` writes down. -/
lemma lattice [h : Disc d k] (f : Form (d ^ 2 - 4 * k)) (β : R d k) (hβ : β.im = 1)
    (hb : f.b = 2 * β.re + d) :
    IsBasis (span {(f.a : R d k), β}) (f.a : R d k) β ∧
    (absNorm (span {(f.a : R d k), β}) : ℤ) = f.a ∧
    β * β = f.b * β - f.a * f.c ∧
    ∀ x y : ℤ, nm ((x : R d k) * (f.a : R d k) + (y : R d k) * β) = f.a * eval f x y := by
  have disc := f.disc
  have c : β.re ^ 2 + d * β.re + k = f.a * f.c := by rw [hb] at disc; nlinarith
  have sq : β * β = f.b * β - f.a * f.c := by
    apply QuadraticAlgebra.ext
    · simp [hβ, hb]; linear_combination -c
    · simp [hβ, hb]; ring
  have basis : IsBasis (span {(f.a : R d k), β}) (f.a : R d k) β := by
    refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, by simpa [hβ] using f.pos⟩
    · obtain ⟨u, v, rfl⟩ := mem_span_pair.mp hz
      -- write `u = p + qβ` and `v = r + sβ`
      have co (u : R d k) : u = ((u.re - u.im * β.re : ℤ) : R d k) + (u.im : R d k) * β := by
        apply QuadraticAlgebra.ext <;> simp [hβ]
      refine ⟨u.re - u.im * β.re - v.im * f.c, u.im * f.a + (v.re - v.im * β.re) + v.im * f.b, ?_⟩
      conv_lhs => rw [co u, co v]
      push_cast
      linear_combination (v.im : R d k) * sq
    · rintro ⟨x, y, rfl⟩
      exact mem_span_pair.mpr ⟨x, y, rfl⟩
  refine ⟨basis, ?_, sq, fun x y => ?_⟩
  · rw [← basis.det]; simp [Forms.det, pair, hβ]
  · rw [norm_coord]; simp [hβ, Forms.N, eval, hb]
    linear_combination y ^ 2 * c

/-- A form has the parity `b ≡ d` modulo `2`. -/
lemma parity (f : Form (d ^ 2 - 4 * k)) : ∃ t : ℤ, f.b = 2 * t + d := by
  have e := f.disc
  have h : f.b % 2 = d % 2 := by
    have s (n : ℤ) : n ^ 2 % 2 = n % 2 := by
      rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [pow_two, Int.mul_emod, h]
    have := s f.b
    have := s d
    have : f.b ^ 2 = d ^ 2 + 2 * (2 * f.a * f.c - 2 * k) := by linarith
    omega
  exact ⟨(f.b - d) / 2, by omega⟩

/-- The Chinese remainder theorem for finitely many coprime moduli. -/
lemma crt (s : Finset ℕ) (m : ℕ → ℤ) (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (m i) (m j))
    (g : ℕ → ℤ) : ∃ x : ℤ, ∀ i ∈ s, x ≡ g i [ZMOD m i] := by
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i : s => span {m i})
    (fun i j ne => (isCoprime_span_singleton_iff _ _).mpr
      (cop i i.2 j j.2 fun e => ne (Subtype.ext e))) fun i => g i
  exact ⟨x, fun i hi => (Int.modEq_iff_dvd.mpr (mem_span_singleton.mp (hx ⟨i, hi⟩))).symm⟩

/-- An ideal inside another one with the same norm is equal to it. -/
lemma eq_of_le [Disc d k] {I J : Ideal (R d k)} (h : I ≤ J) (e : absNorm I = absNorm J)
    (n : J ≠ ⊥) : I = J := by
  obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at e
  have := Nat.eq_of_mul_eq_mul_left (absNorm_pos n) (show absNorm J * absNorm K =
    absNorm J * 1 by simpa using e)
  rw [absNorm_eq_one_iff.mp this]; simp

end
end Arche.Lessons.GenusTheory.Shared
