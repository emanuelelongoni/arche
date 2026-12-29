import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Model

/-! Step 7. Use the inverse ideal class of the lattice attached to the form. Distinct
prime norms give infinitely many represented primes and infinitely many integer pairs. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Forms

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Model Arche.Lessons.GenusTheory.Shared
open Arche.Lessons.QuadraticIdeals.Forms (Form eval)
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

section Coordinates
variable {d k : ℤ} [Disc d k]

lemma realize (f : Form (d ^ 2 - 4 * k)) :
    ∃ I : (Ideal (R d k))⁰, Belongs f I.val := by
  obtain ⟨t, ht⟩ := parity f
  let β : R d k := ⟨t,1⟩
  let I := span {(f.a : R d k), β}
  obtain ⟨hb, ha, _, hn⟩ := lattice f β rfl ht
  have H : Belongs f I := ⟨_,_,hb,fun x y => by rw [hn, ha]⟩
  exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero H.ne_bot⟩, H⟩

lemma represented {f : Form (d ^ 2 - 4 * k)} {I J : (Ideal (R d k))⁰}
    (hi : Belongs f I.val) (hj : ClassGroup.mk0 J = (ClassGroup.mk0 I)⁻¹) :
    ∃ x y : ℤ, eval f x y = absNorm J.val := by
  obtain ⟨α, _, hα⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hj
  apply (Arche.Lessons.GenusTheory.Classes.values_iff hi _).mpr
  refine ⟨α, (span_singleton_le_iff_mem I.val).mp ?_, ?_⟩
  · rw [← hα]
    exact Ideal.mul_le_right
  · rw [← absNorm_elem, ← hα, map_mul, Nat.cast_mul, mul_comm]

end Coordinates

lemma class_for_form (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    (f : Form (discr K)) :
    ∃ c : Cl K, ∀ P : Pr K, pc P = c → ∃ x y : ℤ, eval f x y = Euler.N P := by
  obtain ⟨d,k,hd,he,⟨e⟩⟩ := model h₂ hD
  generalize discr K = D at f he
  subst D
  obtain ⟨I,hi⟩ := realize f
  refine ⟨(ClassGroup.mulEquiv e).symm (ClassGroup.mk0 I)⁻¹, fun P hP => ?_⟩
  have hj : ClassGroup.mk0 (Model.image e (Euler.toIdeal P)) = (ClassGroup.mk0 I)⁻¹ := by
    rw [image_class]
    exact (ClassGroup.mulEquiv e).eq_symm_apply.mp hP
  have h := represented hi hj
  rw [image_norm] at h
  exact h

def PrimeValues {D : ℤ} (f : Form D) : Set ℕ :=
  {p | p.Prime ∧ ∃ x y : ℤ, eval f x y = p}

def PrimePairs {D : ℤ} (f : Form D) : Set (ℤ × ℤ) :=
  {z | ∃ p : ℕ, p.Prime ∧ eval f z.1 z.2 = p}

theorem forms (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    (h : ∀ c : Cl K, (good c).Infinite) (f : Form (discr K)) :
    (PrimeValues f).Infinite ∧ (PrimePairs f).Infinite := by
  obtain ⟨c,hc⟩ := class_for_form h₂ hD f
  have hv : (PrimeValues f).Infinite := by
    intro hf
    obtain ⟨M, hM⟩ := hf.bddAbove
    apply h c
    refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le M).subset ?_
    intro P hP
    exact hM (show Euler.N P ∈ PrimeValues f from ⟨hP.2, hc P hP.1⟩)
  refine ⟨hv, fun hp => hv ?_⟩
  refine (hp.image (fun z => (eval f z.1 z.2).natAbs)).subset ?_
  rintro p ⟨hpr, x, y, he⟩
  exact ⟨(x,y), ⟨p,hpr,he⟩, by simp [he]⟩

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Forms
