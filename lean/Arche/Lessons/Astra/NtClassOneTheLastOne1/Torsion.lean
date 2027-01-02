import Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Polynomial Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion

variable {p : ℕ} {a c z w : ℂ} {L M : PeriodPair} {σ : Sym}

def RationalMultiples (L : PeriodPair) : Prop :=
  ∀ a : ℂ, Preserves L a → ∃ P Q : ℂ[X], IsCoprime P Q ∧ Q ≠ 0 ∧ Formula L a P Q

theorem conjugate_periods (r : RationalMultiples L) (hp : Preserves L a)
    (ha : a ≠ 0) (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃) :
    Preserves M (σ a) := by
  obtain ⟨P,Q,_,hq,f⟩ := r a hp
  exact (f.map ha h₂ h₃).preserves ((map_ne_zero σ).mpr ha)
    (Polynomial.map_ne_zero hq)

lemma image_mul (r : RationalMultiples L) (im : Image σ L L z w)
    (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃)
    (ha : a ≠ 0) (hp : Preserves L a) (hn : a*z ∉ L.lattice) :
    Image σ L L (a*z) (σ a*w) := by
  obtain ⟨P,Q,hcop,_,hf⟩ := r a hp
  exact im.mul h₂ h₃ ha hcop hf hn

lemma preserve_eight (L : PeriodPair) : Preserves L 8 := by
  intro l hl
  convert double (double (double hl)) using 1
  ring

lemma eight_image (r : RationalMultiples L) (im : Image σ L L z w)
    (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃)
    (hz : 8*z ∈ L.lattice) : 8*w ∈ L.lattice := by
  by_contra hn
  have iv : Image σ.symm L L w z :=
    ⟨im.tgt, im.src,σ.symm_apply_eq.mpr im.x.symm, σ.symm_apply_eq.mpr im.y.symm⟩
  have ni := (image_mul r iv (σ.symm_apply_eq.mpr h₂.symm) (σ.symm_apply_eq.mpr h₃.symm)
    (by norm_num : (8:ℂ) ≠ 0) (preserve_eight L) hn).tgt
  rw [map_ofNat] at ni
  exact ni hz

lemma image_exists (onto : ∀ t : ℂ, ∃ v ∉ L.lattice, ℘[L] v = t)
    (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) (hz : z ∉ L.lattice) :
    ∃ w, Image σ L L z w := by
  obtain ⟨w,hw,he⟩ := onto (σ (℘[L] z))
  have hs : σ (℘'[L] z)^2 = ℘'[L] w^2 := by
    rw [← map_pow,L.derivWeierstrassP_sq z hz,L.derivWeierstrassP_sq w hw,he]
    simp only [map_sub,map_mul,map_ofNat,map_pow,h₂,h₃]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq|eq
  · exact ⟨w,hz,hw,he.symm,eq⟩
  · exact ⟨-w,hz,by simpa using hw,by rw [L.weierstrassP_neg,he],
      by rw [L.derivWeierstrassP_neg,eq]⟩

/-- The order-eight module is generated over O by c/8. Choose a preimage of
its conjugate point and use all integral multipliers on this one choice. -/
theorem scalar (h : PrimeData p) (s : Scaled p c L) (r : RationalMultiples L)
    (onto : ∀ t : ℂ, ∃ v ∉ L.lattice, ℘[L] v = t)
    (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) (hω : σ (om p) = om p) :
    ∃ u ∈ ints p, Acts L σ u := by
  have hn : c/8 ∉ L.lattice := by
    intro he
    apply (frame h s).one.out
    convert double (double he) using 1;ring
  obtain ⟨w,im⟩ := image_exists onto h₂ h₃ hn
  have h8 : 8*(c/8) ∈ L.lattice :=
    (s.lattice _).mpr ⟨1,one_mem _, by ring⟩
  obtain ⟨u,hu,ew⟩ := (s.lattice _).mp (eight_image r im h₂ h₃ h8)
  refine ⟨u,hu,?_⟩
  intro z hz hne
  obtain ⟨a,ha,ez⟩ := (s.lattice _).mp hz
  have hza : a*(c/8) = z := by linear_combination -ez/8
  have hna : a ≠ 0 := by intro e; exact hne (by rw [← hza,e,zero_mul]; exact zero_mem _)
  have he : σ a = a := by
    obtain ⟨m,n,rfl⟩ := (coeffs h).mp ha
    rw [map_add,map_intCast,map_mul,map_intCast,hω]
  have hw : σ a * w = u*z := by
    rw [he, ← hza]
    linear_combination a*ew/8
  have H := image_mul r im h₂ h₃ hna (fun _ hl => multiply s ha hl) (by rwa [hza])
  rw [hza,hw] at H
  exact ⟨H.tgt,H.x,H.y⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion

