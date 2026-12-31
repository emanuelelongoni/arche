import Mathlib
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Push
abbrev P := ℝ × ℝ
def S (z : P) : P := (z.1+z.2,z.2)
def T (z : P) : P := (z.1-z.2,z.2)

theorem area (E : Set P) : volume (S '' E) = volume E ∧ volume (T '' E) = volume E := by
  have a : MeasurePreserving S volume volume := measurePreserving_add_prod volume volume
  have b : MeasurePreserving T volume volume := measurePreserving_sub_prod volume volume
  have l : Function.LeftInverse T S := by intro z; simp [T,S]
  have r : Function.LeftInverse S T := by intro z; simp [T,S]
  have u (F : Set P) : volume (S '' F) ≤ volume F :=
    (measure_mono (show S '' F ⊆ T ⁻¹' F by
      rintro _ ⟨x,hx,rfl⟩; exact show T (S x) ∈ F by rwa [l x])).trans (b.measure_preimage_le F)
  have v (F : Set P) : volume (T '' F) ≤ volume F :=
    (measure_mono (show T '' F ⊆ S ⁻¹' F by
      rintro _ ⟨x,hx,rfl⟩; exact show S (T x) ∈ F by rwa [r x])).trans (a.measure_preimage_le F)
  exact ⟨le_antisymm (u _) (by simpa [image_image,l _] using v (S '' E)),
    le_antisymm (v _) (by simpa [image_image,r _] using u (T '' E))⟩

def Q : Set P := Ico 0 1 ×ˢ Ico 0 1
def cut : Set P := {z ∈ S '' Q | z.1 < 1}
def moved : Set P := (fun z : P => (z.1-1,z.2)) '' {z ∈ S '' Q | 1 ≤ z.1}

theorem tiles :
    S '' Q = {z : P | 0 ≤ z.2 ∧ z.2 < 1 ∧ z.2 ≤ z.1 ∧ z.1 < z.2+1} ∧
    cut ∪ moved = Q ∧ Disjoint cut moved := by
  have e (x y : ℝ) : (x,y) ∈ S '' Q ↔ 0 ≤ y ∧ y < 1 ∧ y ≤ x ∧ x < y+1 := by
    constructor
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,h⟩
      simp [S] at h
      change 0 ≤ a at ha
      change a < 1 at hb
      change 0 ≤ b at hc
      change b < 1 at hd
      grind
    · rintro ⟨a,b,c,d⟩
      exact ⟨(x-y,y),⟨show x-y ∈ Ico (0:ℝ) 1 from ⟨by linarith,by linarith⟩,a,b⟩,by simp [S]⟩
  have m (x y : ℝ) : (x,y) ∈ moved ↔ 0 ≤ y ∧ y < 1 ∧ 0 ≤ x ∧ x < y := by
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,ha⟩,eq⟩
      simp at eq ha
      rw [e] at h
      grind
    · rintro ⟨a,b,c,d⟩
      exact ⟨(x+1,y),⟨(e _ _).mpr ⟨a,b,by linarith,by linarith⟩,show 1 ≤ x+1 by linarith⟩,by simp⟩
  refine ⟨Set.ext fun ⟨x,y⟩ => e x y,?_,?_⟩
  · ext ⟨x,y⟩
    change ((x,y) ∈ S '' Q ∧ x < 1) ∨ (x,y) ∈ moved ↔ (0 ≤ x ∧ x < 1) ∧ 0 ≤ y ∧ y < 1
    rw [e,m]
    grind
  · rw [disjoint_left]
    rintro ⟨x,y⟩ ⟨h,_⟩ hm
    exact ((m x y).mp hm).2.2.2.not_ge ((e x y).mp h).2.2.1

theorem scale (a : ℝ) (ha : a ≠ 0) :
    (fun z : P => (z.1+a*z.2,z.2)) =
    (fun z : P => (z.1,z.2/a)) ∘ S ∘ (fun z : P => (z.1,a*z.2)) := by
  funext z
  simp [S,ha]

theorem invariant (f : P ≃ₗ[ℝ] P) {E : Set P} (_ : MeasurableSet E)
    (hp : 0 < volume E) (hf : volume E < ∞) (h : f '' E = E) :
    ∀ B : Set P, volume (f '' B) = volume B := by
  have k := volume.addHaar_image_linearMap f.toLinearMap E
  rw [LinearEquiv.coe_toLinearMap,h] at k
  have one := (ENNReal.mul_left_inj hp.ne' hf.ne).mp (k.symm.trans (one_mul _).symm)
  intro B
  simpa [one] using volume.addHaar_image_linearMap f.toLinearMap B
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Push
