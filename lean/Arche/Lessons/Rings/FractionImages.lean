import Mathlib
import Arche.Lessons.Rings.ForcedMaps

namespace Arche.Rings.FractionImages

open Arche.ForcedMaps
variable {D : Type*} [CommRing D] [IsDomain D] (K : Type*) [Field K]
  [Algebra D K] [IsFractionRing D K] {F : Type*} [Field F]

def values (f : D →+* F) := {z : F | ∃ a b : D, b ≠ 0 ∧ f a / f b = z}

theorem smallest (f : D →+* F) (hf : Function.Injective f) :
    (∃! H : K →+* F, H.comp (algebraMap D K) = f) ∧
    ∃ S : Subfield F, (S : Set F) = values f ∧ (∀ a, f a ∈ S) ∧
      (∀ T : Subfield F, (∀ a, f a ∈ T) → S ≤ T) ∧
      ∃ e : K ≃+* S, (∀ a, (e (algebraMap D K a) : F) = f a) ∧
       ∀ a b : D, b ≠ 0 → (e (algebraMap D K a / algebraMap D K b) : F) = f a / f b := by
  have he := (extensionTest K f).mpr ((denominatorTest f).mpr hf)
  refine ⟨he,?_⟩
  obtain ⟨H,hH,_⟩ := he
  obtain ⟨formula,inj⟩ := embedding f H hH
  have image : (H.fieldRange : Set F) = values f := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨a,b,hb,rfl⟩ := names D x
      exact ⟨a,b,hb,(formula a b hb).symm⟩
    · rintro ⟨a,b,hb,rfl⟩
      exact ⟨_,formula a b hb⟩
  have extD (a : D) : H (algebraMap D K a) = f a := RingHom.congr_fun hH a
  refine ⟨H.fieldRange,image,fun a => ⟨_,extD a⟩,?_,?_⟩
  · intro T ht z hz
    change z ∈ (H.fieldRange : Set F) at hz
    rw [image] at hz
    obtain ⟨a,b,_,rfl⟩ := hz
    exact T.div_mem (ht a) (ht b)
  · have bij : Function.Bijective H.rangeRestrictField :=
      ⟨fun _ _ h => inj (congrArg Subtype.val h),H.rangeRestrictField_bijective.2⟩
    exact ⟨RingEquiv.ofBijective _ bij,extD,formula⟩

theorem full (f : D →+* F) (hf : Function.Injective f)
    (all : ∀ z, z ∈ values f) :
    ∃ e : K ≃+* F, ∀ a b : D, b ≠ 0 → e (algebraMap D K a / algebraMap D K b) = f a / f b := by
  obtain ⟨⟨H,hH,_⟩,_⟩ := smallest K f hf
  obtain ⟨formula,inj⟩ := embedding f H hH
  have onto : Function.Surjective H := by
    intro z
    obtain ⟨a,b,hb,rfl⟩ := all z
    exact ⟨_,formula a b hb⟩
  exact ⟨RingEquiv.ofBijective H ⟨inj,onto⟩,formula⟩

theorem integers [Algebra ℤ K] [IsFractionRing ℤ K] :
    ∃ e : K ≃+* ℚ, ∀ a b : ℤ, b ≠ 0 → e (algebraMap ℤ K a / algebraMap ℤ K b) = a / (b : ℚ) := by
  apply full K (Int.castRingHom ℚ) (by intro a b h; change (a : ℚ) = (b : ℚ) at h; exact_mod_cast h)
  intro z
  exact ⟨z.num,z.den,by exact_mod_cast z.den_ne_zero,by simpa using Rat.num_div_den z⟩

open Polynomial in
theorem polynomials (k : Type*) [Field k] [Algebra k[X] K] [IsFractionRing k[X] K] :
    ∃ e : K ≃+* RatFunc k, ∀ p q : k[X], q ≠ 0 →
      e (algebraMap k[X] K p / algebraMap k[X] K q) = RatFunc.mk p q := by
  have h : ∀ z, z ∈ values (algebraMap k[X] (RatFunc k)) := by
    intro z
    refine RatFunc.induction_on' z ?_
    exact fun p q hq => ⟨p,q,hq,(RatFunc.mk_eq_div p q).symm⟩
  obtain ⟨e,he⟩ := full K _ (RatFunc.algebraMap_injective k) h
  exact ⟨e,fun p q hq => (he p q hq).trans (RatFunc.mk_eq_div p q).symm⟩

open Complex
def pairs := {z : ℂ | ∃ x y : ℚ, z = (x : ℂ) + y * I}

theorem both : values GaussianInt.toComplex = pairs := by
  ext z
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    refine ⟨(a.re*b.re+a.im*b.im : ℚ)/(b.re^2+b.im^2),
      (a.im*b.re-a.re*b.im : ℚ)/(b.re^2+b.im^2),?_⟩
    change (a : ℂ) / (b : ℂ) = _
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
        Complex.I_im,Complex.ratCast_re,Complex.ratCast_im] <;>
      simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,
      ← GaussianInt.intCast_re,← GaussianInt.intCast_im,pow_two] <;> ring
  · rintro ⟨x,y,rfl⟩
    obtain ⟨a,b,hb,rfl⟩ := names ℤ x
    obtain ⟨c,d,hd,rfl⟩ := names ℤ y
    refine ⟨⟨a*d,c*b⟩,⟨b*d,0⟩,?_,?_⟩
    · intro hz
      exact mul_ne_zero hb hd (congrArg (fun w : GaussianInt => w.re) hz)
    · change ((⟨a*d,c*b⟩ : GaussianInt) : ℂ) / ((⟨b*d,0⟩ : GaussianInt) : ℂ) = _
      simp [GaussianInt.toComplex_def']
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      field_simp

theorem gaussian [Algebra GaussianInt K] [IsFractionRing GaussianInt K] :
    ∃ S : Subfield ℂ, (S : Set ℂ) = pairs ∧ (∀ a : GaussianInt, (a : ℂ) ∈ S) ∧
      (∀ T : Subfield ℂ, (∀ a : GaussianInt, (a : ℂ) ∈ T) → S ≤ T) ∧
      ∃ e : K ≃+* S, (∀ a : GaussianInt, (e (algebraMap GaussianInt K a) : ℂ) = a) ∧
        ∀ a b : GaussianInt, b ≠ 0 →
          (e (algebraMap GaussianInt K a / algebraMap GaussianInt K b) : ℂ) = (a : ℂ) / b := by
  obtain ⟨_,S,hs,inc,least,e,he,formula⟩ := smallest K _ GaussianInt.toComplex_injective
  exact ⟨S,hs.trans both,inc,least,e,he,formula⟩

end Arche.Rings.FractionImages
