import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

namespace Arche.MapImages
variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S)

theorem subImage (A : Subring R) :
    ∃ B : Subring S, (B : Set S) = f '' (A : Set R) := by
  let G := A.toAddSubgroup.map f.toAddMonoidHom
  refine ⟨{ G with one_mem' := ?_, mul_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,A.mul_mem hx hy,map_mul f x y⟩
  · exact ⟨1,A.one_mem,map_one f⟩

theorem idealImage (I : Ideal R) [I.IsTwoSided] (hf : Function.Surjective f) :
    ∃ J : AddSubgroup S, (J : Set S) = f '' (I : Set R) ∧
      ∀ s : S, ∀ z ∈ J, s*z ∈ J ∧ z*s ∈ J := by
  refine ⟨I.toAddSubgroup.map f.toAddMonoidHom,rfl,?_⟩
  rintro s _ ⟨x,hx,rfl⟩
  obtain ⟨r,rfl⟩ := hf s
  exact ⟨⟨r*x,I.mul_mem_left r hx,map_mul f r x⟩,⟨x*r,I.mul_mem_right r hx,map_mul f x r⟩⟩

theorem subPre (A : Subring S) :
    ∃ B : Subring R, (B : Set R) = f ⁻¹' (A : Set S) := by
  let G := A.toAddSubgroup.comap f.toAddMonoidHom
  refine ⟨{ G with one_mem' := ?_, mul_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    change f (x*y) ∈ A
    rw [map_mul]
    exact A.mul_mem hx hy
  · change f 1 ∈ A
    rw [map_one]
    exact A.one_mem

theorem idealPre (I : Ideal S) [I.IsTwoSided] :
    ∃ J : AddSubgroup R, (J : Set R) = f ⁻¹' (I : Set S) ∧
      ∀ r : R, ∀ x ∈ J, r*x ∈ J ∧ x*r ∈ J := by
  refine ⟨I.toAddSubgroup.comap f.toAddMonoidHom,rfl,?_⟩
  intro r x hx
  change f (r*x) ∈ I ∧ f (x*r) ∈ I
  rw [map_mul,map_mul]
  exact ⟨I.mul_mem_left _ hx,I.mul_mem_right _ hx⟩

theorem preBoth (A : Subring S) (I : Ideal S) [I.IsTwoSided] :
    (∃ B : Subring R, (B : Set R) = f ⁻¹' (A : Set S)) ∧
    ∃ J : AddSubgroup R, (J : Set R) = f ⁻¹' (I : Set S) ∧
      ∀ r : R, ∀ x ∈ J, r*x ∈ J ∧ x*r ∈ J :=
  ⟨subPre f A,idealPre f I⟩

theorem cosetTest (H : AddSubgroup R)
    (h : ∀ a b c d : R, a-b ∈ H → c-d ∈ H → a*c-b*d ∈ H) :
    ∀ r : R, ∀ i ∈ H, r*i ∈ H ∧ i*r ∈ H := by
  intro r i hi
  have e : r-r ∈ H := by simp
  have z : i-0 ∈ H := by simpa
  exact ⟨by simpa using h r r i 0 e z,by simpa using h i 0 r r z e⟩

theorem product {ι : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Ring (B i)] (g : ∀ i, A i →+* B i) :
    ∃ F : (∀ i, A i) →+* (∀ i, B i), ∀ x i, F x i = g i (x i) :=
  ⟨{ toFun := fun x i => g i (x i)
     map_zero' := funext fun i => map_zero (g i)
     map_one' := funext fun i => map_one (g i)
     map_add' := fun x y => funext fun i => map_add (g i) (x i) (y i)
     map_mul' := fun x y => funext fun i => map_mul (g i) (x i) (y i) },fun _ _ => rfl⟩

theorem inclusion :
    let U := (Int.castRingHom ℚ) '' ((⊤ : Ideal ℤ) : Set ℤ)
    (1 : ℚ) ∈ U ∧ (1/2 : ℚ)*1 ∉ U := by
  refine ⟨⟨1,trivial,map_one _⟩,?_⟩
  rintro ⟨n,_,hn⟩
  change (n : ℚ) = 1/2*1 at hn
  have a : (0 : ℤ) < n := by exact_mod_cast (show (0:ℚ) < n by rw [hn]; norm_num)
  have b : n < (1 : ℤ) := by exact_mod_cast (show (n:ℚ) < 1 by rw [hn]; norm_num)
  omega
end Arche.MapImages
