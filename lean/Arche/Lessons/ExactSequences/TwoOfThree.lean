import Mathlib

namespace Arche.Lessons.ExactSequences.TwoOfThree

open Function
variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]

/-- x.mod.exact.two-of-three.solution, steps 1–2. -/
theorem finite (f : A →ₗ[R] B) (g : B →ₗ[R] C) (e : Exact f g) (s : Surjective g) :
    (Module.Finite R B → Module.Finite R C) ∧
    (Module.Finite R A → Module.Finite R C → Module.Finite R B) := by
  constructor
  · intro h
    exact Module.Finite.of_surjective g s
  intro ha hc
  obtain ⟨t,ht,span⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := C))
  choose lift hl using s
  let L := Submodule.span R (lift '' t)
  have covers : L.map g = ⊤ := by
    rw [Submodule.map_span,Set.image_image,show (fun x => g (lift x)) = id from funext hl,
      Set.image_id,span]
  have total : LinearMap.range f ⊔ L = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro b
    obtain ⟨y,hy,eq⟩ := (show g b ∈ L.map g by rw [covers]; trivial)
    obtain ⟨x,hx⟩ := (e (b-y)).mp (by rw [map_sub,eq,sub_self])
    exact Submodule.mem_sup.mpr ⟨b-y,⟨x,hx⟩,y,hy,sub_add_cancel _ _⟩
  constructor
  rw [← total,← Submodule.map_top]
  exact ((Module.Finite.fg_top).map f).sup (Submodule.fg_span (ht.image lift))

open MvPolynomial
/-- x.mod.exact.two-of-three.solution, step 3. Evaluation at a fresh variable. -/
theorem counterexample (k : Type*) [Field k] :
    let S := MvPolynomial ℕ k
    let I := RingHom.ker (constantCoeff : S →+* k)
    Module.Finite S S ∧ Module.Finite S (S ⧸ I) ∧ Nonempty ((S ⧸ I) ≃+* k) ∧ ¬ I.FG := by
  let S := MvPolynomial ℕ k
  let I := RingHom.ker (constantCoeff : S →+* k)
  refine ⟨inferInstance,inferInstance,⟨RingHom.quotientKerEquivOfSurjective
    (fun x => ⟨MvPolynomial.C x,by simp⟩)⟩,?_⟩
  rintro ⟨t,ht⟩
  change Ideal.span (↑t : Set S) = I at ht
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (t.biUnion MvPolynomial.vars)
  let v : ℕ → k := fun i => if i = n then 1 else 0
  let φ := eval₂Hom (RingHom.id k) v
  have vanish : I ≤ RingHom.ker φ := by
    rw [← ht]
    apply Submodule.span_le.mpr
    intro p hp
    have zero : constantCoeff p = 0 := (show p ∈ I by rw [← ht]; exact Submodule.subset_span hp)
    change φ p = 0
    rw [show φ p = _ from eval₂Hom_eq_constantCoeff_of_vars (RingHom.id k) (p := p)
      (g := v) (fun i hi => by
        have ne : i ≠ n := fun h => hn (Finset.mem_biUnion.mpr ⟨p,hp,h ▸ hi⟩)
        simp [v,ne]),zero,map_zero]
  have bad : φ (X n) = 0 := vanish (show X n ∈ I from by change constantCoeff (X n : S) = 0; simp)
  simp [φ,v] at bad
end Arche.Lessons.ExactSequences.TwoOfThree
