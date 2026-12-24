import Arche.Lessons.CharacteristicClasses.Cross

/-! top.singular.cohomology.proof: the certificate for the full statement. It adds to
`Cohomology.certificate` the comparison of the cochains for `A ∪ B` with those for `A` and `B`, and
the associativity of the product of relative classes (Step 3), which is proved in `Cross`. -/
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.CohomologyFull
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology hiding certificate
universe u v w

/-- top.singular.cohomology.proof, parts (a) to (e). `HC R X A n` is `H^n(X,A)` with coefficients in
`R`, `CC R X A` the complex of cochains with the degree `n` at the index `n+1`, `Join R A B` the
complex `C^*(X; A,B)` of the cochains that are `0` on the simplices in `A` and on those in `B`, `mul`
the product of cochains, `cupJ` the product of classes with values in the cohomology of `Join R A B`,
and `prod` the product of classes with values in `H^n(X, A ∪ B)`. -/
theorem certificate (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] :
    -- (a) the rules for cochains
    (∀ {p q n : ℕ} (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1)
      (f : (CC R X ∅).M (p+1)) (g : (CC R X ∅).M (q+1)),
      (CC R X ∅).δ _ (mul h f g) =
        mul h₁ ((CC R X ∅).δ _ f) g + (-1 : R)^p • mul h₂ f ((CC R X ∅).δ _ g)) ∧
    (∀ (Y : Type w) [TopologicalSpace Y] (φ : C(X,Y)) (i : Into (push R φ) (within R ∅) (within R ∅))
      {p q n : ℕ} (h : p + q = n) (f : (CC R Y ∅).M (p+1)) (g : (CC R Y ∅).M (q+1)),
      (chmap (push R φ) i).f _ (mul h f g) =
        mul h ((chmap (push R φ) i).f _ f) ((chmap (push R φ) i).f _ g)) ∧
    (∀ {p q r k l n : ℕ} (h₁ : p + q = k) (h₂ : k + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
      (f : (CC R X ∅).M (p+1)) (g : (CC R X ∅).M (q+1)) (g' : (CC R X ∅).M (r+1)),
      mul h₂ (mul h₁ f g) g' = mul h₄ f (mul h₃ g g')) ∧
    (∀ p (f : (CC R X ∅).M (p+1)), mul (add_zero p) f (unit R X) = f ∧
      mul (zero_add p) (unit R X) f = f) ∧
    -- (a) the product of classes for open sets; (b) its commutativity
    (∀ (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) {p q n : ℕ} (h : p + q = n) (h' : q + p = n),
      (∀ (f : (CC R X A).M (p+1)) (g : (CC R X B).M (q+1)) (w : (CC R X (A ∪ B)).M (n+1))
          (hf : (CC R X A).δ _ f = 0) (hg : (CC R X B).δ _ g = 0) (hw : (CC R X (A ∪ B)).δ _ w = 0),
        (∀ σ, ev w σ = ev f (sub σ (fst h)) * ev g (sub σ (lst h))) →
          prod hA hB rfl h (cl hf) (cl hg) = cl hw) ∧
      (∀ (x : HC R X A p) (y : HC R X B q) (z : HC R X (A ∪ B) n), prod hA hB rfl h x y = z ↔
        hm (chmap (Hom.id _) (into_join rfl)) (n+1) z = cupJ h x y) ∧
      ∀ (x : HC R X A p) (y : HC R X B q), prod hB hA (Set.union_comm A B) h' y x =
        (-1 : R)^(p*q) • prod hA hB rfl h x y) ∧
    -- (a) the inclusion `C^*(X, A ∪ B) → C^*(X; A,B)` is bijective on cohomology, in each index
    (∀ (A B : Set X), IsOpen A → IsOpen B → ∀ k,
      Bijective (hm (chmap (R := R) (Hom.id (Sing R X)) (into_join (A := A) (B := B) rfl)) k)) ∧
    -- (a) `(x ∪ y) ∪ z = x ∪ (y ∪ z)` in `H^{p+q+r}(X, A ∪ B ∪ D)` for three open sets
    (∀ (A B D : Set X) (hA : IsOpen A) (hB : IsOpen B) (hD : IsOpen D) {p q r k l n : ℕ}
      (h₁ : p + q = k) (h₂ : k + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
      (x : HC R X A p) (y : HC R X B q) (z : HC R X D r),
      prod (hA.union hB) hD rfl h₂ (prod hA hB rfl h₁ x y) z =
        prod hA (hB.union hD) (Set.union_assoc A B D) h₄ x (prod hB hD rfl h₃ y z)) ∧
    -- (c) homotopy invariance, the sequence of a triple with (d), excision, Mayer and Vietoris with (d)
    (∀ (Y : Type w) [TopologicalSpace Y] (A : Set X) (B : Set Y) (f g : C(X,Y))
      (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (F : f.Homotopy g),
      (∀ t, ∀ a ∈ A, F (t,a) ∈ B) → ∀ n, pull R f hf n = pull R g hg n) ∧
    (∀ (A B : Set X) (h : B ⊆ A), ∃ D : ∀ n, HC R A (val A ⁻¹' B) n →ₗ[R] HC R X A (n+1),
      Injective (widen R h 0) ∧ (∀ n, Exact (widen R h n) (restP R A B n)) ∧
      (∀ n, Exact (restP R A B n) (D n)) ∧ (∀ n, Exact (D n) (widen R h (n+1))) ∧
      ∀ (hA : IsOpen A) (hB : IsOpen B) {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1)
        (x : HC R A (val A ⁻¹' B) n) (y : HC R X ∅ q),
        D m (prod (hB.preimage (val A).continuous) isOpen_empty (un _) l x (rest R A q y)) =
          prod hA isOpen_empty (un A) l' (D n x) y) ∧
    (∀ (Z A : Set X), closure Z ⊆ interior A → ∀ n,
      Bijective (pull R (val Zᶜ) (A := val Zᶜ ⁻¹' A) (B := A) (fun _ h => h) n)) ∧
    (∀ (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
      ∃ D : ∀ n, HC R ↥(U ∩ V) ∅ n →ₗ[R] HC R X ∅ (n+1),
        Injective (toBoth R U V 0) ∧ (∀ n, Exact (toBoth R U V n) (minus R U V n)) ∧
        (∀ n, Exact (minus R U V n) (D n)) ∧ (∀ n, Exact (D n) (toBoth R U V (n+1))) ∧
        ∀ {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1) (x : HC R ↥(U ∩ V) ∅ n)
          (y : HC R X ∅ q),
          D m (prod isOpen_empty isOpen_empty (un _) l x (rest R (U ∩ V) q y)) =
            prod isOpen_empty isOpen_empty (un _) l' (D n x) y) ∧
    -- (e) a point and the pair of `ℝᵐ` and the complement of `0`
    (∀ [Unique X], Nonempty (HC R X ∅ 0 ≃ₗ[R] R) ∧ ∀ n (x : HC R X ∅ (n+1)), x = 0) ∧
    ∀ m, Nonempty (HC R (EuclideanSpace ℝ (Fin m)) {0}ᶜ m ≃ₗ[R] R) ∧
      ∀ n, n ≠ m → ∀ x : HC R (EuclideanSpace ℝ (Fin m)) {0}ᶜ n, x = 0 :=
  let ⟨leib,nat,assoc,one,classes,rest⟩ := Cohomology.certificate.{u,v,w} R X
  ⟨leib,nat,assoc,one,classes,fun _ _ hA hB k => join_bij hA hB rfl k,
    fun _ _ _ hA hB hD {_ _ _ _ _ _} h₁ h₂ h₃ h₄ x y z =>
      Cross.prod_assoc hA hB hD (hA.union hB) (hB.union hD) rfl rfl rfl (Set.union_assoc _ _ _)
        h₁ h₂ h₃ h₄ x y z,rest⟩
end Arche.Lessons.CharacteristicClasses.CohomologyFull
