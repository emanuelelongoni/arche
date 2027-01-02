import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic

/-!
The addition of arrows that a category with a zero object, products, sums, kernels and cokernels
already carries. Composition is written in the order of the arrows: `f ≫ g` is `gf` in the prose.

`HasZeroMorphisms` names the arrows through the zero object. In a category with a zero object there is
only one such family, so this is notation and no further structure.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.AdditionForced

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-! ### The words of the statement -/

section Words

variable [HasZeroMorphisms C]

/-- The arrow `c : A + B → A × B` with the components `1, 0` on `A` and `0, 1` on `B`. -/
noncomputable def compare [HasBinaryProducts C] [HasBinaryCoproducts C] (A B : C) : A ⨿ B ⟶ A ⨯ B :=
  coprod.desc (prod.lift (𝟙 A) 0) (prod.lift 0 (𝟙 B))

/-- Copy, undo `c`, collect. -/
noncomputable def plus [HasBinaryProducts C] [HasBinaryCoproducts C] [∀ A B : C, IsIso (compare A B)]
    {X Y : C} (f g : X ⟶ Y) : X ⟶ Y :=
  prod.lift f g ≫ inv (compare Y Y) ≫ coprod.desc (𝟙 Y) (𝟙 Y)

/-- `h` is a middle arrow of `f`: `f = mhq`, where `q` is the cokernel of the kernel of `f` and `m` is
the kernel of the cokernel of `f`. -/
def Middle [HasKernels C] [HasCokernels C] {X Y : C} (f : X ⟶ Y)
    (h : cokernel (kernel.ι f) ⟶ kernel (cokernel.π f)) : Prop :=
  f = cokernel.π (kernel.ι f) ≫ h ≫ kernel.ι (cokernel.π f)

/-- `cat.middle.abelian` (a): there is exactly one middle arrow. -/
theorem middle [HasKernels C] [HasCokernels C] {X Y : C} (f : X ⟶ Y) : ∃! h, Middle f h := by
  obtain ⟨g, hg⟩ : ∃ g, cokernel.π (kernel.ι f) ≫ g = f :=
    ⟨cokernel.desc _ f (kernel.condition f), cokernel.π_desc _ _ _⟩
  have zero : g ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (cokernel.π (kernel.ι f)), ← Category.assoc, hg, cokernel.condition, comp_zero]
  refine ⟨kernel.lift _ g zero, ?_, fun h hh => ?_⟩
  · change f = _
    rw [kernel.lift_ι, hg]
  · rw [← cancel_mono (kernel.ι (cokernel.π f)), ← cancel_epi (cokernel.π (kernel.ι f)),
      kernel.lift_ι, hg]
    exact hh.symm

theorem cokernel_of_zero {X Y : C} (k : X ⟶ Y) [HasCokernel k] (h : k = 0) : IsIso (cokernel.π k) := by
  subst h; infer_instance

theorem kernel_of_zero {X Y : C} (k : X ⟶ Y) [HasKernel k] (h : k = 0) : IsIso (kernel.ι k) := by
  subst h; infer_instance

/-- An arrow with kernel `0` and cokernel `0`: one may take identities for `q` and `m`, so that the
middle arrow is the arrow itself. -/
theorem iso_iff_middle [HasKernels C] [HasCokernels C] {X Y : C} {f : X ⟶ Y}
    (hk : kernel.ι f = 0) (hc : cokernel.π f = 0) {h} (hh : Middle f h) : IsIso f ↔ IsIso h := by
  have := cokernel_of_zero _ hk
  have := kernel_of_zero _ hc
  constructor
  · intro hf
    have e : h = inv (cokernel.π (kernel.ι f)) ≫ f ≫ inv (kernel.ι (cokernel.π f)) := by
      rw [IsIso.eq_inv_comp, IsIso.eq_comp_inv, Category.assoc]; exact hh.symm
    rw [e]; infer_instance
  · intro _
    rw [show f = _ from hh]; infer_instance

end Words

/-! ### Steps 1 to 3: the addition -/

section Addition

variable [HasZeroMorphisms C] [HasBinaryProducts C] [HasBinaryCoproducts C]

/-- `j₁ : Y → Y × Y` with the components `1, 0`. -/
noncomputable abbrev j₁ (Y : C) : Y ⟶ Y ⨯ Y := prod.lift (𝟙 Y) 0

/-- `j₂ : Y → Y × Y` with the components `0, 1`. -/
noncomputable abbrev j₂ (Y : C) : Y ⟶ Y ⨯ Y := prod.lift 0 (𝟙 Y)

variable [∀ A B : C, IsIso (compare A B)]

/-- `σ = ∇c⁻¹`. -/
noncomputable def σ (Y : C) : Y ⨯ Y ⟶ Y := inv (compare Y Y) ≫ coprod.desc (𝟙 Y) (𝟙 Y)

theorem plus_eq {X Y : C} (f g : X ⟶ Y) : plus f g = prod.lift f g ≫ σ Y := rfl

theorem j₁_σ (Y : C) : j₁ Y ≫ σ Y = 𝟙 Y := by
  have h : j₁ Y = coprod.inl ≫ compare Y Y := by simp [compare]
  rw [h, σ]; simp

theorem j₂_σ (Y : C) : j₂ Y ≫ σ Y = 𝟙 Y := by
  have h : j₂ Y = coprod.inr ≫ compare Y Y := by simp [compare]
  rw [h, σ]; simp

/-- Step 1. An arrow out of `Y × Y` is known from its compositions with `j₁` and `j₂`. -/
theorem out_ext {Y Z : C} {a b : Y ⨯ Y ⟶ Z} (h₁ : j₁ Y ≫ a = j₁ Y ≫ b) (h₂ : j₂ Y ≫ a = j₂ Y ≫ b) :
    a = b := by
  rw [← cancel_epi (compare Y Y)]
  apply coprod.hom_ext <;> simpa [compare] using by assumption

/-- Step 1. -/
theorem plus_zero {X Y : C} (f : X ⟶ Y) : plus f 0 = f := by
  have h : prod.lift f (0 : X ⟶ Y) = f ≫ j₁ Y := by apply prod.hom_ext <;> simp
  rw [plus_eq, h, Category.assoc, j₁_σ, Category.comp_id]

/-- Step 1. -/
theorem zero_plus {X Y : C} (f : X ⟶ Y) : plus 0 f = f := by
  have h : prod.lift (0 : X ⟶ Y) f = f ≫ j₂ Y := by apply prod.hom_ext <;> simp
  rw [plus_eq, h, Category.assoc, j₂_σ, Category.comp_id]

/-- Step 2: `(f + g)t = ft + gt`. -/
theorem comp_plus {W X Y : C} (t : W ⟶ X) (f g : X ⟶ Y) : t ≫ plus f g = plus (t ≫ f) (t ≫ g) := by
  rw [plus_eq, plus_eq, ← Category.assoc, prod.comp_lift]

/-- Step 2: `sσ = σ(s × s)`. -/
theorem σ_natural {Y Z : C} (s : Y ⟶ Z) : σ Y ≫ s = prod.map s s ≫ σ Z := by
  have h₁ : j₁ Y ≫ prod.map s s = s ≫ j₁ Z := by apply prod.hom_ext <;> simp
  have h₂ : j₂ Y ≫ prod.map s s = s ≫ j₂ Z := by apply prod.hom_ext <;> simp
  apply out_ext
  · rw [← Category.assoc, ← Category.assoc, j₁_σ, h₁, Category.assoc, j₁_σ, Category.id_comp,
      Category.comp_id]
  · rw [← Category.assoc, ← Category.assoc, j₂_σ, h₂, Category.assoc, j₂_σ, Category.id_comp,
      Category.comp_id]

/-- Step 2: `s(f + g) = sf + sg`. -/
theorem plus_comp {X Y Z : C} (f g : X ⟶ Y) (s : Y ⟶ Z) : plus f g ≫ s = plus (f ≫ s) (g ≫ s) := by
  rw [plus_eq, plus_eq, Category.assoc, σ_natural, ← Category.assoc, prod.lift_map]

/-- Step 3: the rule for two rows and two columns. -/
theorem exchange {X Y : C} (a b a' b' : X ⟶ Y) :
    plus (plus a b) (plus a' b') = plus (plus a a') (plus b b') := by
  have uv : plus (prod.lift a a') (prod.lift b b') = prod.lift (plus a b) (plus a' b') := by
    apply prod.hom_ext <;> simp [plus_comp]
  rw [plus_eq (plus a b), ← uv, plus_comp, ← plus_eq, ← plus_eq]

theorem assoc {X Y : C} (a b b' : X ⟶ Y) : plus (plus a b) b' = plus a (plus b b') := by
  simpa only [plus_zero, zero_plus] using exchange a b 0 b'

theorem comm {X Y : C} (b a' : X ⟶ Y) : plus b a' = plus a' b := by
  simpa only [plus_zero, zero_plus] using exchange 0 b a' 0

end Addition

/-! ### Step 4: no other addition -/

/-- The sum of two arrows for a given structure of a preadditive category. -/
def sumIn (P : Preadditive C) {X Y : C} (f g : X ⟶ Y) : X ⟶ Y := letI := P; f + g

/-- Step 4. Every addition that makes the category additive is `plus`. -/
theorem forced [Z : HasZeroMorphisms C] [HasBinaryProducts C] [HasBinaryCoproducts C]
    [∀ A B : C, IsIso (compare A B)] (P : Preadditive C) {X Y : C} (f g : X ⟶ Y) :
    sumIn P f g = plus f g := by
  -- the neutral arrows are those through the zero object
  obtain rfl : Z = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  change f + g = _
  have one : (prod.fst ≫ j₁ Y + prod.snd ≫ j₂ Y : Y ⨯ Y ⟶ Y ⨯ Y) = 𝟙 _ := by
    apply prod.hom_ext <;> simp
  have hσ : σ Y = prod.fst + prod.snd := by
    calc σ Y = (prod.fst ≫ j₁ Y + prod.snd ≫ j₂ Y) ≫ σ Y := by rw [one, Category.id_comp]
      _ = prod.fst + prod.snd := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, j₁_σ, j₂_σ, Category.comp_id,
          Category.comp_id]
  rw [plus_eq, hσ, Preadditive.comp_add, prod.lift_fst, prod.lift_snd]

attribute [local ext] Preadditive in
/-- Step 4: two structures with the same sums are equal. -/
theorem same (P Q : Preadditive C) (h : ∀ (X Y : C) (f g : X ⟶ Y), sumIn P f g = sumIn Q f g) :
    P = Q := by
  apply Preadditive.ext
  funext X Y
  apply AddCommGroup.ext
  funext f g
  exact h X Y f g

/-! ### Steps 5 and 6: the shear and the negative -/

section Negative

variable [HasZeroMorphisms C] [HasBinaryProducts C] [HasBinaryCoproducts C] [HasKernels C]
  [HasCokernels C] [∀ A B : C, IsIso (compare A B)]

/-- The arrow `s` with the components `p₁ + p₂` and `p₂`. -/
noncomputable def shear (X : C) : X ⨯ X ⟶ X ⨯ X := prod.lift (plus prod.fst prod.snd) prod.snd

/-- Step 5. -/
theorem shear_iso (ii : ∀ {X Y : C} (f : X ⟶ Y) h, Middle f h → IsIso h) (X : C) :
    IsIso (shear X) := by
  have left : ∀ {T : C} (t : T ⟶ X ⨯ X), t ≫ shear X = 0 → t = 0 := by
    intro T t ht
    have h₂ : t ≫ prod.snd = 0 := by simpa [shear] using congrArg (· ≫ prod.snd) ht
    have h₁ : plus (t ≫ prod.fst) (t ≫ prod.snd) = 0 := by
      simpa [shear, comp_plus] using congrArg (· ≫ prod.fst) ht
    rw [h₂, plus_zero] at h₁
    apply prod.hom_ext <;> simpa
  have s₁ : j₁ X ≫ shear X = j₁ X := by
    apply prod.hom_ext <;> simp [shear, comp_plus, plus_zero]
  have s₂ : j₂ X ≫ shear X = plus (j₁ X) (j₂ X) := by
    apply prod.hom_ext <;> simp [shear, comp_plus, plus_comp, plus_zero, zero_plus]
  have right : ∀ {T : C} (u : X ⨯ X ⟶ T), shear X ≫ u = 0 → u = 0 := by
    intro T u hu
    have h₁ : j₁ X ≫ u = 0 := by rw [← s₁, Category.assoc, hu, comp_zero]
    have h₂ : plus (j₁ X ≫ u) (j₂ X ≫ u) = 0 := by
      rw [← plus_comp, ← s₂, Category.assoc, hu, comp_zero]
    rw [h₁, zero_plus] at h₂
    apply out_ext
    · rw [h₁, comp_zero]
    · rw [h₂, comp_zero]
  obtain ⟨h, hh, -⟩ := middle (shear X)
  exact (iso_iff_middle (left _ (kernel.condition _)) (right _ (cokernel.condition _)) hh).2 (ii _ _ hh)

/-- Step 6: the identity has a negative. -/
theorem negative (ii : ∀ {X Y : C} (f : X ⟶ Y) h, Middle f h → IsIso h) (X : C) :
    ∃ n : X ⟶ X, plus n (𝟙 X) = 0 := by
  have := shear_iso (@ii) X
  have e : (j₂ X ≫ inv (shear X)) ≫ shear X = j₂ X := by simp
  have h₂ : (j₂ X ≫ inv (shear X)) ≫ prod.snd = 𝟙 X := by
    have := congrArg (· ≫ prod.snd) e
    simpa only [shear, Category.assoc, prod.lift_snd] using this
  have h₁ : plus ((j₂ X ≫ inv (shear X)) ≫ prod.fst) ((j₂ X ≫ inv (shear X)) ≫ prod.snd) = 0 := by
    have := congrArg (· ≫ prod.fst) e
    rw [← comp_plus]
    simpa only [shear, Category.assoc, prod.lift_fst] using this
  exact ⟨_, h₂ ▸ h₁⟩

/-- Step 6: `plus` makes the category additive. -/
theorem additive (ii : ∀ {X Y : C} (f : X ⟶ Y) h, Middle f h → IsIso h) :
    ∃ P : Preadditive C, ∀ {X Y : C} (f g : X ⟶ Y), sumIn P f g = plus f g := by
  choose n hn using negative (@ii)
  let group (X Y : C) : AddCommGroup (X ⟶ Y) :=
    { add := plus
      zero := 0
      neg := fun f => n X ≫ f
      add_assoc := assoc
      zero_add := zero_plus
      add_zero := plus_zero
      add_comm := comm
      nsmul := @nsmulRec _ ⟨0⟩ ⟨plus⟩
      zsmul := @zsmulRec _ ⟨0⟩ ⟨plus⟩ ⟨fun f => n X ≫ f⟩ (@nsmulRec _ ⟨0⟩ ⟨plus⟩)
      neg_add_cancel := fun f => by
        change plus (n X ≫ f) f = 0
        have := plus_comp (n X) (𝟙 X) f
        rwa [hn, zero_comp, Category.id_comp, eq_comm] at this }
  exact ⟨{ homGroup := group
           add_comp := fun _ _ _ f f' g => plus_comp f f' g
           comp_add := fun _ _ _ f g g' => comp_plus f g g' }, fun _ _ => rfl⟩

end Negative

/-- Step 6, last sentence: the converse half of `cat.middle.abelian` (b). If all middle arrows are
isomorphisms, each monomorphism is a kernel of its cokernel and each epimorphism a cokernel of its
kernel. -/
theorem abelian [HasZeroObject C] [Z : HasZeroMorphisms C] [HasBinaryProducts C] [HasKernels C]
    [HasCokernels C] (ii : ∀ {X Y : C} (f : X ⟶ Y) h, Middle f h → IsIso h) (P : Preadditive C) :
    ∃ A : Abelian C, A.toPreadditive = P := by
  obtain rfl : Z = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have monos : IsNormalMonoCategory C := ⟨fun {X Y} f _ => by
    obtain ⟨h, hh, -⟩ := middle f
    have := ii f h hh
    have k0 : kernel.ι f = 0 := by rw [← cancel_mono f, kernel.condition, zero_comp]
    have := cokernel_of_zero _ k0
    let e := cokernel.π (kernel.ι f) ≫ h
    have he : e ≫ kernel.ι (cokernel.π f) = f := by rw [Category.assoc]; exact hh.symm
    exact ⟨{ Z := _, g := cokernel.π f, w := cokernel.condition f
             isLimit := KernelFork.IsLimit.ofι _ _
               (fun a ha => kernel.lift _ a ha ≫ inv e)
               (fun a ha => by
                 rw [Category.assoc, (IsIso.inv_comp_eq e).2 he.symm, kernel.lift_ι])
               (fun a ha b hb => by
                 rw [← cancel_mono f, hb, Category.assoc, (IsIso.inv_comp_eq e).2 he.symm,
                   kernel.lift_ι]) }⟩⟩
  have epis : IsNormalEpiCategory C := ⟨fun {X Y} f _ => by
    obtain ⟨h, hh, -⟩ := middle f
    have := ii f h hh
    have c0 : cokernel.π f = 0 := by rw [← cancel_epi f, cokernel.condition, comp_zero]
    have := kernel_of_zero _ c0
    let e := h ≫ kernel.ι (cokernel.π f)
    have he : cokernel.π (kernel.ι f) ≫ e = f := hh.symm
    exact ⟨{ W := _, g := kernel.ι f, w := kernel.condition f
             isColimit := CokernelCofork.IsColimit.ofπ _ _
               (fun a ha => inv e ≫ cokernel.desc _ a ha)
               (fun a ha => by
                 rw [← Category.assoc, (IsIso.comp_inv_eq e).2 he.symm, cokernel.π_desc])
               (fun a ha b hb => by
                 rw [← cancel_epi f, hb, ← Category.assoc, (IsIso.comp_inv_eq e).2 he.symm,
                   cokernel.π_desc]) }⟩⟩
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact ⟨{ toPreadditive := P, toIsNormalMonoCategory := monos, toIsNormalEpiCategory := epis }, rfl⟩

/-- `cat.middle.addition-forced.proof`. Let `C` have a zero object, products and sums of two objects,
kernels and cokernels. Each arrow has exactly one middle arrow. If (i) all arrows `A + B → A × B` and
(ii) all middle arrows are isomorphisms, then exactly one addition makes `C` additive, its sum is
`∇ ∘ c⁻¹ ∘ (f, g)`, and with it `C` is abelian. -/
theorem additionForced [HasZeroObject C] [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasBinaryCoproducts C] [HasKernels C] [HasCokernels C] :
    (∀ {X Y : C} (f : X ⟶ Y), ∃! h, Middle f h) ∧
    ∀ (_ : ∀ A B : C, IsIso (compare A B)) (_ : ∀ {X Y : C} (f : X ⟶ Y) h, Middle f h → IsIso h),
      ∃ P : Preadditive C, (∀ Q : Preadditive C, Q = P) ∧
        (∀ {X Y : C} (f g : X ⟶ Y),
          sumIn P f g = prod.lift f g ≫ inv (compare Y Y) ≫ coprod.desc (𝟙 Y) (𝟙 Y)) ∧
        ∃ A : Abelian C, A.toPreadditive = P := by
  refine ⟨middle, fun i ii => ?_⟩
  obtain ⟨P, hP⟩ := additive (@ii)
  exact ⟨P, fun Q => same Q P fun X Y f g => (forced Q f g).trans (hP f g).symm, hP,
    abelian (@ii) P⟩

/-! ### The same words for a product and a sum that are given by a construction -/

section Concrete

variable [HasZeroMorphisms C] [HasBinaryProducts C] [HasBinaryCoproducts C]

/-- For any sum `S` and any product `P` of `A` and `B`, the arrow `S → P` with the components `1, 0`
and `0, 1` is an isomorphism exactly if `c` is one. -/
theorem compare_iff {A B S P : C} {i : A ⟶ S} {j : B ⟶ S} {p : P ⟶ A} {q : P ⟶ B}
    (hS : IsColimit (BinaryCofan.mk i j)) (hP : IsLimit (BinaryFan.mk p q)) (m : S ⟶ P)
    (h₁ : i ≫ m ≫ p = 𝟙 A) (h₂ : i ≫ m ≫ q = 0) (h₃ : j ≫ m ≫ p = 0) (h₄ : j ≫ m ≫ q = 𝟙 B) :
    IsIso (compare A B) ↔ IsIso m := by
  let α : S ≅ A ⨿ B := hS.coconePointUniqueUpToIso (colimit.isColimit (pair A B))
  let β : P ≅ A ⨯ B := hP.conePointUniqueUpToIso (limit.isLimit (pair A B))
  have a₁ : i ≫ α.hom = coprod.inl :=
    hS.comp_coconePointUniqueUpToIso_hom (colimit.isColimit (pair A B)) ⟨WalkingPair.left⟩
  have a₂ : j ≫ α.hom = coprod.inr :=
    hS.comp_coconePointUniqueUpToIso_hom (colimit.isColimit (pair A B)) ⟨WalkingPair.right⟩
  have b₁ : β.hom ≫ prod.fst = p :=
    hP.conePointUniqueUpToIso_hom_comp (limit.isLimit (pair A B)) ⟨WalkingPair.left⟩
  have b₂ : β.hom ≫ prod.snd = q :=
    hP.conePointUniqueUpToIso_hom_comp (limit.isLimit (pair A B)) ⟨WalkingPair.right⟩
  have e : α.hom ≫ compare A B = m ≫ β.hom := by
    apply BinaryCofan.IsColimit.hom_ext hS
    · change i ≫ α.hom ≫ compare A B = i ≫ m ≫ β.hom
      rw [← Category.assoc, a₁]
      apply prod.hom_ext <;> simp [compare, b₁, b₂, h₁, h₂]
    · change j ≫ α.hom ≫ compare A B = j ≫ m ≫ β.hom
      rw [← Category.assoc, a₂]
      apply prod.hom_ext <;> simp [compare, b₁, b₂, h₃, h₄]
  constructor
  · intro _
    rw [(Iso.eq_comp_inv β).2 e.symm]; infer_instance
  · intro _
    rw [(Iso.eq_inv_comp α).2 e]; infer_instance

/-- `plus` computed on an object `S` that is a sum of `Y` and `Y` and has projections. -/
theorem plus_concrete [∀ A B : C, IsIso (compare A B)] {X Y S : C} {i j : Y ⟶ S} {p q : S ⟶ Y}
    (hS : IsColimit (BinaryCofan.mk i j)) (h₁ : i ≫ p = 𝟙 Y) (h₂ : i ≫ q = 0) (h₃ : j ≫ p = 0)
    (h₄ : j ≫ q = 𝟙 Y) {f g : X ⟶ Y} (l : X ⟶ S) (lf : l ≫ p = f) (lg : l ≫ q = g)
    (d : S ⟶ Y) (d₁ : i ≫ d = 𝟙 Y) (d₂ : j ≫ d = 𝟙 Y) : plus f g = l ≫ d := by
  have k : prod.lift p q ≫ σ Y = d := by
    apply BinaryCofan.IsColimit.hom_ext hS
    · change i ≫ prod.lift p q ≫ σ Y = i ≫ d
      rw [← Category.assoc, prod.comp_lift, h₁, h₂, d₁]; exact j₁_σ Y
    · change j ≫ prod.lift p q ≫ σ Y = j ≫ d
      rw [← Category.assoc, prod.comp_lift, h₃, h₄, d₂]; exact j₂_σ Y
  rw [plus_eq, ← k, ← Category.assoc, prod.comp_lift, lf, lg]

end Concrete

end Arche.Lessons.Next.N6Middle.AdditionForced
