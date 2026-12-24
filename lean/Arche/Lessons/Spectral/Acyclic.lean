import Arche.Lessons.AbelianCategories.Snake
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Tactic

/-!
# Acyclic resolutions compute derived functors

`F.rightDerived n` is Mathlib's functor, the cohomology of `F` applied to an injective resolution.
That it does not depend on the resolution, and `R⁰F ≅ F` for a left exact `F`, belong to the
definition and are taken from Mathlib. The long exact sequence is proved here, as in the atom, by
building the three resolutions together.
-/

namespace Arche.Lessons.Spectral.Acyclic
open CategoryTheory Category Limits
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Elements

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- `0 → A → J⁰ → J¹ → ⋯` is exact. -/
structure IsRes {A : C} (J : CochainComplex C ℕ) (ε : A ⟶ J.X 0) : Prop where
  w : ε ≫ J.d 0 1 = 0
  mono : Mono ε
  ex₀ : (ShortComplex.mk ε (J.d 0 1) w).Exact
  ex : ∀ n, (ShortComplex.mk _ _ (J.d_comp_d n (n + 1) (n + 2))).Exact

lemma IsRes.exactAt {A : C} {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0} (h : IsRes J ε) (n : ℕ) :
    J.ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).2 (h.ex n)

/-- An exact sequence of injective objects as a resolution in the sense of Mathlib. -/
noncomputable def IsRes.res {A : C} {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0} (h : IsRes J ε)
    (hJ : ∀ n, Injective (J.X n)) : InjectiveResolution A where
  cocomplex := J
  injective := hJ
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨ε, h.w⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨h.ex₀, h.mono⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      · exact ((CochainComplex.single₀ C).obj A).shape 0 0 (by simp)
      · rfl
      · exact J.shape 0 0 (by simp)
    · rw [quasiIsoAt_iff_exactAt]
      · exact h.exactAt _
      · apply CochainComplex.exactAt_succ_single_obj⟩

lemma IsRes.res_ι {A : C} {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0} (h : IsRes J ε)
    (hJ : ∀ n, Injective (J.X n)) : (h.res hJ).ι.f 0 = ε := by simp [IsRes.res]

variable (C) in
/-- Short exact sequences `0 → Z n → J n → Z (n + 1) → 0`. -/
structure Glue where
  Z : ℕ → C
  J : ℕ → C
  i : ∀ n, Z n ⟶ J n
  p : ∀ n, J n ⟶ Z (n + 1)
  w : ∀ n, i n ≫ p n = 0
  ex : ∀ n, (ShortComplex.mk _ _ (w n)).ShortExact

/-- They are glued to the complex `J 0 → J 1 → ⋯`. -/
abbrev Glue.cx (G : Glue C) : CochainComplex C ℕ where
  X := G.J
  d m n := if h : m + 1 = n then (G.p m ≫ G.i (m + 1)) ≫ eqToHom (by rw [h]) else 0
  shape m n h := dite_eq_right h
  d_comp_d' m n k := by
    rintro rfl rfl
    simp [reassoc_of% (G.w (m + 1))]

lemma Glue.cx_d (G : Glue C) (n : ℕ) : G.cx.d n (n + 1) = G.p n ≫ G.i (n + 1) := by simp

/-- Exactness is not disturbed by an epimorphism before and a monomorphism after the sequence. -/
lemma exact_comp {V X Y Z W : C} (e : V ⟶ X) [Epi e] {f : X ⟶ Y} {g : Y ⟶ Z} (m : Z ⟶ W) [Mono m]
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (w' : (e ≫ f) ≫ g ≫ m = 0) :
    (ShortComplex.mk (e ≫ f) (g ≫ m) w').Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements] at h ⊢
  intro T x (hx : x ≫ g ≫ m = 0)
  obtain ⟨T', π, hπ, y, hy⟩ := h x ((cancel_mono m).1 (by rw [assoc, hx, zero_comp]))
  obtain ⟨T'', π', hπ', z, hz⟩ := surjective_up_to_refinements_of_epi e y
  refine ⟨T'', π' ≫ π, epi_comp _ _, z, ?_⟩
  change π ≫ x = y ≫ f at hy
  change (π' ≫ π) ≫ x = z ≫ e ≫ f
  rw [assoc, hy, reassoc_of% hz]

lemma Glue.isRes (G : Glue C) : IsRes G.cx (G.i 0) := by
  have m (n : ℕ) : Mono (G.i n) := (G.ex n).mono_f
  have e (n : ℕ) : Epi (G.p n) := (G.ex n).epi_g
  have w : G.i 0 ≫ G.cx.d 0 1 = 0 :=
    (congrArg (G.i 0 ≫ ·) (G.cx_d 0)).trans (by
      change G.i 0 ≫ G.p 0 ≫ G.i 1 = 0
      rw [reassoc_of% (G.w 0), zero_comp])
  refine ⟨w, m 0, ?_, fun n => ?_⟩
  · have h := exact_comp (𝟙 _) (G.i 1) (G.ex 0).exact (by
      rw [id_comp, reassoc_of% (G.w 0), zero_comp])
    refine ShortComplex.exact_of_iso ?_ h
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (id_comp _).trans ((id_comp (G.i 0)).symm.trans (comp_id _).symm)
    · exact (id_comp _).trans ((G.cx_d 0).trans (comp_id _).symm)
  · have h := exact_comp (G.p n) (G.i (n + 2)) (G.ex (n + 1)).exact (by
      rw [assoc, reassoc_of% (G.w (n + 1)), zero_comp, comp_zero])
    refine ShortComplex.exact_of_iso ?_ h
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (id_comp _).trans ((G.cx_d n).trans (comp_id _).symm)
    · exact (id_comp _).trans ((G.cx_d (n + 1)).trans (comp_id _).symm)

/-- Exactness is carried over by isomorphisms. -/
lemma exact_iso {X Y Z X' Y' Z' : D} (e₁ : X ≅ X') (e₂ : Y ≅ Y') (e₃ : Z ≅ Z') {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {w' : f' ≫ g' = 0} (h : (ShortComplex.mk f' g' w').Exact)
    (h₁ : f ≫ e₂.hom = e₁.hom ≫ f') (h₂ : g ≫ e₃.hom = e₂.hom ≫ g') :
    ∃ w, (ShortComplex.mk f g w).Exact := by
  refine ⟨?_, ?_⟩
  · rw [← cancel_mono e₃.hom, assoc, h₂, reassoc_of% h₁, w', comp_zero, zero_comp]
  · exact ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk f' g' w')
      e₁.symm e₂.symm e₃.symm ((Iso.inv_comp_eq _).2 (by
        change f = e₁.hom ≫ f' ≫ e₂.inv
        rw [← assoc, ← h₁, assoc, e₂.hom_inv_id, comp_id])) ((Iso.inv_comp_eq _).2 (by
        change g = e₂.hom ≫ g' ≫ e₃.inv
        rw [← assoc, ← h₂, assoc, e₃.hom_inv_id, comp_id]))) h

/-! ### Step 1: the three resolutions -/

section Horseshoe
variable [EnoughInjectives C]

/-- `A → I`. -/
noncomputable abbrev a (S : ShortComplex C) : S.X₁ ⟶ Injective.under S.X₁ := Injective.ι _

/-- `C → K`. -/
noncomputable abbrev c (S : ShortComplex C) : S.X₃ ⟶ Injective.under S.X₃ := Injective.ι _

/-- `B → I ⊕ K`, from an extension of `A → I` and from `B → C → K`. -/
noncomputable def b (S : ShortComplex C) [Mono S.f] :
    S.X₂ ⟶ Injective.under S.X₁ ⊞ Injective.under S.X₃ :=
  biprod.lift (Injective.factorThru (a S) S.f) (S.g ≫ c S)

lemma f_b (S : ShortComplex C) [Mono S.f] : S.f ≫ b S = a S ≫ biprod.inl := by
  ext <;> simp [b]

lemma g_c (S : ShortComplex C) [Mono S.f] : S.g ≫ c S = b S ≫ biprod.snd := by simp [b]

lemma mono_b {S : ShortComplex C} (hS : S.ShortExact) [Mono S.f] : Mono (b S) := by
  refine Preadditive.mono_of_cancel_zero _ fun {T} x hx => ?_
  have h1 : x ≫ S.g = 0 := by
    rw [← cancel_mono (c S), assoc, g_c, reassoc_of% hx, zero_comp, zero_comp]
  obtain ⟨y, rfl⟩ : ∃ y, y ≫ S.f = x := ⟨hS.exact.lift x h1, hS.exact.lift_f x h1⟩
  rw [assoc, f_b, ← assoc] at hx
  have h2 : y ≫ a S = 0 := by rw [← cancel_mono (biprod.inl : _ ⟶ _ ⊞ Injective.under S.X₃), hx,
    zero_comp]
  rw [(cancel_mono (a S)).1 (h2.trans zero_comp.symm), zero_comp]

/-- The sequence of the cokernels. -/
noncomputable def nx (S : ShortComplex C) [Mono S.f] : ShortComplex C :=
  ShortComplex.mk (cokernel.map (a S) (b S) S.f biprod.inl (f_b S))
    (cokernel.map (b S) (c S) S.g biprod.snd (g_c S))
    (by rw [← cancel_epi (cokernel.π _)]; simp)

/-- `I → I/A`. -/
noncomputable def πa (S : ShortComplex C) [Mono S.f] : Injective.under S.X₁ ⟶ (nx S).X₁ :=
  cokernel.π (a S)

/-- `I ⊕ K → (I ⊕ K)/B`. -/
noncomputable def πb (S : ShortComplex C) [Mono S.f] :
    Injective.under S.X₁ ⊞ Injective.under S.X₃ ⟶ (nx S).X₂ := cokernel.π (b S)

/-- `K → K/C`. -/
noncomputable def πc (S : ShortComplex C) [Mono S.f] : Injective.under S.X₃ ⟶ (nx S).X₃ :=
  cokernel.π (c S)

lemma πa_f (S : ShortComplex C) [Mono S.f] : πa S ≫ (nx S).f = biprod.inl ≫ πb S :=
  cokernel.π_desc _ _ _

lemma πb_g (S : ShortComplex C) [Mono S.f] : πb S ≫ (nx S).g = biprod.snd ≫ πc S :=
  cokernel.π_desc _ _ _

/-- It is exact again, by the snake lemma. -/
lemma nx_exact {S : ShortComplex C} (hS : S.ShortExact) [Mono S.f] : (nx S).ShortExact := by
  have hg := hS.epi_g
  have sp : (ShortComplex.mk (biprod.inl : _ ⟶ Injective.under S.X₁ ⊞ Injective.under S.X₃)
      biprod.snd biprod.inl_snd).ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  obtain ⟨⟨δ, hδ, -⟩, h, -, h'⟩ := AbelianCategories.Snake.snake S.f S.g biprod.inl biprod.snd
    (a S) (b S) (c S) (f_b S) (g_c S) ((exactAt_iff_exact _ _).2 ⟨_, hS.exact⟩) hg inferInstance
    ((exactAt_iff_exact _ _).2 ⟨_, sp.exact⟩)
  obtain ⟨-, -, h1, h2⟩ := h δ hδ
  obtain ⟨_, h1⟩ := (exactAt_iff_exact _ _).1 h1
  obtain ⟨_, h2⟩ := (exactAt_iff_exact _ _).1 h2
  have z : δ = 0 := by
    have : IsZero (kernel (c S)) := isZero_kernel_of_mono _
    exact this.eq_of_src _ _
  exact { exact := h2, mono_f := h1.mono_g z, epi_g := h' inferInstance }

/-- The iterated sequences of cokernels. -/
noncomputable def seq (S : ShortComplex C) (hS : S.ShortExact) :
    ℕ → { S : ShortComplex C // S.ShortExact }
  | 0 => ⟨S, hS⟩
  | n + 1 => have := (seq S hS n).2.mono_f; ⟨nx (seq S hS n).1, nx_exact (seq S hS n).2⟩

omit [EnoughInjectives C] in
lemma coker_exact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  { exact := ShortComplex.exact_cokernel f }

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The pieces of the resolution of `A`. -/
noncomputable def G₁ : Glue C where
  Z n := (seq S hS n).1.X₁
  J n := Injective.under (seq S hS n).1.X₁
  i _ := a _
  p n := have := (seq S hS n).2.mono_f; πa (seq S hS n).1
  w _ := cokernel.condition _
  ex _ := coker_exact _

/-- The pieces of the resolution of `C`. -/
noncomputable def G₃ : Glue C where
  Z n := (seq S hS n).1.X₃
  J n := Injective.under (seq S hS n).1.X₃
  i _ := c _
  p n := have := (seq S hS n).2.mono_f; πc (seq S hS n).1
  w _ := cokernel.condition _
  ex _ := coker_exact _

/-- The pieces of the resolution of `B`, with the terms `Iⁿ ⊕ Kⁿ`. -/
noncomputable def G₂ : Glue C where
  Z n := (seq S hS n).1.X₂
  J n := Injective.under (seq S hS n).1.X₁ ⊞ Injective.under (seq S hS n).1.X₃
  i n := have := (seq S hS n).2.mono_f; b _
  p n := have := (seq S hS n).2.mono_f; πb (seq S hS n).1
  w _ := cokernel.condition _
  ex n := have := (seq S hS n).2.mono_f; have := mono_b (seq S hS n).2; coker_exact _

/-- `I → I ⊕ K`. -/
noncomputable def mapI : (G₁ hS).cx ⟶ (G₂ hS).cx :=
  CochainComplex.ofHom (fun n => (biprod.inl : _ ⟶ Injective.under (seq S hS n).1.X₁ ⊞
    Injective.under (seq S hS n).1.X₃)) fun n => by
    have m := (seq S hS n).2.mono_f
    have m' := (seq S hS (n + 1)).2.mono_f
    refine Eq.symm ((congrArg (biprod.inl ≫ ·) ((G₂ hS).cx_d n)).trans (Eq.trans ?_
      (congrArg (· ≫ biprod.inl) ((G₁ hS).cx_d n)).symm))
    change Mono (nx (seq S hS n).1).f at m'
    change biprod.inl ≫ πb (seq S hS n).1 ≫ b (nx (seq S hS n).1) =
      (πa (seq S hS n).1 ≫ a (nx (seq S hS n).1)) ≫ biprod.inl
    rw [assoc, ← f_b, ← assoc, ← assoc, πa_f]

/-- `I ⊕ K → K`. -/
noncomputable def mapK : (G₂ hS).cx ⟶ (G₃ hS).cx :=
  CochainComplex.ofHom (fun n => (biprod.snd : Injective.under (seq S hS n).1.X₁ ⊞
    Injective.under (seq S hS n).1.X₃ ⟶ _)) fun n => by
    have m := (seq S hS n).2.mono_f
    have m' := (seq S hS (n + 1)).2.mono_f
    refine Eq.symm ((congrArg (biprod.snd ≫ ·) ((G₃ hS).cx_d n)).trans (Eq.trans ?_
      (congrArg (· ≫ biprod.snd) ((G₂ hS).cx_d n)).symm))
    change Mono (nx (seq S hS n).1).f at m'
    change biprod.snd ≫ πc (seq S hS n).1 ≫ c (nx (seq S hS n).1) =
      (πb (seq S hS n).1 ≫ b (nx (seq S hS n).1)) ≫ biprod.snd
    rw [assoc, ← g_c, ← assoc, ← assoc, πb_g]

/-- The exact sequence `0 → I → I ⊕ K → K → 0` of complexes. -/
noncomputable abbrev threeCx : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (mapI hS) (mapK hS) (by ext n : 1; exact biprod.inl_snd)

lemma inj₁ (n : ℕ) : Injective ((G₁ hS).cx.X n) := Injective.injective_under _
lemma inj₃ (n : ℕ) : Injective ((G₃ hS).cx.X n) := Injective.injective_under _
lemma inj₂ (n : ℕ) : Injective ((G₂ hS).cx.X n) := by
  change Injective (Injective.under _ ⊞ Injective.under _); infer_instance

variable (F : C ⥤ D) [F.Additive]

/-- An additive functor respects the sequence, which splits in each degree. -/
lemma three_exact : ((threeCx hS).map (F.mapHomologicalComplex _)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    ((ShortComplex.Splitting.ofHasBinaryBiproduct (Injective.under (seq S hS n).1.X₁)
      (Injective.under (seq S hS n).1.X₃)).map F).shortExact

include hS in
/-- The long exact sequence of the derived functors. -/
theorem long : ∃ δ : ∀ k, (F.rightDerived k).obj S.X₃ ⟶ (F.rightDerived (k + 1)).obj S.X₁, ∀ k,
    (∃ w, (ShortComplex.mk ((F.rightDerived k).map S.f) ((F.rightDerived k).map S.g) w).Exact) ∧
    (∃ w, (ShortComplex.mk ((F.rightDerived k).map S.g) (δ k) w).Exact) ∧
    (∃ w, (ShortComplex.mk (δ k) ((F.rightDerived (k + 1)).map S.f) w).Exact) := by
  have m := hS.mono_f
  let I₁ := (G₁ hS).isRes.res (inj₁ hS)
  let I₂ := (G₂ hS).isRes.res (inj₂ hS)
  let I₃ := (G₃ hS).isRes.res (inj₃ hS)
  let T := (threeCx hS).map (F.mapHomologicalComplex (ComplexShape.up ℕ))
  let e₁ (k : ℕ) : (F.rightDerived k).obj S.X₁ ≅ T.X₁.homology k := I₁.isoRightDerivedObj F k
  let e₂ (k : ℕ) : (F.rightDerived k).obj S.X₂ ≅ T.X₂.homology k := I₂.isoRightDerivedObj F k
  let e₃ (k : ℕ) : (F.rightDerived k).obj S.X₃ ≅ T.X₃.homology k := I₃.isoRightDerivedObj F k
  have E : T.ShortExact := three_exact hS F
  have cf : I₁.ι.f 0 ≫ (mapI hS).f 0 = S.f ≫ I₂.ι.f 0 := by
    rw [IsRes.res_ι, IsRes.res_ι]; exact (f_b S).symm
  have cg : I₂.ι.f 0 ≫ (mapK hS).f 0 = S.g ≫ I₃.ι.f 0 := by
    rw [IsRes.res_ι, IsRes.res_ι]; exact (g_c S).symm
  have nf (k : ℕ) : (F.rightDerived k).map S.f ≫ (e₂ k).hom =
      (e₁ k).hom ≫ HomologicalComplex.homologyMap T.f k :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality S.f I₁ I₂ (mapI hS) cf F k
  have ng (k : ℕ) : (F.rightDerived k).map S.g ≫ (e₃ k).hom =
      (e₂ k).hom ≫ HomologicalComplex.homologyMap T.g k :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality S.g I₂ I₃ (mapK hS) cg F k
  have nδ (k : ℕ) : ((e₃ k).hom ≫ E.δ k (k + 1) rfl ≫ (e₁ (k + 1)).inv) ≫ (e₁ (k + 1)).hom =
      (e₃ k).hom ≫ E.δ k (k + 1) rfl := by rw [assoc, assoc, Iso.inv_hom_id, comp_id]
  exact ⟨fun k => (e₃ k).hom ≫ E.δ k (k + 1) rfl ≫ (e₁ (k + 1)).inv, fun k =>
    ⟨exact_iso (e₁ k) (e₂ k) (e₃ k) (E.homology_exact₂ k) (nf k) (ng k),
      exact_iso (e₂ k) (e₃ k) (e₁ (k + 1)) (E.homology_exact₃ k (k + 1) rfl) (ng k) (nδ k),
      exact_iso (e₃ k) (e₁ (k + 1)) (e₂ (k + 1)) (E.homology_exact₁ k (k + 1) rfl) (nδ k)
        (nf (k + 1))⟩⟩

end Horseshoe
/-! ### Step 2: the degree is shifted -/

section Shift
variable {A : C} {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0} (h : IsRes J ε)
include h

/-- `0 → Zⁿ → Jⁿ → Zⁿ⁺¹ → 0`, where `Zⁿ` is the kernel of `Jⁿ → Jⁿ⁺¹`; by exactness it is the image
of the map before it. -/
lemma sesZ (n : ℕ) : (ShortComplex.mk (J.iCycles n) (J.toCycles n (n + 1)) (by
    rw [← cancel_mono (J.iCycles (n + 1))]; simp)).ShortExact := by
  refine { exact := ?_, mono_f := inferInstanceAs (Mono (J.iCycles n)), epi_g := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x (hx : x ≫ J.toCycles n (n + 1) = 0)
    have hx' : x ≫ J.d n (n + 1) = 0 :=
      (congrArg (x ≫ ·) (J.toCycles_i n (n + 1)).symm).trans (by
        change x ≫ J.toCycles n (n + 1) ≫ J.iCycles (n + 1) = 0
        rw [reassoc_of% hx, zero_comp])
    exact ⟨T, 𝟙 T, inferInstance, J.liftCycles x (n + 1) (by simp) hx', by simp⟩
  · change Epi (J.toCycles n (n + 1))
    rw [epi_iff_surjective_up_to_refinements]
    intro T y
    obtain ⟨T', π, hπ, z, hz⟩ := (h.ex n).exact_up_to_refinements (y ≫ J.iCycles (n + 1)) (by simp)
    refine ⟨T', π, hπ, z, ?_⟩
    rw [← cancel_mono (J.iCycles (n + 1)), assoc, assoc, J.toCycles_i]
    exact hz

/-- `A = Z⁰`. -/
lemma isoZ₀ : Nonempty (A ≅ J.cycles 0) := by
  have := h.mono
  let l := J.liftCycles ε 1 (by simp) h.w
  have m : Mono l := mono_of_mono_fac (J.liftCycles_i ε 1 (by simp) h.w)
  have e : Epi l := by
    rw [epi_iff_surjective_up_to_refinements]
    intro T y
    obtain ⟨T', π, hπ, z, hz⟩ := h.ex₀.exact_up_to_refinements (y ≫ J.iCycles 0) (by simp)
    refine ⟨T', π, hπ, z, ?_⟩
    rw [← cancel_mono (J.iCycles 0), assoc, assoc, J.liftCycles_i]
    exact hz
  have := isIso_of_mono_of_epi l
  exact ⟨asIso l⟩

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
  (hJ : ∀ n k, IsZero ((F.rightDerived (k + 1)).obj (J.X n)))
include hJ

/-- `R^k F(Zⁿ⁺¹) ≅ R^{k+1} F(Zⁿ)` for `k ≥ 1`. -/
lemma shift (n k : ℕ) : Nonempty ((F.rightDerived (k + 1)).obj (J.cycles (n + 1)) ≅
    (F.rightDerived (k + 2)).obj (J.cycles n)) := by
  obtain ⟨δ, hδ⟩ := long (sesZ h n) F
  obtain ⟨-, ⟨w, e⟩, ⟨w', e'⟩⟩ := hδ (k + 1)
  have : Mono (δ (k + 1)) := e.mono_g ((hJ n k).eq_of_src _ _)
  have : Epi (δ (k + 1)) := e'.epi_f ((hJ n (k + 1)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (δ (k + 1))
  exact ⟨asIso (δ (k + 1))⟩

/-- `R¹F(Zⁿ)` is the cokernel of `FJⁿ → FZⁿ⁺¹`. -/
lemma first [PreservesFiniteLimits F] (n : ℕ) :
    Nonempty (cokernel (F.map (J.toCycles n (n + 1))) ≅ (F.rightDerived 1).obj (J.cycles n)) := by
  obtain ⟨δ, hδ⟩ := long (sesZ h n) F
  obtain ⟨-, ⟨w, e⟩, ⟨w', e'⟩⟩ := hδ 0
  have : Epi (δ 0) := e'.epi_f ((hJ n 0).eq_of_tgt _ _)
  exact ⟨(cokernel.mapIso _ _ (F.rightDerivedZeroIsoSelf.app _) (F.rightDerivedZeroIsoSelf.app _)
    (F.rightDerivedZeroIsoSelf.hom.naturality (J.toCycles n (n + 1)))).symm ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso e.gIsCokernel⟩

/-- `R^{n+1} F(Z^m) ≅ R¹F(Z^{m+n})`. -/
lemma descend (n : ℕ) : ∀ m, Nonempty ((F.rightDerived (n + 1)).obj (J.cycles m) ≅
    (F.rightDerived 1).obj (J.cycles (m + n))) := by
  induction n with
  | zero => exact fun m => ⟨Iso.refl _⟩
  | succ n ih =>
    intro m
    obtain ⟨e⟩ := shift h F hJ m n
    obtain ⟨e'⟩ := ih (m + 1)
    rw [show m + (n + 1) = m + 1 + n by ring]
    exact ⟨e.symm ≪≫ e'⟩

end Shift

/-! ### Step 3: the cohomology of `FJ` -/

section Third
variable (J : CochainComplex C ℕ) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- `FZⁿ` is the kernel of `FJⁿ → FJⁿ⁺¹`. -/
lemma kernel_image (n : ℕ) :
    ∃ θ : F.obj (J.cycles n) ≅ ((F.mapHomologicalComplex _).obj J).cycles n,
      θ.hom ≫ ((F.mapHomologicalComplex _).obj J).iCycles n = F.map (J.iCycles n) := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  have l₁ := isLimitForkMapOfIsLimit' F _ (J.cyclesIsKernel n (n + 1) (by simp))
  have l₂ := K.cyclesIsKernel n (n + 1) (by simp)
  exact ⟨l₁.conePointUniqueUpToIso l₂, l₁.conePointUniqueUpToIso_hom_comp l₂ WalkingParallelPair.zero⟩

/-- `Hⁿ⁺¹(FJ)` is the cokernel of `FJⁿ → FZⁿ⁺¹`. -/
lemma homology_succ (n : ℕ) : Nonempty (((F.mapHomologicalComplex _).obj J).homology (n + 1) ≅
    cokernel (F.map (J.toCycles n (n + 1)))) := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  obtain ⟨θ, hθ⟩ := kernel_image J F (n + 1)
  have e : F.map (J.toCycles n (n + 1)) ≫ θ.hom = 𝟙 _ ≫ K.toCycles n (n + 1) := by
    rw [← cancel_mono (K.iCycles (n + 1)), assoc, assoc, K.toCycles_i, hθ, ← F.map_comp,
      J.toCycles_i]
    exact (id_comp _).symm
  exact ⟨(K.homologyIsCokernel n (n + 1) (by simp)).coconePointUniqueUpToIso (cokernelIsCokernel _) ≪≫
    (cokernel.mapIso _ _ (Iso.refl _) θ e).symm⟩

/-- `H⁰(FJ) ≅ FZ⁰`. -/
lemma homology_zero :
    Nonempty (((F.mapHomologicalComplex _).obj J).homology 0 ≅ F.obj (J.cycles 0)) := by
  obtain ⟨θ, -⟩ := kernel_image J F 0
  exact ⟨(CochainComplex.isoHomologyπ₀ _).symm ≪≫ θ.symm⟩

end Third

/-! ### Step 4 -/

/-- An acyclic resolution computes the right derived functors. -/
theorem right [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] {A : C}
    {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0} (h : IsRes J ε)
    (hJ : ∀ n k, IsZero ((F.rightDerived (k + 1)).obj (J.X n))) (n : ℕ) :
    Nonempty ((F.rightDerived n).obj A ≅ ((F.mapHomologicalComplex _).obj J).homology n) := by
  obtain ⟨a⟩ := isoZ₀ h
  cases n with
  | zero =>
    obtain ⟨e⟩ := homology_zero J F
    exact ⟨F.rightDerivedZeroIsoSelf.app A ≪≫ F.mapIso a ≪≫ e.symm⟩
  | succ n =>
    obtain ⟨e₁⟩ := descend h F hJ n 0
    obtain ⟨e₂⟩ := first h F hJ n
    obtain ⟨e₃⟩ := homology_succ J F n
    rw [zero_add] at e₁
    exact ⟨(F.rightDerived (n + 1)).mapIso a ≪≫ e₁ ≪≫ e₂.symm ≪≫ e₃.symm⟩

/-! ### Step 5: all arrows reversed -/

/-- `⋯ → J₁ → J₀ → A → 0` is exact. -/
structure IsCores {A : C} (J : ChainComplex C ℕ) (ε : J.X 0 ⟶ A) : Prop where
  w : J.d 1 0 ≫ ε = 0
  epi : Epi ε
  ex₀ : (ShortComplex.mk (J.d 1 0) ε w).Exact
  ex : ∀ n, (ShortComplex.mk _ _ (J.d_comp_d (n + 2) (n + 1) n)).Exact

/-- A chain complex with reversed arrows. -/
def opCx (K : ChainComplex C ℕ) : CochainComplex Cᵒᵖ ℕ := K.op

lemma opCx_homology (K : ChainComplex C ℕ) (n : ℕ) :
    Nonempty ((opCx K).homology n ≅ Opposite.op (K.homology n)) := ⟨K.homologyOp n⟩

lemma IsCores.op {A : C} {J : ChainComplex C ℕ} {ε : J.X 0 ⟶ A} (h : IsCores J ε) :
    IsRes (opCx J) (show Opposite.op A ⟶ (opCx J).X 0 from ε.op) where
  w := congrArg Quiver.Hom.op h.w
  mono := by have := h.epi; exact inferInstanceAs (Mono ε.op)
  ex₀ := h.ex₀.op
  ex n := (h.ex n).op

/-- A projective resolution in the sense of Mathlib. -/
lemma cores_of_projective {A : C} (P : ProjectiveResolution A) : IsCores P.complex (P.π.f 0) where
  w := P.complex_d_comp_π_f_zero
  epi := inferInstance
  ex₀ := P.exact₀
  ex := P.exact_succ

/-- `(R^n F^op)(A) = (L_n F)(A)`. -/
lemma derived_op [EnoughProjectives C] (F : C ⥤ D) [F.Additive] (A : C) (n : ℕ) :
    Nonempty ((F.op.rightDerived n).obj (Opposite.op A) ≅ Opposite.op ((F.leftDerived n).obj A)) := by
  let P := ProjectiveResolution.of A
  let I : InjectiveResolution (Opposite.op A) := (cores_of_projective P).op.res fun n =>
    inferInstanceAs (Injective (Opposite.op (P.complex.X n)))
  obtain ⟨e⟩ := opCx_homology ((F.mapHomologicalComplex _).obj P.complex) n
  exact ⟨I.isoRightDerivedObj F.op n ≪≫ e ≪≫ (P.isoLeftDerivedObj F n).op⟩

/-- The dual statement, for a right exact functor. -/
theorem left [EnoughProjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] {A : C}
    {J : ChainComplex C ℕ} {ε : J.X 0 ⟶ A} (h : IsCores J ε)
    (hJ : ∀ n k, IsZero ((F.leftDerived (k + 1)).obj (J.X n))) (n : ℕ) :
    Nonempty ((F.leftDerived n).obj A ≅ ((F.mapHomologicalComplex _).obj J).homology n) := by
  have := preservesFiniteLimits_op F
  obtain ⟨e⟩ := right F.op h.op (fun n k => by
    obtain ⟨e⟩ := derived_op F (J.X n) (k + 1)
    exact (hJ n k).op.of_iso e) n
  obtain ⟨e₁⟩ := derived_op F A n
  obtain ⟨e₂⟩ := opCx_homology ((F.mapHomologicalComplex _).obj J) n
  exact ⟨((e₁.symm ≪≫ e ≪≫ e₂).unop).symm⟩

section Tor
open MonoidalCategory
variable {R : Type u} [CommRing R]

/-- Tensoring with `N`. -/
noncomputable abbrev T (N : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R := tensorRight N

instance (N : ModuleCat.{u} R) : PreservesFiniteColimits (T N) := by
  have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  exact this

variable {L : ModuleCat.{u} R} (Q : ProjectiveResolution L)

/-- The complex `Q ⊗ N`. -/
noncomputable abbrev QT (N : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((T N).mapHomologicalComplex _).obj Q.complex

/-- The map `Q ⊗ N → Q ⊗ N'`. -/
noncomputable abbrev QTmap {N N' : ModuleCat.{u} R} (f : N ⟶ N') : QT Q N ⟶ QT Q N' :=
  (NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app Q.complex

lemma flat_of_projective (P : ModuleCat.{u} R) [Projective P] : Module.Flat R P := by
  have : Module.Projective R P := (IsProjective.iff_projective P).2 inferInstance
  infer_instance

/-- A flat module on the left keeps a short exact sequence exact. -/
lemma flat_left (P : ModuleCat.{u} R) [Module.Flat R P] {E : ShortComplex (ModuleCat.{u} R)}
    (hE : E.ShortExact) : (E.map (tensorLeft P)).ShortExact := by
  have := hE.mono_f
  have := hE.epi_g
  exact { exact := Module.Flat.lTensor_shortComplex_exact P E hE.exact
          mono_f := (ModuleCat.mono_iff_injective _).2 (Module.Flat.lTensor_preserves_injective_linearMap
            (M := P) E.f.hom ((ModuleCat.mono_iff_injective _).1 inferInstance))
          epi_g := inferInstanceAs (Epi ((tensorLeft P).map E.g)) }

/-- `0 → Q ⊗ N' → Q ⊗ P → Q ⊗ N → 0`. -/
lemma QT_exact {E : ShortComplex (ModuleCat.{u} R)} (hE : E.ShortExact) :
    ∃ w, (ShortComplex.mk (QTmap Q E.f) (QTmap Q E.g) w).ShortExact := by
  have w : QTmap Q E.f ≫ QTmap Q E.g = 0 := by
    ext n : 1
    change (Q.complex.X n ◁ E.f) ≫ (Q.complex.X n ◁ E.g) = 0
    rw [← MonoidalCategory.whiskerLeft_comp, E.zero, MonoidalPreadditive.whiskerLeft_zero]
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  have := flat_of_projective (Q.complex.X n)
  exact flat_left (Q.complex.X n) hE

/-- `H₀(Q ⊗ N) = L ⊗ N`, as a cokernel. -/
lemma QT_zero (N : ModuleCat.{u} R) : ∃ θ : (QT Q N).opcycles 0 ≅ L ⊗ N,
    (QT Q N).pOpcycles 0 ≫ θ.hom = Q.π.f 0 ▷ N := by
  have l₁ := isColimitCoforkMapOfIsColimit' (T N) _ Q.exact₀.gIsCokernel
  have l₂ := (QT Q N).opcyclesIsCokernel 1 0 (by simp)
  exact ⟨l₂.coconePointUniqueUpToIso l₁,
    l₂.comp_coconePointUniqueUpToIso_hom l₁ WalkingParallelPair.one⟩

/-- For a flat `L` the functor `H₀(Q ⊗ -) = L ⊗ -` keeps monomorphisms. -/
lemma QT_mono [Module.Flat R L] {N N' : ModuleCat.{u} R} (f : N ⟶ N') [Mono f] :
    Mono (HomologicalComplex.homologyMap (QTmap Q f) 0) := by
  obtain ⟨θ, hθ⟩ := QT_zero Q N
  obtain ⟨θ', hθ'⟩ := QT_zero Q N'
  have m : Mono (L ◁ f) := (ModuleCat.mono_iff_injective _).2
    (Module.Flat.lTensor_preserves_injective_linearMap (M := L) f.hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance))
  have e : HomologicalComplex.opcyclesMap (QTmap Q f) 0 ≫ θ'.hom = θ.hom ≫ L ◁ f := by
    rw [← cancel_epi ((QT Q N).pOpcycles 0), HomologicalComplex.p_opcyclesMap_assoc, hθ',
      reassoc_of% hθ]
    exact (whisker_exchange _ _)
  have m' : Mono (HomologicalComplex.opcyclesMap (QTmap Q f) 0) := by
    have : Mono (θ.hom ≫ L ◁ f) := mono_comp _ _
    exact mono_of_mono_fac e
  have : Mono ((QT Q N).homologyι 0 ≫ HomologicalComplex.opcyclesMap (QTmap Q f) 0) := mono_comp _ _
  exact mono_of_mono_fac (HomologicalComplex.homologyι_naturality (QTmap Q f) 0)

/-- For a flat module `P` the complex `Q ⊗ P` is exact in positive degrees. -/
lemma QT_flat (P : ModuleCat.{u} R) [Module.Flat R P] (n : ℕ) :
    IsZero ((QT Q P).homology (n + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  exact Module.Flat.rTensor_shortComplex_exact P _ (Q.exact_succ n)

/-- `Tor_n(L, N) = 0` for a flat module `L` and `n ≥ 1`. -/
lemma tor_flat [Module.Flat R L] (n : ℕ) : ∀ N : ModuleCat.{u} R,
    IsZero ((QT Q N).homology (n + 1)) := by
  have start (N : ModuleCat.{u} R) :
      (ShortComplex.mk (kernel.ι (Projective.π N)) (Projective.π N) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have P (N : ModuleCat.{u} R) (n : ℕ) : IsZero ((QT Q (Projective.over N)).homology (n + 1)) :=
    have := flat_of_projective (Projective.over N)
    QT_flat Q (Projective.over N) n
  induction n with
  | zero =>
    intro N
    obtain ⟨w, h⟩ := QT_exact Q (start N)
    have m := QT_mono Q (kernel.ι (Projective.π N))
    refine (h.homology_exact₃ 1 0 rfl).isZero_of_both_zeros ((P N 0).eq_of_src _ _) ?_
    rw [← cancel_mono (HomologicalComplex.homologyMap (QTmap Q (kernel.ι (Projective.π N))) 0), zero_comp]
    exact h.δ_comp 1 0 rfl
  | succ n ih =>
    intro N
    obtain ⟨w, h⟩ := QT_exact Q (start N)
    exact (h.homology_exact₃ (n + 2) (n + 1) rfl).isZero_of_both_zeros ((P N (n + 1)).eq_of_src _ _)
      ((ih _).eq_of_tgt _ _)

end Tor

/-- `mod.homological.acyclic.proof`: an acyclic resolution computes the right derived functors of a
left exact functor, the dual statement holds, and `Tor_n(M, N) = H_n(P ⊗ N)` can be computed from a
resolution `J` of `M` by flat modules. -/
theorem acyclic :
    (∀ {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
      [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] {A : C}
      {J : CochainComplex C ℕ} {ε : A ⟶ J.X 0}, IsRes J ε →
      (∀ n k, IsZero ((F.rightDerived (k + 1)).obj (J.X n))) → ∀ n,
      Nonempty ((F.rightDerived n).obj A ≅ ((F.mapHomologicalComplex _).obj J).homology n)) ∧
    (∀ {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
      [EnoughProjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] {A : C}
      {J : ChainComplex C ℕ} {ε : J.X 0 ⟶ A}, IsCores J ε →
      (∀ n k, IsZero ((F.leftDerived (k + 1)).obj (J.X n))) → ∀ n,
      Nonempty ((F.leftDerived n).obj A ≅ ((F.mapHomologicalComplex _).obj J).homology n)) ∧
    (∀ {R : Type u} [CommRing R] (M N : ModuleCat.{u} R) (P : ProjectiveResolution M)
      {J : ChainComplex (ModuleCat.{u} R) ℕ} {ε : J.X 0 ⟶ M}, IsCores J ε →
      (∀ n, Module.Flat R (J.X n)) → ∀ n,
      Nonempty ((((T N).mapHomologicalComplex _).obj P.complex).homology n ≅
        (((T N).mapHomologicalComplex _).obj J).homology n)) := by
  refine ⟨fun F _ _ _ _ _ h hJ n => right F h hJ n, fun F _ _ _ _ _ h hJ n => left F h hJ n, ?_⟩
  intro R _ M N P J ε h hJ n
  obtain ⟨e⟩ := left (T N) h (fun n k => by
    have := hJ n
    let Q := ProjectiveResolution.of (J.X n)
    exact (tor_flat Q k N).of_iso (Q.isoLeftDerivedObj (T N) (k + 1))) n
  exact ⟨(P.isoLeftDerivedObj (T N) n).symm ≪≫ e⟩

end Arche.Lessons.Spectral.Acyclic
