import Arche.Lessons.AbelianCategories.Exactness

/-!
# Chasing generalised elements

Certificate for `cat.abelian.elements.proof`. A generalised element of `X` is a morphism `T ⟶ X`, and
its image under `f` is `x ≫ f`. Mathlib's lemmas on refinements and on pullbacks of epimorphisms are
not used.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness

universe v u

namespace Arche.Lessons.AbelianCategories.Elements

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Step 1 -/

/-- The morphism `d` that is `f` on `X` and `-g` on `Y`. -/
noncomputable def diff {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : X ⊞ Y ⟶ Z := biprod.desc f (-g)

lemma lift_diff {T X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (a : T ⟶ X) (b : T ⟶ Y) :
    biprod.lift a b ≫ diff f g = a ≫ f - b ≫ g := by
  simp [diff, sub_eq_add_neg]

/-- The kernel of the difference is a pullback. -/
lemma isPullback_kernel {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (kernel.ι (diff f g) ≫ biprod.fst) (kernel.ι (diff f g) ≫ biprod.snd) f g := by
  have hj := isKer_kernel (diff f g)
  set j := kernel.ι (diff f g)
  have hjl : biprod.lift (j ≫ biprod.fst) (j ≫ biprod.snd) = j := by ext <;> simp
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => hj.2 _ (biprod.lift s.fst s.snd)
    (by rw [lift_diff, s.condition, sub_self]) |>.choose) (fun s => ?_) (fun s => ?_)
    (fun s m h1 h2 => ?_)⟩⟩
  · rw [← sub_eq_zero, ← lift_diff, hjl, hj.1]
  · have h := (hj.2 _ (biprod.lift s.fst s.snd)
      (by rw [lift_diff, s.condition, sub_self])).choose_spec.1
    rw [← Category.assoc, h, biprod.lift_fst]
  · have h := (hj.2 _ (biprod.lift s.fst s.snd)
      (by rw [lift_diff, s.condition, sub_self])).choose_spec.1
    rw [← Category.assoc, h, biprod.lift_snd]
  · have h := (hj.2 _ (biprod.lift s.fst s.snd)
      (by rw [lift_diff, s.condition, sub_self])).choose_spec.2
    refine h m ?_
    ext
    · simpa using h1
    · simpa using h2

/-- In the constructed pullback the morphism opposite to an epimorphism is an epimorphism. -/
lemma epi_snd_kernel {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [Epi f] :
    Epi (kernel.ι (diff f g) ≫ biprod.snd) := by
  have hj := isKer_kernel (diff f g)
  set j := kernel.ι (diff f g)
  have hl : biprod.inl ≫ diff f g = f := by simp [diff]
  have hd : Epi (diff f g) := by
    rw [Preadditive.epi_iff_cancel_zero]
    intro T t ht
    rw [← cancel_epi f, comp_zero, ← hl, Category.assoc, ht, comp_zero]
  have hcok := epi_isCoker (diff f g) j hj
  rw [Preadditive.epi_iff_cancel_zero]
  intro U u hu
  have h0 : j ≫ biprod.desc 0 u = 0 := by
    have : (biprod.desc 0 u : X ⊞ Y ⟶ U) = biprod.snd ≫ u := by ext <;> simp
    rw [this, ← Category.assoc, hu]
  obtain ⟨w, hw, -⟩ := hcok.2 _ _ h0
  have hv : w = 0 := by
    rw [← cancel_epi f, comp_zero, ← hl, Category.assoc, hw, biprod.inl_desc]
  have : u = biprod.inr ≫ (biprod.desc 0 u : X ⊞ Y ⟶ U) := by simp
  rw [this, ← hw, hv, comp_zero, comp_zero]

lemma epi_of_isPullback {P X Y Z : C} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) [Epi f] : Epi q := by
  have h' := isPullback_kernel f g
  have := epi_snd_kernel f g
  rw [← h.isoIsPullback_hom_snd _ _ h']
  exact epi_comp _ _

/-- The statement on pushouts, by passing to the opposite category. -/
lemma mono_of_isPushout {P X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ P} {j : Z ⟶ P}
    (h : IsPushout f g i j) [Mono f] : Mono j := by
  have := epi_of_isPullback h.op.flip
  exact (op_epi_iff j).1 this

lemma exists_pushout {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    ∃ (P : C) (i : Y ⟶ P) (j : Z ⟶ P), IsPushout f g i j :=
  ⟨_, _, _, (isPullback_kernel g.op f.op).unop⟩

/-! ### Step 2 -/

lemma epi_iff_elements {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ ∀ (T : C) (y : T ⟶ Y), ∃ (S : C) (p : S ⟶ T) (x : S ⟶ X), Epi p ∧ x ≫ f = p ≫ y := by
  constructor
  · intro _ T y
    have h := isPullback_kernel f y
    exact ⟨_, _, _, epi_of_isPullback h, h.w⟩
  · intro h
    obtain ⟨S, p, x, hp, hx⟩ := h Y (𝟙 Y)
    rw [Category.comp_id] at hx
    exact epi_of_epi_fac hx

/-! ### Step 3 -/

lemma exactAt_iff_elements {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    ExactAt f g ↔ f ≫ g = 0 ∧ ∀ (T : C) (b : T ⟶ B), b ≫ g = 0 →
      ∃ (S : C) (p : S ⟶ T) (a : S ⟶ A), Epi p ∧ a ≫ f = p ≫ b := by
  have hc := isCoker_cokernel f
  have hk := isKer_kernel g
  have := hk.mono
  constructor
  · intro h
    refine ⟨h.1, fun T b hb => ?_⟩
    obtain ⟨I, e, m, he, hm, hf, hmc⟩ := exists_factorisation f _ hc
    -- the image is equivalent to the kernel of `g`
    have hs := (exactAt_iff_subobject f g _ hk e m hf).1 h
    obtain ⟨b₀, hb₀, -⟩ := hk.2 _ b hb
    obtain ⟨b', hb'⟩ : ∃ b' : T ⟶ I, b' ≫ m = b :=
      ⟨b₀ ≫ Subobject.ofMkLEMk _ _ hs.ge, by
        rw [Category.assoc, Subobject.ofMkLEMk_comp, hb₀]⟩
    obtain ⟨S, p, a, hp, ha⟩ := (epi_iff_elements e).1 he T b'
    exact ⟨S, p, a, hp, by rw [← hf, ← Category.assoc, ha, Category.assoc, hb']⟩
  · rintro ⟨h0, h⟩
    obtain ⟨f', hf', -⟩ := hk.2 _ f h0
    obtain ⟨S, p, a, hp, ha⟩ := h _ (kernel.ι g) hk.1
    have ha' : a ≫ f' = p := by
      rw [← cancel_mono (kernel.ι g), Category.assoc, hf', ha]
    have : Epi f' := epi_of_epi_fac ha'
    exact (exactAt_iff_subobject f g _ hk f' (kernel.ι g) hf').2 rfl

/-! ### Step 4 -/

lemma exists_factor {X Q Y : C} (q : X ⟶ Q) (h : X ⟶ Y) [Epi q]
    (hq : ∀ (T : C) (x : T ⟶ X), x ≫ q = 0 → x ≫ h = 0) : ∃! h' : Q ⟶ Y, q ≫ h' = h := by
  have hn := isKer_kernel q
  exact (epi_isCoker q _ hn).2 _ h (hq _ _ hn.1)

/-- `cat.abelian.elements.proof`: parts (a), (b), (c) and (d). -/
theorem elements :
    -- (a)
    ((∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z),
        ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), IsPullback p q f g) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z),
        ∃ (P : C) (i : Y ⟶ P) (j : Z ⟶ P), IsPushout f g i j) ∧
      (∀ {P X Y Z : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
        IsPullback p q f g → Epi f → Epi q) ∧
      (∀ {P X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (i : Y ⟶ P) (j : Z ⟶ P),
        IsPushout f g i j → (Mono f → Mono j) ∧ (Mono g → Mono i))) ∧
    -- (b)
    (∀ {X Y : C} (f : X ⟶ Y),
      (Mono f ↔ ∀ (T : C) (x : T ⟶ X), x ≫ f = 0 → x = 0) ∧
      (Epi f ↔ ∀ (T : C) (y : T ⟶ Y),
        ∃ (S : C) (p : S ⟶ T) (x : S ⟶ X), Epi p ∧ x ≫ f = p ≫ y)) ∧
    -- (c)
    (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      ExactAt f g ↔ f ≫ g = 0 ∧ ∀ (T : C) (b : T ⟶ B), b ≫ g = 0 →
        ∃ (S : C) (p : S ⟶ T) (a : S ⟶ A), Epi p ∧ a ≫ f = p ≫ b) ∧
    -- (d)
    (∀ {X Q Y : C} (q : X ⟶ Q) (h : X ⟶ Y), Epi q →
      (∀ (T : C) (x : T ⟶ X), x ≫ q = 0 → x ≫ h = 0) → ∃! h' : Q ⟶ Y, q ≫ h' = h) :=
  ⟨⟨fun f g => ⟨_, _, _, isPullback_kernel f g⟩, exists_pushout,
    fun _ _ _ _ h _ => epi_of_isPullback h,
    fun _ _ _ _ h => ⟨fun _ => mono_of_isPushout h, fun _ => mono_of_isPushout h.flip⟩⟩,
    fun f => ⟨mono_iff_zero f, epi_iff_elements f⟩, exactAt_iff_elements,
    fun q h _ => exists_factor q h⟩

/-! ### Forms for later use -/

lemma exists_lift_of_exactAt {A B D T : C} {f : A ⟶ B} {g : B ⟶ D} (h : ExactAt f g) (b : T ⟶ B)
    (hb : b ≫ g = 0) : ∃ (S : C) (p : S ⟶ T) (a : S ⟶ A), Epi p ∧ a ≫ f = p ≫ b :=
  ((exactAt_iff_elements f g).1 h).2 T b hb

lemma exists_lift_of_epi {X Y T : C} (f : X ⟶ Y) [hf : Epi f] (y : T ⟶ Y) :
    ∃ (S : C) (p : S ⟶ T) (x : S ⟶ X), Epi p ∧ x ≫ f = p ≫ y :=
  (epi_iff_elements f).1 hf T y

lemma isKer_exactAt {K X Y : C} {k : K ⟶ X} {f : X ⟶ Y} (h : IsKer k f) : ExactAt k f :=
  (exactAt_iff_elements k f).2 ⟨h.1, fun T b hb =>
    let ⟨a, ha, _⟩ := h.2 T b hb
    ⟨T, 𝟙 T, a, inferInstance, by rw [ha, Category.id_comp]⟩⟩

lemma isCoker_exactAt {X Y Q : C} {c : Y ⟶ Q} {f : X ⟶ Y} (h : IsCoker c f) : ExactAt f c :=
  (exactAt_op f c).2 (isKer_exactAt h.op)

/-- In an exact sequence `0 → A → B → D` the first morphism is a kernel of the second. -/
lemma isKer_of_exactAt {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (h : ExactAt f g) [Mono f] :
    IsKer f g := by
  refine ⟨h.1, fun T t ht => ?_⟩
  have hc := isCoker_cokernel f
  have hk := isKer_kernel g
  obtain ⟨s, hs, -⟩ := hk.2 _ t ht
  refine (mono_isKer f _ hc).2 T t ?_
  rw [← hs, Category.assoc, h.2 _ _ _ _ hk hc, comp_zero]

/-- In an exact sequence `A → B → D → 0` the second morphism is a cokernel of the first. -/
lemma isCoker_of_exactAt {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (h : ExactAt f g) [Epi g] :
    IsCoker g f :=
  (isKer_of_exactAt ((exactAt_op f g).1 h)).unop

end Arche.Lessons.AbelianCategories.Elements
