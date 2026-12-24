import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Simple
import Mathlib.Tactic

/-! Objects of finite length in an abelian category: the theorem of Jordan and Hölder, additivity of
the length, and the bound on chains of subobjects. -/

namespace Arche.Lessons.AbelianCategories.JordanHoelder

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Definitions -/

/-- A chain `A = X₀ ⊆ X₁ ⊆ ⋯ ⊆ Xₙ = B` of subobjects with simple factors. -/
structure SimpleChain {X : C} (A B : Subobject X) (n : ℕ) where
  /-- the terms -/
  obj : Fin (n + 1) → Subobject X
  first : obj 0 = A
  last : obj (Fin.last n) = B
  le (i : Fin n) : obj i.castSucc ≤ obj i.succ
  simple (i : Fin n) : Simple (cokernel (Subobject.ofLE _ _ (le i)))

/-- A composition series of `X` of length `n`: a chain from `0` to `X` with simple factors. -/
abbrev CompositionSeries (X : C) (n : ℕ) := SimpleChain (⊥ : Subobject X) ⊤ n

/-- The factor `Xᵢ₊₁/Xᵢ`. -/
noncomputable def SimpleChain.factor {X : C} {A B : Subobject X} {n : ℕ} (s : SimpleChain A B n)
    (i : Fin n) : C :=
  cokernel (Subobject.ofLE _ _ (s.le i))

/-- `X` has a composition series. -/
def FiniteLength (X : C) : Prop := ∃ n, Nonempty (CompositionSeries X n)

open Classical in
/-- The length of an object of finite length (and `0` for the others). -/
noncomputable def length (X : C) : ℕ := if h : FiniteLength X then h.choose else 0

/-! ### Multisets of isomorphism classes -/

/-- Isomorphism classes of objects. -/
abbrev Cls (C : Type u) [Category.{v} C] := Quotient (isIsomorphicSetoid C)

/-- The class of an object. -/
abbrev cls (X : C) : Cls C := Quotient.mk (isIsomorphicSetoid C) X

omit [Abelian C] in
lemma cls_eq {X Y : C} : cls X = cls Y ↔ Nonempty (X ≅ Y) := Quotient.eq (r := isIsomorphicSetoid C)

/-- The quotient `B/A` of two nested subobjects. -/
noncomputable abbrev quot {X : C} {A B : Subobject X} (h : A ≤ B) : C :=
  cokernel (Subobject.ofLE A B h)

/-- `Series A B m`: there is a chain from `A` to `B` with simple factors, whose classes form the
multiset `m`. A chain is built by adding a last term. -/
inductive Series {X : C} : Subobject X → Subobject X → Multiset (Cls C) → Prop
  | refl (A : Subobject X) : Series A A 0
  | step {A B D : Subobject X} {m : Multiset (Cls C)} (s : Series A B m) (h : B ≤ D)
      (hS : Simple (quot h)) : Series A D (m + {cls (quot h)})

lemma Series.trans {X : C} {A B D : Subobject X} {m m' : Multiset (Cls C)} (s : Series A B m)
    (t : Series B D m') : Series A D (m + m') := by
  induction t with
  | refl => simpa using s
  | step _ h hS ih => rw [← add_assoc]; exact ih.step h hS

lemma quot_isZero {X : C} {A B : Subobject X} (h : A ≤ B) : IsZero (quot h) ↔ A = B := by
  constructor
  · intro hz
    have : Epi (Subobject.ofLE A B h) :=
      Preadditive.epi_of_isZero_cokernel _ hz
    have := isIso_of_mono_of_epi (Subobject.ofLE A B h)
    exact le_antisymm h (Subobject.le_of_comm (inv (Subobject.ofLE A B h)) (by simp))
  · rintro rfl
    have : Epi (Subobject.ofLE A A h) := by rw [Subobject.ofLE_refl]; infer_instance
    exact isZero_cokernel_of_epi _

lemma Series.le {X : C} {A B : Subobject X} {m : Multiset (Cls C)} (s : Series A B m) : A ≤ B := by
  induction s with
  | refl => exact le_rfl
  | step _ h _ ih => exact ih.trans h

/-- A chain from `A` to `A` has no factors, because simple objects are not `0`. -/
lemma Series.eq_zero {X : C} {A : Subobject X} {m : Multiset (Cls C)} (s : Series A A m) :
    m = 0 := by
  suffices ∀ B, Series A B m → B = A → m = 0 from this A s rfl
  intro B t hBA
  cases t with
  | refl => rfl
  | step t' h hS =>
    exact absurd ((quot_isZero h).2 (le_antisymm h (hBA.trans_le t'.le))) (Simple.not_isZero _)

/-! ### Step 1: the factors are shared -/

/-- The snake lemma for a monomorphism of short exact sequences: the cokernels form a short exact
sequence. -/
lemma cokernels_shortExact {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (h₃ : Mono φ.τ₃) :
    ∃ Q : ShortComplex C, Q.ShortExact ∧ Nonempty (Q.X₁ ≅ cokernel φ.τ₁) ∧
      Nonempty (Q.X₂ ≅ cokernel φ.τ₂) ∧ Nonempty (Q.X₃ ≅ cokernel φ.τ₃) := by
  let I : ShortComplex.SnakeInput C :=
    { L₀ := kernel φ, L₁ := S, L₂ := T, L₃ := cokernel φ
      v₀₁ := kernel.ι φ, v₁₂ := φ, v₂₃ := cokernel.π φ
      w₀₂ := kernel.condition φ
      w₁₃ := cokernel.condition φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := hT.exact
      mono_L₂_f := hT.mono_f }
  have hδ : I.δ = 0 := by
    have h0 : I.v₀₁.τ₃ = 0 := zero_of_comp_mono φ.τ₃ I.w₀₂_τ₃
    have hm : Mono I.v₀₁.τ₃ := ShortComplex.SnakeInput.mono_v₀₁_τ₃ I
    have h1 : 𝟙 I.L₀.X₃ = 0 := by rw [← cancel_mono I.v₀₁.τ₃, h0, comp_zero, comp_zero]
    rw [← Category.id_comp I.δ, h1, zero_comp]
  have hepi : Epi I.L₂.g := hT.epi_g
  refine ⟨I.L₃, { exact := I.L₃_exact, mono_f := I.L₂'_exact.mono_g hδ, epi_g := I.epi_L₃_g },
    ⟨I.h₃τ₁.coconePointUniqueUpToIso (colimit.isColimit _)⟩,
    ⟨I.h₃τ₂.coconePointUniqueUpToIso (colimit.isColimit _)⟩,
    ⟨I.h₃τ₃.coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩

section cut

variable {S : ShortComplex C}

/-- The intersection `Y'` of a subobject `Y` with `X'`, a pullback. -/
noncomputable abbrev sub (S : ShortComplex C) (Y : Subobject S.X₂) : Subobject S.X₁ :=
  (Subobject.pullback S.f).obj Y

/-- The image `Y''` of a subobject `Y` in `X''`. -/
noncomputable abbrev im (S : ShortComplex C) (Y : Subobject S.X₂) : Subobject S.X₃ :=
  imageSubobject (Y.arrow ≫ S.g)

/-- The sequence `Y' → Y → Y''`. -/
noncomputable def cut (S : ShortComplex C) (Y : Subobject S.X₂) : ShortComplex C :=
  ShortComplex.mk (Subobject.pullbackπ S.f Y) (factorThruImageSubobject (Y.arrow ≫ S.g)) (by
    rw [← cancel_mono (imageSubobject (Y.arrow ≫ S.g)).arrow, Category.assoc,
      imageSubobject_arrow_comp, ← Category.assoc, (Subobject.isPullback S.f Y).w, Category.assoc,
      S.zero, comp_zero, zero_comp])

lemma comp_eq_zero_of_im {Y : Subobject S.X₂} {A : C} (x : A ⟶ (Y : C))
    (h : x ≫ factorThruImageSubobject (Y.arrow ≫ S.g) = 0) : (x ≫ Y.arrow) ≫ S.g = 0 := by
  rw [Category.assoc, ← imageSubobject_arrow_comp (Y.arrow ≫ S.g), ← Category.assoc, h, zero_comp]

/-- The sequence `0 → Y' → Y → Y'' → 0` is exact. -/
lemma cut_shortExact (hS : S.ShortExact) (Y : Subobject S.X₂) : (cut S Y).ShortExact := by
  have := hS.mono_f
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : (x ≫ Y.arrow) ≫ S.g = 0 := comp_eq_zero_of_im x hx
    refine ⟨A, 𝟙 A, inferInstance,
      (Subobject.isPullback S.f Y).lift x (hS.exact.lift _ hx') (hS.exact.lift_f _ hx').symm, ?_⟩
    rw [Category.id_comp]
    exact ((Subobject.isPullback S.f Y).lift_fst _ _ _).symm
  · exact (Subobject.isPullback S.f Y).mono_fst_of_mono
  · dsimp [cut]; infer_instance

lemma sub_mono {Y Z : Subobject S.X₂} (h : Y ≤ Z) : sub S Y ≤ sub S Z :=
  (Subobject.pullback S.f).monotone h

lemma im_mono {Y Z : Subobject S.X₂} (h : Y ≤ Z) : im S Y ≤ im S Z := by
  have : Y.arrow ≫ S.g = Subobject.ofLE Y Z h ≫ Z.arrow ≫ S.g := by simp
  simp only [im, this]
  exact imageSubobject_comp_le _ _

lemma cut_comm₁ {Y Z : Subobject S.X₂} (h : Y ≤ Z) :
    Subobject.ofLE _ _ (sub_mono h) ≫ Subobject.pullbackπ S.f Z =
      Subobject.pullbackπ S.f Y ≫ Subobject.ofLE Y Z h := by
  rw [← cancel_mono Z.arrow, Category.assoc, Category.assoc, (Subobject.isPullback S.f Z).w,
    Subobject.ofLE_arrow, (Subobject.isPullback S.f Y).w, ← Category.assoc, Subobject.ofLE_arrow]

lemma cut_comm₂ {Y Z : Subobject S.X₂} (h : Y ≤ Z) :
    Subobject.ofLE Y Z h ≫ factorThruImageSubobject (Z.arrow ≫ S.g) =
      factorThruImageSubobject (Y.arrow ≫ S.g) ≫ Subobject.ofLE _ _ (im_mono h) := by
  rw [← cancel_mono (im S Z).arrow]
  simp [im]

/-- The inclusion of the sequence of `Y` into that of `Z`. -/
noncomputable def cutMap {Y Z : Subobject S.X₂} (h : Y ≤ Z) : cut S Y ⟶ cut S Z where
  τ₁ := Subobject.ofLE _ _ (sub_mono h)
  τ₂ := Subobject.ofLE Y Z h
  τ₃ := Subobject.ofLE _ _ (im_mono h)
  comm₁₂ := cut_comm₁ h
  comm₂₃ := cut_comm₂ h

/-- The exact sequence `0 → Z'/Y' → Z/Y → Z''/Y'' → 0`. -/
lemma quotients (hS : S.ShortExact) {Y Z : Subobject S.X₂} (h : Y ≤ Z) :
    ∃ Q : ShortComplex C, Q.ShortExact ∧ Nonempty (Q.X₁ ≅ quot (sub_mono h)) ∧
      Nonempty (Q.X₂ ≅ quot h) ∧ Nonempty (Q.X₃ ≅ quot (im_mono h)) :=
  cokernels_shortExact (cut_shortExact hS Y) (cut_shortExact hS Z) (cutMap h)
    (inferInstanceAs (Mono (Subobject.ofLE _ _ (im_mono h))))

/-- If `Z'/Y'` is `0`, then `Z/Y ≅ Z''/Y''`. -/
lemma quot_iso_im (hS : S.ShortExact) {Y Z : Subobject S.X₂} (h : Y ≤ Z)
    (h0 : sub S Y = sub S Z) : Nonempty (quot h ≅ quot (im_mono (S := S) h)) := by
  obtain ⟨Q, hQ, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := quotients hS h
  have := hQ.epi_g
  have : Mono Q.g := hQ.exact.mono_g ((((quot_isZero _).2 h0).of_iso e₁).eq_of_src _ _)
  have := isIso_of_mono_of_epi Q.g
  exact ⟨e₂.symm ≪≫ asIso Q.g ≪≫ e₃⟩

/-- If `Z''/Y''` is `0`, then `Z'/Y' ≅ Z/Y`. -/
lemma quot_iso_sub (hS : S.ShortExact) {Y Z : Subobject S.X₂} (h : Y ≤ Z)
    (h0 : im S Y = im S Z) : Nonempty (quot h ≅ quot (sub_mono (S := S) h)) := by
  obtain ⟨Q, hQ, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := quotients hS h
  have := hQ.mono_f
  have : Epi Q.f := hQ.exact.epi_f ((((quot_isZero _).2 h0).of_iso e₃).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi Q.f
  exact ⟨e₂.symm ≪≫ (asIso Q.f).symm ≪≫ e₁⟩

/-- If `Z/Y` is simple, one of the two outer quotients is `0`. -/
lemma simple_cases (hS : S.ShortExact) {Y Z : Subobject S.X₂} (h : Y ≤ Z) (hs : Simple (quot h)) :
    sub S Y = sub S Z ∨ im S Y = im S Z := by
  obtain ⟨Q, hQ, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := quotients hS h
  have := hQ.mono_f
  have := hQ.epi_g
  have : Simple Q.X₂ := Simple.of_iso e₂
  by_cases hf : Q.f = 0
  · left
    exact (quot_isZero (sub_mono h)).1 ((IsZero.of_mono_eq_zero Q.f hf).of_iso e₁.symm)
  · right
    have : IsIso Q.f := isIso_of_mono_of_ne_zero hf
    have hg : Q.g = 0 := by rw [← cancel_epi Q.f, Q.zero, comp_zero]
    exact (quot_isZero (im_mono h)).1 ((IsZero.of_epi_eq_zero Q.g hg).of_iso e₃.symm)

lemma Series.step_iso {X Y : C} {A B D : Subobject X} {m : Multiset (Cls C)} (s : Series A B m)
    (h : B ≤ D) (e : Nonempty (Y ≅ quot h)) (hS : Simple Y) : Series A D (m + {cls Y}) := by
  rw [cls_eq.2 e]
  exact s.step h (Simple.of_iso e.some.symm)

/-- Step 1: the factors of a chain are shared between the intersections with `X'` and the images in
`X''`; repeated terms are left out. -/
lemma Series.cut (hS : S.ShortExact) {A B : Subobject S.X₂} {m : Multiset (Cls C)}
    (s : Series A B m) : ∃ m' m'', m = m' + m'' ∧ Series (sub S A) (sub S B) m' ∧
      Series (im S A) (im S B) m'' := by
  induction s with
  | refl => exact ⟨0, 0, rfl, .refl _, .refl _⟩
  | step s h hs ih =>
    obtain ⟨m', m'', rfl, s', s''⟩ := ih
    rcases simple_cases hS h hs with h0 | h0
    · exact ⟨m', _, add_assoc _ _ _, h0 ▸ s', s''.step_iso (im_mono h) (quot_iso_im hS h h0) hs⟩
    · exact ⟨_, m'', add_right_comm _ _ _, s'.step_iso (sub_mono h) (quot_iso_sub hS h h0) hs,
        h0 ▸ s''⟩

lemma sub_bot (hS : S.ShortExact) : sub S ⊥ = ⊥ := by
  have := hS.mono_f
  rw [← Subobject.mk_arrow (sub S ⊥), Subobject.mk_eq_bot_iff_zero]
  refine zero_of_comp_mono S.f ?_
  rw [← (Subobject.isPullback S.f ⊥).w, Subobject.bot_arrow, comp_zero]

lemma sub_top : sub S ⊤ = ⊤ := Subobject.pullback_top _

lemma im_bot : im S ⊥ = ⊥ := by simp [im]

lemma im_top (hS : S.ShortExact) : im S ⊤ = ⊤ := by
  have := hS.epi_g
  have : Epi (im S ⊤).arrow := by
    have h : Epi ((⊤ : Subobject S.X₂).arrow ≫ S.g) := inferInstance
    rw [← imageSubobject_arrow_comp ((⊤ : Subobject S.X₂).arrow ≫ S.g)] at h
    exact epi_of_epi (factorThruImageSubobject _) (im S ⊤).arrow
  have := isIso_of_mono_of_epi (im S ⊤).arrow
  exact Subobject.eq_top_of_isIso_arrow _

/-- Step 1 for composition series. -/
lemma Series.cut_full (hS : S.ShortExact) {m : Multiset (Cls C)}
    (s : Series (⊥ : Subobject S.X₂) ⊤ m) : ∃ m' m'', m = m' + m'' ∧
      Series (⊥ : Subobject S.X₁) ⊤ m' ∧ Series (⊥ : Subobject S.X₃) ⊤ m'' := by
  have := s.cut hS
  rwa [sub_bot hS, sub_top, im_bot, im_top hS] at this

/-! ### Step 2: the factors are determined -/

lemma Series.inv {X : C} {A D : Subobject X} {m : Multiset (Cls C)} (s : Series A D m) :
    (A = D ∧ m = 0) ∨ ∃ (B : Subobject X) (m₀ : Multiset (Cls C)) (h : B ≤ D),
      Series A B m₀ ∧ Simple (quot h) ∧ m = m₀ + {cls (quot h)} := by
  cases s with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step t h hS => exact .inr ⟨_, _, h, t, hS, rfl⟩

lemma quot_congr {X : C} {A B A' B' : Subobject X} (hA : A = A') (hB : B = B') (h : A ≤ B)
    (h' : A' ≤ B') : Nonempty (quot h ≅ quot h') := by
  subst hA hB
  exact ⟨Iso.refl _⟩

lemma quot_top {X : C} {B : Subobject X} (h : B ≤ ⊤) : Nonempty (quot h ≅ cokernel B.arrow) :=
  ⟨(cokernelCompIsIso (⊤ : Subobject X).arrow (Subobject.ofLE B ⊤ h)).symm ≪≫
    cokernelIsoOfEq (Subobject.ofLE_arrow h)⟩

/-- A series of a simple object `X` has the one factor `X`. -/
lemma Series.of_simple {X : C} [Simple X] {m : Multiset (Cls C)}
    (s : Series (⊥ : Subobject X) ⊤ m) : m = {cls X} := by
  rcases s.inv with ⟨h, -⟩ | ⟨B, m₀, h, s₀, hS, rfl⟩
  · exact absurd h bot_ne_top
  · rcases eq_bot_or_eq_top B with rfl | rfl
    · obtain ⟨e⟩ := quot_top h
      have e' : cokernel (⊥ : Subobject X).arrow ≅ X :=
        cokernelIsoOfEq Subobject.bot_arrow ≪≫ cokernelZeroIsoTarget
      rw [s₀.eq_zero, zero_add, cls_eq.2 ⟨e ≪≫ e'⟩]
    · exact absurd ((quot_isZero h).2 rfl) (Simple.not_isZero _)

/-- The exact sequence of a subobject and its quotient. -/
noncomputable abbrev quotSeq {X : C} (B : Subobject X) : ShortComplex C :=
  ShortComplex.mk B.arrow (cokernel.π B.arrow) (cokernel.condition _)

lemma mono_shortExact {A B : C} (i : A ⟶ B) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact where
  exact := ShortComplex.exact_cokernel i
  mono_f := ‹_›
  epi_g := inferInstance

/-- Step 2, with the factors as a multiset of isomorphism classes: induction on the length of the
first series, whose last factor is split off from the second one. -/
lemma Series.unique (n : ℕ) : ∀ (X : C) (m t : Multiset (Cls C)), m.card = n →
    Series (⊥ : Subobject X) ⊤ m → Series (⊥ : Subobject X) ⊤ t → m = t := by
  induction n with
  | zero =>
    intro X m t hm s s'
    rcases s.inv with ⟨h, rfl⟩ | ⟨B, m₀, h, s₀, hS, rfl⟩
    · rw [← h] at s'
      exact s'.eq_zero.symm
    · simp at hm
  | succ n ih =>
    intro X m t hm s s'
    rcases s.inv with ⟨h, rfl⟩ | ⟨B, m₀, h, s₀, hS, rfl⟩
    · simp at hm
    have hB : (quotSeq B).ShortExact := mono_shortExact B.arrow
    obtain ⟨e⟩ := quot_top h
    have : Simple (quotSeq B).X₃ := Simple.of_iso e.symm
    -- the second series is cut into one of `X' = B` and one of the simple object `X/B`
    obtain ⟨t', t'', rfl, s₁, s₂⟩ := s'.cut_full hB
    rw [s₂.of_simple]
    -- the first series, without its last term, is a series of `B`
    obtain ⟨a, b, rfl, r₁, r₂⟩ := s₀.cut hB
    have h1 : sub (quotSeq B) B = ⊤ := by
      have := Subobject.pullback_self B.arrow
      rwa [Subobject.mk_arrow] at this
    have h2 : im (quotSeq B) B = ⊥ := by
      simp only [im, cokernel.condition]
      exact imageSubobject_zero
    rw [im_bot, h2] at r₂
    rw [sub_bot hB, h1] at r₁
    rw [r₂.eq_zero, add_zero] at hm ⊢
    rw [ih _ a t' (by simpa using hm) r₁ s₁, cls_eq.2 ⟨e⟩]

/-! ### Step 3: extensions -/

lemma sub_map [Mono S.f] (A : Subobject S.X₁) :
    sub S ((Subobject.map S.f).obj A) = A := Subobject.pullback_map_self _ _

lemma im_map [Mono S.f] (A : Subobject S.X₁) : im S ((Subobject.map S.f).obj A) = ⊥ := by
  have h : ((Subobject.map S.f).obj A).arrow ≫ S.g = 0 := by
    have hf : (Subobject.mk (A.arrow ≫ S.f)).arrow ≫ S.g = 0 := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, Category.assoc, S.zero,
        comp_zero, comp_zero]
    have he : (Subobject.map S.f).obj A = Subobject.mk (A.arrow ≫ S.f) := by
      conv_lhs => rw [← Subobject.mk_arrow A]
      exact Subobject.map_mk _ _
    rw [he, hf]
  simp only [im, h]
  exact imageSubobject_zero

/-- A chain of subobjects of `X'` is a chain of subobjects of `X`, with the same factors. -/
lemma Series.push (hS : S.ShortExact) [Mono S.f] {A B : Subobject S.X₁} {m : Multiset (Cls C)}
    (s : Series A B m) :
    Series ((Subobject.map S.f).obj A) ((Subobject.map S.f).obj B) m := by
  induction s with
  | refl => exact .refl _
  | step t h hs ih =>
    have h' := (Subobject.map S.f).monotone h
    obtain ⟨e⟩ := quot_iso_sub hS h' (by rw [im_map, im_map])
    obtain ⟨e'⟩ := quot_congr (sub_map _) (sub_map _) (sub_mono h') h
    exact ih.step_iso h' ⟨(e ≪≫ e').symm⟩ hs

/-- The inverse image of a subobject of `X''`, a pullback. -/
noncomputable abbrev preim (S : ShortComplex C) (W : Subobject S.X₃) : Subobject S.X₂ :=
  (Subobject.pullback S.g).obj W

/-- The inverse image contains `X'`. -/
lemma sub_inv (W : Subobject S.X₃) : sub S (preim S W) = ⊤ := by
  refine top_le_iff.1 (Subobject.le_of_comm (Subobject.factorThru _ (⊤ : Subobject S.X₁).arrow ?_)
    (Subobject.factorThru_arrow _ _ _))
  refine pullback_factors _ _ _ (pullback_factors _ _ _ ?_)
  rw [Category.assoc, S.zero, comp_zero]
  exact Subobject.factors_zero

/-- The inverse image of `W` has the image `W`, because the pullback of an epimorphism is one. -/
lemma im_inv (hS : S.ShortExact) (W : Subobject S.X₃) : im S (preim S W) = W := by
  have := hS.epi_g
  simp only [im, ← (Subobject.isPullback S.g W).w]
  have : StrongEpi (Subobject.pullbackπ S.g W) := strongEpi_of_epi _
  rw [imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]

/-- The inverse images of a chain of subobjects of `X''` form a chain with the same factors. -/
lemma Series.pull (hS : S.ShortExact) {A B : Subobject S.X₃} {m : Multiset (Cls C)}
    (s : Series A B m) : Series (preim S A) (preim S B) m := by
  induction s with
  | refl => exact .refl _
  | step t h hs ih =>
    have h' : preim S _ ≤ preim S _ := (Subobject.pullback S.g).monotone h
    obtain ⟨e⟩ := quot_iso_im hS h' (by rw [sub_inv, sub_inv])
    obtain ⟨e'⟩ := quot_congr (im_inv hS _) (im_inv hS _) (im_mono h') h
    exact ih.step_iso h' ⟨(e ≪≫ e').symm⟩ hs

/-- The inverse image of `0` is `X'`. -/
lemma inv_bot (hS : S.ShortExact) [Mono S.f] : preim S ⊥ = Subobject.mk S.f := by
  apply le_antisymm
  · have h : (preim S ⊥).arrow ≫ S.g = 0 := by
      rw [← (Subobject.isPullback S.g ⊥).w, Subobject.bot_arrow, comp_zero]
    exact Subobject.le_mk_of_comm (hS.exact.lift _ h) (hS.exact.lift_f _ h)
  · refine Subobject.mk_le_of_comm (Subobject.factorThru _ S.f ?_) (Subobject.factorThru_arrow _ _ _)
    refine pullback_factors _ _ _ ?_
    rw [S.zero]
    exact Subobject.factors_zero

/-- Step 3: a series of `X'`, followed by the inverse images of a series of `X''`. -/
lemma Series.extension (hS : S.ShortExact) {m' m'' : Multiset (Cls C)}
    (s' : Series (⊥ : Subobject S.X₁) ⊤ m') (s'' : Series (⊥ : Subobject S.X₃) ⊤ m'') :
    Series (⊥ : Subobject S.X₂) ⊤ (m' + m'') := by
  have := hS.mono_f
  have h1 := s'.push hS
  have h2 := s''.pull hS
  rw [Subobject.map_bot, Subobject.map_top] at h1
  rw [inv_bot hS, preim, Subobject.pullback_top] at h2
  exact h1.trans h2

end cut

/-! ### Indexed chains and `Series` -/

/-- The factors of an indexed chain as a multiset of isomorphism classes. -/
noncomputable def SimpleChain.classes {X : C} {A B : Subobject X} {n : ℕ}
    (s : SimpleChain A B n) : Multiset (Cls C) := ∑ i, {cls (s.factor i)}

lemma SimpleChain.card_classes {X : C} {A B : Subobject X} {n : ℕ} (s : SimpleChain A B n) :
    s.classes.card = n := by
  simp [SimpleChain.classes]

lemma SimpleChain.series {X : C} {A : Subobject X} {n : ℕ} :
    ∀ {B : Subobject X} (s : SimpleChain A B n), Series A B s.classes := by
  induction n with
  | zero =>
    intro B s
    have h : A = B := s.first.symm.trans s.last
    subst h
    exact .refl _
  | succ n ih =>
    intro B s
    let t : SimpleChain A (s.obj (Fin.last n).castSucc) n :=
      { obj := fun i => s.obj i.castSucc
        first := s.first
        last := rfl
        le := fun i => s.le i.castSucc
        simple := fun i => s.simple i.castSucc }
    have h := (ih t).step (s.le (Fin.last n)) (s.simple (Fin.last n))
    have h' : Series A (s.obj (Fin.last n).succ) s.classes := by
      rw [SimpleChain.classes, Fin.sum_univ_castSucc]
      exact h
    have hl : s.obj (Fin.last n).succ = B := s.last
    rwa [hl] at h'

/-- Add a last term to an indexed chain. -/
lemma SimpleChain.exists_snoc {X : C} {A B D : Subobject X} {n : ℕ} (s : SimpleChain A B n)
    (h : B ≤ D) (hS : Simple (quot h)) :
    ∃ t : SimpleChain A D (n + 1), t.classes = s.classes + {cls (quot h)} := by
  let o : Fin (n + 2) → Subobject X := Fin.snoc s.obj D
  have o1 (i : Fin (n + 1)) : o i.castSucc = s.obj i := Fin.snoc_castSucc (α := fun _ => _) _ _ _
  have o2 : o (Fin.last (n + 1)) = D := Fin.snoc_last (α := fun _ => _) _ _
  have hle (i : Fin (n + 1)) : o i.castSucc ≤ o i.succ := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [o1, Fin.succ_last, o2, s.last]; exact h
    · rw [o1, Fin.succ_castSucc, o1]; exact s.le j
  have e1 (j : Fin n) : Nonempty (quot (hle j.castSucc) ≅ s.factor j) :=
    quot_congr (o1 _) (by rw [Fin.succ_castSucc, o1]) _ _
  have e2 : Nonempty (quot (hle (Fin.last n)) ≅ quot h) :=
    quot_congr (by rw [o1, s.last]) (by rw [Fin.succ_last, o2]) _ _
  refine ⟨⟨o, (o1 0).trans s.first, o2, hle, fun i => ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Simple.of_iso e2.some
    · have : Simple (s.factor j) := s.simple j
      exact Simple.of_iso (e1 j).some
  · rw [SimpleChain.classes, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · exact congrArg _ (cls_eq.2 (e1 j))
    · exact congrArg _ (cls_eq.2 e2)

lemma Series.exists_chain {X : C} {A B : Subobject X} {m : Multiset (Cls C)} (s : Series A B m) :
    ∃ (n : ℕ) (t : SimpleChain A B n), t.classes = m := by
  induction s with
  | refl => exact ⟨0, ⟨fun _ => A, rfl, rfl, fun i => i.elim0, fun i => i.elim0⟩, by
      simp [SimpleChain.classes]⟩
  | step _ h hS ih =>
    obtain ⟨n, t, rfl⟩ := ih
    exact ⟨n + 1, t.exists_snoc h hS⟩

lemma finiteLength_iff {X : C} :
    FiniteLength X ↔ ∃ m : Multiset (Cls C), Series (⊥ : Subobject X) ⊤ m := by
  constructor
  · rintro ⟨n, ⟨s⟩⟩
    exact ⟨_, s.series⟩
  · rintro ⟨m, s⟩
    obtain ⟨n, t, -⟩ := s.exists_chain
    exact ⟨n, ⟨t⟩⟩

/-- Two families with the same multiset of classes agree up to a bijection of the indices. -/
lemma exists_perm {ι κ : Type*} [Fintype ι] [Fintype κ] {α : Type*} (a : ι → α) (b : κ → α)
    (h : ∑ i, ({a i} : Multiset α) = ∑ j, {b j}) : ∃ σ : ι ≃ κ, ∀ i, a i = b (σ i) := by
  classical
  have hc (x : α) : Fintype.card {i // a i = x} = Fintype.card {j // b j = x} := by
    have := congrArg (Multiset.count x) h
    simp only [Multiset.count_sum', Multiset.count_singleton] at this
    simpa [Fintype.card_subtype, eq_comm] using this
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight fun x => Fintype.equivOfCardEq (hc x)).trans
      (Equiv.sigmaFiberEquiv b)), fun i => ?_⟩
  exact ((Fintype.equivOfCardEq (hc (a i))) ⟨i, rfl⟩).2.symm

/-- Part (a). -/
lemma jordan_hoelder_a {X : C} {n m : ℕ} (s : CompositionSeries X n) (t : CompositionSeries X m) :
    n = m ∧ ∃ σ : Fin n ≃ Fin m, ∀ i, Nonempty (s.factor i ≅ t.factor (σ i)) := by
  have h : s.classes = t.classes := Series.unique _ X _ _ rfl s.series t.series
  obtain ⟨σ, hσ⟩ := exists_perm _ _ h
  exact ⟨by simpa using Fintype.card_congr σ, σ, fun i => cls_eq.1 (hσ i)⟩

lemma length_eq {X : C} {n : ℕ} (s : CompositionSeries X n) : length X = n := by
  have h : FiniteLength X := ⟨n, ⟨s⟩⟩
  rw [length, dite_eq_left h]
  exact (jordan_hoelder_a h.choose_spec.some s).1

lemma length_eq_card {X : C} {m : Multiset (Cls C)} (s : Series (⊥ : Subobject X) ⊤ m) :
    length X = m.card := by
  obtain ⟨n, t, rfl⟩ := s.exists_chain
  rw [length_eq t, t.card_classes]

/-- Part (b), the equivalence. -/
lemma finiteLength_ext {S : ShortComplex C} (hS : S.ShortExact) :
    FiniteLength S.X₂ ↔ FiniteLength S.X₁ ∧ FiniteLength S.X₃ := by
  simp only [finiteLength_iff]
  constructor
  · rintro ⟨m, s⟩
    obtain ⟨m', m'', -, s', s''⟩ := s.cut_full hS
    exact ⟨⟨m', s'⟩, ⟨m'', s''⟩⟩
  · rintro ⟨⟨m', s'⟩, ⟨m'', s''⟩⟩
    exact ⟨_, s'.extension hS s''⟩

/-- Part (b), additivity. -/
lemma length_add {S : ShortComplex C} (hS : S.ShortExact) (h : FiniteLength S.X₂) :
    length S.X₂ = length S.X₁ + length S.X₃ := by
  obtain ⟨m, s⟩ := finiteLength_iff.1 h
  obtain ⟨m', m'', rfl, s', s''⟩ := s.cut_full hS
  rw [length_eq_card s, length_eq_card s', length_eq_card s'', Multiset.card_add]

/-! ### Step 4: chains are bounded -/

lemma isZero_of_length {X : C} (h : FiniteLength X) (h0 : length X = 0) : IsZero X := by
  obtain ⟨n, ⟨s⟩⟩ := h
  obtain rfl : n = 0 := by rw [← length_eq s, h0]
  have hbt : (⊥ : Subobject X) = ⊤ := s.first.symm.trans s.last
  have h1 : (⊤ : Subobject X).arrow = 0 := by rw [← hbt, Subobject.bot_arrow]
  exact IsZero.of_epi_eq_zero _ h1

lemma length_mono {A B : C} (i : A ⟶ B) [Mono i] (h : FiniteLength B) :
    FiniteLength A ∧ FiniteLength (cokernel i) ∧ length B = length A + length (cokernel i) :=
  have hs := mono_shortExact i
  ⟨((finiteLength_ext hs).1 h).1, ((finiteLength_ext hs).1 h).2, length_add hs h⟩

lemma length_eq_zero_iff {X : C} (h : FiniteLength X) : length X = 0 ↔ IsZero X := by
  refine ⟨isZero_of_length h, fun hz => ?_⟩
  have hbt : (⊥ : Subobject X) = ⊤ := (Subobject.subsingleton_of_isZero hz).elim _ _
  have s : Series (⊥ : Subobject X) ⊤ 0 := by rw [← hbt]; exact .refl _
  rw [length_eq_card s, Multiset.card_zero]

/-- Part (c). -/
lemma chain_bound {X : C} (hX : FiniteLength X) {k : ℕ} (Y : Fin (k + 1) → Subobject X)
    (hY : ∀ i : Fin k, Y i.castSucc ≤ Y i.succ)
    (hne : ∀ i : Fin k, ¬ IsIso (Subobject.ofLE _ _ (hY i))) : k ≤ length X := by
  have hfin (i) : FiniteLength (Y i : C) := (length_mono (Y i).arrow hX).1
  have key (i : Fin (k + 1)) : (i : ℕ) ≤ length (Y i : C) := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨-, hq, hl⟩ := length_mono (Subobject.ofLE _ _ (hY i)) (hfin i.succ)
      have : length (cokernel (Subobject.ofLE _ _ (hY i))) ≠ 0 := by
        intro h0
        have : Epi (Subobject.ofLE _ _ (hY i)) :=
          Preadditive.epi_of_isZero_cokernel _ (isZero_of_length hq h0)
        exact hne i (isIso_of_mono_of_epi _)
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, hl]
      omega
  have h1 := key (Fin.last k)
  have h2 := (length_mono (Y (Fin.last k)).arrow hX).2.2
  rw [Fin.val_last] at h1
  omega

/-- cat.abelian.jordan-hoelder.proof. Parts (a), (b), (c); `length` is the common length of all
composition series. -/
theorem jordan_hoelder :
    (∀ (X : C) (n m : ℕ) (s : CompositionSeries X n) (t : CompositionSeries X m),
      n = m ∧ length X = n ∧
        ∃ σ : Fin n ≃ Fin m, ∀ i, Nonempty (s.factor i ≅ t.factor (σ i))) ∧
    (∀ S : ShortComplex C, S.ShortExact →
      (FiniteLength S.X₂ ↔ FiniteLength S.X₁ ∧ FiniteLength S.X₃) ∧
      (FiniteLength S.X₂ → length S.X₂ = length S.X₁ + length S.X₃)) ∧
    (∀ X : C, FiniteLength X → ∀ (k : ℕ) (Y : Fin (k + 1) → Subobject X)
      (hY : ∀ i : Fin k, Y i.castSucc ≤ Y i.succ),
      (∀ i : Fin k, ¬ IsIso (Subobject.ofLE _ _ (hY i))) → k ≤ length X) :=
  ⟨fun _ _ _ s t => ⟨(jordan_hoelder_a s t).1, length_eq s, (jordan_hoelder_a s t).2⟩,
    fun _ hS => ⟨finiteLength_ext hS, length_add hS⟩,
    fun _ hX _ Y hY hne => chain_bound hX Y hY hne⟩

end Arche.Lessons.AbelianCategories.JordanHoelder
