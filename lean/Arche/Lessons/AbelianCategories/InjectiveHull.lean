import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Order.Zorn
import Arche.Lessons.AbelianCategories.Injectives

/-! Injective hulls in an abelian category in which subobjects have sums and intersections commute
with directed sums. -/

namespace Arche.Lessons.AbelianCategories.InjectiveHull

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every set of subobjects has a least upper bound, its sum. -/
def HasSums (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ (E : C) (s : Set (Subobject E)), ∃ Y, IsLUB s Y

/-- For a nonempty directed set of subobjects with the sum `Y`, the intersection `S ∩ Y` is the sum
of the intersections of `S` with the members. -/
def DirectedDistributive (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ (E : C) (s : Set (Subobject E)), s.Nonempty → DirectedOn (· ≤ ·) s →
    ∀ Y, IsLUB s Y → ∀ S : Subobject E, IsLUB ((fun Z => S ⊓ Z) '' s) (S ⊓ Y)

/-- An essential monomorphism: every subobject that is not `0` meets the image. -/
def Essential {X Y : C} (u : X ⟶ Y) : Prop :=
  ∃ _ : Mono u, ∀ S : Subobject Y, S ≠ ⊥ → S ⊓ Subobject.mk u ≠ ⊥

/-- An injective hull: an essential monomorphism into an injective object. -/
def IsInjectiveHull {X H : C} (u : X ⟶ H) : Prop := Essential u ∧ Injective H

/-! ### Intersections and generalised elements -/

lemma eq_bot_of_arrow {E : C} {S : Subobject E} (h : S.arrow = 0) : S = ⊥ := by
  rw [← Subobject.mk_arrow S]
  exact Subobject.mk_eq_bot_iff_zero.2 h

lemma inf_eq_bot_iff {E : C} (S T : Subobject E) :
    S ⊓ T = ⊥ ↔ ∀ ⦃A : C⦄ (x : A ⟶ E), S.Factors x → T.Factors x → x = 0 := by
  constructor
  · intro h A x hS hT
    rw [← Subobject.bot_factors_iff_zero, ← h, Subobject.inf_factors]
    exact ⟨hS, hT⟩
  · intro h
    exact eq_bot_of_arrow (h _ (Subobject.inf_arrow_factors_left S T)
      (Subobject.inf_arrow_factors_right S T))

omit [Abelian C] in
lemma mk_factors {X E A : C} (u : X ⟶ E) [Mono u] (x : A ⟶ E) :
    (Subobject.mk u).Factors x ↔ ∃ y : A ⟶ X, y ≫ u = x :=
  Subobject.mk_factors_iff u x

omit [Abelian C] in
lemma arrow_factors {E A : C} (S : Subobject E) (x : A ⟶ E) :
    S.Factors x ↔ ∃ y : A ⟶ (S : C), y ≫ S.arrow = x :=
  ⟨fun h => ⟨S.factorThru x h, S.factorThru_arrow x h⟩,
    fun ⟨y, hy⟩ => hy ▸ Subobject.factors_comp_arrow y⟩

/-- A morphism whose kernel is `0` is a monomorphism. -/
lemma mono_of_kernel {Y Z : C} (h : Y ⟶ Z) (hk : kernelSubobject h = ⊥) : Mono h := by
  refine Preadditive.mono_of_cancel_zero _ fun {A} x hx => ?_
  rw [← Subobject.bot_factors_iff_zero, ← hk]
  exact kernelSubobject_factors h x hx

/-! ### Step 1 -/

/-- Step 1: a morphism that is a monomorphism on `X` is one, because its kernel does not
meet `X`. -/
lemma mono_of_essential {X Y Z : C} {u : X ⟶ Y} (hu : Essential u) (h : Y ⟶ Z)
    (huh : Mono (u ≫ h)) : Mono h := by
  obtain ⟨_, hu⟩ := hu
  refine mono_of_kernel h (by_contra fun hk => hu _ hk ?_)
  rw [inf_eq_bot_iff]
  intro A x hx hx'
  obtain ⟨y, rfl⟩ := (mk_factors u x).1 hx'
  rw [kernelSubobject_factors_iff, Category.assoc] at hx
  rw [Preadditive.mono_iff_cancel_zero] at huh
  rw [huh _ y hx, zero_comp]

/-- Step 1: essential monomorphisms compose. -/
lemma essential_comp {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z} (hu : Essential u) (hv : Essential v) :
    Essential (u ≫ v) := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  refine ⟨inferInstance, fun S hS h => ?_⟩
  -- the intersection of `S` with `Y`, as a subobject of `Y`
  have h1 : (Subobject.pullback v).obj S ≠ ⊥ := by
    intro h0
    refine hv S hS ((inf_eq_bot_iff _ _).2 fun A x hx hx' => ?_)
    obtain ⟨y, rfl⟩ := (mk_factors v x).1 hx'
    have : y = 0 := by
      rw [← Subobject.bot_factors_iff_zero, ← h0]
      exact pullback_factors v S y hx
    rw [this, zero_comp]
  refine hu _ h1 ((inf_eq_bot_iff _ _).2 fun A x hx hx' => ?_)
  obtain ⟨y, rfl⟩ := (mk_factors u x).1 hx'
  rw [pullback_factors_iff] at hx
  have := (inf_eq_bot_iff _ _).1 h _ hx ((mk_factors _ _).2 ⟨y, by simp⟩)
  exact zero_of_comp_mono v this

/-! ### Step 2 -/

/-- `Y` contains `P` and is essential over `P`, for subobjects of one object. -/
def EssentialOver {E : C} (P Y : Subobject E) : Prop :=
  P ≤ Y ∧ ∀ S ≤ Y, S ≠ ⊥ → S ⊓ P ≠ ⊥

/-- The two forms of "essential" agree: subobjects of `Z` are subobjects of `E` inside `Z`. -/
lemma essentialOver_iff {X Z E : C} (v : X ⟶ Z) (h : Z ⟶ E) [Mono h] (i : X ⟶ E) [Mono i]
    (e : v ≫ h = i) : EssentialOver (Subobject.mk i) (Subobject.mk h) ↔ Essential v := by
  have hv : Mono v := mono_of_mono_fac e
  subst e
  constructor
  · rintro ⟨-, H⟩
    refine ⟨hv, fun T hT hTv => ?_⟩
    refine H (Subobject.mk (T.arrow ≫ h)) (Subobject.mk_le_mk_of_comm T.arrow rfl) ?_ ?_
    · intro h0
      rw [Subobject.mk_eq_bot_iff_zero] at h0
      exact hT (eq_bot_of_arrow (zero_of_comp_mono h h0))
    · rw [inf_eq_bot_iff] at hTv ⊢
      intro A x hx hx'
      obtain ⟨a, rfl⟩ := (mk_factors _ x).1 hx
      obtain ⟨b, hb⟩ := (mk_factors _ _).1 hx'
      have hab : b ≫ v = a ≫ T.arrow := by
        rw [← cancel_mono h]; simpa using hb
      rw [← Category.assoc, hTv (a ≫ T.arrow) (Subobject.factors_comp_arrow a)
        ((mk_factors _ _).2 ⟨b, hab⟩), zero_comp]
  · rintro ⟨_, H⟩
    refine ⟨Subobject.mk_le_mk_of_comm v rfl, fun S hS hS0 hSX => ?_⟩
    refine H ((Subobject.pullback h).obj S) ?_ ?_
    · intro h0
      refine hS0 (eq_bot_of_arrow ?_)
      have hy : S.ofLEMk h hS ≫ h = S.arrow := Subobject.ofLEMk_comp hS
      have : S.ofLEMk h hS = 0 := by
        rw [← Subobject.bot_factors_iff_zero, ← h0]
        refine pullback_factors h S _ ?_
        rw [hy]
        exact Subobject.factors_self S
      rw [← hy, this, zero_comp]
    · rw [inf_eq_bot_iff] at hSX ⊢
      intro A x hx hx'
      obtain ⟨y, rfl⟩ := (mk_factors v x).1 hx'
      rw [pullback_factors_iff] at hx
      exact zero_of_comp_mono h
        (hSX _ hx ((mk_factors _ _).2 ⟨y, by simp⟩))

/-- Step 2: a maximal essential extension of `P` inside `E`, by Zorn's lemma. -/
lemma exists_maximal_essential (hs : HasSums C) (hd : DirectedDistributive C) {E : C}
    (P : Subobject E) : ∃ H, Maximal (EssentialOver P) H := by
  refine (zorn_le_nonempty₀ {Y | EssentialOver P Y} ?_ P
    ⟨le_rfl, fun S hS hS0 => by rwa [inf_eq_left.2 hS]⟩).imp fun H h => h.2
  intro c hc hchain Y₀ hY₀
  obtain ⟨Y, hY⟩ := hs E c
  refine ⟨Y, ⟨(hc hY₀).1.trans (hY.1 hY₀), fun S hS hS0 hSP => hS0 ?_⟩, fun Z hZ => hY.1 hZ⟩
  have hsum := hd E c ⟨Y₀, hY₀⟩ hchain.directedOn Y hY S
  rw [inf_eq_left.2 hS] at hsum
  refine le_bot_iff.1 (hsum.2 ?_)
  rintro _ ⟨Z, hZ, rfl⟩
  refine le_bot_iff.2 (by_contra fun hne => (hc hZ).2 (S ⊓ Z) inf_le_right hne ?_)
  exact le_bot_iff.1 (hSP ▸ inf_le_inf_right P inf_le_left)

/-- Step 2: a maximal subobject that does not meet `H`, by Zorn's lemma. -/
lemma exists_maximal_disjoint (hs : HasSums C) (hd : DirectedDistributive C) {E : C}
    (H : Subobject E) : ∃ K, Maximal (fun K => H ⊓ K = ⊥) K := by
  refine (zorn_le_nonempty₀ {K | H ⊓ K = ⊥} ?_ ⊥ (inf_bot_eq H)).imp fun K h => h.2
  intro c hc hchain K₀ hK₀
  obtain ⟨Y, hY⟩ := hs E c
  refine ⟨Y, le_bot_iff.1 ((hd E c ⟨K₀, hK₀⟩ hchain.directedOn Y hY H).2 ?_),
    fun Z hZ => hY.1 hZ⟩
  rintro _ ⟨Z, hZ, rfl⟩
  exact le_of_eq (hc hZ)

/-! ### Step 3 -/

/-- What `E → E/K` sends to `0` belongs to `K`. -/
lemma factors_of_comp_cokernel {E A : C} (K : Subobject E) (x : A ⟶ E)
    (h : x ≫ cokernel.π K.arrow = 0) : K.Factors x :=
  (arrow_factors K x).2 ⟨Abelian.monoLift K.arrow x h, Abelian.monoLift_comp _ _ _⟩

/-- Step 3: for a maximal `K` with `H ∩ K = 0` the morphism `H → E → E/K` is an essential
monomorphism. -/
lemma essential_to_quotient {E : C} {H K : Subobject E} (hK : Maximal (fun K => H ⊓ K = ⊥) K) :
    Essential (H.arrow ≫ cokernel.π K.arrow) := by
  have hHK := (inf_eq_bot_iff H K).1 hK.1
  have hw : Mono (H.arrow ≫ cokernel.π K.arrow) := by
    refine Preadditive.mono_of_cancel_zero _ fun {A} x hx => ?_
    refine zero_of_comp_mono H.arrow
      (hHK _ (Subobject.factors_comp_arrow x) (factors_of_comp_cokernel K _ ?_))
    rw [Category.assoc, hx]
  refine ⟨hw, fun S hS hSw => ?_⟩
  -- the inverse image `D` of `S` contains `K` and is not `K`
  let D := (Subobject.pullback (cokernel.π K.arrow)).obj S
  have hKD : K ≤ D := by
    refine Subobject.le_of_comm (D.factorThru K.arrow ?_) (Subobject.factorThru_arrow _ _ _)
    refine pullback_factors _ S _ ?_
    rw [cokernel.condition]
    exact Subobject.factors_zero
  have hDK : ¬ D ≤ K := by
    intro hle
    refine hS (eq_bot_of_arrow ?_)
    have h1 : Subobject.pullbackπ (cokernel.π K.arrow) S ≫ S.arrow = 0 := by
      rw [(Subobject.isPullback (cokernel.π K.arrow) S).w]
      change D.arrow ≫ _ = 0
      rw [← Subobject.ofLE_arrow hle, Category.assoc, cokernel.condition, comp_zero]
    exact zero_of_epi_comp (Subobject.pullbackπ (cokernel.π K.arrow) S) h1
  -- so `D` meets `H`, and `w` maps the intersection into `S`
  refine hDK (hK.2 ((inf_eq_bot_iff H D).2 fun A x hxH hxD => ?_) hKD)
  obtain ⟨y, rfl⟩ := (arrow_factors H x).1 hxH
  rw [pullback_factors_iff] at hxD
  have := (inf_eq_bot_iff _ _).1 hSw _ hxD ((mk_factors _ _).2 ⟨y, by simp⟩)
  rw [Category.assoc] at this
  rw [zero_of_comp_mono _ this, zero_comp]

/-- Step 3: the maximal essential extension of `X` in an injective object `E` is a direct
summand. -/
lemma maximal_essential_splits (hs : HasSums C) (hd : DirectedDistributive C) {X E : C}
    (hE : Injective E) (i : X ⟶ E) [Mono i] {H : Subobject E}
    (hH : Maximal (EssentialOver (Subobject.mk i)) H) :
    ∃ r : E ⟶ (H : C), H.arrow ≫ r = 𝟙 (H : C) := by
  obtain ⟨K, hK⟩ := exists_maximal_disjoint hs hd H
  have hw := essential_to_quotient hK
  have := hw.1
  obtain ⟨h, hh⟩ := hE.factors H.arrow (H.arrow ≫ cokernel.π K.arrow)
  have hmono : Mono h := mono_of_essential hw h (by rw [hh]; infer_instance)
  -- `X → H` is essential, so `X → E/K` is, so the image of `h` is an essential extension of `X`
  let u := Subobject.ofMkLE i H hH.1.1
  have hu : Essential u := by
    refine (essentialOver_iff u H.arrow i (Subobject.ofMkLE_arrow _)).1 ?_
    rw [Subobject.mk_arrow]
    exact hH.1
  have himage : EssentialOver (Subobject.mk i) (Subobject.mk h) := by
    refine (essentialOver_iff _ h i ?_).2 (essential_comp hu hw)
    rw [Category.assoc, hh]
    exact Subobject.ofMkLE_arrow _
  have hle : H ≤ Subobject.mk h := Subobject.le_mk_of_comm _ hh
  have hge : Subobject.mk h ≤ H := hH.2 himage hle
  let h' := Subobject.ofMkLE h H hge
  have hh' : h' ≫ H.arrow = h := Subobject.ofMkLE_arrow hge
  refine ⟨cokernel.π K.arrow ≫ h', ?_⟩
  rw [← cancel_mono H.arrow]
  simp only [Category.assoc, Category.id_comp, hh'] at hh ⊢
  exact hh

/-- A retract in an abelian category is a direct summand. -/
lemma summand_of_retraction {H E : C} (s : H ⟶ E) (r : E ⟶ H) (h : s ≫ r = 𝟙 H) :
    ∃ K : C, ∃ e : H ⊞ K ≅ E, biprod.inl ≫ e.hom = s := by
  have : Mono s := mono_of_mono_fac h
  let S := ShortComplex.mk s (cokernel.π s) (cokernel.condition s)
  have hS : S.Exact := ShortComplex.exact_cokernel s
  have : Epi S.g := inferInstanceAs (Epi (cokernel.π s))
  let σ := ShortComplex.Splitting.ofExactOfRetraction S hS r h inferInstance
  refine ⟨cokernel s, σ.isoBinaryBiproduct.symm, ?_⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq]
  ext
  · simpa [S] using σ.f_r.symm
  · simp [σ, S]

/-! ### Steps 4 and 5 -/

/-- Step 4. A hull of `X` embeds over `X` into every injective object that contains `X`. -/
lemma hull_embeds {X H E : C} {u : X ⟶ H} (hu : IsInjectiveHull u) (v : X ⟶ E) (hv : Mono v)
    (hE : Injective E) : ∃ φ : H ⟶ E, Mono φ ∧ u ≫ φ = v := by
  have := hu.1.1
  obtain ⟨φ, hφ⟩ := hE.factors v u
  exact ⟨φ, mono_of_essential hu.1 φ (hφ ▸ hv), hφ⟩

/-- Step 5. Two hulls of `X` are isomorphic over `X`. -/
lemma hull_unique {X H H' : C} {u : X ⟶ H} {u' : X ⟶ H'} (hu : IsInjectiveHull u)
    (hu' : IsInjectiveHull u') : ∃ φ : H ≅ H', u ≫ φ.hom = u' := by
  have := hu'.1.1
  obtain ⟨φ, hφ, hφu⟩ := hull_embeds hu u' this hu'.2
  obtain ⟨r, hr⟩ := hu.2.factors (𝟙 H) φ
  have hker : kernelSubobject r = ⊥ := by
    refine by_contra fun hk => hu'.1.2 _ hk ((inf_eq_bot_iff _ _).2 fun A x hx hx' => ?_)
    obtain ⟨y, rfl⟩ := (mk_factors u' x).1 hx'
    rw [kernelSubobject_factors_iff, ← hφu, Category.assoc, Category.assoc, hr,
      Category.comp_id] at hx
    rw [← hφu, ← Category.assoc, hx, zero_comp]
  have hrm : Mono r := mono_of_kernel r hker
  have hre : IsSplitEpi r := ⟨⟨⟨φ, hr⟩⟩⟩
  have hri : IsIso r := isIso_of_mono_of_isSplitEpi r
  have hφr : φ = inv r := by rw [← cancel_mono r, hr, IsIso.inv_hom_id]
  exact ⟨(asIso r).symm, by rw [Iso.symm_hom, asIso_inv, ← hφr, hφu]⟩

/-- cat.abelian.injective-hull.proof. Parts (a), (b), (c). In (a) the hull `u : X → H` is composed
with an inclusion `s : H → E` as a direct summand, and `us` is the given monomorphism. -/
theorem injective_hull (hs : HasSums C) (hd : DirectedDistributive C) (X : C) :
    (∀ (E : C) (i : X ⟶ E), Mono i → Injective E →
      ∃ (H : C) (u : X ⟶ H), IsInjectiveHull u ∧
        ∃ (K : C) (e : H ⊞ K ≅ E), u ≫ biprod.inl ≫ e.hom = i) ∧
    (∀ (H H' : C) (u : X ⟶ H) (u' : X ⟶ H'), IsInjectiveHull u → IsInjectiveHull u' →
      ∃ φ : H ≅ H', u ≫ φ.hom = u') ∧
    (∀ (H E : C) (u : X ⟶ H) (v : X ⟶ E), IsInjectiveHull u → Mono v → Injective E →
      ∃ φ : H ⟶ E, Mono φ ∧ u ≫ φ = v) := by
  refine ⟨fun E i hi hE => ?_, fun H H' u u' hu hu' => hull_unique hu hu',
    fun H E u v hu hv hE => hull_embeds hu v hv hE⟩
  obtain ⟨H, hH⟩ := exists_maximal_essential hs hd (Subobject.mk i)
  obtain ⟨r, hr⟩ := maximal_essential_splits hs hd hE i hH
  obtain ⟨K, e, he⟩ := summand_of_retraction H.arrow r hr
  refine ⟨H, Subobject.ofMkLE i H hH.1.1, ⟨?_, Injectives.summand hE H.arrow r hr⟩, K, e, ?_⟩
  · refine (essentialOver_iff _ H.arrow i (Subobject.ofMkLE_arrow _)).1 ?_
    rw [Subobject.mk_arrow]
    exact hH.1
  · rw [he]
    exact Subobject.ofMkLE_arrow _

end Arche.Lessons.AbelianCategories.InjectiveHull
