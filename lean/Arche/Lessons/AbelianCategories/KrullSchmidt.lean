import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Order.OrderIsoNat
import Arche.Lessons.AbelianCategories.JordanHoelder

/-! Fitting's lemma and the theorem of Krull, Remak and Schmidt for objects of finite length. -/

namespace Arche.Lessons.AbelianCategories.KrullSchmidt

open CategoryTheory CategoryTheory.Limits JordanHoelder

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### Powers and lengths -/

/-- The power `f ^ m` of an endomorphism. -/
def power {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | m + 1 => power f m ≫ f

omit [Abelian C] in
lemma power_add {X : C} (f : X ⟶ X) (a b : ℕ) : power f (a + b) = power f a ≫ power f b := by
  induction b with
  | zero => simp [power]
  | succ b ih => rw [← add_assoc, power, ih, power, Category.assoc]

omit [Abelian C] in
lemma power_one {X : C} (f : X ⟶ X) : power f 1 = f := by simp [power]

omit [Abelian C] in
lemma power_succ' {X : C} (f : X ⟶ X) (a : ℕ) : power f (a + 1) = f ≫ power f a := by
  rw [add_comm, power_add, power_one]

lemma length_iso {A B : C} (e : A ≅ B) (h : FiniteLength B) :
    FiniteLength A ∧ length A = length B := by
  obtain ⟨h1, h2, h3⟩ := length_mono e.hom h
  rw [(length_eq_zero_iff h2).2 (isZero_cokernel_of_epi e.hom), add_zero] at h3
  exact ⟨h1, h3.symm⟩

lemma length_biprod {A B : C} (h : FiniteLength (A ⊞ B)) :
    FiniteLength A ∧ FiniteLength B ∧ length (A ⊞ B) = length A + length B := by
  obtain ⟨h1, h2, h3⟩ := length_mono (biprod.inl : A ⟶ A ⊞ B) h
  let e : B ≅ cokernel (biprod.inl : A ⟶ A ⊞ B) :=
    (biprod.isCokernelInlCokernelFork A B).coconePointUniqueUpToIso (colimit.isColimit _)
  obtain ⟨h4, h5⟩ := length_iso e h2
  exact ⟨h1, h4, by rw [h3, h5]⟩

/-- The length of a subobject increases strictly, and it is bounded by the length of `X`. -/
lemma exists_strictMono {X : C} (hX : FiniteLength X) :
    ∃ g : Subobject X → Fin (length X + 1), StrictMono g := by
  have hle (Y : Subobject X) : length (Y : C) < length X + 1 := by
    have := (length_mono Y.arrow hX).2.2
    omega
  refine ⟨fun Y => ⟨length (Y : C), hle Y⟩, fun Y Z h => ?_⟩
  obtain ⟨-, hq, hl⟩ := length_mono (Subobject.ofLE Y Z h.le) (length_mono Z.arrow hX).1
  have : length (quot h.le) ≠ 0 := fun h0 =>
    h.ne ((quot_isZero h.le).1 (isZero_of_length hq h0))
  change length (Y : C) < length (Z : C)
  have h' : length (cokernel (Subobject.ofLE Y Z h.le)) ≠ 0 := this
  omega

/-! ### Step 1: part (a) -/

/-- An increasing and a decreasing sequence of subobjects are constant from some `m ≥ 1` on. -/
lemma exists_stable {X : C} (hX : FiniteLength X) (K I : ℕ → Subobject X) (hK : Monotone K)
    (hI : Antitone I) : ∃ m, 1 ≤ m ∧ K (m + m) = K m ∧ I (m + m) = I m := by
  obtain ⟨g, hg⟩ := exists_strictMono hX
  have := hg.wellFoundedGT
  have := hg.wellFoundedLT
  obtain ⟨a, ha⟩ := WellFoundedGT.monotone_chain_condition ⟨K, hK⟩
  obtain ⟨b, hb⟩ := WellFoundedLT.antitone_chain_condition hI
  refine ⟨a + b + 1, by omega, ?_, ?_⟩
  · exact (ha _ (by omega)).symm.trans (ha _ (by omega))
  · exact (hb _ (by omega)).symm.trans (hb _ (by omega))

/-- Step 1. Fitting: for some `m ≥ 1` the kernel and the image of `f ^ m` have `X` as their direct
sum. -/
lemma fitting {X : C} (hX : FiniteLength X) (f : X ⟶ X) :
    ∃ m, 1 ≤ m ∧ IsIso (biprod.desc (kernel.ι (power f m)) (image.ι (power f m))) := by
  obtain ⟨m, hm, hK, hI⟩ := exists_stable hX (fun n => kernelSubobject (power f n))
    (fun n => imageSubobject (power f n))
    (monotone_nat_of_le_succ fun n => kernelSubobject_comp_le _ _)
    (antitone_nat_of_succ_le fun n => by
      simp only [power_succ']
      exact imageSubobject_comp_le _ _)
  refine ⟨m, hm, ?_⟩
  -- the two equalities for generalised elements
  have hK' {T : C} (y : T ⟶ X) (h : y ≫ power f (m + m) = 0) : y ≫ power f m = 0 := by
    rw [← kernelSubobject_factors_iff] at h ⊢
    exact hK ▸ h
  have hI' {T : C} (x : T ⟶ X) : ∃ (T' : C) (p : T' ⟶ T) (_ : Epi p) (y : T' ⟶ X),
      p ≫ x ≫ power f m = y ≫ power f (m + m) := by
    have h : (imageSubobject (power f (m + m))).Factors (x ≫ power f m) := by
      rw [hI]
      exact imageSubobject_factors_comp_self _ x
    obtain ⟨T', p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi
      (factorThruImageSubobject (power f (m + m))) (Subobject.factorThru _ _ h)
    refine ⟨T', p, hp, y, ?_⟩
    have := congrArg (· ≫ (imageSubobject (power f (m + m))).arrow) hy
    simpa using this
  have hmono : Mono (biprod.desc (kernel.ι (power f m)) (image.ι (power f m))) := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} w hw => ?_
    rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at hw
    -- `x = v` belongs to the image, and to the kernel because `v = -u`
    have hv : (w ≫ biprod.snd) ≫ image.ι (power f m) = 0 := by
      obtain ⟨T', p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi
        (factorThruImage (power f m)) (w ≫ biprod.snd)
      have h1 : p ≫ (w ≫ biprod.snd) ≫ image.ι (power f m) = y ≫ power f m := by
        rw [← Category.assoc, hy, Category.assoc, image.fac]
      have h2 : ((w ≫ biprod.snd) ≫ image.ι (power f m)) ≫ power f m = 0 := by
        rw [← neg_eq_of_add_eq_zero_right hw, Preadditive.neg_comp, Category.assoc,
          kernel.condition, comp_zero, neg_zero]
      have h3 : y ≫ power f (m + m) = 0 := by
        rw [power_add, ← Category.assoc, ← h1, Category.assoc, h2, comp_zero]
      rw [← cancel_epi p, h1, hK' y h3, comp_zero]
    rw [hv, add_zero] at hw
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [zero_comp]; exact zero_of_comp_mono _ hw
    · rw [zero_comp]; exact zero_of_comp_mono _ hv
  have hepi : Epi (biprod.desc (kernel.ι (power f m)) (image.ι (power f m))) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro T x
    obtain ⟨T', p, hp, y, hy⟩ := hI' x
    have h1 : (p ≫ x - y ≫ power f m) ≫ power f m = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hy, Category.assoc, ← power_add, sub_self]
    refine ⟨T', p, hp, biprod.lift (kernel.lift _ _ h1) (y ≫ factorThruImage (power f m)), ?_⟩
    simp
  exact isIso_of_mono_of_epi _

/-! ### Step 2: part (b) -/

lemma isIso_of_power {X : C} (f : X ⟶ X) {m : ℕ} (hm : 1 ≤ m) (h : IsIso (power f m)) :
    IsIso f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Mono f := by
    have : Mono (f ≫ power f k) := by rw [← power_succ']; infer_instance
    exact mono_of_mono f (power f k)
  have h2 : Epi f := by
    have : Epi (power f k ≫ f) := h.epi_of_iso
    exact epi_of_epi (power f k) f
  exact isIso_of_mono_of_epi f

/-- Step 2: an endomorphism of an indecomposable object is an isomorphism or nilpotent. -/
lemma isIso_or_nilpotent {X : C} (hX : FiniteLength X) (hi : Indecomposable X) (f : X ⟶ X) :
    IsIso f ∨ ∃ m, 1 ≤ m ∧ power f m = 0 := by
  obtain ⟨m, hm, h⟩ := fitting hX f
  rcases hi.2 _ _ (asIso (biprod.desc (kernel.ι (power f m)) (image.ι (power f m)))).symm with
    hz | hz
  · left
    have hk : kernel.ι (power f m) = 0 := hz.eq_of_src _ _
    have h1 : Mono (power f m) := Preadditive.mono_of_kernel_zero hk
    have h2 : Epi (image.ι (power f m)) := by
      have h3 : biprod.desc (kernel.ι (power f m)) (image.ι (power f m)) =
          biprod.snd ≫ image.ι (power f m) := by
        rw [biprod.desc_eq, hk, comp_zero, zero_add]
      have h4 : Epi ((biprod.snd : kernel (power f m) ⊞ _ ⟶ _) ≫ image.ι (power f m)) := by rw [← h3]; infer_instance
      exact epi_of_epi (biprod.snd : kernel (power f m) ⊞ _ ⟶ _) _
    have h5 : Epi (power f m) := by rw [← image.fac (power f m)]; exact epi_comp _ _
    exact isIso_of_power f hm (isIso_of_mono_of_epi _)
  · right
    refine ⟨m, hm, ?_⟩
    rw [← image.fac (power f m), hz.eq_of_src (image.ι (power f m)) 0, comp_zero]

/-- If `n ^ m = 0`, then `1 - n` has the inverse `1 + n + ⋯ + n ^ (m - 1)`. -/
lemma isIso_one_sub {X : C} (n : X ⟶ X) {m : ℕ} (h : power n m = 0) : IsIso (𝟙 X - n) := by
  have h1 (k : ℕ) : (𝟙 X - n) ≫ ∑ i ∈ Finset.range k, power n i = 𝟙 X - power n k := by
    induction k with
    | zero => simp [power]
    | succ k ih =>
      rw [Finset.sum_range_succ, Preadditive.comp_add, ih, Preadditive.sub_comp, Category.id_comp,
        ← power_succ']
      abel
  have h2 (k : ℕ) : (∑ i ∈ Finset.range k, power n i) ≫ (𝟙 X - n) = 𝟙 X - power n k := by
    induction k with
    | zero => simp [power]
    | succ k ih =>
      rw [Finset.sum_range_succ, Preadditive.add_comp, ih, Preadditive.comp_sub, Category.comp_id,
        power]
      abel
  exact ⟨∑ i ∈ Finset.range m, power n i, by rw [h1, h, sub_zero], by rw [h2, h, sub_zero]⟩

/-- Step 2: the sum of two endomorphisms that are no isomorphisms is none. -/
lemma not_isIso_add {X : C} (hX : FiniteLength X) (hi : Indecomposable X) (f g : X ⟶ X)
    (hf : ¬ IsIso f) (hg : ¬ IsIso g) : ¬ IsIso (f + g) := by
  intro h
  have hn : ¬ IsIso (f ≫ inv (f + g)) := fun h1 => hf (by
    have : IsIso ((f ≫ inv (f + g)) ≫ (f + g)) := inferInstance
    rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at this)
  obtain ⟨m, -, hm⟩ := (isIso_or_nilpotent hX hi _).resolve_left hn
  have h1 := isIso_one_sub _ hm
  have h2 : 𝟙 X - f ≫ inv (f + g) = g ≫ inv (f + g) := by
    rw [sub_eq_iff_eq_add', ← Preadditive.add_comp, IsIso.hom_inv_id]
  rw [h2] at h1
  refine hg ?_
  have : IsIso ((g ≫ inv (f + g)) ≫ (f + g)) := inferInstance
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at this

lemma not_isIso_sum {X : C} (hX : FiniteLength X) (hi : Indecomposable X) {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ X)) (hf : ∀ i ∈ s, ¬ IsIso (f i)) :
    ¬ IsIso (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.sum_empty] at h
    exact hi.1 ((IsZero.iff_id_eq_zero X).2 (by rw [← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_isIso_add hX hi _ _ (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Step 3: a decomposition exists -/

/-- `X` is a direct sum of a finite family of indecomposable objects. -/
def Decomposes (X : C) : Prop :=
  ∃ (r : ℕ) (V : Fin r → C), (∀ i, Indecomposable (V i)) ∧ Nonempty (X ≅ ⨁ V)

/-- The direct sums of two families form the direct sum of the joint family. -/
lemma biproduct_sum {ι κ : Type} [Fintype ι] [Fintype κ] (U : ι ⊕ κ → C) :
    Nonempty ((⨁ fun i => U (.inl i)) ⊞ (⨁ fun j => U (.inr j)) ≅ ⨁ U) := by
  classical
  let q : (x : ι ⊕ κ) → (U x ⟶ (⨁ fun i => U (.inl i)) ⊞ (⨁ fun j => U (.inr j))) := fun
    | .inl i => biproduct.ι (fun i => U (.inl i)) i ≫ biprod.inl
    | .inr j => biproduct.ι (fun j => U (.inr j)) j ≫ biprod.inr
  refine ⟨⟨biprod.desc (biproduct.desc fun i => biproduct.ι U (.inl i))
      (biproduct.desc fun j => biproduct.ι U (.inr j)), biproduct.desc q, ?_, ?_⟩⟩
  · refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => ?_)
      (biproduct.hom_ext' _ _ fun j => ?_) <;> simp [q]
  · refine biproduct.hom_ext' _ _ fun
      | .inl i => ?_
      | .inr j => ?_ <;> simp [q]

lemma decomposes_of_fintype {X : C} {ι : Type} [Fintype ι] (V : ι → C)
    (hV : ∀ i, Indecomposable (V i)) (e : X ≅ ⨁ V) : Decomposes X := by
  let σ := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, fun i => V (σ i), fun i => hV _,
    ⟨e ≪≫ (biproduct.whiskerEquiv σ fun i => Iso.refl (V (σ i))).symm⟩⟩

/-- Step 3, by induction on the length. -/
lemma decomposes (n : ℕ) : ∀ X : C, FiniteLength X → length X = n → Decomposes X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro X hX rfl
    by_cases hz : IsZero X
    · refine ⟨0, fun i => i.elim0, fun i => i.elim0, ⟨hz.iso ?_⟩⟩
      exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => i.elim0)
    by_cases hi : Indecomposable X
    · exact decomposes_of_fintype (ι := Unit) (fun _ => X) (fun _ => hi)
        (biproductUniqueIso fun _ : Unit => X).symm
    obtain ⟨Y, Z, e, hY, hZ⟩ : ∃ (Y Z : C) (_ : X ≅ Y ⊞ Z), ¬ IsZero Y ∧ ¬ IsZero Z := by
      by_contra h
      push Not at h
      exact hi ⟨hz, fun Y Z e => or_iff_not_imp_left.2 (h Y Z e)⟩
    obtain ⟨h1, h2⟩ := length_iso e.symm hX
    obtain ⟨h3, h4, h5⟩ := length_biprod h1
    have hY' := mt (length_eq_zero_iff h3).1 hY
    have hZ' := mt (length_eq_zero_iff h4).1 hZ
    obtain ⟨r, V, hV, ⟨eV⟩⟩ := ih _ (by omega) Y h3 rfl
    obtain ⟨s, W, hW, ⟨eW⟩⟩ := ih _ (by omega) Z h4 rfl
    obtain ⟨e'⟩ := biproduct_sum (Sum.elim V W)
    exact decomposes_of_fintype (Sum.elim V W) (fun | .inl i => hV i | .inr j => hW j)
      (e ≪≫ biprod.mapIso eV eW ≪≫ e')

/-! ### Step 4: one summand is exchanged -/

omit [Abelian C] in
lemma power_swap {V W : C} (α : V ⟶ W) (β : W ⟶ V) (m : ℕ) :
    α ≫ power (β ≫ α) m ≫ β = power (α ≫ β) (m + 1) := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power, power, ← ih]
    simp only [Category.assoc]

omit [Abelian C] in
lemma isIso_power {X : C} (f : X ⟶ X) [IsIso f] (m : ℕ) : IsIso (power f m) := by
  induction m with
  | zero => exact inferInstanceAs (IsIso (𝟙 X))
  | succ m ih => exact inferInstanceAs (IsIso (power f m ≫ f))

/-- If `βα` is an isomorphism, so is `α`. -/
lemma isIso_of_swap {V W : C} (hV : ¬ IsZero V) (hW : FiniteLength W) (hi : Indecomposable W)
    (α : V ⟶ W) (β : W ⟶ V) (h : IsIso (α ≫ β)) : IsIso α := by
  have h1 : IsIso (β ≫ α) := by
    refine (isIso_or_nilpotent hW hi (β ≫ α)).resolve_right ?_
    rintro ⟨m, -, hm⟩
    have h2 := power_swap α β m
    rw [hm, zero_comp, comp_zero] at h2
    have h3 := isIso_power (α ≫ β) (m + 1)
    rw [← h2] at h3
    exact hV ((IsZero.iff_id_eq_zero V).2 (by rw [← IsIso.hom_inv_id (0 : V ⟶ V), zero_comp]))
  have h2 : Mono α := mono_of_mono α β
  have h3 : Epi α := epi_of_epi β α
  exact isIso_of_mono_of_epi α

section exchange

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Step 4: if `V₁ → X → Wⱼ` is an isomorphism, then `V₁ ⊕ W' → X` is one. -/
lemma isIso_exchange {V₁ : C} (W : κ → C) (j : κ) (i₁ : V₁ ⟶ ⨁ W)
    (h : IsIso (i₁ ≫ biproduct.π W j)) :
    IsIso (biprod.desc i₁ (biproduct.fromSubtype W fun k => k ≠ j)) := by
  let κ' := biproduct.fromSubtype W fun k => k ≠ j
  have hκ0 : κ' ≫ biproduct.π W j = 0 := by simp [κ', biproduct.fromSubtype_π]
  have hκ : IsLimit (KernelFork.ofι κ' hκ0) := biproduct.isLimitFromSubtype W j
  have hκm : Mono κ' := mono_of_isLimit_fork hκ
  have hmono : Mono (biprod.desc i₁ κ') := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} w hw => ?_
    rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at hw
    have hv : w ≫ biprod.fst = 0 := by
      have h1 := congrArg (· ≫ biproduct.π W j) hw
      simp only [Preadditive.add_comp, Category.assoc, hκ0, comp_zero, add_zero, zero_comp] at h1
      rw [← Category.assoc] at h1
      exact zero_of_comp_mono (i₁ ≫ biproduct.π W j) h1
    rw [hv, zero_comp, zero_add] at hw
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [hv, zero_comp]
    · rw [zero_comp]; exact zero_of_comp_mono _ hw
  have hepi : Epi (biprod.desc i₁ κ') := by
    rw [epi_iff_surjective_up_to_refinements]
    intro T x
    -- `x - ι₁ α⁻¹ π₁' x` is killed by `π₁'`, so it belongs to `W'`
    let v := x ≫ biproduct.π W j ≫ inv (i₁ ≫ biproduct.π W j)
    have h1 : (x - v ≫ i₁) ≫ biproduct.π W j = 0 := by
      simp only [v, Preadditive.sub_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        sub_self]
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' hκ _ h1
    have hw' : w ≫ κ' = x - v ≫ i₁ := hw
    exact ⟨T, 𝟙 T, inferInstance, biprod.lift v w, by simp [hw']⟩
  exact isIso_of_mono_of_epi _

omit [DecidableEq ι] in
/-- Step 4: for two decompositions of one object, `V i₀` is isomorphic to some `W j`, and the
sums of the others are isomorphic. -/
lemma exchange (V : ι → C) (W : κ → C) (hV : ∀ i, Indecomposable (V i))
    (hW : ∀ j, Indecomposable (W j)) (fV : ∀ i, FiniteLength (V i))
    (fW : ∀ j, FiniteLength (W j)) (e : (⨁ V) ≅ ⨁ W) (i₀ : ι) :
    ∃ j, Nonempty (V i₀ ≅ W j) ∧
      Nonempty ((⨁ fun i : {i // i ≠ i₀} => V i) ≅ ⨁ fun k : {k // k ≠ j} => W k) := by
  have hsum : ∑ j, (biproduct.ι V i₀ ≫ e.hom ≫ biproduct.π W j) ≫
      (biproduct.ι W j ≫ e.inv ≫ biproduct.π V i₀) = 𝟙 (V i₀) := by
    have h1 : ∑ j, (biproduct.ι V i₀ ≫ e.hom ≫ biproduct.π W j) ≫
        (biproduct.ι W j ≫ e.inv ≫ biproduct.π V i₀) =
        (biproduct.ι V i₀ ≫ e.hom) ≫ (∑ j, biproduct.π W j ≫ biproduct.ι W j) ≫
          e.inv ≫ biproduct.π V i₀ := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
    rw [h1, biproduct.total]
    simp
  obtain ⟨j, hj⟩ : ∃ j, IsIso ((biproduct.ι V i₀ ≫ e.hom ≫ biproduct.π W j) ≫
      (biproduct.ι W j ≫ e.inv ≫ biproduct.π V i₀)) := by
    by_contra hne
    push Not at hne
    exact not_isIso_sum (fV i₀) (hV i₀) Finset.univ _ (fun j _ => hne j)
      (by rw [hsum]; infer_instance)
  have hα := isIso_of_swap (hV i₀).1 (fW j) (hW j) _ _ hj
  refine ⟨j, ⟨asIso (biproduct.ι V i₀ ≫ e.hom ≫ biproduct.π W j)⟩, ?_⟩
  rw [← Category.assoc] at hα
  have hd := isIso_exchange W j (biproduct.ι V i₀ ≫ e.hom) hα
  -- the two cokernels of `ι₁`
  let D := biprod.desc (biproduct.ι V i₀ ≫ e.hom) (biproduct.fromSubtype W fun k => k ≠ j)
  have c1 : cokernel (biproduct.ι V i₀ ≫ e.hom) ≅ cokernel (biproduct.ι V i₀) :=
    cokernelCompIsIso e.hom (biproduct.ι V i₀)
  have c2 : cokernel (biproduct.ι V i₀ ≫ e.hom) ≅ cokernel (biprod.inl ≫ D) :=
    cokernelIsoOfEq (biprod.inl_desc _ _).symm
  have c3 : cokernel (biprod.inl ≫ D) ≅ cokernel (biprod.inl : V i₀ ⟶ V i₀ ⊞ _) :=
    cokernelCompIsIso D biprod.inl
  exact ⟨(cokernelBiproductιIso V i₀).symm ≪≫ c1.symm ≪≫ c2 ≪≫ c3 ≪≫ cokernelBiprodInlIso⟩

end exchange

/-! ### Step 5: part (c) -/

lemma isZero_summand {ι : Type} [Fintype ι] (V : ι → C) (h : IsZero (⨁ V)) (i : ι) :
    IsZero (V i) := by
  classical
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← biproduct.ι_π_self V i, h.eq_of_tgt (biproduct.ι V i) 0, zero_comp]

/-- Step 5, the uniqueness, by induction on the number of summands. -/
lemma unique (r : ℕ) : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (V : ι → C) (W : κ → C),
    Fintype.card ι = r → (∀ i, Indecomposable (V i)) → (∀ j, Indecomposable (W j)) →
    (∀ i, FiniteLength (V i)) → (∀ j, FiniteLength (W j)) → ((⨁ V) ≅ ⨁ W) →
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (V i ≅ W (σ i)) := by
  classical
  induction r with
  | zero =>
    intro ι κ _ _ V W hr _ hW _ _ e
    have hι : IsEmpty ι := Fintype.card_eq_zero_iff.1 hr
    have hz : IsZero (⨁ V) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => hι.elim i)
    have hκ : IsEmpty κ := ⟨fun j => (hW j).1 (isZero_summand W (hz.of_iso e.symm) j)⟩
    exact ⟨Equiv.equivOfIsEmpty ι κ, fun i => hι.elim i⟩
  | succ r ih =>
    intro ι κ _ _ V W hr hV hW fV fW e
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j, hj, ⟨e'⟩⟩ := exchange V W hV hW fV fW e i₀
    obtain ⟨τ, hτ⟩ := ih {i // i ≠ i₀} {k // k ≠ j} (fun i => V i) (fun k => W k)
      (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]; rfl)
      (fun i => hV i) (fun k => hW k) (fun i => fV i) (fun k => fW k) e'
    refine ⟨(Equiv.optionSubtypeNe i₀).symm.trans
      ((Equiv.optionCongr τ).trans (Equiv.optionSubtypeNe j)), fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simpa using hj
    · simpa [Equiv.optionSubtypeNe_symm_of_ne hi] using hτ ⟨i, hi⟩

/-- cat.abelian.krull-schmidt.proof. Parts (a), (b), (c); `power f m` is `f ^ m`, and in (c) the
direct sums are biproducts over `Fin r` and `Fin s`. -/
theorem krull_schmidt :
    (∀ X : C, FiniteLength X → ∀ f : X ⟶ X, ∃ m, 1 ≤ m ∧
      IsIso (biprod.desc (kernel.ι (power f m)) (image.ι (power f m)))) ∧
    (∀ X : C, FiniteLength X → Indecomposable X →
      (∀ f : X ⟶ X, IsIso f ∨ ∃ m, 1 ≤ m ∧ power f m = 0) ∧
      (∀ f g : X ⟶ X, ¬ IsIso f → ¬ IsIso g → ¬ IsIso (f + g))) ∧
    (∀ X : C, FiniteLength X →
      ∃ (r : ℕ) (V : Fin r → C), (∀ i, Indecomposable (V i)) ∧ Nonempty (X ≅ ⨁ V)) ∧
    (∀ (r s : ℕ) (V : Fin r → C) (W : Fin s → C), (∀ i, Indecomposable (V i)) →
      (∀ j, Indecomposable (W j)) → (∀ i, FiniteLength (V i)) → (∀ j, FiniteLength (W j)) →
      Nonempty ((⨁ V) ≅ ⨁ W) →
      r = s ∧ ∃ σ : Fin r ≃ Fin s, ∀ i, Nonempty (V i ≅ W (σ i))) := by
  refine ⟨fun X hX f => fitting hX f,
    fun X hX hi => ⟨isIso_or_nilpotent hX hi, not_isIso_add hX hi⟩,
    fun X hX => decomposes _ X hX rfl, ?_⟩
  rintro r s V W hV hW fV fW ⟨e⟩
  obtain ⟨σ, hσ⟩ := unique _ _ _ V W rfl hV hW fV fW e
  exact ⟨by simpa using Fintype.card_congr σ, σ, hσ⟩

end Arche.Lessons.AbelianCategories.KrullSchmidt
