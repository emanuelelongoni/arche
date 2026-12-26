import Arche.Lessons.AbelianCategories.FalseAdditive
import Arche.Lessons.Next.N6Middle.Abelian

/-!
# Groups in which only zero has finite order

Certificate for `x.cat.middle.torsion-free.solution`. The category `𝒯` is the one of
`cat.abelian.false-additive.witness`; `closure f` is the subgroup `B₀` of the text.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.FalseAdditive
open Arche.Lessons.Next.N6Middle.Abelian

namespace Arche.Lessons.Next.N6Middle.Torsion

/-! ### Step 1 -/

/-- A subgroup of a group in `𝒯`, as an object of `𝒯`. -/
def sub {X : T} (K : AddSubgroup X.obj) : T :=
  ob K (fun n a hn h => Subtype.ext (X.property n a.1 hn (congrArg Subtype.val h)))

/-- The inclusion of a subgroup. -/
def incl {X : T} (K : AddSubgroup X.obj) : sub K ⟶ X := ar K.subtype

/-- The inclusion of a subgroup in a larger one. -/
def step {X : T} {K L : AddSubgroup X.obj} (h : K ≤ L) : sub K ⟶ sub L :=
  ar (AddSubgroup.inclusion h)

lemma step_incl {X : T} {K L : AddSubgroup X.obj} (h : K ≤ L) : step h ≫ incl L = incl K :=
  ext_fn fun _ => rfl

/-- The subgroup of the elements that `f` takes to `0` is a kernel. -/
lemma isKer_incl {X Y : T} (f : X ⟶ Y) (K : AddSubgroup X.obj) (hK : ∀ x, x ∈ K ↔ fn f x = 0) :
    IsKer (incl K) f := by
  refine ⟨ext_fn fun x => (hK _).1 (x : K).2, fun S t ht => ?_⟩
  have h : ∀ s, fn t s ∈ K := fun s => (hK _).2 (by rw [← fn_comp, ht, fn_zero])
  refine ⟨ar ((fn t).codRestrict K h), ext_fn fun _ => rfl, fun s hs => ext_fn fun x => ?_⟩
  exact Subtype.ext (show fn (s ≫ incl K) x = fn t x by rw [hs])

/-- The object `B/B₀`. -/
def quo {X Y : T} (f : X ⟶ Y) : T := ob (Y.obj ⧸ closure f) (noTorsion_quotient f)

/-- The projection `B → B/B₀`. -/
def pr {X Y : T} (f : X ⟶ Y) : Y ⟶ quo f := ar (QuotientAddGroup.mk' (closure f))

lemma pr_eq_zero {X Y : T} (f : X ⟶ Y) (y : Y.obj) : y ∈ closure f ↔ fn (pr f) y = 0 :=
  (QuotientAddGroup.eq_zero_iff y).symm

/-- A homomorphism in `𝒯` that is `0` on `f(A)` is `0` on `B₀`. -/
lemma zero_on_closure {X Y S : T} (f : X ⟶ Y) (t : Y ⟶ S) (ht : f ≫ t = 0) {b : Y.obj}
    (hb : b ∈ closure f) : fn t b = 0 := by
  obtain ⟨n, hn, a, ha⟩ := hb
  refine S.property n _ hn ?_
  rw [← map_nsmul, ← ha, ← fn_comp, ht, fn_zero]

/-- `B → B/B₀` is a cokernel, by `cat.abelian.false-additive.witness`. -/
lemma isCoker_pr {X Y : T} (f : X ⟶ Y) : IsCoker (pr f) f := by
  refine ⟨ext_fn fun x => (pr_eq_zero f _).1 ⟨1, le_rfl, x, (one_smul _ _).symm⟩, fun S t ht => ?_⟩
  refine ⟨ar (QuotientAddGroup.lift (closure f) (fn t) fun b hb => zero_on_closure f t ht hb),
    ext_fn fun _ => rfl, fun s hs => ext_fn fun x => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective (s := closure f) x
  exact show fn (pr f ≫ s) y = fn t y by rw [hs]

/-- The inclusion `N → A` of the kernel. -/
def ker {X Y : T} (f : X ⟶ Y) : sub (fn f).ker ⟶ X := incl (fn f).ker

/-- If `na ∈ N` with `n ≥ 1`, then `a ∈ N`. -/
lemma closure_ker {X Y : T} (f : X ⟶ Y) : closure (ker f) = (fn f).ker := by
  ext a
  constructor
  · rintro ⟨n, hn, b, hb⟩
    have h : fn f (n • a) = 0 := by rw [← hb]; exact (b : (fn f).ker).2
    exact Y.property n _ hn (by rw [← map_nsmul, h])
  · intro ha
    exact ⟨1, le_rfl, (⟨a, ha⟩ : (fn f).ker), (one_smul _ _).symm⟩

/-- `f` as a homomorphism onto `f(A)`. -/
def onto {X Y : T} (f : X ⟶ Y) : X ⟶ sub (fn f).range := ar (fn f).rangeRestrict

/-- The cokernel `A/N` of `N → A` is `f(A)`. -/
lemma quotient_iso {X Y : T} (f : X ⟶ Y) :
    ∃ u : quo (ker f) ≅ sub (fn f).range, pr (ker f) ≫ u.hom = onto f := by
  let e : (X.obj ⧸ closure (ker f)) ≃+ (fn f).range :=
    (QuotientAddGroup.quotientAddEquivOfEq (closure_ker f)).trans
      (QuotientAddGroup.quotientKerEquivRange (fn f))
  let a : quo (ker f) ⟶ sub (fn f).range := ar e.toAddMonoidHom
  let b : sub (fn f).range ⟶ quo (ker f) := ar e.symm.toAddMonoidHom
  exact ⟨⟨a, b, ext_fn fun x => e.symm_apply_apply x, ext_fn fun x => e.apply_symm_apply x⟩,
    ext_fn fun _ => rfl⟩

lemma isCoker_onto {X Y : T} (f : X ⟶ Y) : IsCoker (onto f) (ker f) := by
  obtain ⟨u, hu⟩ := quotient_iso f
  have h := isCoker_pr (ker f)
  refine ⟨by rw [← hu, ← Category.assoc, h.1, zero_comp], fun S t ht => ?_⟩
  obtain ⟨s, hs, hs'⟩ := h.2 S t ht
  refine ⟨u.inv ≫ s, by simp [← hu, hs], fun r hr => ?_⟩
  rw [← hs' (u.hom ≫ r) (show pr (ker f) ≫ u.hom ≫ r = t by rw [← Category.assoc, hu]; exact hr)]
  simp

lemma range_le {X Y : T} (f : X ⟶ Y) : (fn f).range ≤ closure f := by
  rintro _ ⟨a, rfl⟩
  exact ⟨1, le_rfl, a, (one_smul _ _).symm⟩

/-- The choice of kernels and cokernels in the text. -/
lemma choice {X Y : T} (f : X ⟶ Y) :
    Choice f (ker f) (pr f) (onto f) (incl (closure f)) :=
  ⟨isKer_incl f _ fun _ => Iff.rfl, isCoker_pr f, isCoker_onto f, isKer_incl _ _ (pr_eq_zero f)⟩

/-- The middle arrow is the inclusion of `f(A)` in `B₀`. -/
lemma middle_eq {X Y : T} (f : X ⟶ Y) : onto f ≫ step (range_le f) ≫ incl (closure f) = f :=
  ext_fn fun _ => rfl

/-! ### Step 2 -/

/-- The group `ℤ²`. -/
def Z2 : T := ob (ℤ × ℤ) (fun n a hn h => by
  have h0 : n ≠ 0 := by omega
  have h1 : n • a.1 = 0 := congr(($h).1)
  have h2 : n • a.2 = 0 := congr(($h).2)
  exact Prod.ext ((smul_eq_zero.1 h1).resolve_left h0) ((smul_eq_zero.1 h2).resolve_left h0))

/-- `f(a, b) = (2a, 0)`. -/
def dbl : Z2 ⟶ Z2 := ar ((AddMonoidHom.inl ℤ ℤ).comp
  ((AddMonoidHom.mulLeft (2 : ℤ)).comp (AddMonoidHom.fst ℤ ℤ)))

/-- `x ↦ (x, 0)`. -/
def in₁ : Z ⟶ Z2 := ar (AddMonoidHom.inl ℤ ℤ)
/-- `y ↦ (0, y)`. -/
def in₂ : Z ⟶ Z2 := ar (AddMonoidHom.inr ℤ ℤ)
/-- `(x, y) ↦ x`. -/
def out₁ : Z2 ⟶ Z := ar (AddMonoidHom.fst ℤ ℤ)
/-- `(x, y) ↦ y`. -/
def out₂ : Z2 ⟶ Z := ar (AddMonoidHom.snd ℤ ℤ)

lemma dbl_apply (a b : ℤ) : fn dbl ((a, b) : ℤ × ℤ) = ((2 * a, 0) : ℤ × ℤ) := rfl

lemma in₁_out₁ : in₁ ≫ out₁ = 𝟙 Z := ext_fn fun _ => rfl
lemma in₂_out₂ : in₂ ≫ out₂ = 𝟙 Z := ext_fn fun _ => rfl
lemma total : out₁ ≫ in₁ + out₂ ≫ in₂ = 𝟙 Z2 :=
  ext_fn fun x => Prod.ext (add_zero (x : ℤ × ℤ).1) (zero_add (x : ℤ × ℤ).2)
lemma dbl_eq : dbl = out₁ ≫ two ≫ in₁ := ext_fn fun _ => rfl

/-- A morphism that is split off is a kernel of `f` if `f` kills the same as the other projection. -/
lemma isKer_split {A B X Y : T} {i : A ⟶ X} {p : X ⟶ A} {j : B ⟶ X} {r : X ⟶ B}
    (h1 : i ≫ p = 𝟙 A) (h2 : p ≫ i + r ≫ j = 𝟙 X) (f : X ⟶ Y) (hi : i ≫ f = 0)
    (hr : ∀ (S : T) (t : S ⟶ X), t ≫ f = 0 → t ≫ r = 0) : IsKer i f := by
  refine ⟨hi, fun S t ht => ⟨t ≫ p, ?_, fun s hs => ?_⟩⟩
  · change (t ≫ p) ≫ i = t
    have h : t ≫ (p ≫ i + r ≫ j) = t := by rw [h2, Category.comp_id]
    rwa [Preadditive.comp_add, ← Category.assoc t r, hr S t ht, zero_comp, add_zero,
      ← Category.assoc] at h
  · rw [← hs, Category.assoc, h1, Category.comp_id]

lemma isCoker_split {A B X Y : T} {i : A ⟶ X} {p : X ⟶ A} {j : B ⟶ X} {r : X ⟶ B}
    (h1 : i ≫ p = 𝟙 A) (h2 : p ≫ i + r ≫ j = 𝟙 X) (f : Y ⟶ X) (hp : f ≫ p = 0)
    (hj : ∀ (S : T) (t : X ⟶ S), f ≫ t = 0 → j ≫ t = 0) : IsCoker p f := by
  refine ⟨hp, fun S t ht => ⟨i ≫ t, ?_, fun s hs => ?_⟩⟩
  · change p ≫ i ≫ t = t
    have h : (p ≫ i + r ≫ j) ≫ t = t := by rw [h2, Category.id_comp]
    rwa [Preadditive.add_comp, Category.assoc r, hj S t ht, comp_zero, add_zero,
      Category.assoc] at h
  · rw [← hs, ← Category.assoc, h1, Category.id_comp]

/-- The kernel is `y ↦ (0, y)`, the cokernel `(x, y) ↦ y`, `q(a, b) = a` and `m(x) = (x, 0)`. -/
lemma choice_dbl : Choice dbl in₂ out₂ out₁ in₁ := by
  have h2 := total
  have h2' : out₂ ≫ in₂ + out₁ ≫ in₁ = 𝟙 Z2 := by rw [add_comm, total]
  refine ⟨isKer_split in₂_out₂ h2' _ (ext_fn fun _ => rfl) fun S t ht => ?_,
    isCoker_split in₂_out₂ h2' _ (ext_fn fun _ => rfl) fun S t ht => ?_,
    isCoker_split in₁_out₁ h2 _ (ext_fn fun _ => rfl) fun S t ht => ht,
    isKer_split in₁_out₁ h2 _ (ext_fn fun _ => rfl) fun S t ht => ht⟩
  · -- `2a = 0` only for `a = 0`
    have : (t ≫ out₁) ≫ two = 0 := by
      have h : (t ≫ dbl) ≫ out₁ = 0 := by rw [ht, zero_comp]
      rw [← h]
      exact ext_fn fun _ => rfl
    rw [← cancel_mono two, this, zero_comp]
  · -- `2 t(1, 0) = 0`
    refine eq_zero_of_two _ ?_
    have h : in₁ ≫ dbl ≫ t = 0 := by rw [ht, comp_zero]
    rw [← h]
    exact ext_fn fun _ => rfl

/-- The kernel of `f` as a subgroup is `{0} × ℤ`. -/
lemma ker_dbl (x : ℤ × ℤ) : fn dbl x = 0 ↔ x.1 = 0 := by
  constructor
  · intro h
    have h1 : 2 * x.1 = 0 := congr((show ℤ × ℤ from $h).1)
    omega
  · intro h
    exact Prod.ext (show 2 * x.1 = 0 by rw [h, mul_zero]) rfl

/-- `B₀ = ℤ × {0}`. -/
lemma closure_dbl (x : ℤ × ℤ) : (show Z2.obj from x) ∈ closure dbl ↔ x.2 = 0 := by
  constructor
  · rintro ⟨n, hn, a, ha⟩
    have h : (0 : ℤ) = n • x.2 := congr((show ℤ × ℤ from $ha).2)
    exact (smul_eq_zero.1 h.symm).resolve_left (by omega)
  · intro h
    refine ⟨2, by norm_num, x, Prod.ext ?_ ?_⟩
    · exact (two_nsmul x.1 ▸ two_mul x.1 : (2 * x.1 : ℤ) = 2 • x.1)
    · exact (show (0 : ℤ) = 2 • x.2 by rw [h, smul_zero])

/-! ### Step 3 -/

/-- The inclusion of `f(A)` in `B₀` is an isomorphism if and only if `B₀ = f(A)`. -/
lemma isIso_step_iff {X Y : T} (f : X ⟶ Y) :
    IsIso (step (range_le f)) ↔ closure f ≤ (fn f).range := by
  constructor
  · intro _ b hb
    let y : (sub (closure f)).obj := (⟨b, hb⟩ : closure f)
    let z : (fn f).range := fn (inv (step (range_le f))) y
    have h : fn (step (range_le f)) z = y := by
      rw [← fn_comp, IsIso.inv_hom_id, fn_id]
    have hz : z.1 = b := congrArg (fun w : closure f => w.1) h
    rw [← hz]
    exact z.2
  · intro h
    exact ⟨step h, ext_fn fun _ => rfl, ext_fn fun _ => rfl⟩

/-- The classes of finite order in `B/f(A)` are those of the elements of `B₀`. -/
lemma class_finite_order {X Y : T} (f : X ⟶ Y) (b : Y.obj) :
    (∃ n : ℕ, 1 ≤ n ∧ n • (b : Y.obj ⧸ (fn f).range) = 0) ↔ b ∈ closure f := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff (n • b)).1 h
    exact ⟨n, hn, a, ha⟩
  · rintro ⟨n, hn, a, ha⟩
    exact ⟨n, hn, (QuotientAddGroup.eq_zero_iff (n • b)).2 ⟨a, ha⟩⟩

lemma isIso_step_iff_noTorsion {X Y : T} (f : X ⟶ Y) :
    IsIso (step (range_le f)) ↔ NoTorsion (Y.obj ⧸ (fn f).range) := by
  rw [isIso_step_iff]
  constructor
  · intro h n b hn hb
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (QuotientAddGroup.eq_zero_iff b).2 (h ((class_finite_order f b).1 ⟨n, hn, hb⟩))
  · intro h b hb
    obtain ⟨n, hn, h0⟩ := (class_finite_order f b).2 hb
    exact (QuotientAddGroup.eq_zero_iff b).1 (h n _ hn h0)

/-! ### Step 4 -/

/-- The middle arrow is injective, so only `0` becomes `0`. -/
lemma step_left {X Y S : T} (f : X ⟶ Y) (t : S ⟶ sub (fn f).range)
    (ht : t ≫ step (range_le f) = 0) : t = 0 :=
  ext_fn fun s => AddSubgroup.inclusion_injective (range_le f) congr(fn $ht s)

/-- If `nb ∈ f(A)`, then `n t(b) = 0`, so `t(b) = 0`. -/
lemma step_right {X Y S : T} (f : X ⟶ Y) (t : sub (closure f) ⟶ S)
    (ht : step (range_le f) ≫ t = 0) : t = 0 := by
  refine ext_fn fun b => ?_
  obtain ⟨n, hn, a, ha⟩ := (b : closure f).2
  refine S.property n _ hn ?_
  rw [← map_nsmul]
  have h : n • b = fn (step (range_le f)) (fn (onto f) a) :=
    Subtype.ext (show n • (b : closure f).1 = fn f a from ha.symm)
  rw [h, ← fn_comp, ht, fn_zero]

/-- `x.cat.middle.torsion-free.solution`: the middle arrow in general, and parts (a), (b), (c). In
(b) and (c) all choices of the kernels and cokernels are allowed. -/
theorem torsion_free :
    -- step 1
    (∀ {X Y : T} (f : X ⟶ Y),
      Choice f (ker f) (pr f) (onto f) (incl (closure f)) ∧
      onto f ≫ step (range_le f) ≫ incl (closure f) = f) ∧
    -- (a)
    ((∀ a b : ℤ, fn dbl ((a, b) : ℤ × ℤ) = ((2 * a, 0) : ℤ × ℤ)) ∧
      (∀ x : ℤ × ℤ, fn dbl x = 0 ↔ x.1 = 0) ∧
      (∀ x : ℤ × ℤ, (show Z2.obj from x) ∈ closure dbl ↔ x.2 = 0) ∧
      Choice dbl in₂ out₂ out₁ in₁ ∧ (∀ x : ℤ, fn two x = (2 * x : ℤ)) ∧
      ∀ h : Z ⟶ Z, out₁ ≫ h ≫ in₁ = dbl ↔ h = two) ∧
    -- (b) and (c)
    (∀ {K X Y W Q I : T} (f : X ⟶ Y) (k : K ⟶ X) (c : Y ⟶ W) (q : X ⟶ Q) (m : I ⟶ Y)
      (h : Q ⟶ I), Choice f k c q m → q ≫ h ≫ m = f →
      (IsIso h ↔ NoTorsion (Y.obj ⧸ (fn f).range)) ∧
      (∀ (L : T) (l : L ⟶ Q), IsKer l h → IsZero L) ∧
      (∀ (L : T) (l : I ⟶ L), IsCoker l h → IsZero L)) := by
  refine ⟨fun f => ⟨choice f, middle_eq f⟩, ⟨dbl_apply, ker_dbl, closure_dbl, choice_dbl, fn_two,
    fun h => ⟨fun e => (existsUnique_middle choice_dbl).unique e dbl_eq.symm, ?_⟩⟩, ?_⟩
  · rintro rfl
    exact dbl_eq.symm
  · intro K X Y W Q I f k c q m h H e
    refine ⟨?_, fun L l hl => ?_, fun L l hl => ?_⟩
    · rw [← isIso_step_iff_noTorsion]
      exact ⟨isIso_middle H (choice f) e (middle_eq f), isIso_middle (choice f) H (middle_eq f) e⟩
    · obtain ⟨a, b, hab⟩ := middle_unique H (choice f) e (middle_eq f)
      have h0 : l ≫ a.hom = 0 := step_left f _ (by
        rw [hab]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc, hl.1, zero_comp])
      have hl0 : l = 0 := by rw [← cancel_mono a.hom, h0, zero_comp]
      have := hl.mono
      rw [IsZero.iff_id_eq_zero, ← cancel_mono l, hl0, comp_zero, comp_zero]
    · obtain ⟨a, b, hab⟩ := middle_unique H (choice f) e (middle_eq f)
      have h0 : b.inv ≫ l = 0 := step_right f _ (by
        rw [hab]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [hl.1, comp_zero])
      have hl0 : l = 0 := by rw [← cancel_epi b.inv, h0, comp_zero]
      have := hl.epi
      rw [IsZero.iff_id_eq_zero, ← cancel_epi l, hl0, zero_comp, zero_comp]

end Arche.Lessons.Next.N6Middle.Torsion
