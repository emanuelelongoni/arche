import Arche.Lessons.Category.Classifiers
import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.FormalDuality
import Arche.Lessons.Category.PairingSchemes
import Arche.Lessons.Category.Subobjects
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Second proofs by the routes of Smith, Chapters 2 to 24 (issue 466). In Lean, `f ≫ g` is the prose `g ∘ f`.
The first proofs of the same or of neighbouring statements are in the imported files, and are not used here.
Mathlib's quotient groups, limits, classifiers and its type `Subobject` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SecondProofs

open CategoryTheory Arche.Lessons.Category.Universal SubobjectMeets

universe u v w t

/-! ### The image of a homomorphism is a quotient of its source -/

section Image

open PairingSchemes QuotientSchemes

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The relation "equal values". -/
def equalValues {Y : Type u} {Z : Type v} (f : Y → Z) : Setoid Y where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The homomorphism onto its image. -/
def ontoImage (f : G →* H) (x : G) : f.range := ⟨f x, x, rfl⟩

/-- cat.forks.image-scheme.proof, step 1. Change one factor at a time, then both. -/
theorem valuesCongruence (f : G →* H) : Congruence (equalValues f) := by
  have right {x y : G} (z : G) (h : f x = f y) : f (x * z) = f (y * z) := by
    calc
      f (x * z) = f x * f z := map_mul f x z
      _ = f y * f z := by rw [h]
      _ = f (y * z) := (map_mul f y z).symm
  have left {x y : G} (z : G) (h : f x = f y) : f (z * x) = f (z * y) := by
    calc
      f (z * x) = f z * f x := map_mul f z x
      _ = f z * f y := by rw [h]
      _ = f (z * y) := (map_mul f z y).symm
  intro x x' y y' hx hy
  exact (right y hx).trans (left x' hy)

/-- cat.forks.image-scheme.proof, step 2. -/
theorem valuesScheme (f : G →* H) : Scheme (equalValues f) (ontoImage f) :=
  ⟨fun _ _ h => Subtype.ext h, fun _ _ h => congrArg Subtype.val h, fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

/-- cat.forks.image-scheme, both clauses. The last one is step 3. -/
theorem imageScheme (f : G →* H) :
    Congruence (equalValues f) ∧ Scheme (equalValues f) (ontoImage f) ∧
    (∀ x y, ontoImage f x * ontoImage f y = ontoImage f (x * y)) ∧
    ∀ op : f.range → f.range → f.range,
      (∀ x y, op (ontoImage f x) (ontoImage f y) = ontoImage f (x * y)) → ∀ a b, op a b = a * b := by
  have rule (x y : G) : ontoImage f x * ontoImage f y = ontoImage f (x * y) :=
    Subtype.ext (map_mul f x y).symm
  refine ⟨valuesCongruence f, valuesScheme f, rule, fun op h a b => ?_⟩
  obtain ⟨x, rfl⟩ := (valuesScheme f).onto a
  obtain ⟨y, rfl⟩ := (valuesScheme f).onto b
  exact (h x y).trans (rule x y).symm

/-- The example of cat.forks.image-scheme, the powers of `i`. -/
theorem powersOfI (z : ℂˣ) (hz : z.1 = Complex.I) :
    (∀ m n : ℤ, zpowersHom ℂˣ z (.ofAdd m) = zpowersHom ℂˣ z (.ofAdd n) ↔ (4 : ℤ) ∣ m - n) ∧
    (zpowersHom ℂˣ z).range = ({1, z, -1, -z} : Set ℂˣ) := by
  have two : z ^ 2 = -1 := Units.ext (by simp [hz])
  have four : z ^ (4 : ℤ) = 1 := by
    have : z ^ 4 = (z ^ 2) ^ 2 := by rw [← pow_mul]
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, this, two, neg_one_sq]
  have three : z ^ 3 = -z := by rw [pow_succ, two, neg_one_mul]
  have ne : (-1 : ℂˣ) ≠ 1 := fun h => by
    have := congrArg (fun u : ℂˣ => u.1.re) h
    norm_num at this
  have order : orderOf z = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by rw [pow_one, two]; exact ne)
    (by rw [← zpow_natCast]; exact four)
  refine ⟨fun m n => ?_, ?_⟩
  · change z ^ m = z ^ n ↔ _
    rw [zpow_eq_zpow_iff_modEq, order, Int.modEq_comm, Int.modEq_iff_dvd]
    norm_num
  · ext w
    constructor
    · rintro ⟨m, rfl⟩
      change z ^ m.toAdd ∈ _
      generalize m.toAdd = k
      have reduce : z ^ k = z ^ (k % 4) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv k 4, zpow_add, zpow_mul, four, one_zpow, mul_one]
      have low := Int.emod_nonneg k (by norm_num : (4 : ℤ) ≠ 0)
      have high := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 4)
      rw [reduce]
      generalize k % 4 = r at low high
      interval_cases r
      · exact Or.inl (zpow_zero z)
      · exact Or.inr (Or.inl (zpow_one z))
      · exact Or.inr (Or.inr (Or.inl two))
      · exact Or.inr (Or.inr (Or.inr three))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.ofAdd 0, zpow_zero z⟩
      · exact ⟨.ofAdd 1, zpow_one _⟩
      · exact ⟨.ofAdd 2, two⟩
      · exact ⟨.ofAdd 3, three⟩

end Image

/-! ### A left inverse is epic, by duality -/

section Inverses

/-- cat.cancel.loop.proof-by-duality, step 1. A right inverse is monic, in any category. -/
theorem rightInverseMonic {C : Type u} [Category.{v} C] {A B : C} (s : A ⟶ B) (p : B ⟶ A)
    (h : s ≫ p = 𝟙 A) : Mono s := by
  have rules := CancelRules.monicRules s p
  have composite : Mono (s ≫ p) := by rw [h]; exact rules.1
  exact rules.2.2 composite

/-- cat.cancel.loop.proof-by-duality. -/
theorem leftInverseEpic {C : Type u} [Category.{v} C] {A B : C} (p : A ⟶ B) (s : B ⟶ A)
    (h : s ≫ p = 𝟙 B) : Epi p := by
  -- Step 2. In the opposite category `p` is a right inverse of `s`.
  have reversed : p.op ≫ s.op = 𝟙 (Opposite.op B) := congrArg Quiver.Hom.op h
  -- Step 3. Step 1 holds there, and monic there means epic here.
  have monic : Mono p.op := rightInverseMonic p.op s.op reversed
  exact (FormalDuality.cancelNotions p).2.mpr monic

/-- The last paragraph of cat.cancel.loop.proof-by-duality, with the rules for epic arrows. -/
theorem leftInverseEpicByRules {C : Type u} [Category.{v} C] {A B : C} (p : A ⟶ B) (s : B ⟶ A)
    (h : s ≫ p = 𝟙 B) : Epi p := by
  have rules := FormalDuality.epicRulesByDuality s p
  have composite : Epi (s ≫ p) := by rw [h]; exact rules.1
  exact rules.2.2 composite

end Inverses

/-! ### Two schemes for one relation -/

section Schemes

open QuotientSchemes

/-- cat.forks.scheme-comparison.proof. -/
theorem schemeComparison {Y : Type u} {Q : Type v} {Q' : Type w} {R : Setoid Y} {q : Y → Q}
    {q' : Y → Q'} (h : Scheme R q) (h' : Scheme R q') :
    ∃ f : Q → Q', f ∘ q = q' ∧ Function.Bijective f ∧ ∀ g : Q → Q', g ∘ q = q' → g = f := by
  -- Step 1. The rule `q(y) ↦ q'(y)` gives every member of `Q` exactly one value.
  have value (o : Q) : ∃! o' : Q', ∃ y, q y = o ∧ q' y = o' := by
    obtain ⟨y, rfl⟩ := h.onto o
    refine ⟨q' y, ⟨y, rfl, rfl⟩, ?_⟩
    rintro _ ⟨x, same, rfl⟩
    exact h'.respects x y (h.separates x y same)
  choose f rule only using value
  have formula (y : Y) : f (q y) = q' y := (only (q y) (q' y) ⟨y, rfl, rfl⟩).symm
  -- Step 2. One-to-one.
  have oneToOne : Function.Injective f := by
    intro a b same
    obtain ⟨x, rfl⟩ := h.onto a
    obtain ⟨y, rfl⟩ := h.onto b
    rw [formula, formula] at same
    exact h.respects x y (h'.separates x y same)
  -- Step 3. Onto.
  have onto : Function.Surjective f := by
    intro o'
    obtain ⟨y, rfl⟩ := h'.onto o'
    exact ⟨q y, formula y⟩
  -- Step 4. No other function will do, bijective or not.
  refine ⟨f, funext formula, ⟨oneToOne, onto⟩, fun g hg => funext fun o => ?_⟩
  obtain ⟨y, rfl⟩ := h.onto o
  exact (congrFun hg y).trans (formula y).symm

/-- The example of cat.forks.scheme-comparison. Parity, read by remainders and by signs. -/
theorem evenAndOdd (R : Setoid ℤ) (hR : ∀ m n, R.r m n ↔ (Even m ↔ Even n)) :
    let q (n : ℤ) : ({0, 1} : Set ℤ) := ⟨n % 2, Int.emod_two_eq_zero_or_one n⟩
    let q' (n : ℤ) : ({1, -1} : Set ℤ) :=
      ⟨((-1 : ℤˣ) ^ n : ℤˣ), (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)⟩
    Scheme R q ∧ Scheme R q' ∧ ∀ f, f ∘ q = q' →
      f ⟨0, Or.inl rfl⟩ = ⟨1, Or.inl rfl⟩ ∧ f ⟨1, Or.inr rfl⟩ = ⟨-1, Or.inr rfl⟩ := by
  intro q q'
  have rem (n : ℤ) : n % 2 = if Even n then 0 else 1 := by
    split_ifs with h
    · exact Int.even_iff.mp h
    · exact Int.not_even_iff.mp h
  have sign (n : ℤ) : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = if Even n then 1 else -1 := by
    split_ifs with h
    · rw [h.neg_one_zpow]; rfl
    · rw [(Int.not_even_iff_odd.mp h).neg_one_zpow]; rfl
  refine ⟨⟨fun a b r => Subtype.ext ?_, fun a b e => ?_, ?_⟩,
    ⟨fun a b r => Subtype.ext ?_, fun a b e => ?_, ?_⟩, fun f hf => ⟨?_, ?_⟩⟩
  · change a % 2 = b % 2
    simp only [rem, (hR a b).mp r]
  · have e : a % 2 = b % 2 := congrArg Subtype.val e
    rw [hR, Int.even_iff, Int.even_iff, e]
  · rintro ⟨_, rfl | rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · change (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) = (((-1 : ℤˣ) ^ b : ℤˣ) : ℤ)
    simp only [sign, (hR a b).mp r]
  · have e : (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) = (((-1 : ℤˣ) ^ b : ℤˣ) : ℤ) := congrArg Subtype.val e
    rw [sign, sign] at e
    rw [hR]
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb] at e ⊢
  · rintro ⟨_, rfl | rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact congrFun hf 0
  · exact congrFun hf 1

end Schemes

/-! ### A coequaliser of groups is a quotient by a congruence -/

section Groups

open PairingSchemes QuotientSchemes

/-- cat.coequalisers.groups-quotient.proof, step 2. `q` is onto. -/
theorem coequaliserOnto {X Y Q : GrpCat.{u}} {f g : X ⟶ Y} {q : Y ⟶ Q} (h : Coequaliser f g q) :
    Function.Surjective q.hom := by
  -- `q` is a homomorphism `e` onto the image followed by the inclusion `m`.
  let e : Y ⟶ GrpCat.of q.hom.range := GrpCat.ofHom q.hom.rangeRestrict
  let m : GrpCat.of q.hom.range ⟶ Q := GrpCat.ofHom q.hom.range.subtype
  have factors : e ≫ m = q := rfl
  -- `e` is a cofork, since `m` is injective.
  have cofork : f ≫ e = g ≫ e := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext ?_)
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom h.fork) x
  obtain ⟨r, hr, _⟩ := h.mediate _ e cofork
  -- `m ∘ u` and the identity are both factors of `q` through `q`.
  have back : r ≫ m = 𝟙 Q := by
    refine (h.mediate Q q h.fork).unique ?_ (Category.comp_id q)
    rw [← Category.assoc, hr, factors]
  intro z
  have reached : (r.hom z).1 = z := DFunLike.congr_fun (congrArg GrpCat.Hom.hom back) z
  obtain ⟨y, hy⟩ := (r.hom z).2
  exact ⟨y, hy.trans reached⟩

/-- cat.coequalisers.groups-quotient.proof. -/
theorem coequaliserQuotient {X Y Q : GrpCat.{u}} (f g : X ⟶ Y) (q : Y ⟶ Q) (h : Coequaliser f g q) :
    Congruence (equalValues q.hom) ∧ Function.Surjective q.hom ∧ Scheme (equalValues q.hom) q.hom ∧
    (∀ y y', q.hom y * q.hom y' = q.hom (y * y')) ∧
    ∀ op : Q → Q → Q, (∀ y y', op (q.hom y) (q.hom y') = q.hom (y * y')) → ∀ a b, op a b = a * b := by
  -- Step 1. The theorem on the image, for `q`.
  obtain ⟨congruence, scheme, rule, only⟩ := imageScheme q.hom
  have onto := coequaliserOnto h
  -- Step 3. The image is all of `Q`.
  refine ⟨congruence, onto,
    ⟨fun _ _ e => congrArg Subtype.val (scheme.respects _ _ e),
      fun _ _ e => scheme.separates _ _ (Subtype.ext e), onto⟩,
    fun y y' => congrArg Subtype.val (rule y y'), fun op hop a b => ?_⟩
  obtain ⟨y, rfl⟩ := onto a
  obtain ⟨y', rfl⟩ := onto b
  exact (hop y y').trans (congrArg Subtype.val (rule y y')).symm

end Groups

/-! ### From subsets to classes of subobjects -/

section Subsets

attribute [local instance] Monic.setoid

variable {D : Type u}

/-- The set of values of a subobject of a set. -/
def values (i : Monic D) : Set D := Set.range i.arrow

/-- The rule of cat.receipts.image.proof-from-subsets. A subset goes to the class of its inclusion. -/
def classOf (A : Set D) : SubobjectMeets.Sub D := cls (Subobjects.subset A)

/-- cat.receipts.image.proof-from-subsets, step 1. A factor cannot lose values. -/
theorem fewerValues {i j : Monic D} (h : i.Le j) : values i ⊆ values j := by
  obtain ⟨k, hk⟩ := h
  rintro _ ⟨x, rfl⟩
  exact ⟨k x, types_congr_hom hk x⟩

/-- Step 1. Equivalent subobjects have the same image. -/
theorem sameValues {i j : Monic D} (h : i ≈ j) : values i = values j :=
  Set.Subset.antisymm (fewerValues h.1) (fewerValues h.2)

/-- The image of the inclusion of `A` is `A`. -/
theorem inclusionValues (A : Set D) : values (Subobjects.subset A) = A := by
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Step 2. Different subsets give different classes. -/
theorem classOneToOne : Function.Injective (classOf (D := D)) := by
  intro A B same
  have equivalent : Subobjects.subset A ≈ Subobjects.subset B := Quotient.exact same
  exact (inclusionValues A).symm.trans ((sameValues equivalent).trans (inclusionValues B))

/-- Step 3. An injection is equivalent to the inclusion of its image. -/
theorem inclusionOfImage (i : Monic D) : i ≈ Subobjects.subset (values i) := by
  have injective := (Cancellation.monoSet i.arrow).mp i.mono
  let e (x : i.source) : ↥(values i) := ⟨i.arrow x, x, rfl⟩
  have bijective : Function.Bijective e :=
    ⟨fun _ _ h => injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  obtain ⟨d, _, right⟩ := Function.bijective_iff_has_inverse.mp bijective
  exact ⟨⟨TypeCat.ofHom e, TypeCat.homEquiv.injective (funext fun _ => rfl)⟩,
    ⟨TypeCat.ofHom d, TypeCat.homEquiv.injective (funext fun a => congrArg Subtype.val (right a))⟩⟩

/-- The way back. The class of an injection goes to its image. -/
def subsetOf : SubobjectMeets.Sub D → Set D := Quotient.lift values fun _ _ => sameValues

/-- Step 4. The order is the order of the images. -/
theorem orderOfValues (i j : Monic D) : i.Le j ↔ values i ⊆ values j := by
  refine ⟨fewerValues, fun h => ?_⟩
  have between : (Subobjects.subset (values i)).Le (Subobjects.subset (values j)) :=
    ⟨TypeCat.ofHom fun a => ⟨a.1, h a.2⟩, TypeCat.homEquiv.injective (funext fun _ => rfl)⟩
  exact ((inclusionOfImage i).1.trans between).trans (inclusionOfImage j).2

/-- cat.receipts.image.proof-from-subsets. -/
theorem subsetsToClasses (D : Type u) :
    Function.Bijective (classOf (D := D)) ∧
    (∀ i : Monic D, Function.Injective i.arrow ∧ subsetOf (cls i) = Set.range i.arrow) ∧
    Function.Bijective (subsetOf (D := D)) ∧
    (Function.LeftInverse (classOf (D := D)) subsetOf ∧
      Function.RightInverse (classOf (D := D)) subsetOf) ∧
    ∀ i j : Monic D, i.Le j ↔ Set.range i.arrow ⊆ Set.range j.arrow := by
  have onto : Function.Surjective (classOf (D := D)) := by
    intro c
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    exact ⟨values i, (Quotient.sound (inclusionOfImage i)).symm⟩
  have back : Function.RightInverse (classOf (D := D)) subsetOf := inclusionValues
  have there : Function.LeftInverse (classOf (D := D)) subsetOf := by
    intro c
    obtain ⟨A, rfl⟩ := onto c
    exact congrArg classOf (back A)
  exact ⟨⟨classOneToOne, onto⟩, fun i => ⟨(Cancellation.monoSet _).mp i.mono, rfl⟩,
    ⟨there.injective, back.surjective⟩, ⟨there, back⟩, orderOfValues⟩

end Subsets

/-! ### Carrying a classifier along an isomorphism -/

section Classifier

open Classifiers

variable {C : Type u} [Category.{v} C] {One Ω Ω' : C} {tr : One ⟶ Ω}

/-- cat.classifiers.transport.proof, step 1. The square with `j` at the bottom is a pullback. Only
cancelling `j` is used. -/
theorem monicSquare (j : Ω ⟶ Ω') (hj : Mono j) : Pullback j (tr ≫ j) tr (𝟙 One) := by
  refine ⟨(Category.id_comp _).symm, fun T a b e => ?_⟩
  have cancelled : b ≫ tr = a :=
    hj.right_cancellation _ _ ((Category.assoc b tr j).trans e.symm)
  exact ⟨b, ⟨cancelled, Category.comp_id b⟩, fun x hx => (Category.comp_id x).symm.trans hx.2⟩

/-- Step 1 for an isomorphism, with the upper side named as in a classifying square. -/
theorem rightSquare (one : Terminal One) (j : Ω ≅ Ω') :
    Pullback j.hom (tr ≫ j.hom) tr (bang one One) := by
  rw [← bang_only one (𝟙 One)]
  exact monicSquare j.hom ⟨fun a b same => by
    have back := congrArg (· ≫ j.inv) same
    simpa only [Category.assoc, j.hom_inv_id, Category.comp_id] using back⟩

/-- cat.classifiers.transport.proof. -/
theorem transport (h : Classifier tr) (j : Ω ≅ Ω') :
    Pullback j.hom (tr ≫ j.hom) tr (𝟙 One) ∧
    ∃ k : Classifier (tr ≫ j.hom), ∀ {S X : C} (s : S ⟶ X) (hs : Mono s),
      k.char s hs = h.char s hs ≫ j.hom := by
  have right := rightSquare (tr := tr) h.one j
  -- Step 2. Paste the square of `χ_s` and the square of `j`.
  have exist {S X : C} (s : S ⟶ X) (hs : Mono s) :
      Pullback (h.char s hs ≫ j.hom) (tr ≫ j.hom) s (bang h.one S) := by
    have pasted := PastingAndSlices.paste right (h.square s hs)
    rwa [bang_comp] at pasted
  -- Step 3. Cut the square of `j` off the square of any other arrow `ψ`.
  have only {S X : C} (s : S ⟶ X) (hs : Mono s) (ψ : X ⟶ Ω')
      (p : Pullback ψ (tr ≫ j.hom) s (bang h.one S)) : ψ = h.char s hs ≫ j.hom := by
    have form : (ψ ≫ j.inv) ≫ j.hom = ψ := by rw [Category.assoc, j.inv_hom_id, Category.comp_id]
    have commutes : s ≫ ψ ≫ j.inv = bang h.one S ≫ tr := by
      calc
        s ≫ ψ ≫ j.inv = (s ≫ ψ) ≫ j.inv := (Category.assoc _ _ _).symm
        _ = (bang h.one S ≫ tr ≫ j.hom) ≫ j.inv := by rw [p.comm]
        _ = bang h.one S ≫ tr := by
          rw [Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id]
    have outer : Pullback ((ψ ≫ j.inv) ≫ j.hom) (tr ≫ j.hom) s (bang h.one S ≫ bang h.one One) := by
      rw [form, bang_comp]
      exact p
    have left : Pullback (ψ ≫ j.inv) tr s (bang h.one S) :=
      PastingAndSlices.cancelWeak right.comm right.unique commutes outer
    rw [← h.unique s hs left, form]
  have k : Classifier (tr ≫ j.hom) :=
    ⟨h.one, fun s hs => ⟨h.char s hs ≫ j.hom, exist s hs, only s hs⟩⟩
  refine ⟨?_, k, fun s hs => only s hs _ (k.square s hs)⟩
  rw [bang_only h.one (𝟙 One)]
  exact right

/-- The sentence after clause 2. `j` is the characteristic arrow of `⊤` for the new classifier. -/
theorem carriedTrue (j : Ω ≅ Ω') (k : Classifier (tr ≫ j.hom)) (mono : Mono tr) :
    k.char tr mono = j.hom := (k.unique tr mono (rightSquare k.one j)).symm

end Classifier

end Arche.Lessons.Category.SecondProofs
