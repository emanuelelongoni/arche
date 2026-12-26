import Arche.Lessons.Next.N6Middle.AdditionForced
import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.Tactic

/-!
The category of sets and relations: it has the products, sums, kernels and cokernels of an abelian
category and an addition of arrows, the union, but no negatives. The category is Mathlib's `RelCat`.
Composition is written in the order of the arrows: `R ≫ S` is `S ∘ R` in the prose.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.Relations

open CategoryTheory Limits AdditionForced

universe u

/-! ### Relations as arrows -/

section Words

variable {X Y Z : RelCat.{u}}

/-- `x` is related to `y` by `R`. -/
def At (R : X ⟶ Y) (x : X) (y : Y) : Prop := (x, y) ∈ R.rel

/-- The arrow given by a relation. -/
def of (r : X → Y → Prop) : X ⟶ Y := RelCat.Hom.ofRel {p | r p.1 p.2}

theorem at_of (r : X → Y → Prop) (x : X) (y : Y) : At (of r) x y ↔ r x y := Iff.rfl

theorem at_id (x y : X) : At (𝟙 X) x y ↔ x = y := Iff.rfl

theorem at_comp (R : X ⟶ Y) (S : Y ⟶ Z) (x : X) (z : Z) :
    At (R ≫ S) x z ↔ ∃ y, At R x y ∧ At S y z := Iff.rfl

theorem rel_ext {R S : X ⟶ Y} (h : ∀ x y, At R x y ↔ At S x y) : R = S :=
  RelCat.Hom.ext _ _ (Set.ext fun p => h p.1 p.2)

end Words

/-! ### Step 1: zero object, products and sums -/

/-- The empty set. -/
abbrev empty : RelCat.{u} := (PEmpty.{u + 1} : Type u)

theorem empty_isZero : IsZero empty.{u} where
  unique_to _ := ⟨⟨⟨of fun _ _ => False⟩, fun _ => rel_ext fun x _ => x.elim⟩⟩
  unique_from _ := ⟨⟨⟨of fun _ _ => False⟩, fun _ => rel_ext fun _ y => y.elim⟩⟩

/-- The arrows `0` are the empty relations. -/
instance zeros : HasZeroMorphisms RelCat.{u} where
  zero _ _ := ⟨of fun _ _ => False⟩
  comp_zero _ _ := rel_ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, fun h => h.elim⟩
  zero_comp _ _ _ _ := rel_ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩

theorem at_zero {X Y : RelCat.{u}} (x : X) (y : Y) : ¬ At (0 : X ⟶ Y) x y := fun h => h

/-- An arrow is `0` exactly if it relates nothing. -/
theorem eq_zero_iff {X Y : RelCat.{u}} (R : X ⟶ Y) : R = 0 ↔ ∀ x y, ¬ At R x y :=
  ⟨by rintro rfl; exact at_zero, fun h => rel_ext fun x y => iff_of_false (h x y) (at_zero x y)⟩

/-- The disjoint union. -/
abbrev union (A B : RelCat.{u}) : RelCat.{u} := (Sum (α := A) (β := B) : Type u)

section Union

variable (A B : RelCat.{u})

/-- The relation that sends each element of `A` in the union to itself. -/
def p₁ : union A B ⟶ A := of fun z a => z = Sum.inl a
def p₂ : union A B ⟶ B := of fun z b => z = Sum.inr b
/-- The inclusions. -/
def i₁ : A ⟶ union A B := of fun a z => z = Sum.inl a
def i₂ : B ⟶ union A B := of fun b z => z = Sum.inr b

variable {A B}

/-- The relation with the two parts `R` and `S`. -/
def pair {T : RelCat.{u}} (R : T ⟶ A) (S : T ⟶ B) : T ⟶ union A B :=
  of fun t z => Sum.elim (At R t) (At S t) z

def copair {T : RelCat.{u}} (R : A ⟶ T) (S : B ⟶ T) : union A B ⟶ T :=
  of fun z t => Sum.elim (fun a => At R a t) (fun b => At S b t) z

/-- The parts of a relation are its compositions with `p₁` and `p₂`. -/
theorem at_p₁ {T : RelCat.{u}} (R : T ⟶ union A B) (t : T) (a : A) :
    At (R ≫ p₁ A B) t a ↔ At R t (Sum.inl a) :=
  ⟨fun ⟨z, h, e⟩ => by obtain rfl : z = Sum.inl a := e; exact h, fun h => ⟨Sum.inl a, h, rfl⟩⟩

theorem at_p₂ {T : RelCat.{u}} (R : T ⟶ union A B) (t : T) (b : B) :
    At (R ≫ p₂ A B) t b ↔ At R t (Sum.inr b) :=
  ⟨fun ⟨z, h, e⟩ => by obtain rfl : z = Sum.inr b := e; exact h, fun h => ⟨Sum.inr b, h, rfl⟩⟩

theorem at_i₁ {T : RelCat.{u}} (R : union A B ⟶ T) (a : A) (t : T) :
    At (i₁ A B ≫ R) a t ↔ At R (Sum.inl a) t :=
  ⟨fun ⟨z, e, h⟩ => by obtain rfl : z = Sum.inl a := e; exact h, fun h => ⟨Sum.inl a, rfl, h⟩⟩

theorem at_i₂ {T : RelCat.{u}} (R : union A B ⟶ T) (b : B) (t : T) :
    At (i₂ A B ≫ R) b t ↔ At R (Sum.inr b) t :=
  ⟨fun ⟨z, e, h⟩ => by obtain rfl : z = Sum.inr b := e; exact h, fun h => ⟨Sum.inr b, rfl, h⟩⟩

theorem pair_p₁ {T : RelCat.{u}} (R : T ⟶ A) (S : T ⟶ B) : pair R S ≫ p₁ A B = R :=
  rel_ext fun t a => at_p₁ _ t a
theorem pair_p₂ {T : RelCat.{u}} (R : T ⟶ A) (S : T ⟶ B) : pair R S ≫ p₂ A B = S :=
  rel_ext fun t a => at_p₂ _ t a
theorem i₁_copair {T : RelCat.{u}} (R : A ⟶ T) (S : B ⟶ T) : i₁ A B ≫ copair R S = R :=
  rel_ext fun a t => at_i₁ _ a t
theorem i₂_copair {T : RelCat.{u}} (R : A ⟶ T) (S : B ⟶ T) : i₂ A B ≫ copair R S = S :=
  rel_ext fun a t => at_i₂ _ a t

variable (A B)

/-- The disjoint union is a product. -/
def product : IsLimit (BinaryFan.mk (p₁ A B) (p₂ A B)) :=
  BinaryFan.isLimitMk (fun s => pair s.fst s.snd) (fun s => pair_p₁ _ _) (fun s => pair_p₂ _ _)
    fun s m h₁ h₂ => rel_ext fun t z => by
      rcases z with a | b
      · rw [← at_p₁, h₁]; exact Iff.rfl
      · rw [← at_p₂, h₂]; exact Iff.rfl

/-- The disjoint union is a sum. -/
def sum : IsColimit (BinaryCofan.mk (i₁ A B) (i₂ A B)) :=
  BinaryCofan.isColimitMk (fun s => copair s.inl s.inr) (fun s => i₁_copair _ _)
    (fun s => i₂_copair _ _) fun s m h₁ h₂ => rel_ext fun z t => by
      rcases z with a | b
      · rw [← at_i₁, h₁]; exact Iff.rfl
      · rw [← at_i₂, h₂]; exact Iff.rfl

/-- The components `1, 0` and `0, 1` of the identity of the disjoint union. -/
theorem parts : i₁ A B ≫ p₁ A B = 𝟙 A ∧ i₁ A B ≫ p₂ A B = 0 ∧ i₂ A B ≫ p₁ A B = 0 ∧
    i₂ A B ≫ p₂ A B = 𝟙 B := by
  refine ⟨rel_ext fun a a' => ?_, rel_ext fun a b => ?_, rel_ext fun b a => ?_,
    rel_ext fun b b' => ?_⟩
  · rw [at_i₁]; exact Sum.inl_injective.eq_iff
  · rw [at_i₁]; exact iff_of_false Sum.inl_ne_inr (at_zero _ _)
  · rw [at_i₂]; exact iff_of_false Sum.inr_ne_inl (at_zero _ _)
  · rw [at_i₂]; exact Sum.inr_injective.eq_iff

end Union

instance : HasBinaryProducts RelCat.{u} :=
  have (A B : RelCat.{u}) : HasLimit (Limits.pair A B) := ⟨⟨⟨_, product A B⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

instance : HasBinaryCoproducts RelCat.{u} :=
  have (A B : RelCat.{u}) : HasColimit (Limits.pair A B) := ⟨⟨⟨_, sum A B⟩⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-- Hypothesis (i): the arrow `c` is an isomorphism, since on the disjoint union it is the
identity. -/
instance compare_iso (A B : RelCat.{u}) : IsIso (compare A B) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parts A B
  exact (compare_iff (sum A B) (product A B) (𝟙 _) (by rw [Category.id_comp, h₁])
    (by rw [Category.id_comp, h₂]) (by rw [Category.id_comp, h₃])
    (by rw [Category.id_comp, h₄])).2 inferInstance

/-! ### Step 2: the sum is the union -/

section Sums

variable {X Y : RelCat.{u}}

/-- Copy and collect. -/
theorem plus_eq_collect (R S : X ⟶ Y) : plus R S = pair R S ≫ copair (𝟙 Y) (𝟙 Y) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := parts Y Y
  exact plus_concrete (sum Y Y) h₁ h₂ h₃ h₄ _ (pair_p₁ R S) (pair_p₂ R S) _ (i₁_copair _ _)
    (i₂_copair _ _)

theorem at_plus (R S : X ⟶ Y) (x : X) (y : Y) : At (plus R S) x y ↔ At R x y ∨ At S x y := by
  rw [plus_eq_collect, at_comp]
  constructor
  · rintro ⟨y' | y', h, h'⟩
    · obtain rfl : y' = y := h'
      exact Or.inl h
    · obtain rfl : y' = y := h'
      exact Or.inr h
  · rintro (h | h)
    · exact ⟨Sum.inl y, h, rfl⟩
    · exact ⟨Sum.inr y, h, rfl⟩

theorem negative_iff (R : X ⟶ Y) : (∃ S, plus R S = 0) ↔ R = 0 := by
  constructor
  · rintro ⟨S, h⟩
    exact (eq_zero_iff R).2 fun x y hR => (eq_zero_iff _).1 h x y ((at_plus R S x y).2 (Or.inl hR))
  · rintro rfl
    exact ⟨0, plus_zero 0⟩

end Sums

/-! ### Step 3: kernels, cokernels and the shear -/

section Kernels

variable {X Y : RelCat.{u}} (R : X ⟶ Y)

/-- The set of all `x` that are related to no `y`. -/
abbrev ker : RelCat.{u} := ({x : X // ∀ y, ¬ At R x y} : Type u)

/-- The set of all `y` to which no `x` is related. -/
abbrev coker : RelCat.{u} := ({y : Y // ∀ x, ¬ At R x y} : Type u)

/-- The inclusion of the kernel. -/
def kerι : ker R ⟶ X := of fun k x => k.1 = x

/-- The relation from `Y` to the cokernel that sends each element of the cokernel to itself. -/
def cokerπ : Y ⟶ coker R := of fun y k => k.1 = y

theorem kerι_comp : kerι R ≫ R = 0 :=
  (eq_zero_iff _).2 fun k y ⟨x, hx, h⟩ => k.2 y (by obtain rfl : k.1 = x := hx; exact h)

theorem comp_cokerπ : R ≫ cokerπ R = 0 :=
  (eq_zero_iff _).2 fun x k ⟨y, h, hy⟩ => k.2 x (by obtain rfl : k.1 = y := hy; exact h)

variable {R}

theorem at_kerι {T : RelCat.{u}} (S : T ⟶ ker R) (t : T) (k : ker R) :
    At (S ≫ kerι R) t k.1 ↔ At S t k :=
  ⟨fun ⟨k', h, e⟩ => by obtain rfl : k' = k := Subtype.ext e; exact h, fun h => ⟨k, h, rfl⟩⟩

theorem at_cokerπ {T : RelCat.{u}} (S : coker R ⟶ T) (k : coker R) (t : T) :
    At (cokerπ R ≫ S) k.1 t ↔ At S k t :=
  ⟨fun ⟨k', e, h⟩ => by obtain rfl : k' = k := Subtype.ext e; exact h, fun h => ⟨k, rfl, h⟩⟩

/-- A relation `T` to `X` with `R ∘ T = ∅` has all its values in the kernel. -/
theorem values {T : RelCat.{u}} {S : T ⟶ X} (h : S ≫ R = 0) {t : T} {x : X} (hx : At S t x) (y : Y) :
    ¬ At R x y := fun hy => (eq_zero_iff _).1 h t y ⟨x, hx, hy⟩

theorem covalues {T : RelCat.{u}} {S : Y ⟶ T} (h : R ≫ S = 0) {t : T} {y : Y} (hy : At S y t) (x : X) :
    ¬ At R x y := fun hx => (eq_zero_iff _).1 h x t ⟨y, hx, hy⟩

variable (R)

def isKernel : IsLimit (KernelFork.ofι (kerι R) (kerι_comp R)) :=
  KernelFork.IsLimit.ofι _ _ (fun S _ => of fun t k => At S t k.1)
    (fun S h => rel_ext fun t x =>
      ⟨fun ⟨k, hk, e⟩ => by obtain rfl : k.1 = x := e; exact hk,
        fun hx => ⟨⟨x, values h hx⟩, hx, rfl⟩⟩)
    (fun S h m hm => rel_ext fun t k => by rw [← at_kerι, hm]; exact Iff.rfl)

def isCokernel : IsColimit (CokernelCofork.ofπ (cokerπ R) (comp_cokerπ R)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun S _ => of fun k t => At S k.1 t)
    (fun S h => rel_ext fun y t =>
      ⟨fun ⟨k, e, hk⟩ => by obtain rfl : k.1 = y := e; exact hk,
        fun hy => ⟨⟨y, covalues h hy⟩, rfl, hy⟩⟩)
    (fun S h m hm => rel_ext fun k t => by rw [← at_cokerπ, hm]; exact Iff.rfl)

end Kernels

/-- A set without elements is a zero object. -/
theorem isZero_of_isEmpty (X : RelCat.{u}) (h : ∀ _ : X, False) : IsZero X where
  unique_to _ := ⟨⟨⟨0⟩, fun _ => rel_ext fun x _ => (h x).elim⟩⟩
  unique_from _ := ⟨⟨⟨0⟩, fun _ => rel_ext fun _ y => (h y).elim⟩⟩

section Shear

variable (X : RelCat.{u})

/-- The relation `s`: `x` in the first copy goes to `x` in the first copy, and `x` in the second copy
goes to `x` in both copies. -/
def s : union X X ⟶ union X X :=
  of fun z w => Sum.elim (fun x => w = Sum.inl x) (fun x => w = Sum.inl x ∨ w = Sum.inr x) z

/-- `s` belongs to the matrix with rows `1, 1` and `0, 1`. -/
theorem s_matrix : i₁ X X ≫ s X ≫ p₁ X X = 𝟙 X ∧ i₂ X X ≫ s X ≫ p₁ X X = 𝟙 X ∧
    i₁ X X ≫ s X ≫ p₂ X X = 0 ∧ i₂ X X ≫ s X ≫ p₂ X X = 𝟙 X := by
  refine ⟨rel_ext fun x y => ?_, rel_ext fun x y => ?_, rel_ext fun x y => ?_,
    rel_ext fun x y => ?_⟩
  · rw [at_i₁, at_p₁, at_id]
    exact ⟨fun h => (Sum.inl.inj h).symm, fun h => congrArg Sum.inl h.symm⟩
  · rw [at_i₂, at_p₁, at_id]
    exact ⟨fun h => h.elim (fun e => (Sum.inl.inj e).symm) fun e => absurd e Sum.inl_ne_inr,
      fun h => Or.inl (congrArg Sum.inl h.symm)⟩
  · rw [at_i₁, at_p₂]; exact iff_of_false Sum.inr_ne_inl (at_zero _ _)
  · rw [at_i₂, at_p₂, at_id]
    exact ⟨fun h => h.elim (fun e => absurd e Sum.inr_ne_inl) fun e => (Sum.inr.inj e).symm,
      fun h => Or.inr (congrArg Sum.inr h.symm)⟩

/-- Only that relation has this matrix. -/
theorem s_unique (r : union X X ⟶ union X X) (h₁ : i₁ X X ≫ r ≫ p₁ X X = 𝟙 X)
    (h₂ : i₂ X X ≫ r ≫ p₁ X X = 𝟙 X) (h₃ : i₁ X X ≫ r ≫ p₂ X X = 0)
    (h₄ : i₂ X X ≫ r ≫ p₂ X X = 𝟙 X) : r = s X := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := s_matrix X
  refine rel_ext fun z w => ?_
  rcases z with x | x <;> rcases w with y | y
  · rw [← at_p₁, ← at_i₁, h₁, ← at_p₁, ← at_i₁, k₁]
  · rw [← at_p₂, ← at_i₁, h₃, ← at_p₂, ← at_i₁, k₃]
  · rw [← at_p₁, ← at_i₂, h₂, ← at_p₁, ← at_i₂, k₂]
  · rw [← at_p₂, ← at_i₂, h₄, ← at_p₂, ← at_i₂, k₄]

/-- Each element is related to something. -/
theorem ker_s : IsZero (ker (s X)) := isZero_of_isEmpty _ fun ⟨z, h⟩ => by
  rcases z with x | x
  · exact h (Sum.inl x) rfl
  · exact h (Sum.inr x) (Or.inr rfl)

/-- To each element something is related. -/
theorem coker_s : IsZero (coker (s X)) := isZero_of_isEmpty _ fun ⟨z, h⟩ => by
  rcases z with x | x
  · exact h (Sum.inl x) rfl
  · exact h (Sum.inr x) (Or.inr rfl)

theorem s_not_iso (x : X) : ¬ IsIso (s X) := by
  rintro ⟨t, -, h⟩
  -- `s ∘ t` relates `x₂` to `x₂`
  obtain ⟨u, hu, hs⟩ := (at_comp t (s X) (Sum.inr x) (Sum.inr x)).1 (by rw [h]; rfl)
  -- then `u = x₂`
  obtain rfl : u = Sum.inr x := by
    rcases u with y | y
    · exact absurd hs Sum.inr_ne_inl
    · exact hs.elim (fun e => absurd e Sum.inr_ne_inl) Eq.symm
  -- so `s ∘ t` relates `x₂` to `x₁`
  have : At (t ≫ s X) (Sum.inr x) (Sum.inl x) := ⟨_, hu, Or.inl rfl⟩
  rw [h] at this
  exact Sum.inr_ne_inl this

end Shear

/-- `x.cat.middle.relations.solution`, parts (a), (b) and (c), for the category of sets and
relations. `plus` is the sum `∇ ∘ c⁻¹ ∘ (R, S)` of `cat.middle.addition-forced`. -/
theorem relationsAdd :
    -- (a) the empty set is a zero object, the arrows `0` are the empty relations
    (IsZero empty.{u} ∧ ∀ {X Y : RelCat.{u}} (R : X ⟶ Y), R = 0 ↔ ∀ x y, ¬ At R x y) ∧
    -- the disjoint union is a product and a sum, `c` is the identity, (i) holds
    (∀ A B : RelCat.{u}, Nonempty (IsLimit (BinaryFan.mk (p₁ A B) (p₂ A B))) ∧
      Nonempty (IsColimit (BinaryCofan.mk (i₁ A B) (i₂ A B))) ∧
      (∀ c : union A B ⟶ union A B, i₁ A B ≫ c ≫ p₁ A B = 𝟙 A → i₁ A B ≫ c ≫ p₂ A B = 0 →
        i₂ A B ≫ c ≫ p₁ A B = 0 → i₂ A B ≫ c ≫ p₂ A B = 𝟙 B → c = 𝟙 _) ∧
      IsIso (compare A B)) ∧
    -- (b) the sum is the union, and only the empty relation has a negative
    (∀ {X Y : RelCat.{u}} (R S : X ⟶ Y), (∀ x y, At (plus R S) x y ↔ At R x y ∨ At S x y) ∧
      ((∃ N, plus R N = 0) ↔ R = 0)) ∧
    -- (c) kernels and cokernels
    (∀ {X Y : RelCat.{u}} (R : X ⟶ Y),
      Nonempty (IsLimit (KernelFork.ofι (kerι R) (kerι_comp R))) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ (cokerπ R) (comp_cokerπ R)))) ∧
    -- the relation of the matrix with rows `1, 1` and `0, 1`
    ∀ X : RelCat.{u}, (∀ r : union X X ⟶ union X X,
        (i₁ X X ≫ r ≫ p₁ X X = 𝟙 X ∧ i₂ X X ≫ r ≫ p₁ X X = 𝟙 X ∧
          i₁ X X ≫ r ≫ p₂ X X = 0 ∧ i₂ X X ≫ r ≫ p₂ X X = 𝟙 X) ↔ r = s X) ∧
      IsZero (ker (s X)) ∧ IsZero (coker (s X)) ∧ (Nonempty X → ¬ IsIso (s X)) := by
  refine ⟨⟨empty_isZero, eq_zero_iff⟩, fun A B => ⟨⟨product A B⟩, ⟨sum A B⟩, ?_, inferInstance⟩,
    fun R S => ⟨at_plus R S, negative_iff R⟩, fun R => ⟨⟨isKernel R⟩, ⟨isCokernel R⟩⟩,
    fun X => ⟨fun r => ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => s_unique X r h₁ h₂ h₃ h₄, ?_⟩, ker_s X, coker_s X,
      fun ⟨x⟩ => s_not_iso X x⟩⟩
  · intro c h₁ h₂ h₃ h₄
    obtain ⟨k₁, k₂, k₃, k₄⟩ := parts A B
    refine rel_ext fun z w => ?_
    rcases z with x | x <;> rcases w with y | y
    · rw [← at_p₁, ← at_i₁, h₁, ← k₁, at_i₁]; exact Iff.rfl
    · rw [← at_p₂, ← at_i₁, h₂, ← k₂, at_i₁]; exact Iff.rfl
    · rw [← at_p₁, ← at_i₂, h₃, ← k₃, at_i₂]; exact Iff.rfl
    · rw [← at_p₂, ← at_i₂, h₄, ← k₄, at_i₂]; exact Iff.rfl
  · rintro rfl
    exact s_matrix X

end Arche.Lessons.Next.N6Middle.Relations
