import Arche.Lessons.Adjunctions.Equivalence

/-!
The homotopy category of a model category. The axioms are Mathlib's class `ModelCategory`, which has the
axioms 1 to 5 of cat.model.category. Cylinders, path objects and homotopies are defined here, and
Mathlib's homotopies, its bifibrant objects, its fundamental lemma and its theorem of Whitehead are not
used. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.HomotopyCategory

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe v u

/-! ### Step 1. The argument of retracts -/

section Retract

variable {M : Type u} [Category.{v} M] {L R : MorphismProperty M}

/-- An arrow with a lift against all of `R` is a retract of an arrow of `L`. -/
theorem left_class [L.HasFactorization R] [L.IsStableUnderRetracts] {A B : M} (j : A ⟶ B)
    (h : ∀ {X Y : M} (p : X ⟶ Y), R p → HasLiftingProperty j p) : L j := by
  let d := MorphismProperty.factorizationData L R j
  have := h d.p d.hp
  have sq : CommSq d.i j d.p (𝟙 B) := ⟨by rw [d.fac, Category.comp_id]⟩
  let r : RetractArrow j d.i :=
    { i := Arrow.homMk (𝟙 A) sq.lift (by simp)
      r := Arrow.homMk (𝟙 A) d.p (by simp)
      retract := by ext <;> simp }
  exact MorphismProperty.of_retract r d.hi

theorem right_class [L.HasFactorization R] [R.IsStableUnderRetracts] {X Y : M} (p : X ⟶ Y)
    (h : ∀ {A B : M} (j : A ⟶ B), L j → HasLiftingProperty j p) : R p := by
  let d := MorphismProperty.factorizationData L R p
  have := h d.i d.hi
  have sq : CommSq (𝟙 X) d.i p d.p := ⟨by rw [d.fac, Category.id_comp]⟩
  let r : RetractArrow p d.p :=
    { i := Arrow.homMk d.i (𝟙 Y) (by simp)
      r := Arrow.homMk sq.lift (𝟙 Y) (by simp)
      retract := by ext <;> simp }
  exact MorphismProperty.of_retract r d.hp

/-- So `L` is preserved by pushouts. -/
theorem push [L.HasFactorization R] [L.IsStableUnderRetracts]
    (lift : ∀ {A B X Y : M} (j : A ⟶ B) (p : X ⟶ Y), L j → R p → HasLiftingProperty j p)
    {A B A' B' : M} {f : A ⟶ A'} {j : A ⟶ B} {j' : A' ⟶ B'} {g : B ⟶ B'} (sq : IsPushout f j j' g)
    (hj : L j) : L j' := by
  refine left_class (R := R) j' fun p hp => ⟨fun {a b} e => ?_⟩
  have := lift j p hj hp
  have w : CommSq (f ≫ a) j p (g ≫ b) := ⟨by rw [Category.assoc, e.w, ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨{ l := sq.desc a w.lift w.fac_left.symm
            fac_left := sq.inl_desc _ _ _
            fac_right := sq.hom_ext (by rw [← Category.assoc, sq.inl_desc, e.w])
              (by rw [← Category.assoc, sq.inr_desc, w.fac_right]) }⟩⟩

theorem pull [L.HasFactorization R] [R.IsStableUnderRetracts]
    (lift : ∀ {A B X Y : M} (j : A ⟶ B) (p : X ⟶ Y), L j → R p → HasLiftingProperty j p)
    {X Y X' Y' : M} {g : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {f : Y' ⟶ Y} (sq : IsPullback g p' p f)
    (hp : R p) : R p' := by
  refine right_class (L := L) p' fun j hj => ⟨fun {a b} e => ?_⟩
  have := lift j p hj hp
  have w : CommSq (a ≫ g) j p (b ≫ f) := ⟨by rw [Category.assoc, sq.w, ← Category.assoc, e.w, Category.assoc]⟩
  exact ⟨⟨{ l := sq.lift w.lift b w.fac_right
            fac_left := sq.hom_ext (by rw [Category.assoc, sq.lift_fst, w.fac_left])
              (by rw [Category.assoc, sq.lift_snd, e.w])
            fac_right := sq.lift_snd _ _ _ }⟩⟩

end Retract

variable {M : Type u} [Category.{v} M] [ModelCategory M]

theorem push_cof {A B A' B' : M} {f : A ⟶ A'} {j : A ⟶ B} {j' : A' ⟶ B'} {g : B ⟶ B'}
    (sq : IsPushout f j j' g) (hj : Cofibration j) : Cofibration j' :=
  ⟨push (L := cofibrations M) (R := trivialFibrations M) (fun j p hj hp => by
    have : Cofibration j := ⟨hj⟩
    have := ((mem_trivialFibrations_iff p).mp hp).1
    have := ((mem_trivialFibrations_iff p).mp hp).2
    infer_instance) sq hj.mem⟩

theorem push_trivial {A B A' B' : M} {f : A ⟶ A'} {j : A ⟶ B} {j' : A' ⟶ B'} {g : B ⟶ B'}
    (sq : IsPushout f j j' g) (hj : Cofibration j) (hw : WeakEquivalence j) :
    Cofibration j' ∧ WeakEquivalence j' := by
  have : (trivialCofibrations M).IsStableUnderRetracts := by
    unfold trivialCofibrations; infer_instance
  exact (mem_trivialCofibrations_iff j').mp
    (push (L := trivialCofibrations M) (R := fibrations M) (fun j p hj hp => by
      have : Fibration p := ⟨hp⟩
      have := ((mem_trivialCofibrations_iff j).mp hj).1
      have := ((mem_trivialCofibrations_iff j).mp hj).2
      infer_instance) sq ((mem_trivialCofibrations_iff j).mpr ⟨hj, hw⟩))

theorem pull_fib {X Y X' Y' : M} {g : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {f : Y' ⟶ Y}
    (sq : IsPullback g p' p f) (hp : Fibration p) : Fibration p' :=
  ⟨pull (L := trivialCofibrations M) (R := fibrations M) (fun j p hj hp => by
    have : Fibration p := ⟨hp⟩
    have := ((mem_trivialCofibrations_iff j).mp hj).1
    have := ((mem_trivialCofibrations_iff j).mp hj).2
    infer_instance) sq hp.mem⟩

/-! ### Cylinders, path objects, homotopies -/

/-- A cylinder of `A`. -/
structure Cyl (A : M) where
  obj : M
  i₀ : A ⟶ obj
  i₁ : A ⟶ obj
  c : obj ⟶ A
  h₀ : i₀ ≫ c = 𝟙 A
  h₁ : i₁ ≫ c = 𝟙 A
  cof : Cofibration (coprod.desc i₀ i₁)
  we : WeakEquivalence c

/-- A path object of `X`. -/
structure Pth (X : M) where
  obj : M
  s : X ⟶ obj
  p₀ : obj ⟶ X
  p₁ : obj ⟶ X
  h₀ : s ≫ p₀ = 𝟙 X
  h₁ : s ≫ p₁ = 𝟙 X
  fib : Fibration (prod.lift p₀ p₁)
  we : WeakEquivalence s

variable {A A' X X' Y Z : M}

/-- A left homotopy on a given cylinder. -/
def LeftOn (I : Cyl A) (f g : A ⟶ X) : Prop := ∃ H : I.obj ⟶ X, I.i₀ ≫ H = f ∧ I.i₁ ≫ H = g

def LeftHom (f g : A ⟶ X) : Prop := ∃ I : Cyl A, LeftOn I f g

/-- A right homotopy on a given path object. -/
def RightOn (P : Pth X) (f g : A ⟶ X) : Prop := ∃ K : A ⟶ P.obj, K ≫ P.p₀ = f ∧ K ≫ P.p₁ = g

def RightHom (f g : A ⟶ X) : Prop := ∃ P : Pth X, RightOn P f g

/-- Axiom 5 gives a cylinder and a path object. -/
theorem exists_cyl (A : M) : Nonempty (Cyl A) := by
  let d := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M) (coprod.desc (𝟙 A) (𝟙 A))
  have e : coprod.desc (coprod.inl ≫ d.i) (coprod.inr ≫ d.i) = d.i := by ext <;> simp
  exact ⟨⟨d.Z, coprod.inl ≫ d.i, coprod.inr ≫ d.i, d.p, by simp, by simp, by rw [e]; infer_instance,
    inferInstance⟩⟩

theorem exists_pth (X : M) : Nonempty (Pth X) := by
  let d := MorphismProperty.factorizationData (trivialCofibrations M) (fibrations M) (prod.lift (𝟙 X) (𝟙 X))
  have e : prod.lift (d.p ≫ prod.fst) (d.p ≫ prod.snd) = d.p := by ext <;> simp
  exact ⟨⟨d.Z, d.i, d.p ≫ prod.fst, d.p ≫ prod.snd, by simp, by simp, by rw [e]; infer_instance,
    inferInstance⟩⟩

/-- The ends exchanged. -/
def Cyl.swap (I : Cyl A) : Cyl A where
  obj := I.obj
  i₀ := I.i₁
  i₁ := I.i₀
  c := I.c
  h₀ := I.h₁
  h₁ := I.h₀
  cof := by
    have := I.cof
    have e : coprod.desc I.i₁ I.i₀ = (coprod.braiding A A).hom ≫ coprod.desc I.i₀ I.i₁ := by ext <;> simp
    rw [e]
    infer_instance
  we := I.we

/-- Step 1. The ends of a cylinder of a cofibrant object are trivial cofibrations. -/
theorem Cyl.end₀ (I : Cyl A) [hA : IsCofibrant A] : Cofibration I.i₀ ∧ WeakEquivalence I.i₀ := by
  have := I.cof
  have := I.we
  -- `A → A ⊔ A` is a pushout of `∅ → A`.
  have sq : IsPushout (initial.to A) (initial.to A) (coprod.inl : A ⟶ A ⨿ A) coprod.inr :=
    IsPushout.of_hasBinaryCoproduct' A A
  have one : Cofibration (coprod.inl : A ⟶ A ⨿ A) := push_cof sq ((isCofibrant_iff A).mp hA)
  have e : I.i₀ = coprod.inl ≫ coprod.desc I.i₀ I.i₁ := by simp
  refine ⟨by rw [e]; infer_instance, ?_⟩
  have : WeakEquivalence (𝟙 A) := inferInstance
  exact weakEquivalence_of_postcomp_of_fac I.h₀

theorem Cyl.end₁ (I : Cyl A) [IsCofibrant A] : Cofibration I.i₁ ∧ WeakEquivalence I.i₁ := I.swap.end₀

/-- Step 1. The ends of a path object of a fibrant object are trivial fibrations. -/
theorem Pth.end₁ (P : Pth X) [hX : IsFibrant X] : Fibration P.p₁ ∧ WeakEquivalence P.p₁ := by
  have := P.fib
  have := P.we
  have sq : IsPullback (prod.fst : X ⨯ X ⟶ X) prod.snd (terminal.from X) (terminal.from X) :=
    IsPullback.of_hasBinaryProduct' X X
  have one : Fibration (prod.snd : X ⨯ X ⟶ X) := pull_fib sq ((isFibrant_iff X).mp hX)
  have e : P.p₁ = prod.lift P.p₀ P.p₁ ≫ prod.snd := by simp
  refine ⟨by rw [e]; infer_instance, ?_⟩
  have : WeakEquivalence (𝟙 X) := inferInstance
  exact weakEquivalence_of_precomp_of_fac P.h₁

theorem ends {W : M} {i₀ i₁ : A ⟶ Z} {a b : A ⟶ W} {l : Z ⟶ W}
    (h : coprod.desc i₀ i₁ ≫ l = coprod.desc a b) : i₀ ≫ l = a ∧ i₁ ≫ l = b := by
  constructor
  · simpa only [coprod.inl_desc_assoc, coprod.inl_desc] using congrArg (coprod.inl ≫ ·) h
  · simpa only [coprod.inr_desc_assoc, coprod.inr_desc] using congrArg (coprod.inr ≫ ·) h

/-! ### Step 2 -/

/-- Step 2. A left homotopy gives a right homotopy on any path object. -/
theorem left_to_right [IsCofibrant A] {f g : A ⟶ X} (h : LeftHom f g) (P : Pth X) : RightOn P f g := by
  obtain ⟨I, H, hf, hg⟩ := h
  obtain ⟨_, _⟩ := I.end₀
  have := P.fib
  have sq : CommSq (f ≫ P.s) I.i₀ (prod.lift P.p₀ P.p₁) (prod.lift (I.c ≫ f) H) := ⟨by
    ext
    · simp only [Category.assoc, prod.lift_fst, P.h₀, Category.comp_id]
      rw [← Category.assoc, I.h₀, Category.id_comp]
    · simp only [Category.assoc, prod.lift_snd, P.h₁, Category.comp_id, hf]⟩
  have k₀ : sq.lift ≫ P.p₀ = I.c ≫ f := by simpa using congrArg (· ≫ prod.fst) sq.fac_right
  have k₁ : sq.lift ≫ P.p₁ = H := by simpa using congrArg (· ≫ prod.snd) sq.fac_right
  exact ⟨I.i₁ ≫ sq.lift, by rw [Category.assoc, k₀, ← Category.assoc, I.h₁, Category.id_comp],
    by rw [Category.assoc, k₁, hg]⟩

/-- Step 2, the dual. A right homotopy gives a left homotopy on any cylinder. -/
theorem right_to_left [IsFibrant X] {f g : A ⟶ X} (h : RightHom f g) (I : Cyl A) : LeftOn I f g := by
  obtain ⟨P, K, hf, hg⟩ := h
  obtain ⟨_, _⟩ := P.end₁
  have := I.cof
  have sq : CommSq (coprod.desc K (g ≫ P.s)) (coprod.desc I.i₀ I.i₁) P.p₁ (I.c ≫ g) := ⟨by
    ext
    · simp only [coprod.inl_desc_assoc, hg]
      rw [← Category.assoc, I.h₀, Category.id_comp]
    · simp only [coprod.inr_desc_assoc, Category.assoc, P.h₁, Category.comp_id]
      rw [← Category.assoc, I.h₁, Category.id_comp]⟩
  obtain ⟨k₀, k₁⟩ := ends sq.fac_left
  exact ⟨sq.lift ≫ P.p₀, by rw [← Category.assoc, k₀, hf],
    by rw [← Category.assoc, k₁, Category.assoc, P.h₀, Category.comp_id]⟩

theorem left_iff_right [IsCofibrant A] [IsFibrant X] (f g : A ⟶ X) : LeftHom f g ↔ RightHom f g :=
  ⟨fun h => (exists_pth X).elim fun P => ⟨P, left_to_right h P⟩,
    fun h => (exists_cyl A).elim fun I => ⟨I, right_to_left h I⟩⟩

theorem refl (f : A ⟶ X) : LeftHom f f := (exists_cyl A).elim fun I => ⟨I, I.c ≫ f, by
  rw [← Category.assoc, I.h₀, Category.id_comp], by rw [← Category.assoc, I.h₁, Category.id_comp]⟩

theorem symm {f g : A ⟶ X} (h : LeftHom f g) : LeftHom g f := by
  obtain ⟨I, H, hf, hg⟩ := h
  exact ⟨I.swap, H, hg, hf⟩

/-- Step 2. Two cylinders are glued to a cylinder. -/
theorem trans [IsCofibrant A] {f g k : A ⟶ X} (h : LeftHom f g) (h' : LeftHom g k) : LeftHom f k := by
  obtain ⟨I, H, hf, hg⟩ := h
  obtain ⟨I', H', hg', hk⟩ := h'
  have := I.we
  -- The pushout `C`, and the arrow `C → A`.
  let sq := IsPushout.of_hasPushout I.i₁ I'.i₀
  obtain ⟨_, _⟩ := push_trivial sq I'.end₀.1 I'.end₀.2
  let c : pushout I.i₁ I'.i₀ ⟶ A := sq.desc I.c I'.c (by rw [I.h₁, I'.h₀])
  have hc : WeakEquivalence c := weakEquivalence_of_precomp_of_fac (sq.inl_desc I.c I'.c _)
  -- `C'`.
  let e : A ⨿ A ⟶ pushout I.i₁ I'.i₀ :=
    coprod.desc (I.i₀ ≫ pushout.inl _ _) (I'.i₁ ≫ pushout.inr _ _)
  let d := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M) e
  have hd : coprod.desc (coprod.inl ≫ d.i) (coprod.inr ≫ d.i) = d.i := by ext <;> simp
  have e₀ : (coprod.inl ≫ d.i) ≫ d.p = I.i₀ ≫ pushout.inl _ _ := by simp [e]
  have e₁ : (coprod.inr ≫ d.i) ≫ d.p = I'.i₁ ≫ pushout.inr _ _ := by simp [e]
  let J : Cyl A :=
    { obj := d.Z
      i₀ := coprod.inl ≫ d.i
      i₁ := coprod.inr ≫ d.i
      c := d.p ≫ c
      h₀ := by rw [← Category.assoc, e₀, Category.assoc, sq.inl_desc, I.h₀]
      h₁ := by rw [← Category.assoc, e₁, Category.assoc, sq.inr_desc, I'.h₁]
      cof := by rw [hd]; infer_instance
      we := inferInstance }
  refine ⟨J, d.p ≫ sq.desc H H' (by rw [hg, hg']), ?_, ?_⟩
  · change (coprod.inl ≫ d.i) ≫ _ = f
    rw [← Category.assoc, e₀, Category.assoc, sq.inl_desc, hf]
  · change (coprod.inr ≫ d.i) ≫ _ = k
    rw [← Category.assoc, e₁, Category.assoc, sq.inr_desc, hk]

theorem after {f g : A ⟶ X} (h : LeftHom f g) (w : X ⟶ X') : LeftHom (f ≫ w) (g ≫ w) := by
  obtain ⟨I, H, rfl, rfl⟩ := h
  exact ⟨I, H ≫ w, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm⟩

theorem before {f g : A ⟶ X} (h : RightHom f g) (w : A' ⟶ A) : RightHom (w ≫ f) (w ≫ g) := by
  obtain ⟨P, K, rfl, rfl⟩ := h
  exact ⟨P, w ≫ K, Category.assoc _ _ _, Category.assoc _ _ _⟩

theorem before' [IsCofibrant A] [IsCofibrant A'] [IsFibrant X] {f g : A ⟶ X} (h : LeftHom f g) (w : A' ⟶ A) :
    LeftHom (w ≫ f) (w ≫ g) :=
  (left_iff_right _ _).mpr (before ((left_iff_right _ _).mp h) w)

/-! ### Step 3 -/

/-- `g` is an inverse of `f` up to homotopy. -/
def Inv (f : X ⟶ Y) (g : Y ⟶ X) : Prop := LeftHom (f ≫ g) (𝟙 X) ∧ LeftHom (g ≫ f) (𝟙 Y)

theorem inverse_cof [IsCofibrant X] [IsFibrant X] [IsCofibrant Z] [IsFibrant Z] (i : X ⟶ Z) [Cofibration i]
    [WeakEquivalence i] : ∃ r : Z ⟶ X, i ≫ r = 𝟙 X ∧ Inv i r := by
  have : Fibration (terminal.from X) := (isFibrant_iff X).mp inferInstance
  have sq : CommSq (𝟙 X) i (terminal.from X) (terminal.from Z) := ⟨Subsingleton.elim _ _⟩
  have hr : i ≫ sq.lift = 𝟙 X := sq.fac_left
  obtain ⟨P⟩ := exists_pth Z
  have := P.fib
  have sq' : CommSq (i ≫ P.s) i (prod.lift P.p₀ P.p₁) (prod.lift (sq.lift ≫ i) (𝟙 Z)) := ⟨by
    ext
    · simp only [Category.assoc, prod.lift_fst, P.h₀, Category.comp_id]
      rw [← Category.assoc, hr, Category.id_comp]
    · simp only [Category.assoc, prod.lift_snd, P.h₁]⟩
  refine ⟨sq.lift, hr, by rw [hr]; exact refl _, (left_iff_right _ _).mpr ⟨P, sq'.lift, ?_, ?_⟩⟩
  · simpa using congrArg (· ≫ prod.fst) sq'.fac_right
  · simpa using congrArg (· ≫ prod.snd) sq'.fac_right

theorem inverse_fib [IsCofibrant Y] (p : Z ⟶ Y) [Fibration p] [WeakEquivalence p] :
    ∃ r : Y ⟶ Z, r ≫ p = 𝟙 Y ∧ Inv p r := by
  have : Cofibration (initial.to Y) := (isCofibrant_iff Y).mp inferInstance
  have sq : CommSq (initial.to Z) (initial.to Y) p (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  have hr : sq.lift ≫ p = 𝟙 Y := sq.fac_right
  obtain ⟨I⟩ := exists_cyl Z
  have := I.cof
  have sq' : CommSq (coprod.desc (p ≫ sq.lift) (𝟙 Z)) (coprod.desc I.i₀ I.i₁) p (I.c ≫ p) := ⟨by
    ext
    · simp only [coprod.inl_desc_assoc, Category.assoc, hr, Category.comp_id]
      rw [← Category.assoc, I.h₀, Category.id_comp]
    · simp only [coprod.inr_desc_assoc, Category.id_comp]
      rw [← Category.assoc, I.h₁, Category.id_comp]⟩
  refine ⟨sq.lift, hr, ⟨I, sq'.lift, ends sq'.fac_left⟩, by rw [hr]; exact refl _⟩

/-- The factorisation `f = pi` through a cofibrant and fibrant object. -/
theorem through [IsCofibrant X] [IsFibrant Y] (f : X ⟶ Y) : ∃ (Z : M) (i : X ⟶ Z) (p : Z ⟶ Y),
    i ≫ p = f ∧ Cofibration i ∧ WeakEquivalence i ∧ Fibration p ∧ IsCofibrant Z ∧ IsFibrant Z := by
  let d := MorphismProperty.factorizationData (trivialCofibrations M) (fibrations M) f
  exact ⟨d.Z, d.i, d.p, d.fac, inferInstance, inferInstance, inferInstance, isCofibrant_of_cofibration d.i,
    isFibrant_of_fibration d.p⟩

theorem inverse [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y] (f : X ⟶ Y)
    [hf : WeakEquivalence f] : ∃ g : Y ⟶ X, Inv f g := by
  obtain ⟨Z, i, p, rfl, _, _, _, _, _⟩ := through f
  have : WeakEquivalence p := weakEquivalence_of_precomp i p
  obtain ⟨r, _, a, b⟩ := inverse_cof i
  obtain ⟨q, _, c, d⟩ := inverse_fib p
  refine ⟨q ≫ r, ?_, ?_⟩
  · have := after (before' c i) r
    refine trans ?_ a
    simpa using this
  · have := after (before' b q) p
    refine trans ?_ d
    simpa using this

/-! ### Step 4 -/

theorem weak_of_inverse [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Inv f g) : WeakEquivalence f := by
  obtain ⟨Z, i, p, rfl, _, _, _, _, _⟩ := through f
  suffices WeakEquivalence p by infer_instance
  obtain ⟨gf, I, H, h₀, h₁⟩ := h
  obtain ⟨_, _⟩ := I.end₀
  have sq : CommSq (g ≫ i) I.i₀ p H := ⟨by rw [h₀, Category.assoc]⟩
  let q := I.i₁ ≫ sq.lift
  have hq : q ≫ p = 𝟙 Y := by rw [Category.assoc, sq.fac_right, h₁]
  have qg : LeftHom q (g ≫ i) := symm ⟨I, sq.lift, sq.fac_left, rfl⟩
  obtain ⟨r, _, _, ri⟩ := inverse_cof i
  -- `p ∼ fr`.
  have one : LeftHom p (r ≫ i ≫ p) := by simpa using symm (after ri p)
  -- `qp ∼ (ig)(fr) ∼ ir ∼ 1`.
  have two : LeftHom (p ≫ q) (𝟙 Z) := by
    refine trans (before' qg p) (trans (after one (g ≫ i)) (trans ?_ ri))
    simpa using after (before' gf r) i
  obtain ⟨J, H', k₀, k₁⟩ := symm two
  obtain ⟨_, _⟩ := J.end₀
  obtain ⟨_, _⟩ := J.end₁
  have : WeakEquivalence (𝟙 Z) := inferInstance
  have hH : WeakEquivalence H' := weakEquivalence_of_precomp_of_fac k₀
  have hqp : WeakEquivalence (p ≫ q) := by rw [← k₁]; infer_instance
  -- `p` is a retract of `qp`.
  let ρ : RetractArrow p (p ≫ q) :=
    { i := Arrow.homMk (𝟙 Z) q (by simp)
      r := Arrow.homMk (𝟙 Z) p (by simp [hq])
      retract := by ext <;> simp [hq] }
  exact ⟨MorphismProperty.of_retract ρ hqp.mem⟩

/-! ### Step 5 -/

/-- The objects that are cofibrant and fibrant. -/
abbrev good (M : Type u) [Category.{v} M] [ModelCategory M] : ObjectProperty M := fun X =>
  IsCofibrant X ∧ IsFibrant X

instance (X : (good M).FullSubcategory) : IsCofibrant X.obj := X.property.1
instance (X : (good M).FullSubcategory) : IsFibrant X.obj := X.property.2

/-- Homotopy in `M_cf`. -/
def rel (M : Type u) [Category.{v} M] [ModelCategory M] : HomRel (good M).FullSubcategory :=
  fun _ _ f g => LeftHom f.hom g.hom

instance : Congruence (rel M) where
  equivalence := ⟨fun _ => refl _, symm, trans⟩
  comp_left w _ _ h := before' h w.hom
  comp_right w h := after h w.hom

/-- `M_cf / ∼`. -/
abbrev Classes (M : Type u) [Category.{v} M] [ModelCategory M] := CategoryTheory.Quotient (rel M)

/-- `Ho(M)`, in which the weak equivalences are made invertible. -/
abbrev Ho (M : Type u) [Category.{v} M] [ModelCategory M] := (weakEquivalences M).Localization

noncomputable abbrev toHo (M : Type u) [Category.{v} M] [ModelCategory M] : M ⥤ Ho M := (weakEquivalences M).Q

theorem toHo_iso (f : X ⟶ Y) [hf : WeakEquivalence f] : IsIso ((toHo M).map f) :=
  (weakEquivalences M).Q_inverts f hf.mem

/-- Homotopic arrows become equal in `Ho(M)`. -/
theorem same {f g : A ⟶ X} (h : LeftHom f g) : (toHo M).map f = (toHo M).map g := by
  obtain ⟨I, H, rfl, rfl⟩ := h
  have := I.we
  have := toHo_iso I.c
  have e : (toHo M).map I.i₀ = (toHo M).map I.i₁ := by
    rw [← cancel_mono ((toHo M).map I.c), ← Functor.map_comp, ← Functor.map_comp, I.h₀, I.h₁]
  rw [Functor.map_comp, Functor.map_comp, e]

/-- The functor in (c). -/
noncomputable def J (M : Type u) [Category.{v} M] [ModelCategory M] : Classes M ⥤ Ho M :=
  CategoryTheory.Quotient.lift (rel M) ((good M).ι ⋙ toHo M) fun _ _ _ _ h => same h

/-- The objects `QX` and `RQX` with the arrows `X ← QX → RQX`. -/
structure Good (X : M) where
  Q : M
  R : M
  q : Q ⟶ X
  j : Q ⟶ R
  cofQ : IsCofibrant Q
  cofR : IsCofibrant R
  fibR : IsFibrant R
  fibq : Fibration q
  weq : WeakEquivalence q
  cofj : Cofibration j
  wej : WeakEquivalence j

attribute [instance] Good.cofQ Good.cofR Good.fibR Good.fibq Good.weq Good.cofj Good.wej

theorem exists_good (X : M) : Nonempty (Good X) := by
  let d := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M) (initial.to X)
  have hQ : IsCofibrant d.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to d.Z) d.i]; infer_instance
  let e := MorphismProperty.factorizationData (trivialCofibrations M) (fibrations M) (terminal.from d.Z)
  have hR : IsFibrant e.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from e.Z) e.p]; infer_instance
  exact ⟨⟨d.Z, e.Z, d.p, e.i, hQ, isCofibrant_of_cofibration e.i, hR, inferInstance, inferInstance,
    inferInstance, inferInstance⟩⟩

noncomputable def pick (X : M) : Good X := (exists_good X).some

/-- `f̄ : RQX → RQY` extends a lift `f̃ : QX → QY` of `f`. -/
def Lifts (a : Good X) (b : Good Y) (f : X ⟶ Y) (k : a.R ⟶ b.R) : Prop :=
  ∃ l : a.Q ⟶ b.Q, l ≫ b.q = a.q ≫ f ∧ a.j ≫ k = l ≫ b.j

theorem exists_lifts (a : Good X) (b : Good Y) (f : X ⟶ Y) : ∃ k, Lifts a b f k := by
  have : Cofibration (initial.to a.Q) := (isCofibrant_iff _).mp a.cofQ
  have sq : CommSq (initial.to b.Q) (initial.to a.Q) b.q (a.q ≫ f) := ⟨Subsingleton.elim _ _⟩
  have : Fibration (terminal.from b.R) := (isFibrant_iff _).mp b.fibR
  have sq' : CommSq (sq.lift ≫ b.j) a.j (terminal.from b.R) (terminal.from a.R) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq'.lift, sq.lift, sq.fac_right, sq'.fac_left⟩

/-- The class of `f̄` depends only on `f`. -/
theorem lifts_unique {a : Good X} {b : Good Y} {f : X ⟶ Y} {k k' : a.R ⟶ b.R} (h : Lifts a b f k)
    (h' : Lifts a b f k') : LeftHom k k' := by
  obtain ⟨l, hl, hk⟩ := h
  obtain ⟨l', hl', hk'⟩ := h'
  -- The two lifts `l`, `l'` of one arrow are left homotopic.
  obtain ⟨I⟩ := exists_cyl a.Q
  have := I.cof
  have sq : CommSq (coprod.desc l l') (coprod.desc I.i₀ I.i₁) b.q (I.c ≫ a.q ≫ f) := ⟨by
    ext
    · simp only [coprod.inl_desc_assoc, hl]
      rw [← Category.assoc I.i₀, I.h₀, Category.id_comp]
    · simp only [coprod.inr_desc_assoc, hl']
      rw [← Category.assoc I.i₁, I.h₁, Category.id_comp]⟩
  have hom : LeftHom l l' := ⟨I, sq.lift, ends sq.fac_left⟩
  -- So the compositions are right homotopic, and the homotopy is extended to `RQX`.
  obtain ⟨P, K, h₀, h₁⟩ := (left_iff_right _ _).mp (after hom b.j)
  have := P.fib
  have sq' : CommSq K a.j (prod.lift P.p₀ P.p₁) (prod.lift k k') := ⟨by
    ext
    · simp only [Category.assoc, prod.lift_fst, h₀, hk]
    · simp only [Category.assoc, prod.lift_snd, h₁, hk']⟩
  exact (left_iff_right _ _).mpr ⟨P, sq'.lift, by simpa using congrArg (· ≫ prod.fst) sq'.fac_right,
    by simpa using congrArg (· ≫ prod.snd) sq'.fac_right⟩

/-- A cofibrant and fibrant object, as an object of `M_cf / ∼`. -/
def ob (X : M) [hX : IsCofibrant X] [hX' : IsFibrant X] : Classes M :=
  (CategoryTheory.Quotient.functor (rel M)).obj ⟨X, hX, hX'⟩

section Class

variable [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y] [IsCofibrant Z] [IsFibrant Z]

/-- The class of an arrow. -/
def cl (f : X ⟶ Y) : ob X ⟶ ob Y := (CategoryTheory.Quotient.functor (rel M)).map (ObjectProperty.homMk f)

theorem cl_eq {f g : X ⟶ Y} (h : LeftHom f g) : cl f = cl g := CategoryTheory.Quotient.sound (rel M) h

theorem cl_comp (f : X ⟶ Y) (g : Y ⟶ Z) : cl (f ≫ g) = cl f ≫ cl g :=
  (CategoryTheory.Quotient.functor (rel M)).map_comp (X := ⟨X, ‹_›, ‹_›⟩) (Y := ⟨Y, ‹_›, ‹_›⟩)
    (Z := ⟨Z, ‹_›, ‹_›⟩) (ObjectProperty.homMk f) (ObjectProperty.homMk g)

theorem cl_id (X : M) [IsCofibrant X] [IsFibrant X] : cl (𝟙 X) = 𝟙 (ob X) :=
  (CategoryTheory.Quotient.functor (rel M)).map_id _

theorem cl_iso (f : X ⟶ Y) [WeakEquivalence f] : IsIso (cl f) := by
  obtain ⟨g, h, h'⟩ := inverse f
  exact ⟨cl g, by rw [← cl_comp, cl_eq h, cl_id], by rw [← cl_comp, cl_eq h', cl_id]⟩

end Class

/-- The functor `P : M → M_cf / ∼`, with `X ↦ RQX` and `f ↦ [f̄]`. -/
noncomputable def P (M : Type u) [Category.{v} M] [ModelCategory M] : M ⥤ Classes M where
  obj X := ob (pick X).R
  map {X Y} f := cl (exists_lifts (pick X) (pick Y) f).choose
  map_id X := by
    rw [← cl_id]
    exact cl_eq (lifts_unique (exists_lifts _ _ _).choose_spec ⟨𝟙 _, by simp, by simp⟩)
  map_comp {X Y Z} f g := by
    rw [← cl_comp]
    obtain ⟨l, h, h'⟩ := (exists_lifts (pick X) (pick Y) f).choose_spec
    obtain ⟨m, k, k'⟩ := (exists_lifts (pick Y) (pick Z) g).choose_spec
    refine cl_eq (lifts_unique (exists_lifts _ _ _).choose_spec ⟨l ≫ m, ?_, ?_⟩)
    · rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]
    · rw [← Category.assoc, h', Category.assoc, k', ← Category.assoc]

theorem P_map {f : X ⟶ Y} {k : (pick X).R ⟶ (pick Y).R} (h : Lifts (pick X) (pick Y) f k) :
    (P M).map f = cl k := cl_eq (lifts_unique (exists_lifts _ _ _).choose_spec h)

theorem P_inverts : (weakEquivalences M).IsInvertedBy (P M) := by
  intro X Y f hf
  have : WeakEquivalence f := ⟨hf⟩
  obtain ⟨k, l, hl, hk⟩ := exists_lifts (pick X) (pick Y) f
  have : WeakEquivalence l := weakEquivalence_of_postcomp_of_fac hl
  have : WeakEquivalence k := weakEquivalence_of_precomp_of_fac (fg := l ≫ (pick Y).j) hk
  rw [P_map ⟨l, hl, hk⟩]
  exact cl_iso k

/-- `P` on `Ho(M)`. -/
noncomputable def P' (M : Type u) [Category.{v} M] [ModelCategory M] : Ho M ⥤ Classes M :=
  Localization.Construction.lift (P M) P_inverts

theorem fac : toHo M ⋙ P' M = P M := Localization.Construction.fac _ _

/-- `X ← QX → RQX` gives `JP ≅ 1` on `Ho(M)`. -/
noncomputable def there : P M ⋙ J M ≅ toHo M := by
  have hj (X : M) := toHo_iso (pick X).j
  have hq (X : M) := toHo_iso (pick X).q
  refine NatIso.ofComponents (fun X => show (toHo M).obj (pick X).R ≅ (toHo M).obj X from
    (asIso ((toHo M).map (pick X).j)).symm ≪≫ asIso ((toHo M).map (pick X).q)) fun {X Y} f => ?_
  obtain ⟨k, l, hl, hk⟩ := exists_lifts (pick X) (pick Y) f
  have e : (P M ⋙ J M).map f = (show (toHo M).obj (pick X).R ⟶ (toHo M).obj (pick Y).R from (toHo M).map k) :=
    congrArg (J M).map (P_map ⟨l, hl, hk⟩)
  rw [e]
  change (toHo M).map k ≫ inv ((toHo M).map (pick Y).j) ≫ (toHo M).map (pick Y).q =
    (inv ((toHo M).map (pick X).j) ≫ (toHo M).map (pick X).q) ≫ (toHo M).map f
  rw [← cancel_epi ((toHo M).map (pick X).j), ← Category.assoc, ← Functor.map_comp, hk, Functor.map_comp]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, hl]

/-- `X ← QX → RQX` gives `PJ ≅ 1` on `M_cf / ∼`. Here `QX` is fibrant, since `QX → X` is a fibration. -/
noncomputable def back : (good M).ι ⋙ P M ≅ CategoryTheory.Quotient.functor (rel M) := by
  have fib (X : (good M).FullSubcategory) : IsFibrant (pick X.obj).Q := isFibrant_of_fibration (pick X.obj).q
  have hj (X : (good M).FullSubcategory) := cl_iso (pick X.obj).j
  have hq (X : (good M).FullSubcategory) := cl_iso (pick X.obj).q
  refine NatIso.ofComponents (fun X => show ob (pick X.obj).R ≅ ob X.obj from
    (asIso (cl (pick X.obj).j)).symm ≪≫ asIso (cl (pick X.obj).q)) fun {X Y} f => ?_
  obtain ⟨k, l, hl, hk⟩ := exists_lifts (pick X.obj) (pick Y.obj) f.hom
  have e : ((good M).ι ⋙ P M).map f = (show ob (pick X.obj).R ⟶ ob (pick Y.obj).R from cl k) :=
    P_map ⟨l, hl, hk⟩
  rw [e]
  change cl k ≫ inv (cl (pick Y.obj).j) ≫ cl (pick Y.obj).q =
    (inv (cl (pick X.obj).j) ≫ cl (pick X.obj).q) ≫ cl f.hom
  rw [← cancel_epi (cl (pick X.obj).j), ← Category.assoc, ← cl_comp, hk, cl_comp]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← cl_comp, ← cl_comp, hl]

theorem J_equivalence : (J M).IsEquivalence := by
  refine Adjunctions.Equivalence.first ⟨P' M, ⟨?_⟩, ⟨?_⟩⟩
  · exact CategoryTheory.Quotient.natIsoLift (rel M) ((Functor.isoWhiskerLeft (good M).ι (eqToIso fac) ≪≫ back).symm)
  · have : Localization.Lifting (toHo M) (weakEquivalences M) (P M ⋙ J M) (P' M ⋙ J M) :=
      ⟨Functor.isoWhiskerRight (eqToIso fac) (J M)⟩
    have : Localization.Lifting (toHo M) (weakEquivalences M) (toHo M) (𝟭 (Ho M)) :=
      ⟨Functor.rightUnitor _⟩
    exact Localization.liftNatIso (toHo M) (weakEquivalences M) (P M ⋙ J M) (toHo M) _ _ there

/-- cat.model.homotopy-category.proof, parts (a), (b) and (c). -/
theorem homotopy_category (M : Type u) [Category.{v} M] [ModelCategory M] :
    -- (a)
    (∀ {A X : M} [IsCofibrant A] [IsFibrant X], (∀ f g : A ⟶ X, LeftHom f g ↔ RightHom f g) ∧
      Equivalence (LeftHom (A := A) (X := X)) ∧
      ∀ {A' X' : M} [IsCofibrant A'] [IsFibrant X'] (w : A' ⟶ A) (k : X ⟶ X') {f g : A ⟶ X},
        LeftHom f g → LeftHom (w ≫ f ≫ k) (w ≫ g ≫ k)) ∧
    -- (b)
    (∀ {X Y : M} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y] (f : X ⟶ Y),
      WeakEquivalence f ↔ ∃ g : Y ⟶ X, LeftHom (f ≫ g) (𝟙 X) ∧ LeftHom (g ≫ f) (𝟙 Y)) ∧
    -- (c)
    ((∀ {X Y : (good M).FullSubcategory} (f g : X ⟶ Y), (CategoryTheory.Quotient.functor (rel M)).map f =
        (CategoryTheory.Quotient.functor (rel M)).map g ↔ LeftHom f.hom g.hom) ∧
      CategoryTheory.Quotient.functor (rel M) ⋙ J M = (good M).ι ⋙ toHo M ∧ (J M).IsEquivalence ∧
      ∀ X Y : Ho M, Small.{v} (X ⟶ Y)) := by
  refine ⟨fun {A X} _ _ => ⟨left_iff_right, ⟨refl, symm, trans⟩, fun {_ _} _ _ w k {_ _} h => before' (after h k) w⟩,
    fun f => ⟨fun _ => inverse f, fun ⟨g, h⟩ => weak_of_inverse f g h⟩,
    fun f g => CategoryTheory.Quotient.functor_map_eq_iff (rel M) f g, rfl, J_equivalence, fun X Y => ?_⟩
  have := J_equivalence (M := M)
  let e := (J M).asEquivalence.symm.fullyFaithfulFunctor.homEquiv (X := X) (Y := Y)
  exact small_map e

end Arche.Lessons.Toposes.HomotopyCategory
