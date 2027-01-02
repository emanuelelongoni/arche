import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Tactic

/-!
Coequalisers in the category of small categories that make objects equal: cat.glue.loop.proof.
A monoid is a category with one object by Mathlib's `SingleObj`. In Lean `f ≫ g` is the prose `g ∘ f`,
and in `SingleObj M` it is the product `g * f`. The category `𝟐` is the ordered set `Fin 2`, and the
category with exactly one arrow between any two of its objects is `Codiscrete`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.Loop

open CategoryTheory

universe w v w₁ v₁ w₂ v₂ w₃ v₃ u

/-! ### Coequalisers of functors -/

section Coequaliser
variable {X : Type w₁} [Category.{v₁} X] {Y : Type w₂} [Category.{v₂} Y]
  {Q : Type w₃} [Category.{v₃} Q]

/-- The functor `q` is a coequaliser of `F` and `G`: it gives them one value, and every functor `k`
with this property is `q` followed by exactly one functor. Here `k` goes to any category with objects
in `Type w` and arrows in `Type v`; the small categories are those with `w = v`. -/
def IsCoequaliser (F G : X ⥤ Y) (q : Y ⥤ Q) : Prop :=
  F ⋙ q = G ⋙ q ∧ ∀ (C : Type w) [Category.{v} C] (k : Y ⥤ C),
    F ⋙ k = G ⋙ k → ∃! u : Q ⥤ C, q ⋙ u = k

/-- The functor from the category `𝟏` with the value `y`. -/
abbrev point (y : Y) : Discrete PUnit.{1} ⥤ Y := Discrete.functor fun _ => y

variable (Y) in
/-- The two functors to `Y` from the discrete category of all pairs of objects. Their coequaliser
makes all objects of `Y` equal. -/
abbrev first : Discrete (Y × Y) ⥤ Y := Discrete.functor Prod.fst

variable (Y) in
@[inherit_doc first] abbrev second : Discrete (Y × Y) ⥤ Y := Discrete.functor Prod.snd

/-- Functors on a discrete category see objects only. -/
theorem sameOnObjects {I : Type u} (f g : I → Y) (k : Y ⥤ Q) :
    Discrete.functor f ⋙ k = Discrete.functor g ⋙ k ↔ ∀ i, k.obj (f i) = k.obj (g i) :=
  ⟨fun h i => Functor.congr_obj h ⟨i⟩, fun h => Discrete.functor_ext h⟩

theorem point_iff (y z : Y) (k : Y ⥤ Q) : point y ⋙ k = point z ⋙ k ↔ k.obj y = k.obj z :=
  (sameOnObjects _ _ k).trans ⟨fun h => h ⟨⟩, fun h _ => h⟩

theorem all_iff (k : Y ⥤ Q) : first Y ⋙ k = second Y ⋙ k ↔ ∀ y z, k.obj y = k.obj z :=
  (sameOnObjects _ _ k).trans ⟨fun h y z => h (y, z), fun h p => h p.1 p.2⟩

end Coequaliser

/-! ### Functors with one value on objects are families of loops -/

section Loops
variable {Y : Type w₂} [Category.{v₂} Y] {M : Type u} [Monoid M] {N : Type v₁} [Monoid N]

/-- The value of a functor to a monoid at an arrow, as an element of the monoid. -/
def val (m : Y ⥤ SingleObj M) {y z : Y} (f : y ⟶ z) : M := m.map f

theorem val_id (m : Y ⥤ SingleObj M) (y : Y) : val m (𝟙 y) = 1 := m.map_id y

theorem val_comp (m : Y ⥤ SingleObj M) {x y z : Y} (f : x ⟶ y) (g : y ⟶ z) :
    val m (f ≫ g) = val m g * val m f := m.map_comp f g

theorem val_toFunctor (m : Y ⥤ SingleObj M) (φ : M →* N) {y z : Y} (f : y ⟶ z) :
    val (m ⋙ φ.toFunctor) f = φ (val m f) := rfl

/-- The arrows `x → x` of a category, as a part of it. -/
def loops {C : Type w} [Category.{v} C] (x : C) : SingleObj (End x) ⥤ C :=
  SingleObj.functor (MonoidHom.id (End x))

/-- A functor with the value `x` at every object is a functor to the monoid of the arrows `x → x`. -/
theorem throughLoops {C : Type w} [Category.{v} C] (x : C) (k : Y ⥤ C) (h : ∀ y, k.obj y = x) :
    ∃ m : Y ⥤ SingleObj (End x), k = m ⋙ loops x := by
  rcases k with ⟨obj, map, hid, hcomp⟩
  obtain rfl : obj = fun _ => x := funext h
  exact ⟨{ obj := fun _ => SingleObj.star _
           map := fun f => End.of (map f)
           map_id := fun y => congrArg End.of (hid y)
           map_comp := fun f g => congrArg End.of (hcomp f g) }, rfl⟩

/-- Two functors with values in the loops at `x` are equal if they are equal as functors to `C`. -/
theorem loops_injective {C : Type w} [Category.{v} C] (x : C) {m m' : Y ⥤ SingleObj (End x)}
    (h : m ⋙ loops x = m' ⋙ loops x) {y z : Y} (f : y ⟶ z) : val m f = val m' f := by
  have := Functor.congr_hom h f
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at this
  exact End.ext this

/-- The universal property among categories follows from one among monoids: a functor from `M` to `C`
must send the object to the common value `x` of `k`, and is then a homomorphism from `M` to the monoid
of the arrows `x → x`. -/
theorem factor (q : Y ⥤ SingleObj M) (y₀ : Y)
    {C : Type w} [Category.{v} C] (k : Y ⥤ C) (hk : ∀ y z, k.obj y = k.obj z)
    (h : ∀ (N : Type v) [Monoid N] (m : Y ⥤ SingleObj N),
      ∃! φ : M →* N, ∀ (y z : Y) (f : y ⟶ z), φ (val q f) = val m f) :
    ∃! u : SingleObj M ⥤ C, q ⋙ u = k := by
  obtain ⟨x, hx⟩ : ∃ x, x = k.obj y₀ := ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ := throughLoops x k fun y => (hk y y₀).trans hx.symm
  obtain ⟨φ, hφ, unique⟩ := h (End x) m
  refine ⟨φ.toFunctor ⋙ loops x, ?_, fun u hu => ?_⟩
  · have : q ⋙ φ.toFunctor = m :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun y z f => by
        change φ (val q f) = 1 * val m f * 1
        rw [one_mul, mul_one, hφ]
    exact congrArg (· ⋙ loops x) this
  · have hobj : ∀ s, u.obj s = x := fun _ => Functor.congr_obj hu y₀
    obtain ⟨p, rfl⟩ := throughLoops x u hobj
    obtain ⟨ψ, rfl⟩ := (SingleObj.mapHom M (End x)).surjective p
    have : ψ = φ := unique ψ fun y z f => loops_injective x (m := q ⋙ ψ.toFunctor) hu f
    rw [this]

end Loops

/-! ### The functors from `𝟐` and from the category with an isomorphism -/

section Arrow
variable {M : Type u} [Monoid M]

/-- The arrow `a : 0 → 1` of `𝟐`. -/
def a : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The arrows of `𝟐` are the two identities and `a`. -/
theorem arrowsOfTwo {P : ∀ i j : Fin 2, (i ⟶ j) → Prop} (id : ∀ i, P i i (𝟙 i)) (ha : P 0 1 a) :
    ∀ i j (f : i ⟶ j), P i j f := by
  intro i j f
  have hij := leOfHom f
  fin_cases i <;> fin_cases j
  · exact id 0
  · exact ha
  · exact absurd hij (by decide)
  · exact id 1

/-- The functor from `𝟐` to the monoid `M` with the value `s` at `a`. -/
def loop (s : M) : Fin 2 ⥤ SingleObj M :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) s

theorem loop_a (s : M) : val (loop s) a = s := rfl

/-- A functor from `𝟐` to a monoid is determined by its value at `a`. -/
theorem determinedByA (m m' : Fin 2 ⥤ SingleObj M) (h : val m a = val m' a) :
    ∀ (i j : Fin 2) (f : i ⟶ j), val m f = val m' f :=
  arrowsOfTwo (P := fun _ _ f => val m f = val m' f) (fun i => by rw [val_id, val_id]) h

/-- The category with two objects and exactly one arrow between any two of them. -/
abbrev Both : Type := Codiscrete (Fin 2)

/-- The arrow `a : 0 → 1` of `Both`, and its inverse. -/
def a' : (⟨0⟩ : Both) ⟶ ⟨1⟩ := (Codiscrete.iso _ _).hom
@[inherit_doc a'] def a'inv : (⟨1⟩ : Both) ⟶ ⟨0⟩ := (Codiscrete.iso _ _).hom

/-- The functor that sends the arrow `i → j` to `r_j ∘ r_i⁻¹`. -/
def quotients {I : Type w} {G : Type u} [Group G] (r : I → G) : Codiscrete I ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {i j} _ := (r j.as * (r i.as)⁻¹ : G)
  map_id i := mul_inv_cancel (r i.as)
  map_comp {i j k} _ _ := by
    change r k.as * (r i.as)⁻¹ = r k.as * (r j.as)⁻¹ * (r j.as * (r i.as)⁻¹)
    group

/-- The value at `a` is invertible, because `a` is an isomorphism. -/
def unitAt (m : Both ⥤ SingleObj M) : Mˣ where
  val := val m a'
  inv := val m a'inv
  val_inv := (val_comp m a'inv a').symm.trans (val_id m _)
  inv_val := (val_comp m a' a'inv).symm.trans (val_id m _)

/-- The value at the isomorphism `a` determines the functor. -/
theorem determinedByIso (m m' : Both ⥤ SingleObj M) (h : val m a' = val m' a') :
    ∀ (i j : Both) (f : i ⟶ j), val m f = val m' f := by
  have hu : unitAt m = unitAt m' := Units.ext h
  rintro ⟨i⟩ ⟨j⟩ f
  fin_cases i <;> fin_cases j
  · exact (val_id m _).trans (val_id m' _).symm
  · exact h
  · exact congrArg Units.inv hu
  · exact (val_id m _).trans (val_id m' _).symm

end Arrow

/-! ### The homomorphisms -/

section Homs
variable {N : Type u} [Monoid N]

/-- Step 1. The map `n ↦ sⁿ` is a homomorphism, and the only one with `1 ↦ s`. -/
theorem powers (s : N) : ∃! φ : Multiplicative ℕ →* N, φ (.ofAdd 1) = s := by
  refine ⟨{ toFun := fun n => s ^ n.toAdd
            map_one' := pow_zero s
            map_mul' := fun m n => pow_add s m.toAdd n.toAdd }, pow_one s, fun φ hφ => ?_⟩
  refine MonoidHom.ext_mnat ?_
  change φ (.ofAdd 1) = s ^ 1
  rw [hφ, pow_one]

/-- Step 2. The same for all integers, if `s` is invertible. -/
theorem integerPowers (s : Nˣ) : ∃! φ : Multiplicative ℤ →* N, φ (.ofAdd 1) = s := by
  refine ⟨{ toFun := fun n => ((s ^ n.toAdd : Nˣ) : N)
            map_one' := by simp
            map_mul' := fun m n => by simp [zpow_add] }, by simp, fun φ hφ => ?_⟩
  have hu : φ.toHomUnits (.ofAdd 1) = s := Units.ext hφ
  refine MonoidHom.ext fun n => ?_
  have hn : n = (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd := by
    rw [← ofAdd_zsmul]; simp
  change ((φ.toHomUnits n : Nˣ) : N) = ((s ^ n.toAdd : Nˣ) : N)
  conv_lhs => rw [hn, map_zpow, hu]

/-- Step 3. A homomorphism from the monoid of words sends a word to the composite of the values of its
letters in the same order, and this is a homomorphism. -/
theorem words {J : Type w} (s : J → N) : ∃! φ : FreeMonoid J →* N, ∀ j, φ (.of j) = s j := by
  refine ⟨{ toFun := fun l => (l.toList.map s).prod
            map_one' := by simp
            map_mul' := fun l l' => by simp }, fun j => by simp, fun φ hφ => ?_⟩
  refine MonoidHom.ext fun l => ?_
  induction l using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul j l ih => rw [map_mul, map_mul, ih, hφ]; simp

/-- Step 3. For invertible values there is exactly one homomorphism from the free group. The universal
property of the free group gives it with values in the group of invertible elements, and every
homomorphism from a group has its values there. -/
theorem reducedWords {J : Type w} (s : J → Nˣ) :
    ∃! φ : FreeGroup J →* N, ∀ j, φ (.of j) = s j := by
  refine ⟨(Units.coeHom N).comp (FreeGroup.lift s), fun j => by simp, fun φ hφ => ?_⟩
  have : φ.toHomUnits = FreeGroup.lift s := FreeGroup.ext_hom _ _ fun j => by
    rw [FreeGroup.lift_apply_of]; exact Units.ext (hφ j)
  rw [← this]
  rfl

end Homs

/-! ### Copies side by side -/

section Copies
variable {J : Type u} {D : Type} [Category.{0} D] {M : Type w} [Monoid M]

/-- One copy of `D` for each `j`, side by side. -/
abbrev Copies (J : Type u) (D : Type) : Type u := Σ _ : J, D

/-- The copy of `D` with index `j`. -/
abbrev copy (j : J) : D ⥤ Copies J D := Sigma.incl (C := fun _ : J => D) j

/-- An arrow of the copy with index `j`. -/
def inCopy (j : J) {c d : D} (f : c ⟶ d) : (⟨j, c⟩ : Copies J D) ⟶ ⟨j, d⟩ := Sigma.SigmaHom.mk f

/-- Functors from the single copies give one functor. -/
def together (m : J → D ⥤ SingleObj M) : Copies J D ⥤ SingleObj M := Sigma.desc m

theorem together_val (m : J → D ⥤ SingleObj M) (j : J) {c d : D} (f : c ⟶ d) :
    val (together m) (inCopy j f) = val (m j) f := rfl

/-- Two functors that agree on every copy agree. -/
theorem onCopies {m m' : Copies J D ⥤ SingleObj M}
    (h : ∀ j (c d : D) (f : c ⟶ d), val m (inCopy j f) = val m' (inCopy j f)) :
    ∀ (y z : Copies J D) (f : y ⟶ z), val m f = val m' f := by
  rintro _ _ ⟨f⟩
  exact h _ _ _ f

end Copies

/-! ### The theorem -/

section Main

/-- (a): the functor from `𝟐` to `(ℕ, +)`. -/
def toNat : Fin 2 ⥤ SingleObj (Multiplicative ℕ) := loop (.ofAdd 1)

theorem partA : IsCoequaliser.{w, v} (point (0 : Fin 2)) (point 1) toNat := by
  refine ⟨(point_iff _ _ _).2 rfl, fun C _ k hk => ?_⟩
  rw [point_iff] at hk
  have all (i : Fin 2) : k.obj i = k.obj 0 := by
    fin_cases i
    exacts [rfl, hk.symm]
  refine factor toNat 0 k (fun y z => (all y).trans (all z).symm) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := powers (val m a)
  exact ⟨φ, determinedByA (toNat ⋙ φ.toFunctor) m hφ, fun ψ hψ => unique ψ (hψ _ _ a)⟩

/-- (b): the functor to `(ℤ, +)`. It sends the arrow `i → j` to `j - i`. -/
def toInt : Both ⥤ SingleObj (Multiplicative ℤ) := quotients fun i => .ofAdd (i.val : ℤ)

theorem toInt_a : val toInt a' = .ofAdd 1 := rfl

theorem partB : IsCoequaliser.{w, v} (point (⟨0⟩ : Both)) (point ⟨1⟩) toInt := by
  refine ⟨(point_iff _ _ _).2 rfl, fun C _ k hk => ?_⟩
  rw [point_iff] at hk
  have all (i : Both) : k.obj i = k.obj ⟨0⟩ := by
    obtain ⟨i⟩ := i
    fin_cases i
    exacts [rfl, hk.symm]
  refine factor toInt ⟨0⟩ k (fun y z => (all y).trans (all z).symm) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := integerPowers (unitAt m)
  exact ⟨φ, determinedByIso (toInt ⋙ φ.toFunctor) m hφ, fun ψ hψ => unique ψ (hψ _ _ a')⟩

/-- (c): the functor to the monoid of words, `a_j ↦ j`. -/
def toWords (J : Type u) : Copies J (Fin 2) ⥤ SingleObj (FreeMonoid J) :=
  together fun j => loop (.of j)

theorem partC (J : Type u) [Nonempty J] : IsCoequaliser.{w, v}
    (first (Copies J (Fin 2))) (second (Copies J (Fin 2))) (toWords J) := by
  refine ⟨(all_iff _).2 fun _ _ => rfl, fun C _ k hk => ?_⟩
  refine factor (toWords J) ⟨Classical.arbitrary J, 0⟩ k ((all_iff k).1 hk) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := words fun j => val m (inCopy j a)
  exact ⟨φ, onCopies (m := toWords J ⋙ φ.toFunctor) fun j =>
      determinedByA (copy j ⋙ toWords J ⋙ φ.toFunctor) (copy j ⋙ m) (hφ j),
    fun ψ hψ => unique ψ fun j => hψ _ _ (inCopy j a)⟩

/-- (c) with isomorphisms: the functor to the free group, `a_j ↦ j`. -/
def toFreeGroup (J : Type u) : Copies J Both ⥤ SingleObj (FreeGroup J) :=
  together fun j => quotients ![1, .of j]

theorem toFreeGroup_a (J : Type u) (j : J) : val (toFreeGroup J) (inCopy j a') = .of j := by
  change FreeGroup.of j * (1 : FreeGroup J)⁻¹ = _
  simp

theorem partC' (J : Type u) [Nonempty J] : IsCoequaliser.{w, v}
    (first (Copies J Both)) (second (Copies J Both)) (toFreeGroup J) := by
  refine ⟨(all_iff _).2 fun _ _ => rfl, fun C _ k hk => ?_⟩
  refine factor (toFreeGroup J) ⟨Classical.arbitrary J, ⟨0⟩⟩ k ((all_iff k).1 hk) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := reducedWords fun j => unitAt (copy j ⋙ m)
  have value (ψ : FreeGroup J →* N) (j : J) :
      val (toFreeGroup J ⋙ ψ.toFunctor) (inCopy j a') = ψ (.of j) :=
    congrArg ψ (toFreeGroup_a J j)
  exact ⟨φ, onCopies (m := toFreeGroup J ⋙ φ.toFunctor) fun j =>
      determinedByIso (copy j ⋙ toFreeGroup J ⋙ φ.toFunctor) (copy j ⋙ m)
        ((value φ j).trans (hφ j)),
    fun ψ hψ => unique ψ fun j => (value ψ j).symm.trans (hψ _ _ (inCopy j a'))⟩

/-- (d): among preordered sets and monotone maps a single point is the coequaliser. -/
theorem partD (P : Type w) [Preorder P] (k : Fin 2 →o P)
    (hk : k.comp (OrderHom.const PUnit.{1} 0) = k.comp (OrderHom.const PUnit.{1} 1)) :
    ∃! u : PUnit.{1} →o P, u.comp (OrderHom.const (Fin 2) PUnit.unit) = k := by
  have h01 : k 0 = k 1 := DFunLike.congr_fun hk PUnit.unit
  have constant (i : Fin 2) : k i = k 0 := by
    fin_cases i
    exacts [rfl, h01.symm]
  refine ⟨OrderHom.const _ (k 0), ?_, fun u hu => ?_⟩
  · ext i; exact (constant i).symm
  · ext i; exact DFunLike.congr_fun hu 0

/-- cat.glue.loop.proof. (a) The functor `𝟐 → (ℕ, +)` with `a ↦ 1` is the coequaliser of the two
functors `𝟏 → 𝟐`. (b) With an isomorphism `a` it is the functor to `(ℤ, +)` with `a ↦ 1`. (c) If all
objects of `J` copies are made equal, the results are the monoid of words and the free group on `J`,
with `a_j ↦ j`. (d) Among preordered sets the coequaliser is a point. -/
theorem loopTheorem :
    (val toNat a = .ofAdd 1 ∧ IsCoequaliser.{w, v} (point (0 : Fin 2)) (point 1) toNat) ∧
    (val toInt a' = .ofAdd 1 ∧ IsCoequaliser.{w, v} (point (⟨0⟩ : Both)) (point ⟨1⟩) toInt) ∧
    (∀ (J : Type u) [Nonempty J],
      ((∀ j, val (toWords J) (inCopy j a) = .of j) ∧
        IsCoequaliser.{w, v} (first (Copies J (Fin 2))) (second _) (toWords J)) ∧
      ((∀ j, val (toFreeGroup J) (inCopy j a') = .of j) ∧
        IsCoequaliser.{w, v} (first (Copies J Both)) (second _) (toFreeGroup J))) ∧
    ((OrderHom.const (Fin 2) PUnit.unit).comp (OrderHom.const PUnit.{1} (0 : Fin 2)) =
        (OrderHom.const (Fin 2) PUnit.unit).comp (OrderHom.const PUnit.{1} 1) ∧
      ∀ (P : Type w) [Preorder P] (k : Fin 2 →o P),
        k.comp (OrderHom.const PUnit.{1} 0) = k.comp (OrderHom.const PUnit.{1} 1) →
        ∃! u : PUnit.{1} →o P, u.comp (OrderHom.const (Fin 2) PUnit.unit) = k) :=
  ⟨⟨rfl, partA⟩, ⟨toInt_a, partB⟩,
    fun J _ => ⟨⟨fun _ => rfl, partC J⟩, toFreeGroup_a J, partC' J⟩, rfl, partD⟩

end Main

end Arche.Lessons.Next.N6Glue.Loop
