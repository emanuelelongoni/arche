import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

open CategoryTheory

universe u v w z

namespace Arche.Drills.Claims.OneIsomorphism

/-!
Certificates for the claims of `library/pages/cat.quotients.initial-iso.mathematics.yaml`.

Statements about any category use Mathlib's categories, where `f ≫ g` is first `f`, then `g`. For the
concrete kinds of objects (systems, groups with a chosen element, ...) "initial" is written out: for
every object there is exactly one map of the kind in question. The group `ℤ` is `Multiplicative ℤ`,
where `Multiplicative.ofAdd n` is the number `n`.
-/

/-- `P` is initial: for every object `X` there is exactly one arrow from `P` to `X`. -/
def IsInit {C : Type u} [Category.{v} C] (P : C) : Prop :=
  ∀ X : C, ∃ f : P ⟶ X, ∀ g : P ⟶ X, g = f

/-- `P` is terminal: for every object `X` there is exactly one arrow from `X` to `P`. -/
def IsTerm {C : Type u} [Category.{v} C] (P : C) : Prop :=
  ∀ X : C, ∃ f : X ⟶ P, ∀ g : X ⟶ P, g = f

/-- An arrow from the system `(X, x₀, s)` to the system `(Y, y₀, t)`: a map that sends the first to the
first and the next to the next. -/
def IsSystemMap {X : Type u} {Y : Type v} (x₀ : X) (s : X → X) (y₀ : Y) (t : Y → Y) (f : X → Y) :
    Prop :=
  f x₀ = y₀ ∧ ∀ x, f (s x) = t (f x)

/-- The system `(X, x₀, s)` is initial: it has exactly one arrow to every system. -/
def IsInitialSystem {X : Type u} (x₀ : X) (s : X → X) : Prop :=
  ∀ (Y : Type w) (y₀ : Y) (t : Y → Y), ∃! f : X → Y, IsSystemMap x₀ s y₀ t f

/-- The group `G` with the chosen element `g` is initial among groups with a chosen element. -/
def IsInitialPointedGroup (G : Type u) [Group G] (g : G) : Prop :=
  ∀ (H : Type w) [Group H] (h : H), ∃! f : G →* H, f g = h

/-- The ring `R` with `1` is initial among rings with `1`. -/
def IsInitialRing (R : Type u) [Ring R] : Prop :=
  ∀ (S : Type w) [Ring S], ∃ f : R →+* S, ∀ g : R →+* S, g = f

/-- The number `n` of the group `ℤ`. -/
abbrev num (n : ℤ) : Multiplicative ℤ := Multiplicative.ofAdd n

/-- The counting numbers are an initial system, and the arrow sends `n` to the `n`-th step. -/
theorem counting {Y : Type w} (y₀ : Y) (t : Y → Y) (f : ℕ → Y) :
    IsSystemMap 0 (fun n => n + 1) y₀ t f ↔ f = fun n => t^[n] y₀ := by
  constructor
  · rintro ⟨h0, h⟩
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [h, ih, Function.iterate_succ_apply']
  · rintro rfl
    exact ⟨rfl, fun n => Function.iterate_succ_apply' t n y₀⟩

/-- A homomorphism from the group `ℤ` with `1 ↦ h` is `n ↦ h ^ n`. -/
theorem from_int {H : Type w} [Group H] (h : H) (f : Multiplicative ℤ →* H) :
    f (num 1) = h ↔ ∀ n : ℤ, f (num n) = h ^ n := by
  constructor
  · rintro rfl n
    rw [← map_zpow, ← ofAdd_zsmul]
    simp
  · intro e
    rw [e, zpow_one]

/-- `ℤ` with the element `1` is initial among groups with a chosen element. -/
theorem int_initial : IsInitialPointedGroup.{0, w} (Multiplicative ℤ) (num 1) := by
  intro H _ h
  refine ⟨zpowersHom H h, by simp [num], fun f hf => ?_⟩
  ext
  rw [show f (Multiplicative.ofAdd 1) = h from hf]
  simp

/-- The claim `table`, one part for each row, with the arrow of the last column. The sets, groups,
rings and fields to which the arrows go lie in any universe. -/
theorem table :
    -- systems
    (IsInitialSystem.{0, w} (0 : ℕ) (fun n => n + 1) ∧
      ∀ (Y : Type w) (y₀ : Y) (t : Y → Y), IsSystemMap 0 (fun n => n + 1) y₀ t fun n => t^[n] y₀) ∧
    -- sets
    IsInit (PEmpty.{u + 1} : Type u) ∧
    -- groups
    (∀ (E : Type u) [Group E], Nat.card E = 1 → ∀ (G : Type w) [Group G],
      ∃ f : E →* G, (∀ e, f e = 1) ∧ ∀ g : E →* G, g = f) ∧
    -- groups with a chosen element
    (IsInitialPointedGroup.{0, w} (Multiplicative ℤ) (num 1) ∧
      ∀ (G : Type w) [Group G] (g : G) (f : Multiplicative ℤ →* G), f (num 1) = g →
        ∀ n : ℤ, f (num n) = g ^ n) ∧
    -- rings with 1
    (IsInitialRing.{0, w} ℤ ∧
      ∀ (S : Type w) [Ring S] (f : ℤ →+* S) (n : ℤ), f n = n • (1 : S)) ∧
    -- the numbers from 1 on; the arrows from `a` to `b` are the elements of `PLift (a ∣ b)`
    (∀ P : ℕ+, (∀ b : ℕ+, Nonempty (Unique (PLift (P ∣ b)))) ↔ P = 1) ∧
    -- fields
    (¬ ∃ (P : Type u) (_ : Field P), ∀ (K : Type w) [Field K],
      ∃ f : P →+* K, ∀ g : P →+* K, g = f) := by
  refine ⟨⟨fun Y y₀ t => ⟨_, (counting y₀ t _).2 rfl, fun f => (counting y₀ t f).1⟩,
      fun Y y₀ t => (counting y₀ t _).2 rfl⟩, fun X => ⟨↾PEmpty.elim, fun g => ?_⟩,
    fun E _ hE G _ => ?_, ⟨int_initial, fun G _ g f => (from_int g f).1⟩,
    ⟨fun S _ => ⟨Int.castRingHom S, fun g => Subsingleton.elim _ _⟩, fun S _ f n => ?_⟩,
    fun P => ⟨fun h => ?_, ?_⟩, ?_⟩
  · ext x
    exact x.elim
  · have := (Nat.card_eq_one_iff_unique.1 hE).1
    refine ⟨1, fun _ => rfl, fun g => ?_⟩
    ext e
    rw [Subsingleton.elim e 1, map_one, map_one]
  · simp
  · obtain ⟨i⟩ := h 1
    exact (PNat.dvd_one_iff P).1 i.default.down
  · rintro rfl b
    exact ⟨⟨⟨⟨one_dvd b⟩⟩, fun _ => rfl⟩⟩
  · rintro ⟨P, _, h⟩
    obtain ⟨f, -⟩ := h (ULift.{w} (ZMod 2))
    obtain ⟨g, -⟩ := h (ULift.{w} (ZMod 3))
    have h2 : (2 : P) = 0 := f.injective (by
      rw [map_ofNat, map_zero]; apply ULift.down_injective; decide)
    have h3 : (3 : P) = 0 := g.injective (by
      rw [map_ofNat, map_zero]; apply ULift.down_injective; decide)
    exact one_ne_zero (α := P) (by linear_combination h3 - h2)

/-- The claim `there-and-back`, in any category. -/
theorem there_and_back {C : Type u} [Category.{v} C] :
    (∀ P Q : C, IsInit P → IsInit Q →
      (∃! _u : P ⟶ Q, True) ∧ (∃! _v : Q ⟶ P, True) ∧
      ∀ (u : P ⟶ Q) (v : Q ⟶ P), u ≫ v = 𝟙 P ∧ v ≫ u = 𝟙 Q) ∧
    (∀ P Q : C, IsInit P → Nonempty (P ≅ Q) → IsInit Q) := by
  have eq : ∀ {P X : C}, IsInit P → ∀ f g : P ⟶ X, f = g := fun h f g =>
    let ⟨_, one⟩ := h _; (one f).trans (one g).symm
  refine ⟨fun P Q hP hQ => ⟨?_, ?_, fun u v => ⟨eq hP _ _, eq hQ _ _⟩⟩, fun P Q hP ⟨e⟩ X => ?_⟩
  · obtain ⟨u, h⟩ := hP Q
    exact ⟨u, trivial, fun g _ => h g⟩
  · obtain ⟨u, h⟩ := hQ P
    exact ⟨u, trivial, fun g _ => h g⟩
  · obtain ⟨f, -⟩ := hP X
    exact ⟨e.inv ≫ f, fun g => (Iso.eq_inv_comp e).2 (eq hP _ _)⟩

/-- The claim `retract`. -/
theorem retract :
    (∀ (C : Type u) [Category.{v} C] (P X : C), IsInit P → ∀ (f : X ⟶ P) (i : P ⟶ X),
      i ≫ f = 𝟙 P) ∧
    (∀ (X : Type u) [Ring X] (f : X →+* ℤ),
      (∀ n : ℤ, f (n • (1 : X)) = n) ∧ Function.Injective fun n : ℤ => n • (1 : X)) := by
  refine ⟨fun C _ P X h f i => ?_, fun X _ f => ?_⟩
  · obtain ⟨_, one⟩ := h P
    exact (one _).trans (one _).symm
  · have key : ∀ n : ℤ, f (n • (1 : X)) = n := fun n => by simp
    exact ⟨key, Function.LeftInverse.injective key⟩

/-- `(G, g)` is initial exactly when `G` is infinite and `g` generates it. -/
theorem initial_iff (G : Type u) [Group G] (g : G) :
    IsInitialPointedGroup.{u, u} G g ↔ Infinite G ∧ Subgroup.zpowers g = ⊤ := by
  constructor
  · intro h
    obtain ⟨f, hf, -⟩ := h (ULift.{u} (Multiplicative ℤ)) ⟨num 1⟩
    let f' : G →* Multiplicative ℤ := MulEquiv.ulift.toMonoidHom.comp f
    have hf' : f' g = num 1 := congrArg ULift.down hf
    let i : Multiplicative ℤ →* G := zpowersHom G g
    have hi : i (num 1) = g := by simp [i, num]
    have e1 : f'.comp i = MonoidHom.id _ :=
      (int_initial (Multiplicative ℤ) (num 1)).unique (by simp [hi, hf']) rfl
    have e2 : i.comp f' = MonoidHom.id _ := (h G g).unique (by simp [hi, hf']) rfl
    refine ⟨Infinite.of_injective i
      (Function.LeftInverse.injective (g := f') (DFunLike.congr_fun e1)), ?_⟩
    rw [eq_top_iff]
    intro x _
    exact ⟨(f' x).toAdd, DFunLike.congr_fun e2 x⟩
  · rintro ⟨inf, gen⟩ H _ h
    have onto : ∀ x : G, ∃ n : ℤ, g ^ n = x := fun x => by
      have : x ∈ Subgroup.zpowers g := gen ▸ Subgroup.mem_top x
      exact this
    have inj : Function.Injective fun n : ℤ => g ^ n := by
      rw [injective_zpow_iff_not_isOfFinOrder, ← finite_zpowers, gen]
      intro fin
      exact Set.infinite_univ (α := G) fin
    let e : Multiplicative ℤ ≃* G := MulEquiv.ofBijective (zpowersHom G g)
      ⟨fun a b hab => inj hab, fun x => (onto x).imp fun n hn => hn⟩
    have he : e (num 1) = g := zpow_one g
    have he' : e.symm g = num 1 := by rw [← he, e.symm_apply_apply]
    refine ⟨(zpowersHom H h).comp e.symm.toMonoidHom, by simp [he', num], fun f hf => ?_⟩
    ext x
    obtain ⟨n, rfl⟩ := onto x
    simp [hf, he', num]

/-- The claim `chosen-element`. -/
theorem chosen_element :
    -- exactly when `G` is infinite and `g` generates it
    (∀ (G : Type u) [Group G] (g : G),
      IsInitialPointedGroup.{u, u} G g ↔ Infinite G ∧ Subgroup.zpowers g = ⊤) ∧
    -- for `ℤ`
    (∀ k : ℤ, IsInitialPointedGroup.{0, 0} (Multiplicative ℤ) (num k) ↔ k = 1 ∨ k = -1) ∧
    -- the only arrow from `(ℤ, 1)` to `(ℤ, -1)`
    (∀ f : ℤ →+ ℤ, f 1 = -1 ↔ ∀ n, f n = -n) ∧ (∃ f : ℤ ≃+ ℤ, ∀ n, f n = -n) ∧
    -- the automorphisms
    (∀ f : ℤ ≃+ ℤ, (∀ n, f n = n) ∨ ∀ n, f n = -n) ∧ Nat.card (ℤ ≃+ ℤ) = 2 := by
  have lin : ∀ (f : ℤ →+ ℤ) (n : ℤ), f n = n * f 1 := fun f n => by
    have := map_zsmul f n 1
    simpa using this
  have aut : ∀ f : ℤ ≃+ ℤ, (∀ n, f n = n) ∨ ∀ n, f n = -n := fun f => by
    have h : ∀ n, f n = n * f 1 := lin f.toAddMonoidHom
    have := h (f.symm 1)
    rw [f.apply_symm_apply] at this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this.symm with ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl fun n => by rw [h, e, mul_one]
    · exact Or.inr fun n => by rw [h, e, mul_neg_one]
  refine ⟨initial_iff, fun k => ?_, fun f => ⟨fun h n => by rw [lin, h, mul_neg_one],
    fun h => h 1⟩, ⟨AddEquiv.neg ℤ, fun _ => rfl⟩, aut, ?_⟩
  · rw [initial_iff]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨n, hn⟩ : num 1 ∈ Subgroup.zpowers (num k) := h ▸ Subgroup.mem_top _
      have hn' : n * k = 1 := by
        have := congrArg Multiplicative.toAdd hn
        simpa [num] using this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hn' with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl e
      · exact Or.inr e
    · intro h
      refine ⟨inferInstance, eq_top_iff.2 fun x _ => ?_⟩
      rcases h with rfl | rfl
      · exact ⟨x.toAdd, by apply Multiplicative.toAdd.injective; simp [num]⟩
      · exact ⟨-x.toAdd, by apply Multiplicative.toAdd.injective; simp [num]⟩
  · have ne : AddEquiv.refl ℤ ≠ AddEquiv.neg ℤ := fun h => by
      have := DFunLike.congr_fun h 1
      simp at this
    rw [Nat.card_eq_two_iff]
    refine ⟨_, _, ne, Set.eq_univ_of_forall fun f => ?_⟩
    rcases aut f with h | h
    · exact Or.inl (AddEquiv.ext h)
    · exact Or.inr (AddEquiv.ext h)

/-- The claim `changes`, one part for each row. -/
theorem changes :
    -- at least one arrow
    ((∀ X Y : Type u, Nonempty X → Nonempty Y → Nonempty (X → Y)) ∧
      ∃ X Y : Type u, Nonempty X ∧ Nonempty Y ∧ IsEmpty (X ≃ Y)) ∧
    -- at most one arrow
    ((∀ (K : Type u) [Field K],
      (∀ f g : ZMod 2 →+* K, f = g) ∧ ∀ f g : ZMod 3 →+* K, f = g) ∧
      IsEmpty (ZMod 2 ≃+* ZMod 3)) ∧
    -- only the identity
    ((∀ f : ℚ →+* ℚ, f = RingHom.id ℚ) ∧ IsEmpty (ℚ →+* ℤ) ∧ ¬ IsInitialRing.{0, 0} ℚ) ∧
    -- terminal objects
    (∀ (C : Type u) [Category.{v} C] (P Q : C), IsTerm P → IsTerm Q →
      ∃ f : P ⟶ Q, (∀ g : P ⟶ Q, g = f) ∧ IsIso f) ∧
    (∀ P : Type u, IsTerm P ↔ Nat.card P = 1) := by
  have noInt : IsEmpty (ℚ →+* ℤ) := ⟨fun f => by
    have h : f 2 * f (1 / 2) = 1 := by rw [← map_mul]; norm_num
    rw [map_ofNat] at h
    omega⟩
  refine ⟨⟨fun X Y _ ⟨y⟩ => ⟨fun _ => y⟩, PUnit, ULift Bool, ⟨⟨⟩⟩, ⟨⟨true⟩⟩, ⟨fun e => ?_⟩⟩,
    ⟨fun K _ => ⟨fun f g => Subsingleton.elim _ _, fun f g => Subsingleton.elim _ _⟩,
      ⟨fun e => ?_⟩⟩,
    ⟨fun f => Subsingleton.elim _ _, noInt, fun h => noInt.elim (h ℤ).choose⟩,
    fun C _ P Q hP hQ => ?_, fun P => ?_⟩
  · have := e.symm.injective (Subsingleton.elim (e.symm ⟨true⟩) (e.symm ⟨false⟩))
    exact Bool.noConfusion (congrArg ULift.down this)
  · have := Nat.card_congr e.toEquiv
    simp at this
  · obtain ⟨f, hf⟩ := hQ P
    obtain ⟨g, -⟩ := hP Q
    obtain ⟨p, hp⟩ := hP P
    obtain ⟨q, hq⟩ := hQ Q
    exact ⟨f, hf, g, (hp _).trans (hp _).symm, (hq _).trans (hq _).symm⟩
  · rw [Nat.card_eq_one_iff_unique]
    constructor
    · intro h
      obtain ⟨t, one⟩ := h PUnit
      exact ⟨⟨fun d e => ConcreteCategory.congr_hom
        ((one (↾fun _ => d)).trans (one (↾fun _ => e)).symm) PUnit.unit⟩, ⟨t PUnit.unit⟩⟩
    · rintro ⟨_, ⟨e⟩⟩ S
      exact ⟨↾fun _ => e, fun t => by ext s; exact Subsingleton.elim _ _⟩

/-- The claim `apples`. -/
theorem apples (X : Type u) (Y : Type v) (hX : Nat.card X = 3) (hY : Nat.card Y = 3) :
    Nat.card (X ≃ Y) = 6 := by
  have := Nat.finite_of_card_ne_zero (α := X) (by omega)
  have := Nat.finite_of_card_ne_zero (α := Y) (by omega)
  have e : X ≃ Fin 3 := Finite.equivFinOfCardEq hX
  have e' : Y ≃ Fin 3 := Finite.equivFinOfCardEq hY
  rw [Nat.card_congr (e.equivCongr e'), Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- An arrow from `(S, a, b)` to `(T, c, d)`: a map `u` with `c ∘ u = a` and `d ∘ u = b`. -/
def IsArrow {A : Type u} {B : Type v} {S : Type w} {T : Type z} (a : S → A) (b : S → B)
    (c : T → A) (d : T → B) (f : S → T) : Prop :=
  c ∘ f = a ∧ d ∘ f = b

/-- `(T, c, d)` is terminal among the sets with a map to `A` and a map to `B`. -/
def IsTerminalPair {A : Type u} {B : Type v} {T : Type z} (c : T → A) (d : T → B) : Prop :=
  ∀ (S : Type w) (a : S → A) (b : S → B), ∃! f : S → T, IsArrow a b c d f

/-- The claim `product`. The sets `S` of the definition lie in any universe. -/
theorem product (A : Type u) (B : Type v) :
    IsTerminalPair.{u, v, w} (Prod.fst : A × B → A) (Prod.snd : A × B → B) ∧
    ∀ (T : Type z) (c : T → A) (d : T → B), IsTerminalPair.{u, v, w} c d →
      (∀ f : T → A × B, IsArrow c d Prod.fst Prod.snd f ↔ f = fun t => (c t, d t)) ∧
      Function.Bijective fun t => (c t, d t) := by
  refine ⟨fun S a b => ⟨fun s => (a s, b s), ⟨rfl, rfl⟩, fun f => ?_⟩, fun T c d h =>
    ⟨fun f => ⟨?_, ?_⟩, fun s t hst => ?_, fun ⟨x, y⟩ => ?_⟩⟩
  · rintro ⟨rfl, rfl⟩; rfl
  · rintro ⟨rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨rfl, rfl⟩
  · exact congrFun ((h PUnit (fun _ => c t) (fun _ => d t)).unique (y₁ := fun _ => s)
      (y₂ := fun _ => t) ⟨funext fun _ => congrArg Prod.fst hst,
        funext fun _ => congrArg Prod.snd hst⟩ ⟨rfl, rfl⟩) PUnit.unit
  · obtain ⟨f, ⟨h1, h2⟩, -⟩ := h PUnit (fun _ => x) (fun _ => y)
    exact ⟨f PUnit.unit, Prod.ext (congrFun h1 _) (congrFun h2 _)⟩

end Arche.Drills.Claims.OneIsomorphism
