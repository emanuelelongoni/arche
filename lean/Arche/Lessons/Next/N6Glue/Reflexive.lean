import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Tactic

/-!
Two homomorphisms with a common section: their pairs form a congruence for groups, and generate one as an
equivalence relation for monoids. In a category `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.Reflexive

open CategoryTheory
open Arche.Lessons.Category.Universal (Coequaliser)

universe u v w

section Pairs
variable {X : Type u} {Y : Type v} [Monoid X] [Monoid Y]

/-- `(a, b)` is a pair `(f x, g x)`. -/
def R (f g : X →* Y) (a b : Y) : Prop := ∃ x, f x = a ∧ g x = b

variable {f g : X →* Y}

/-! ### Step 1 -/

theorem R_mul {a b a' b' : Y} (h : R f g a b) (h' : R f g a' b') : R f g (a * a') (b * b') := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨x', rfl, rfl⟩ := h'
  exact ⟨x * x', map_mul f x x', map_mul g x x'⟩

theorem R_refl {s : Y →* X} (hf : f.comp s = .id Y) (hg : g.comp s = .id Y) (y : Y) : R f g y y :=
  ⟨s y, DFunLike.congr_fun hf y, DFunLike.congr_fun hg y⟩

/-! ### Step 3: monoids -/

/-- One step of a chain can be multiplied by `c` on both sides, so a chain can. -/
theorem chain_mul (refl : ∀ y, R f g y y) {a b : Y} (h : Relation.EqvGen (R f g) a b) (c : Y) :
    Relation.EqvGen (R f g) (a * c) (b * c) ∧ Relation.EqvGen (R f g) (c * a) (c * b) := by
  induction h with
  | rel a b h => exact ⟨.rel _ _ (R_mul h (refl c)), .rel _ _ (R_mul (refl c) h)⟩
  | refl a => exact ⟨.refl _, .refl _⟩
  | symm a b _ ih => exact ⟨.symm _ _ ih.1, .symm _ _ ih.2⟩
  | trans a b d _ _ ih ih' => exact ⟨.trans _ _ _ ih.1 ih'.1, .trans _ _ _ ih.2 ih'.2⟩

/-- The equivalence relation `E` that `R` generates is a congruence. -/
def E (refl : ∀ y, R f g y y) : Con Y where
  toSetoid := Relation.EqvGen.setoid (R f g)
  mul' {_ a' b _} h h' := .trans _ _ _ (chain_mul refl h b).1 (chain_mul refl h' a').2

/-! ### Step 4: the projection is a coequaliser -/

/-- `c` is the smallest equivalence relation that contains the pairs. -/
def Smallest (f g : X →* Y) (c : Con Y) : Prop :=
  ∀ a b, c a b ↔ Relation.EqvGen (R f g) a b

theorem fork {c : Con Y} (hc : Smallest f g c) (x : X) : c.mk' (f x) = c.mk' (g x) :=
  (Con.eq _).mpr ((hc _ _).mpr (.rel _ _ ⟨x, rfl, rfl⟩))

/-- Among sets. -/
theorem amongSets {c : Con Y} (hc : Smallest f g c) {W : Type w} (k : Y → W)
    (hk : ∀ x, k (f x) = k (g x)) : ∃! t : c.Quotient → W, ∀ y, t (c.mk' y) = k y := by
  have respects : ∀ a b, c a b → k a = k b := by
    intro a b h
    have chain := (hc a b).mp h
    clear h
    induction chain with
    | rel a b h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact hk x
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun q => Con.liftOn q k respects, fun _ => rfl, fun t ht => funext fun q => ?_⟩
  obtain ⟨y, rfl⟩ := Con.mk'_surjective q
  exact ht y

/-- If `k` is a homomorphism, the one map on the classes is a homomorphism. -/
theorem amongMonoids {c : Con Y} (hc : Smallest f g c) {W : Type w} [Monoid W] (k : Y →* W)
    (hk : k.comp f = k.comp g) : ∃! t : c.Quotient →* W, t.comp c.mk' = k := by
  obtain ⟨t, ht, only⟩ := amongSets hc k (DFunLike.congr_fun hk)
  refine ⟨⟨⟨t, (ht 1).trans (map_one k)⟩, fun p q => ?_⟩, MonoidHom.ext ht,
    fun t' ht' => MonoidHom.ext fun q => congrFun (only t' (DFunLike.congr_fun ht')) q⟩
  obtain ⟨a, rfl⟩ := Con.mk'_surjective p
  obtain ⟨b, rfl⟩ := Con.mk'_surjective q
  change t (c.mk' a * c.mk' b) = t (c.mk' a) * t (c.mk' b)
  rw [← map_mul, ht, ht, ht, map_mul]

end Pairs

/-! ### Step 2: groups -/

section Groups
variable {X : Type u} {Y : Type v} [Group X] [Group Y] {f g : X →* Y}

theorem R_inv {a b : Y} (h : R f g a b) : R f g a⁻¹ b⁻¹ := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨x⁻¹, map_inv f x, map_inv g x⟩

theorem R_symm (refl : ∀ y, R f g y y) {a b : Y} (h : R f g a b) : R f g b a := by
  have := R_mul (R_mul (refl a) (R_inv h)) (refl b)
  rwa [mul_inv_cancel, one_mul, inv_mul_cancel_right] at this

theorem R_trans (refl : ∀ y, R f g y y) {a b c : Y} (h : R f g a b) (h' : R f g b c) :
    R f g a c := by
  have := R_mul (R_mul h (R_inv (refl b))) h'
  rwa [inv_mul_cancel_right, mul_inv_cancel, one_mul] at this

/-- For groups `R` itself is a congruence. -/
def groupR (refl : ∀ y, R f g y y) : Con Y where
  r := R f g
  iseqv := ⟨refl, R_symm refl, R_trans refl⟩
  mul' := R_mul

theorem groupR_smallest (refl : ∀ y, R f g y y) : Smallest f g (groupR refl) := by
  intro a b
  refine ⟨.rel a b, fun h => ?_⟩
  induction h with
  | rel a b h => exact h
  | refl a => exact refl a
  | symm a b _ ih => exact R_symm refl ih
  | trans a b d _ _ ih ih' => exact R_trans refl ih ih'

end Groups

/-! ### Step 3: the example -/

/-- The pairs `(m, n)` with `m ≤ n`. The natural numbers with addition are `Multiplicative ℕ`. -/
def below : Submonoid (Multiplicative ℕ × Multiplicative ℕ) where
  carrier := {p | p.1.toAdd ≤ p.2.toAdd}
  one_mem' := le_refl 0
  mul_mem' {p q} (h : p.1.toAdd ≤ p.2.toAdd) (h' : q.1.toAdd ≤ q.2.toAdd) := Nat.add_le_add h h'

theorem notSymmetric :
    ∃ (f g : below →* Multiplicative ℕ) (s : Multiplicative ℕ →* below),
      f.comp s = .id _ ∧ g.comp s = .id _ ∧ ¬ ∀ a b, R f g a b → R f g b a := by
  refine ⟨(MonoidHom.fst _ _).comp below.subtype, (MonoidHom.snd _ _).comp below.subtype,
    ((MonoidHom.id _).prod (MonoidHom.id _)).codRestrict below fun m => le_refl m.toAdd,
    MonoidHom.ext fun _ => rfl, MonoidHom.ext fun _ => rfl, fun h => ?_⟩
  obtain ⟨⟨⟨a, b⟩, hx⟩, h₁, h₂⟩ := h (.ofAdd 0) (.ofAdd 1) ⟨⟨(.ofAdd 0, .ofAdd 1), Nat.zero_le 1⟩, rfl, rfl⟩
  change a = .ofAdd 1 at h₁
  change b = .ofAdd 0 at h₂
  subst h₁ h₂
  exact absurd (show (1 : ℕ) ≤ 0 from hx) (by omega)

/-! ### Step 5: any category -/

section Categories
variable {C : Type u} [Category.{v} C] {X Y P : C}

/-- `P` with `i` and `j` is a coproduct. -/
def IsCoproduct (i : X ⟶ P) (j : Y ⟶ P) : Prop :=
  ∀ (Z : C) (a : X ⟶ Z) (b : Y ⟶ Z), ∃! h : P ⟶ Z, i ≫ h = a ∧ j ≫ h = b

variable {i : X ⟶ P} {j : Y ⟶ P} {f g : X ⟶ Y} {f₁ g₁ : P ⟶ Y}

theorem sameTest (hP : IsCoproduct i j) (hf : i ≫ f₁ = f ∧ j ≫ f₁ = 𝟙 Y)
    (hg : i ≫ g₁ = g ∧ j ≫ g₁ = 𝟙 Y) {Z : C} (k : Y ⟶ Z) :
    f ≫ k = g ≫ k ↔ f₁ ≫ k = g₁ ≫ k := by
  -- The values on `X` and on `Y`.
  have fX : i ≫ f₁ ≫ k = f ≫ k := by rw [← Category.assoc, hf.1]
  have fY : j ≫ f₁ ≫ k = k := by rw [← Category.assoc, hf.2, Category.id_comp]
  have gX : i ≫ g₁ ≫ k = g ≫ k := by rw [← Category.assoc, hg.1]
  have gY : j ≫ g₁ ≫ k = k := by rw [← Category.assoc, hg.2, Category.id_comp]
  constructor
  · intro h
    exact (hP Z (g ≫ k) k).unique ⟨fX.trans h, fY⟩ ⟨gX, gY⟩
  · intro h
    rw [← fX, h, gX]

theorem sameCoequalisers (hP : IsCoproduct i j) (hf : i ≫ f₁ = f ∧ j ≫ f₁ = 𝟙 Y)
    (hg : i ≫ g₁ = g ∧ j ≫ g₁ = 𝟙 Y) {Q : C} (q : Y ⟶ Q) :
    Coequaliser f g q ↔ Coequaliser f₁ g₁ q :=
  ⟨fun h => ⟨(sameTest hP hf hg q).mp h.fork, fun S k hk => h.mediate S k ((sameTest hP hf hg k).mpr hk)⟩,
    fun h => ⟨(sameTest hP hf hg q).mpr h.fork, fun S k hk => h.mediate S k ((sameTest hP hf hg k).mp hk)⟩⟩

end Categories

/-- Certifies `cat.glue.reflexive.proof`: parts (a), (b) and (c). -/
theorem reflexive :
    -- (a) Groups. The quotient by a congruence `c` has the product of classes.
    (∀ {X : Type u} {Y : Type v} [Group X] [Group Y] (f g : X →* Y) (s : Y →* X),
      f.comp s = .id Y → g.comp s = .id Y →
      Equivalence (R f g) ∧
      ∃ c : Con Y, (∀ a b, c a b ↔ R f g a b) ∧
        c.mk'.comp f = c.mk'.comp g ∧
        (∀ {W : Type w} [Group W] (k : Y →* W), k.comp f = k.comp g →
          ∃! t : c.Quotient →* W, t.comp c.mk' = k) ∧
        ∀ {W : Type w} (k : Y → W), k ∘ f = k ∘ g → ∃! t : c.Quotient → W, t ∘ c.mk' = k) ∧
    -- (b) Monoids.
    ((∀ {X : Type u} {Y : Type v} [Monoid X] [Monoid Y] (f g : X →* Y) (s : Y →* X),
      f.comp s = .id Y → g.comp s = .id Y →
      ∃ c : Con Y, (∀ a b, c a b ↔ Relation.EqvGen (R f g) a b) ∧
        c.mk'.comp f = c.mk'.comp g ∧
        (∀ {W : Type w} [Monoid W] (k : Y →* W), k.comp f = k.comp g →
          ∃! t : c.Quotient →* W, t.comp c.mk' = k) ∧
        ∀ {W : Type w} (k : Y → W), k ∘ f = k ∘ g → ∃! t : c.Quotient → W, t ∘ c.mk' = k) ∧
      ∃ (f g : below →* Multiplicative ℕ) (s : Multiplicative ℕ →* below),
        f.comp s = .id _ ∧ g.comp s = .id _ ∧ ¬ ∀ a b, R f g a b → R f g b a) ∧
    -- (c) Any category; `f₁` and `g₁` are the arrows `[f, 1]` and `[g, 1]`.
    ∀ {C : Type u} [Category.{v} C] {X Y P : C} (i : X ⟶ P) (j : Y ⟶ P), IsCoproduct i j →
      ∀ f g : X ⟶ Y, ∃ f₁ g₁ : P ⟶ Y,
        (i ≫ f₁ = f ∧ j ≫ f₁ = 𝟙 Y) ∧ (i ≫ g₁ = g ∧ j ≫ g₁ = 𝟙 Y) ∧
        (∀ {Z : C} (k : Y ⟶ Z), f ≫ k = g ≫ k ↔ f₁ ≫ k = g₁ ≫ k) ∧
        ∀ {Q : C} (q : Y ⟶ Q), Coequaliser f g q ↔ Coequaliser f₁ g₁ q := by
  refine ⟨fun f g s hf hg => ?_, ⟨fun f g s hf hg => ?_, notSymmetric⟩, @fun _ _ X Y P i j hP f g => ?_⟩
  · have refl := R_refl hf hg
    have small := groupR_smallest refl
    refine ⟨(groupR refl).iseqv, groupR refl, fun _ _ => Iff.rfl, MonoidHom.ext (fork small),
      fun k hk => amongMonoids small k hk, fun k hk => ?_⟩
    obtain ⟨t, ht, only⟩ := amongSets small k (congrFun hk)
    exact ⟨t, funext ht, fun t' ht' => only t' (congrFun ht')⟩
  · have small : Smallest f g (E (R_refl hf hg)) := fun _ _ => Iff.rfl
    refine ⟨E (R_refl hf hg), small, MonoidHom.ext (fork small),
      fun k hk => amongMonoids small k hk, fun k hk => ?_⟩
    obtain ⟨t, ht, only⟩ := amongSets small k (congrFun hk)
    exact ⟨t, funext ht, fun t' ht' => only t' (congrFun ht')⟩
  · obtain ⟨f₁, hf, _⟩ := hP Y f (𝟙 Y)
    obtain ⟨g₁, hg, _⟩ := hP Y g (𝟙 Y)
    exact ⟨f₁, g₁, hf, hg, sameTest hP hf hg, sameCoequalisers hP hf hg⟩

end Arche.Lessons.Next.N6Glue.Reflexive
