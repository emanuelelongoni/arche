import Arche.Lessons.Category.FixedPoints
import Arche.Lessons.Category.ProductExamples

/-!
Certificates for cat.exponentials.countable (issue 506): which exponentials exist among the countable
sets. Mathlib's results on countable and uncountable sets of functions are not used. Products of two
countable sets, lists of countable sets and lists without repetition of infinite ones are taken from
Mathlib, as the text takes them from cat.exponentials.sizes.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CountableExponentials

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal ProductArrows ProductExamples
  ConcreteCategories StructuredCategories Transposes

universe u v w

/-- cat.exponentials.countable. The sets with at most countably many members. -/
def Count : Type (u + 1) := {X : Type u // Countable X}

instance : Category.{u} Count.{u} :=
  (cat (finite_sets.{u + 1, u}.1 {X : Type u // Countable X} Subtype.val)).toCategory

/-- An arrow of `Count` is any function. -/
def arrow {X Y : Count.{u}} (f : X.1 → Y.1) : X ⟶ Y :=
  (⟨f, trivial⟩ : Arrow (U := fun X : {X : Type u // Countable X} => X.1) (fun _ _ _ => True) X Y)

/-- The function of an arrow. -/
def fn {X Y : Count.{u}} (f : X ⟶ Y) : X.1 → Y.1 :=
  Arrow.fn (U := fun X : {X : Type u // Countable X} => X.1) (Adm := fun _ _ _ => True) f

theorem arrow_eq {X Y : Count.{u}} {f g : X ⟶ Y} (h : ∀ x, fn f x = fn g x) : f = g :=
  Arrow.eq (U := fun X : {X : Type u // Countable X} => X.1) (Adm := fun _ _ _ => True) h

/-- The product of two countable sets is countable, and it is the product in `Count`. -/
@[reducible] def countChoice : Choice Count.{u} where
  prod X Y := ⟨X.1 × Y.1, by have := X.2; have := Y.2; infer_instance⟩
  fst X Y := arrow Prod.fst
  snd X Y := arrow Prod.snd
  binary X Y := fun S f g =>
    ⟨arrow fun s => (fn f s, fn g s), ⟨rfl, rfl⟩, by
      rintro m ⟨rfl, rfl⟩
      rfl⟩

/-- The equation `ev ∘ (h × 1) = f`, read on members. -/
theorem read {A E B K : Count.{u}} (ev : countChoice.prod E B ⟶ K) (h : A ⟶ E)
    (f : countChoice.prod A B ⟶ K) :
    cross countChoice h B ≫ ev = f ↔ ∀ a b, fn ev (fn h a, b) = fn f (a, b) := by
  have shape : cross countChoice h B = arrow fun p : A.1 × B.1 =>
      (fn h p.1, p.2) := cross_eq _ _ _ rfl rfl
  rw [shape]
  exact ⟨fun e a b => congrFun (congrArg fn e) (a, b), fun e => arrow_eq fun p => e p.1 p.2⟩

/-- cat.exponentials.countable.proof, step 1. Lists of length `n`, by induction. -/
theorem lists {K : Type v} [Countable K] : ∀ n : ℕ, Countable (Fin n → K)
  | 0 => ⟨fun _ => 0, fun f g _ => funext fun i => i.elim0⟩
  | n + 1 => by
    have := lists (K := K) n
    -- A list of length n + 1 is a pair.
    refine Function.Injective.countable (f := fun l : Fin (n + 1) → K =>
      ((fun i : Fin n => l i.castSucc, l (Fin.last n)) : (Fin n → K) × K)) fun l l' h => ?_
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact congrArg Prod.snd h
    · exact congrFun (congrArg Prod.fst h) i

/-- cat.exponentials.countable.proof, step 1. -/
theorem small {B : Type u} {K : Type v} [Countable K] (h : Finite B ∨ Subsingleton K) :
    Countable (B → K) := by
  rcases h with h | h
  · obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin B
    have := lists (K := K) n
    exact Function.Injective.countable (f := fun (g : B → K) (j : Fin n) => g (i.symm j)) fun g g' e =>
      funext fun b => by simpa using congrFun e (i b)
  · exact ⟨fun _ => 0, fun f g _ => funext fun b => Subsingleton.elim _ _⟩

/-- cat.exponentials.countable.proof, step 2. The usual evaluation is an exponential in `Count`. -/
theorem usual (B K : Count.{u}) (h : Countable (B.1 → K.1)) :
    IsExp countChoice (E := ⟨B.1 → K.1, h⟩) (B := B) (K := K) (arrow fun p => p.1 p.2) := by
  intro A f
  obtain ⟨g, hg, only⟩ := Arche.Evaluation.setReader (fn f : A.1 × B.1 → K.1)
  exact ⟨arrow g, (read _ _ _).mpr hg, fun k hk => arrow_eq (congrFun (only (fn k) ((read _ _ _).mp hk)))⟩

/-- cat.exponentials.countable.proof, steps 4 and 5. No countable set of codes reaches every
function. -/
theorem diagonal {D : Type w} {B : Type u} {K : Type v} [Countable D] [Countable B] [Infinite B] {k₀ k₁ : K}
    (different : k₀ ≠ k₁) (r : D × B → K) : ¬ ∀ s : B → K, ∃ c, ∀ b, r (c, b) = s b := by
  intro codes
  -- Step 4.
  obtain ⟨c₀, _⟩ := codes fun _ => k₀
  obtain ⟨b⟩ : Nonempty (ℕ ≃ B) := (nonempty_equiv_of_countable (α := ℕ) (β := B))
  have : Nonempty D := ⟨c₀⟩
  obtain ⟨c, onto⟩ := exists_surjective_nat D
  -- Step 5.
  let j := FixedPoints.move k₀ k₁
  obtain ⟨code, hs⟩ := codes fun x => j (r (c (b.symm x), x))
  obtain ⟨n, rfl⟩ := onto code
  have clash : r (c n, b n) = j (r (c n, b n)) := by
    have at' := hs (b n)
    rwa [Equiv.symm_apply_apply] at at'
  exact FixedPoints.move_ne different _ clash.symm

/-- cat.exponentials.countable.proof, steps 3–5. Only the existence of transposes is used. -/
theorem none (B K : Count.{u}) (infinite : Infinite B.1) {k₀ k₁ : K.1} (different : k₀ ≠ k₁)
    (D : Count.{u}) (r : countChoice.prod D B ⟶ K) :
    ¬ ∀ (A : Count.{u}) (f : countChoice.prod A B ⟶ K), ∃ h : A ⟶ D, cross countChoice h B ≫ r = f := by
  intro H
  have := D.2
  have := B.2
  refine diagonal different (fn r : D.1 × B.1 → K.1) fun s => ?_
  -- Step 3. The source with one member.
  obtain ⟨g, hg⟩ := H ⟨PUnit, inferInstance⟩ (arrow fun p => s p.2)
  exact ⟨fn g PUnit.unit, (read _ _ _).mp hg PUnit.unit⟩

/-- cat.exponentials.countable.proof, steps 1–5, and the last sentence of the theorem. -/
theorem countable (B K : Count.{u}) :
    (Finite B.1 ∨ Subsingleton K.1 → ∃ h : Countable (B.1 → K.1),
      Exponential (countChoice.fst ⟨B.1 → K.1, h⟩ B) (countChoice.snd ⟨B.1 → K.1, h⟩ B)
        (arrow fun p => p.1 p.2 : countChoice.prod ⟨B.1 → K.1, h⟩ B ⟶ K)) ∧
    (Infinite B.1 → ∀ k₀ k₁ : K.1, k₀ ≠ k₁ → ∀ (D : Count.{u}) (r : countChoice.prod D B ⟶ K),
      ¬ ∀ (A : Count.{u}) (f : countChoice.prod A B ⟶ K),
        ∃ h : A ⟶ D, cross countChoice h B ≫ r = f) ∧
    ((∃ (E Q : Count.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ↔
      Finite B.1 ∨ Subsingleton K.1) ∧
    (Infinite B.1 → ∀ k₀ k₁ : K.1, k₀ ≠ k₁ → ¬ Countable (B.1 → K.1)) := by
  have yes (h : Finite B.1 ∨ Subsingleton K.1) : ∃ h : Countable (B.1 → K.1),
      Exponential (countChoice.fst ⟨B.1 → K.1, h⟩ B) (countChoice.snd ⟨B.1 → K.1, h⟩ B)
        (arrow fun p => p.1 p.2 : countChoice.prod ⟨B.1 → K.1, h⟩ B ⟶ K) := by
    have := K.2
    exact ⟨small h, (exponential_iff _).mpr (usual B K (small h))⟩
  have no := fun i (k₀ k₁ : K.1) d D r => none B K i (k₀ := k₀) (k₁ := k₁) d D r
  refine ⟨yes, no, ⟨?_, fun h => ?_⟩, fun i k₀ k₁ d h => ?_⟩
  · rintro ⟨E, Q, q₁, q₂, ev, H⟩
    obtain ⟨_, _, _, hE⟩ := ofExponential countChoice H
    rcases finite_or_infinite B.1 with finite | infinite
    · exact Or.inl finite
    · refine Or.inr ⟨fun k₀ k₁ => ?_⟩
      by_contra d
      exact no infinite k₀ k₁ d E _ fun A f => (hE A f).exists
  · obtain ⟨c, H⟩ := yes h
    exact ⟨_, _, _, _, _, H⟩
  · exact no i k₀ k₁ d _ _ fun A f => (usual B K h A f).exists

/-- cat.transpose.all, the sentence on countable sets: some exponentials and not all. -/
theorem countableSets : ¬ HasExponentials Count.{u} ∧
    ∀ K : Count.{u}, ∃ (E Q : Count.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ (⟨PUnit, inferInstance⟩ : Count.{u}))
      (ev : Q ⟶ K), Exponential q₁ q₂ ev := by
  refine ⟨fun all => ?_, fun K => (countable _ K).2.2.1.mpr (Or.inl (inferInstanceAs (Finite PUnit)))⟩
  let B : Count.{u} := ⟨ULift.{u} ℕ, inferInstance⟩
  let K : Count.{u} := ⟨ULift.{u} Bool, inferInstance⟩
  rcases (countable B K).2.2.1.mp (all B K) with h | h
  · exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite (ULift.{u} ℕ))) h
  · exact Bool.noConfusion (congrArg ULift.down (h.elim (⟨false⟩ : ULift.{u} Bool) ⟨true⟩))

end Arche.Lessons.Category.CountableExponentials
