import Arche.Lessons.RealClosed.EliminationClosures
import Arche.Lessons.RealClosed.Transfer
import Arche.Lessons.RealClosed.OrdersOfFunctions
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-! # Real closed fields with infinite elements (logic.real.false-archimedean.witness) -/

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter
namespace Arche.Lessons.RealClosed.FalseArchimedean
open Formulas EliminationClosures TruthInStructures ClosureExists OrdersOfFunctions

/-! ### A large constant -/

/-- The term `1 + 1 + ⋯ + 1` with `n + 1` summands. -/
def ones : ℕ → Language.ring.Term (Unit ⊕ Fin 0)
  | 0 => 1
  | n + 1 => ones n + 1

/-- The formula `c > 1 + ⋯ + 1` with `n + 1` summands. -/
def larger (n : ℕ) : L.Formula Unit := ∼(le (Term.var (.inl ())) (ones n))

lemma realize_larger {R : Type*} [Field R] [LinearOrder R] (n : ℕ) (y : Unit → R) :
    (larger n).Realize y ↔ (n + 1 : R) < y () := by
  let _ := compatibleRingOfRing R
  have h : ∀ x : Unit ⊕ Fin 0 → R, (ones n).realize x = n + 1 := fun x => by
    induction n with
    | zero => simp [ones]
    | succ n ih => simp [ones, ih]
  rw [larger, Formula.Realize, BoundedFormula.realize_not, realize_le, realize_up, realize_up, h,
    not_le]
  rfl

/-- The set of the sentences for real closed fields together with `c > 1`, `c > 1 + 1`, … -/
def Large : L[[Unit]].Theory := RCFc Unit ∪ Set.range fun n => sent (larger n)

/-- Each finite subset has the model `ℝ` with a large number for `c`. -/
lemma isFinitelySatisfiable : Large.IsFinitelySatisfiable := by
  intro s hs
  let str : ℝ → L[[Unit]].Structure ℝ := fun y =>
    @Language.withConstantsStructure L ℝ _ Unit (constantsOn.structure fun _ => y)
  have h : ∀ σ ∈ s, ∀ᶠ y in atTop, @Sentence.Realize _ ℝ (str y) σ := by
    intro σ hσ
    rcases hs hσ with h | ⟨n, rfl⟩
    · refine .of_forall fun y => ?_
      let _ : (constantsOn Unit).Structure ℝ := constantsOn.structure fun _ => y
      have : ℝ ⊨ RCFc Unit := (LHom.onTheory_model _ _).2 (models_RCF ℝ)
      exact this.realize_of_mem σ h
    · filter_upwards [eventually_gt_atTop (n + 1 : ℝ)] with y hy
      let _ : (constantsOn Unit).Structure ℝ := constantsOn.structure fun _ => y
      exact (Formula.realize_equivSentence ℝ (larger n)).2 ((realize_larger n _).2 hy)
  obtain ⟨y, hy⟩ := ((Finset.eventually_all s).2 h).exists
  let _ := str y
  have : ℝ ⊨ (s : L[[Unit]].Theory) := ⟨fun {σ} hσ => hy σ hσ⟩
  exact ⟨Theory.ModelType.of _ ℝ⟩

/-- By compactness there is a real closed field with an element `c` that is larger than all integers. -/
theorem exists_large : ∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
    (_ : IsRealClosed R) (c : R), ∀ n : ℤ, (n : R) < c := by
  obtain ⟨M⟩ := Compactness.compact isFinitelySatisfiable
  obtain ⟨F, O, h1, h2, y, hy⟩ :=
    exists_field_point M (M.is_model.mono (T' := Large) Set.subset_union_left)
  refine ⟨M, F, O, h1, h2, y (), fun n => ?_⟩
  have h := (realize_larger n.toNat y).1 ((hy _).1 (M.is_model.realize_of_mem _ (.inr ⟨_, rfl⟩)))
  have h' : (n : M) ≤ (n.toNat : M) := by exact_mod_cast Int.self_le_toNat n
  linarith

/-! ### The real closure of `ℝ(X)` -/

/-- There is exactly one order of `ℝ(X)` in which `X` is larger than all real numbers. -/
lemma order_of_functions :
    (∃ o : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o.toPartialOrder ∧
      ∀ r : ℝ, o.lt (RatFunc.C r) RatFunc.X) ∧
    ∀ o₁ o₂ : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o₁.toPartialOrder →
      @IsStrictOrderedRing _ _ o₂.toPartialOrder → (∀ r : ℝ, o₁.lt (RatFunc.C r) RatFunc.X) →
      (∀ r : ℝ, o₂.lt (RatFunc.C r) RatFunc.X) → ∀ f g, o₁.lt f g ↔ o₂.lt f g := by
  constructor
  · obtain ⟨o, ho, h⟩ := ordersOfFunctions.1 .top
    exact ⟨o, ho, ((ordersOfFunctions.2 o ho).2.1).2 h⟩
  · intro o₁ o₂ h₁ h₂ h h' f g
    exact (((ordersOfFunctions.2 o₁ h₁).2.1).1 h f g).trans
      (((ordersOfFunctions.2 o₂ h₂).2.1).1 h' f g).symm

/-- In a real closure `S` of `ℝ(X)` with this order `X` is larger than all real numbers and all
integers. -/
lemma lt_X {_ : LinearOrder (RatFunc ℝ)}
    (h : ∀ r : ℝ, RatFunc.C r < (RatFunc.X : RatFunc ℝ)) {S : Type*} [Field S] [LinearOrder S]
    [Algebra (RatFunc ℝ) S] (hS : IsRealClosure (RatFunc ℝ) S) :
    (∀ r : ℝ, algebraMap (RatFunc ℝ) S (RatFunc.C r) < algebraMap (RatFunc ℝ) S RatFunc.X) ∧
      ∀ n : ℤ, (n : S) < algebraMap (RatFunc ℝ) S RatFunc.X := by
  have h1 : ∀ r : ℝ, algebraMap (RatFunc ℝ) S (RatFunc.C r) < algebraMap (RatFunc ℝ) S RatFunc.X :=
    fun r => lt_of_not_ge fun h' => ((hS.le_iff _ _).1 h').not_gt (h r)
  exact ⟨h1, fun n => by simpa using h1 n⟩

/-! ### What is true -/

/-- An ordered field in which every element is smaller than some integer is, as an ordered field,
isomorphic to a subfield of `ℝ`. -/
lemma exists_subfield (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h : ∀ x : F, ∃ n : ℤ, x < n) : ∃ K : Subfield ℝ, Nonempty (F ≃+*o K) := by
  have : Archimedean F := archimedean_iff_int_lt.2 h
  obtain ⟨f⟩ : Nonempty (F →+*o ℝ) := inferInstance
  have hf : StrictMono f := f.monotone'.strictMono_of_injective f.toRingHom.injective
  exact ⟨f.toRingHom.fieldRange, ⟨{ f.toRingHom.rangeRestrictFieldEquiv with
    map_le_map_iff' := fun {a b} => hf.le_iff_le }⟩⟩

/-- logic.real.false-archimedean.witness. There is a real closed field with an element that is larger
than all integers, so the claim is false. Another example is the real closure of `ℝ(X)` with the one
order in which `X` is larger than all real numbers. Each real closed field satisfies the same sentences
as `ℝ`, so no sentence is true in exactly those real closed fields in which every element is smaller than
some integer. An ordered field with this property is isomorphic to a subfield of `ℝ`. -/
theorem falseArchimedean :
    (∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : IsRealClosed R)
      (c : R), ∀ n : ℤ, (n : R) < c) ∧
    (¬ ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (x : R),
      ∃ n : ℤ, x < n) ∧
    ((∃ o : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o.toPartialOrder ∧
        ∀ r : ℝ, o.lt (RatFunc.C r) RatFunc.X) ∧
      (∀ o₁ o₂ : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o₁.toPartialOrder →
        @IsStrictOrderedRing _ _ o₂.toPartialOrder → (∀ r : ℝ, o₁.lt (RatFunc.C r) RatFunc.X) →
        (∀ r : ℝ, o₂.lt (RatFunc.C r) RatFunc.X) → ∀ f g, o₁.lt f g ↔ o₂.lt f g) ∧
      ∀ (_ : LinearOrder (RatFunc ℝ)) (_ : IsStrictOrderedRing (RatFunc ℝ)),
        (∀ r : ℝ, RatFunc.C r < (RatFunc.X : RatFunc ℝ)) →
        ∃ (S : Type) (_ : Field S) (_ : LinearOrder S) (_ : IsStrictOrderedRing S)
          (_ : Algebra (RatFunc ℝ) S), IsRealClosure (RatFunc ℝ) S ∧
          (∀ r : ℝ, algebraMap (RatFunc ℝ) S (RatFunc.C r) < algebraMap (RatFunc ℝ) S RatFunc.X) ∧
          ∀ n : ℤ, (n : S) < algebraMap (RatFunc ℝ) S RatFunc.X) ∧
    (∀ (φ : L.Sentence) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
      ℝ ⊨ φ ↔ R ⊨ φ) ∧
    (¬ ∃ φ : L.Sentence, ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R], R ⊨ φ ↔ ∀ x : R, ∃ n : ℤ, x < n) ∧
    ∀ (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      (∀ x : F, ∃ n : ℤ, x < n) → ∃ K : Subfield ℝ, Nonempty (F ≃+*o K) := by
  refine ⟨exists_large, fun h => ?_, ⟨order_of_functions.1, order_of_functions.2, fun _ _ h => ?_⟩,
    Transfer.same_sentences, ?_, exists_subfield⟩
  · obtain ⟨R, _, _, _, _, c, hc⟩ := exists_large
    obtain ⟨n, hn⟩ := h R c
    exact hn.not_gt (hc n)
  · obtain ⟨S, i1, i2, i3, i4, hS⟩ := exists_realClosure (RatFunc ℝ)
    exact ⟨S, i1, i2, i3, i4, hS, lt_X h hS⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨R, _, _, _, _, c, hc⟩ := exists_large
    have h1 : ℝ ⊨ φ := (hφ ℝ).2 fun x => (exists_int_gt x)
    obtain ⟨n, hn⟩ := (hφ R).1 ((Transfer.same_sentences φ R).1 h1) c
    exact hn.not_gt (hc n)

end Arche.Lessons.RealClosed.FalseArchimedean
