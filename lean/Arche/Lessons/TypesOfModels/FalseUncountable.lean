import Arche.Lessons.TypesOfModels.Larger

/-! `logic.types.false-uncountable.witness`: too many names. -/

namespace Arche.Lessons.TypesOfModels.FalseUncountable
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal
universe u v w

/-- The set of the countable ordinals, in the form of a type of cardinality `ℵ₁`. -/
abbrev Many : Type := (Cardinal.aleph 1).out

/-- The names `c_α` and `d_n`. -/
abbrev Names := Many ⊕ ℕ

/-- The language with these constants only. -/
abbrev Lan := Language.empty[[Names]]

/-- The value of a constant. -/
def val {M : Type*} [Lan.Structure M] (c : Names) : M := (Language.empty.con c : Lan.Constants)

/-- The `c_α` are pairwise different, and the `d_n` are pairwise different. -/
def Th : Lan.Theory := Language.empty.distinctConstantsTheory (Set.range (Sum.inl : Many → Names)) ∪
  Language.empty.distinctConstantsTheory (Set.range (Sum.inr : ℕ → Names))

/-- The formula `x ≠ d_n`. -/
def off (n : ℕ) : Lan.Formula (Fin 1) :=
  ((Term.var 0).equal (Language.empty.con (Sum.inr n : Names)).term).not

/-- The type that says that `x` is none of the `d_n`. -/
def p : Set (Lan.Formula (Fin 1)) := Set.range off

lemma off_iff {M : Type*} [Lan.Structure M] (n : ℕ) (a : Fin 1 → M) :
    (off n).Realize a ↔ a 0 ≠ (val (Sum.inr n) : M) := by
  simp [off, val, Formula.realize_not, Formula.realize_equal]

lemma model_iff {M : Type*} [Lan.Structure M] : M ⊨ Th ↔
    (∀ a b : Many, (val (.inl a) : M) = val (.inl b) →
      a = b) ∧
    ∀ m n : ℕ, (val (.inr m) : M) = val (.inr n) →
      m = n := by
  rw [Th, Theory.model_union_iff, model_distinctConstantsTheory, model_distinctConstantsTheory]
  simp only [val, Set.InjOn, Set.forall_mem_range, Sum.inl.injEq, Sum.inr.injEq]

/-- `p` is a type of the theory: a set with one more element. -/
lemma isType : IsType Th p := by
  let M := Names ⊕ Unit
  let : Language.empty.Structure M := ⟨fun f => isEmptyElim f,fun r => isEmptyElim r⟩
  let := constantsOn.structure (Sum.inl : Names → M)
  have value (c : Names) : (val c : M) = Sum.inl c := rfl
  have : M ⊨ Th := model_iff.mpr ⟨fun _ _ h => Sum.inl_injective (Sum.inl_injective h),
    fun _ _ h => Sum.inr_injective (Sum.inl_injective h)⟩
  refine isType_of_realises (M := M) (a := fun _ => Sum.inr ()) ?_
  rintro _ ⟨n,rfl⟩
  rw [off_iff, value]; simp

/-- A model that omits `p` is countable, but it contains the values of all `c_α`. -/
lemma notOmitted (M : Type w) [Lan.Structure M] [h : M ⊨ Th] : ¬ Omits M p := by
  intro o
  have all (x : M) : ∃ n : ℕ, (val (.inr n) : M) = x := by
    by_contra! n
    refine o ⟨fun _ => x,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (off_iff k _).mpr (n k).symm
  have : Countable M := (Function.Surjective.countable (f := fun n : ℕ =>
    (val (.inr n) : M)) all)
  have : Countable Many := Function.Injective.countable (fun a b e => (model_iff.mp h).1 a b e)
  have := mk_le_aleph0_iff.mpr this
  rw [mk_out] at this
  exact absurd this (not_le.mpr aleph0_lt_aleph_one)

/-- `p` is not isolated: a name that does not occur in the formula can be given a new value. -/
lemma notIsolated : ¬ Isolated Th p := by
  classical
  rintro ⟨φ,⟨M,a,ha⟩,h⟩
  replace ha := ha φ rfl
  have implied (n : ℕ) := h (off n) ⟨n,rfl⟩
  by_cases named : ∃ n : ℕ, (val (.inr n) : M) = a 0
  · obtain ⟨n,hn⟩ := named
    exact (off_iff n a).mp (implied n M a ha) hn.symm
  · push Not at named
    let f : Names → M := val
    let : Language.empty.Structure M := (Language.empty.lhomWithConstants Names).reduct M
    have old : (vars φ).Realize (Sum.elim f a) := BoundedFormula.realize_constantsVarsEquiv.mpr ha
    obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset
      ((vars φ).freeVarFinset.biUnion fun i => Sum.elim (fun c => Sum.elim (fun _ => ∅)
        (fun n : ℕ => ({n} : Finset ℕ)) c) (fun _ => ∅) i)
    let f' := Function.update f (.inr n) (a 0)
    have new : (vars φ).Realize (Sum.elim f' a) := by
      refine (agree _ fun i hi => ?_).mp old
      rcases i with c|i
      · have : c ≠ .inr n := by
          rintro rfl
          exact hn (Finset.mem_biUnion.mpr ⟨_,hi,by simp⟩)
        simp [f', this]
      · rfl
    obtain ⟨inj,inj'⟩ := model_iff.mp M.is_model
    -- the same set with the new value
    let S : Lan.Structure M := @Language.withConstantsStructure Language.empty M _ Names
      (constantsOn.structure f')
    have good : @Theory.Model Lan M S Th := by
      refine (@model_iff M S).mpr ⟨fun x y e => ?_,fun x y e => ?_⟩
      · change f' (.inl x) = f' (.inl y) at e
        simp only [f', ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne] at e
        exact inj x y e
      · change f' (.inr x) = f' (.inr y) at e
        by_cases hx : x = n <;> by_cases hy : y = n
        · rw [hx,hy]
        · subst hx
          have ne : (.inr y : Names) ≠ .inr x := by simpa using hy
          simp only [f', Function.update_self, Function.update_of_ne ne] at e
          exact (named y e.symm).elim
        · subst hy
          have ne : (.inr x : Names) ≠ .inr y := by simpa using hx
          simp only [f', Function.update_self, Function.update_of_ne ne] at e
          exact (named x e).elim
        · have ne : (.inr x : Names) ≠ .inr n := by simpa using hx
          have ne' : (.inr y : Names) ≠ .inr n := by simpa using hy
          simp only [f', Function.update_of_ne ne, Function.update_of_ne ne'] at e
          exact inj' x y e
    let N : Theory.ModelType.{0,0,0} Th := @ModelType.mk Lan Th M S good inferInstance
    have t := implied n N a ((vars_iff f' φ a).mpr new)
    refine (off_iff (M := N) n a).mp t ?_
    exact (Function.update_self (Sum.inr n : Names) (a 0) f).symm

/-- logic.types.false-uncountable.witness, first part: the claim fails for this theory. -/
theorem witness : Th.IsSatisfiable ∧ IsType Th p ∧ ¬ Isolated Th p ∧
    ∀ (M : Type w) [Lan.Structure M] [M ⊨ Th], ¬ Omits M p :=
  ⟨let ⟨M,_⟩ := isType; ⟨M⟩,isType,notIsolated,fun M _ _ => notOmitted M⟩

/-- logic.types.false-uncountable.witness: the counterexample, and what is true. For an uncountable
language a type not implied by fewer formulas than the language has is omitted; the condition is
strictly stronger than not being isolated. -/
theorem certificate :
    (Th.IsSatisfiable ∧ IsType Th p ∧ ¬ Isolated Th p ∧
      ∀ (M : Type w) [Lan.Structure M] [M ⊨ Th], ¬ Omits M p) ∧
    (∀ {L : FirstOrder.Language.{u,v}} {T : L.Theory} {n : ℕ} {q : Set (L.Formula (Fin n))},
      ℵ₀ < L.card → T.IsSatisfiable → ¬ Larger.FewImply T L.card q →
        ∃ M : Theory.ModelType.{u,v,max u v} T, Omits M q) ∧
    (∀ {L : FirstOrder.Language.{u,v}} {T : L.Theory} {n : ℕ} {q : Set (L.Formula (Fin n))},
      ℵ₀ < L.card → ¬ Larger.FewImply T L.card q → ¬ Isolated T q) ∧
    (ℵ₀ < Lan.card ∧ Larger.FewImply Th Lan.card p ∧ ¬ Isolated Th p) := by
  have big : ℵ₀ < Lan.card := by
    rw [card_withConstants]
    refine (aleph0_lt_aleph_one.trans_le ?_).trans_le le_add_self
    simp
  refine ⟨witness,fun big sat no => ?_,fun big no i => no (Larger.fewImply_of_isolated big.le i),
    big,⟨p,?_,isType,fun ψ hψ _ _ h => h ψ hψ⟩,notIsolated⟩
  · obtain ⟨M,_,h⟩ := Larger.omitting big le_rfl sat no
    exact ⟨M,h⟩
  · exact (Set.countable_range off).le_aleph0.trans_lt big

end Arche.Lessons.TypesOfModels.FalseUncountable
