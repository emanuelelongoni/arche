import Arche.Lessons.TypesOfModels.Realising

/-! `logic.types.omitting.proof`. A sentence with constants `c₀, c₁, …` is written as a formula in
variables indexed by `ℕ`; a model with values for the constants is a model with an assignment. -/

namespace Arche.Lessons.TypesOfModels.Omitting
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal
universe u v w
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory}

/-- logic.types.omitting (a): `∃ x φ` follows from the complete theory. -/
theorem isolatedRealised {n : ℕ} (complete : T.IsComplete) {p : Set (L.Formula (Fin n))}
    (iso : Isolated T p) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    ∃ a : Fin n → M, Realises p a := by
  obtain ⟨φ,⟨N,b,hb⟩,h⟩ := iso
  let σ : L.Sentence := (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iExs (Fin n)
  have eval {P : Type _} [L.Structure P] : P ⊨ σ ↔ ∃ a : Fin n → P, φ.Realize a := by
    simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr]
  have eval' : M ⊨ σ ↔ ∃ a : Fin n → M, φ.Realize a := by
    simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr]
  have follows : T ⊨ᵇ σ := (complete.2 σ).resolve_right fun no => by
    have := no.realize_sentence N
    rw [Sentence.realize_not] at this
    exact this (eval.mpr ⟨b,hb φ rfl⟩)
  obtain ⟨a,ha⟩ := eval'.mp (follows.realize_sentence M)
  exact ⟨a,fun ψ hψ => implies (T := T) (h ψ hψ) ha⟩

/-- `θ` implies `σ` for all values of the constants in all models of `T`. -/
def Forces (T : L.Theory) (θ σ : L.Formula ℕ) : Prop :=
  ∀ (M : Theory.ModelType.{u,v,max u v} T) (c : ℕ → M), θ.Realize c → σ.Realize c

/-- logic.types.omitting.proof, step 2: a consistent sentence about the names leaves room for a
violated member of a type that is not isolated. -/
theorem oneMore {n : ℕ} {p : Set (L.Formula (Fin n))} (no : ¬ Isolated T p)
    {θ : L.Formula ℕ} (con : IsType T {θ}) (d : Fin n → ℕ) :
    ∃ ψ ∈ p, IsType T {θ ⊓ (ψ.relabel d).not} := by
  classical
  obtain ⟨M,c,hc⟩ := con
  replace hc := hc θ rfl
  -- `φ(x)` says that some `y` satisfies `θ`, where the constants `dᵢ` have the values `xᵢ`.
  obtain ⟨φ,φ_iff⟩ := projection.{u,v,max u v} θ d
  have cons : IsType T {φ} := ⟨M,c ∘ d,by
    rintro _ rfl
    exact (φ_iff _).mpr ⟨c,hc,fun _ => rfl⟩⟩
  -- As `φ` does not isolate the type, it is compatible with the negation of a member.
  have bad : ∃ ψ ∈ p, ∃ (N : Theory.ModelType.{u,v,max u v} T) (a : Fin n → N),
      φ.Realize a ∧ ¬ ψ.Realize a := by
    by_contra! h
    exact no ⟨φ,cons,h⟩
  obtain ⟨ψ,hψ,N,a,ha,na⟩ := bad
  obtain ⟨v,hv,e⟩ := (φ_iff a).mp ha
  refine ⟨ψ,hψ,N,v,?_⟩
  rintro _ rfl
  rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
    show v ∘ d = a from funext fun i => (e i).symm]
  exact ⟨hv,na⟩

/-- The three kinds of requirements on the sequence of sentences. -/
inductive Demand (L : FirstOrder.Language.{u,v}) {ι : Type} (n : ι → ℕ)
  | decide (σ : L.Formula ℕ)
  | witness (χ : L.Formula (ℕ ⊕ Fin 1))
  | violate (j : ι) (d : Fin (n j) → ℕ)

/-- What a sentence must imply to meet a requirement. -/
def Meets {ι : Type} {n : ι → ℕ} (T : L.Theory) (p : ∀ j, Set (L.Formula (Fin (n j))))
    (θ : L.Formula ℕ) : Demand L n → Prop
  | .decide σ => Forces T θ σ ∨ Forces T θ σ.not
  | .witness χ => Forces T θ (exOne χ).not ∨
      ∃ c : ℕ, Forces T θ (χ.relabel (Sum.elim id fun _ => c))
  | .violate j d => ∃ ψ ∈ p j, Forces T θ (ψ.relabel d).not

/-- logic.types.omitting.proof, step 3: each single requirement can be met. -/
lemma meet {ι : Type} {n : ι → ℕ} {p : ∀ j, Set (L.Formula (Fin (n j)))}
    (no : ∀ j, ¬ Isolated T (p j)) (r : Demand L n) (θ : L.Formula ℕ) (con : IsType T {θ}) :
    ∃ θ', IsType T {θ'} ∧ Forces T θ' θ ∧ Meets T p θ' r := by
  classical
  have left (σ : L.Formula ℕ) : Forces T (θ ⊓ σ) θ := fun _ _ h => (Formula.realize_inf.mp h).1
  have right (σ : L.Formula ℕ) : Forces T (θ ⊓ σ) σ := fun _ _ h => (Formula.realize_inf.mp h).2
  cases r with
  | decide σ =>
    obtain ⟨M,c,hc⟩ := con
    by_cases h : σ.Realize c
    · exact ⟨θ ⊓ σ,⟨M,c,by rintro _ rfl; exact Formula.realize_inf.mpr ⟨hc θ rfl,h⟩⟩,left _,
        .inl (right _)⟩
    · exact ⟨θ ⊓ σ.not,⟨M,c,by rintro _ rfl; exact Formula.realize_inf.mpr ⟨hc θ rfl,h⟩⟩,left _,
        .inr (right _)⟩
  | witness χ =>
    by_cases h : IsType T {θ ⊓ exOne χ}
    · obtain ⟨M,c,hc⟩ := h
      obtain ⟨h1,h2⟩ := Formula.realize_inf.mp (hc _ rfl)
      obtain ⟨y,hy⟩ := (exOne_iff χ c).mp h2
      -- a constant that has not been used
      let used := θ.freeVarFinset ∪ χ.freeVarFinset.biUnion
        fun i => Sum.elim (fun k => {k}) (fun _ => ∅) i
      obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset used
      have θk : θ.Realize (Function.update c k y) := by
        refine (agree θ fun i hi => ?_).mp h1
        have : i ≠ k := fun e => hk (e ▸ Finset.mem_union_left _ hi)
        simp [this]
      have χk : χ.Realize (Sum.elim (Function.update c k y) fun _ => y) := by
        refine (agree χ fun i hi => ?_).mp hy
        rcases i with i|i
        · have : i ≠ k := fun e => hk (e ▸ Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨_,hi,by simp⟩))
          simp [this]
        · rfl
      refine ⟨θ ⊓ χ.relabel (Sum.elim id fun _ => k),
        ⟨M,Function.update c k y,?_⟩,left _,.inr ⟨k,right _⟩⟩
      rintro _ rfl
      refine Formula.realize_inf.mpr ⟨θk,?_⟩
      rw [Formula.realize_relabel]
      convert χk using 1
      ext (i|i) <;> simp
    · refine ⟨θ,con,fun _ _ h => h,.inl fun M c hc => ?_⟩
      rw [Formula.realize_not]
      exact fun e => h ⟨M,c,by rintro _ rfl; exact Formula.realize_inf.mpr ⟨hc,e⟩⟩
  | violate j d =>
    obtain ⟨ψ,hψ,h⟩ := oneMore (no j) con d
    exact ⟨_,h,left _,ψ,hψ,right _⟩

/-- Formulas of a countable language in countably many variables are countable. -/
lemma countable_formulas (hL : L.card ≤ ℵ₀) (α : Type*) [Countable α] :
    Countable (L.Formula α) := by
  have : #(Σ n, L.BoundedFormula α n) ≤ ℵ₀ := by
    refine BoundedFormula.card_le.trans (max_le le_rfl (add_le_aleph0.mpr ⟨?_,?_⟩))
    · exact lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr inferInstance)
    · exact lift_le_aleph0.mpr hL
  have := mk_le_aleph0_iff.mp this
  exact Function.Injective.countable (f := fun φ : L.Formula α =>
    (⟨0,φ⟩ : Σ n, L.BoundedFormula α n)) fun _ _ e => by simpa using e

/-- logic.types.omitting.proof, step 3: the sequence of sentences. -/
theorem sequence (sat : T.IsSatisfiable) (hL : L.card ≤ ℵ₀) {ι : Type} [Countable ι] {n : ι → ℕ}
    {p : ∀ j, Set (L.Formula (Fin (n j)))} (no : ∀ j, ¬ Isolated T (p j)) :
    ∃ θ : ℕ → L.Formula ℕ, (∀ k, IsType T {θ k}) ∧ (∀ k l, k ≤ l → Forces T (θ l) (θ k)) ∧
      (∀ σ : L.Formula ℕ, ∃ k, Forces T (θ k) σ ∨ Forces T (θ k) σ.not) ∧
      (∀ χ : L.Formula (ℕ ⊕ Fin 1), (∃ k, Forces T (θ k) (exOne χ)) →
        ∃ m, ∃ c : ℕ, Forces T (θ m) (χ.relabel (Sum.elim id fun _ => c))) ∧
      ∀ j (d : Fin (n j) → ℕ), ∃ ψ ∈ p j, ∃ k, Forces T (θ k) (ψ.relabel d).not := by
  have := countable_formulas hL ℕ
  have := countable_formulas hL (ℕ ⊕ Fin 1)
  have : Countable (Demand L n) := by
    let f : Demand L n → L.Formula ℕ ⊕ L.Formula (ℕ ⊕ Fin 1) ⊕ Σ j, Fin (n j) → ℕ
      | .decide σ => .inl σ
      | .witness χ => .inr (.inl χ)
      | .violate j d => .inr (.inr ⟨j,d⟩)
    refine Function.Injective.countable (f := f) ?_
    rintro (_|_|⟨_,_⟩) (_|_|⟨_,_⟩) h <;> simp_all [f]
  have : Nonempty (Demand L n) := ⟨.decide ⊥⟩
  obtain ⟨r,hr⟩ := exists_surjective_nat (Demand L n)
  choose! next con le ok using fun r θ => meet no (T := T) (p := p) r θ
  let θ : ℕ → L.Formula ℕ := fun k => Nat.rec ⊤ (fun k φ => next (r k) φ) k
  have cons (k) : IsType T {θ k} := by
    induction k with
    | zero =>
      obtain ⟨M⟩ := sat
      exact ⟨M,fun _ => Classical.arbitrary M,by rintro _ rfl; exact Formula.realize_top.mpr trivial⟩
    | succ k ih => exact con _ _ ih
  have mono (k l) (h : k ≤ l) : Forces T (θ l) (θ k) := by
    induction l, h using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ l _ ih => exact fun M c h => ih M c (le (r l) (θ l) (cons l) M c h)
  have met (q : Demand L n) : ∃ k, Meets T p (θ k) q := by
    obtain ⟨k,rfl⟩ := hr q
    exact ⟨k+1,ok (r k) (θ k) (cons k)⟩
  refine ⟨θ,cons,mono,fun σ => met (.decide σ),fun χ ⟨k,hk⟩ => ?_,fun j d => ?_⟩
  · obtain ⟨m,h|h⟩ := met (.witness χ)
    · -- a later sentence would be contradictory
      obtain ⟨M,c,hc⟩ := cons (max k m)
      have t := hc _ rfl
      exact (Formula.realize_not.mp (h M c (mono m _ (le_max_right _ _) M c t))
        (hk M c (mono k _ (le_max_left _ _) M c t))).elim
    · exact ⟨m,h⟩
  · obtain ⟨k,ψ,hψ,h⟩ := met (.violate j d)
    exact ⟨ψ,hψ,k,h⟩

/-- logic.types.omitting.proof, step 4: if each true existential sentence about the names has a
named witness, the values of the names form an elementary substructure. -/
theorem namesElementary {β : Type*} {N : Type*} [L.Structure N] (c : β → N)
    (wit : ∀ (χ : L.Formula (β ⊕ Fin 1)) (y : N), χ.Realize (Sum.elim c fun _ => y) →
      ∃ k : β, χ.Realize (Sum.elim c fun _ => c k)) :
    ∃ E : L.ElementarySubstructure N, (E : Set N) = Set.range c := by
  have closed {k : ℕ} (f : L.Functions k) (x : Fin k → N) (hx : ∀ i, x i ∈ Set.range c) :
      Structure.funMap f x ∈ Set.range c := by
    choose d hd using hx
    let χ : L.Formula (β ⊕ Fin 1) := (Term.var (.inr 0)).equal (.func f fun i => .var (.inl (d i)))
    have eval (y : N) : χ.Realize (Sum.elim c fun _ => y) ↔ y = Structure.funMap f x := by
      simp only [χ, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Term.realize_func,
        Sum.elim_inl, hd]
    obtain ⟨m,hm⟩ := wit χ _ ((eval _).mpr rfl)
    exact ⟨m,(eval _).mp hm⟩
  let S : L.Substructure N := ⟨Set.range c,closed⟩
  have elem : S.IsElementary := S.isElementary_of_exists fun k φ x a ha => by
    choose d hd using fun i => (x i).property
    let χ : L.Formula (β ⊕ Fin 1) := φ.toFormula.relabel
      (Sum.elim Empty.elim (Fin.snoc (fun i => Sum.inl (d i)) (Sum.inr 0) : Fin (k+1) → β ⊕ Fin 1))
    have eval (y : N) : χ.Realize (Sum.elim c fun _ => y) ↔
        φ.Realize default (Fin.snoc ((↑) ∘ x) y : _ → N) := by
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      refine iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [hd]
    obtain ⟨m,hm⟩ := wit χ a ((eval a).mpr ha)
    exact ⟨⟨c m,m,rfl⟩,(eval _).mp hm⟩
  exact ⟨⟨S,elem⟩,rfl⟩

/-- logic.types.omitting (b), step 4: the values of the constants form the model. -/
theorem omitting (sat : T.IsSatisfiable) (hL : L.card ≤ ℵ₀) {ι : Type} [Countable ι] {n : ι → ℕ}
    (p : ∀ j, Set (L.Formula (Fin (n j)))) (no : ∀ j, ¬ Isolated T (p j)) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ ∀ j, Omits M (p j) := by
  classical
  obtain ⟨θ,con,le,first,second,third⟩ := sequence sat hL no
  obtain ⟨N,c,hc⟩ := Realising.compact (T := T) θ (fun t => by
    obtain ⟨M,a,ha⟩ := con (t.sup id)
    exact ⟨M,inferInstance,inferInstance,inferInstance,a,fun k hk =>
      le k _ (Finset.le_sup (f := id) hk) M a (ha _ rfl)⟩)
  have wit (χ : L.Formula (ℕ ⊕ Fin 1)) (y : N) (hy : χ.Realize (Sum.elim c fun _ => y)) :
      ∃ k : ℕ, χ.Realize (Sum.elim c fun _ => c k) := by
    -- the sentence is true in `N`, so some `θ k` implies it, and a later one names a witness
    obtain ⟨k,hk⟩ := first (exOne χ)
    have yes := hk.resolve_right fun h =>
      Formula.realize_not.mp (h N c (hc k)) ((exOne_iff χ c).mpr ⟨y,hy⟩)
    obtain ⟨l,m,h⟩ := second χ ⟨k,yes⟩
    refine ⟨m,?_⟩
    have := h N c (hc l)
    rw [Formula.realize_relabel] at this
    convert this using 1
    ext (i|i) <;> rfl
  obtain ⟨E,hE⟩ := namesElementary c wit
  have : E ⊨ T := (E.theory_model_iff T).mpr inferInstance
  refine ⟨ModelType.of T E,(hE ▸ Set.countable_range c : (E : Set N).Countable).to_subtype,fun j => ?_⟩
  rintro ⟨a,ha⟩
  have named (x : E) : ∃ k, c k = x := by
    have : (x : N) ∈ (E : Set N) := x.property
    rwa [hE] at this
  choose d hd using fun i => named (a i)
  obtain ⟨ψ,hψ,k,h⟩ := third j d
  have := h N c (hc k)
  rw [Formula.realize_not, Formula.realize_relabel, show c ∘ d = E.subtype ∘ a from funext hd] at this
  exact this ((E.subtype.map_formula ψ a).mpr (ha ψ hψ))

/-- logic.types.omitting.proof: both parts. -/
theorem certificate (sat : T.IsSatisfiable) :
    (∀ {n : ℕ} (p : Set (L.Formula (Fin n))), T.IsComplete → Isolated T p →
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], ∃ a : Fin n → M, Realises p a) ∧
    (L.card ≤ ℵ₀ → ∀ {ι : Type} [Countable ι] {n : ι → ℕ} (p : ∀ j, Set (L.Formula (Fin (n j)))),
      (∀ j, ¬ Isolated T (p j)) →
      ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ ∀ j, Omits M (p j)) :=
  ⟨fun _ c i M _ _ _ => isolatedRealised c i M,fun hL _ _ _ p no => omitting sat hL p no⟩

end Arche.Lessons.TypesOfModels.Omitting
