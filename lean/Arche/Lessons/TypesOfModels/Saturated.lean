import Arche.Lessons.TypesOfModels.Realising

/-! `logic.types.saturated.proof`: back and forth with types, and the elementary chain. -/

namespace Arche.Lessons.TypesOfModels.Saturated
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal
universe u v w w'
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory}

/-- Each finite part of the set `q` of formulas `ψ(a,y)` has a solution `y`. -/
def Solvable {α : Type*} {M : Type*} [L.Structure M] (a : α → M) (q : Set (L.Formula (α ⊕ Fin 1))) : Prop :=
  ∀ s : Finset (L.Formula (α ⊕ Fin 1)), (s : Set _) ⊆ q →
    ∃ y : M, ∀ ψ ∈ s, ψ.Realize (Sum.elim a fun _ => y)

section
variable {M : Type w} [L.Structure M] [Nonempty M] {α : Type w'}

/-- Formulas `ψ(a,y)` with finitely many parameters `a` as a type over the set of their values. -/
lemma toOver (a : α → M) {q : Set (L.Formula (α ⊕ Fin 1))} (h : Solvable a q) :
    ∃ p : Set (L[[Set.range a]].Formula (Fin 1)), IsType (theoryOver L (Set.range a)) p ∧
      ∀ ψ ∈ q, ∃ φ ∈ p, vars φ = ψ.relabel (Sum.map (Set.rangeFactorization a) id) := by
  classical
  choose back hback using vars_surjective (L := L) (A := Set.range a) (α := Fin 1)
  let g (ψ : L.Formula (α ⊕ Fin 1)) := back (ψ.relabel (Sum.map (Set.rangeFactorization a) id))
  refine ⟨g '' q,Realising.over_iff.mpr fun s hs => ?_,fun ψ hψ => ⟨g ψ,⟨ψ,hψ,rfl⟩,hback _⟩⟩
  obtain ⟨t,ht,rfl⟩ := Finset.subset_set_image_iff.mp hs
  obtain ⟨y,hy⟩ := h t ht
  refine ⟨fun _ => y,fun φ hφ => ?_⟩
  obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hφ
  rw [vars_set, hback, Formula.realize_relabel]
  convert hy ψ hψ using 1
  ext (i|i) <;> rfl

/-- An `ω`-saturated structure solves each finitely solvable set over a finite tuple. -/
lemma solve (sat : OmegaSaturated L M) [Finite α] (a : α → M) {q : Set (L.Formula (α ⊕ Fin 1))}
    (h : Solvable a q) : ∃ y : M, ∀ ψ ∈ q, ψ.Realize (Sum.elim a fun _ => y) := by
  obtain ⟨p,⟨N,b,hb⟩,hp⟩ := toOver a h
  obtain ⟨y,hy⟩ := sat (Set.range a) (Set.finite_range a) (tp _ b) (isComplete_tp b)
  refine ⟨y 0,fun ψ hψ => ?_⟩
  obtain ⟨φ,hφ,e⟩ := hp ψ hψ
  have := (vars_set φ y).mp (hy φ (hb φ hφ))
  rw [e, Formula.realize_relabel] at this
  convert this using 1
  ext (i|i)
  · rfl
  · exact congrArg y (Subsingleton.elim _ _)

omit [Nonempty M] in
/-- It is enough to solve finitely solvable sets over finite tuples. -/
lemma saturated_of_solve (h : ∀ (m : ℕ) (a : Fin m → M) (q : Set (L.Formula (Fin m ⊕ Fin 1))),
    Solvable a q → ∃ y : M, ∀ ψ ∈ q, ψ.Realize (Sum.elim a fun _ => y)) :
    OmegaSaturated L M := by
  classical
  intro A fin p hp
  obtain ⟨m,⟨e⟩⟩ := @Finite.exists_equiv_fin A fin.to_subtype
  let g (φ : L[[A]].Formula (Fin 1)) : L.Formula (Fin m ⊕ Fin 1) := (vars φ).relabel (Sum.map e id)
  have eval (φ) (y : M) : (g φ).Realize (Sum.elim (fun i => (e.symm i : M)) fun _ => y) ↔
      φ.Realize fun _ => y := by
    rw [vars_set, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i|i <;> simp
  obtain ⟨y,hy⟩ := h m (fun i => e.symm i) (g '' p) (fun s hs => by
    obtain ⟨t,ht,rfl⟩ := Finset.subset_set_image_iff.mp hs
    obtain ⟨b,hb⟩ := Realising.finitePart hp.1 t ht
    refine ⟨b 0,fun ψ hψ => ?_⟩
    obtain ⟨φ,hφ,rfl⟩ := Finset.mem_image.mp hψ
    refine (eval φ _).mpr ?_
    convert hb φ hφ using 1
    exact funext fun i => congrArg b (Subsingleton.elim _ _))
  exact ⟨fun _ => y,fun φ hφ => (eval φ y).mp (hy _ ⟨φ,hφ,rfl⟩)⟩
end

section
variable {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N] [Nonempty N]

/-- logic.types.saturated.proof, step 1: tuples of the same type, and one more element. -/
theorem oneMore {α : Type*} [Finite α] (sat : OmegaSaturated L N) {a : α → M} {b : α → N}
    (h : tp L a = tp L b) (a' : M) :
    ∃ b' : N, tp L (Sum.elim a fun _ : Fin 1 => a') = tp L (Sum.elim b fun _ : Fin 1 => b') := by
  let q := tp L (Sum.elim a fun _ : Fin 1 => a')
  have fin : Solvable b q := by
    intro s hs
    -- the conjunction `φ` of finitely many members
    let φ : L.Formula (α ⊕ Fin 1) := s.toList.foldr (· ⊓ ·) ⊤
    have val {P : Type _} [L.Structure P] (z : α ⊕ Fin 1 → P) :
        φ.Realize z ↔ ∀ ψ ∈ s, ψ.Realize z := by
      simp only [φ, Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList]
    have val' (z : α ⊕ Fin 1 → N) : φ.Realize z ↔ ∀ ψ ∈ s, ψ.Realize z := by
      simp only [φ, Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList]
    have ex : exOne φ ∈ tp L a := (exOne_iff φ a).mpr ⟨a',(val _).mpr fun ψ hψ => hs hψ⟩
    rw [h] at ex
    obtain ⟨y,hy⟩ := (exOne_iff φ b).mp ex
    exact ⟨y,(val' _).mp hy⟩
  obtain ⟨b',hb'⟩ := solve sat b fin
  exact ⟨b',eq_tp (p := q) (fun φ => em (φ.Realize (Sum.elim a fun _ => a'))) hb'⟩
end

/-- A correspondence between all elements that preserves formulas is an isomorphism. -/
lemma isomorphism {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N] {ι : Type*}
    {a : ι → M} {b : ι → N} (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : tp L a = tp L b) : ∃ e : M ≃[L] N, ∀ i, e (a i) = b i := by
  have same (φ : L.Formula ι) : φ.Realize a ↔ φ.Realize b := Set.ext_iff.mp h φ
  have eq (i j) : a i = a j ↔ b i = b j := by
    simpa [Formula.realize_equal] using same ((Term.var i).equal (Term.var j))
  choose r hr using ha
  let f : M → N := fun x => b (r x)
  have fa (i) : f (a i) = b i := (eq _ _).mp (hr _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      have := (eq _ _).mpr e
      rwa [hr, hr] at this
    · intro y
      obtain ⟨i,rfl⟩ := hb y
      exact ⟨a i,fa i⟩
  refine ⟨⟨_root_.Equiv.ofBijective f bij,fun {n} g x => ?_,fun {n} R x => ?_⟩,fa⟩
  · have := same ((Term.var (r (Structure.funMap g x))).equal
      (.func g fun i => .var (r (x i))))
    simp only [Formula.realize_equal, Term.realize_var, Term.realize_func, hr, true_iff] at this
    exact this
  · have := same (R.formula fun i => Term.var (r (x i)))
    simp only [Formula.realize_rel, Term.realize_var, hr] at this
    exact this.symm

section
variable {M : Type w} [L.Structure M] [Nonempty M] {N : Type w'} [L.Structure N] [Nonempty N]

/-- Finitely many pairs that respect all formulas. -/
def Good (L : FirstOrder.Language.{u,v}) {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    (s : Finset (M × N)) : Prop :=
  tp L (fun p : s => p.val.1) = tp L (fun p : s => p.val.2)

omit [Nonempty M] [Nonempty N] in
lemma good_insert [DecidableEq (M × N)] {s : Finset (M × N)} {x : M} {y : N}
    (h : tp L (Sum.elim (fun p : s => p.val.1) fun _ : Fin 1 => x) =
      tp L (Sum.elim (fun p : s => p.val.2) fun _ : Fin 1 => y)) : Good L (insert (x,y) s) := by
  let g (p : ↥(insert (x,y) s)) : s ⊕ Fin 1 := if h : p.val ∈ s then .inl ⟨p,h⟩ else .inr 0
  have last (p : ↥(insert (x,y) s)) (h : p.val ∉ s) : p.val = (x,y) :=
    (Finset.mem_insert.mp p.property).resolve_right h
  have e1 : (Sum.elim (fun p : s => p.val.1) fun _ : Fin 1 => x) ∘ g = fun p => p.val.1 := by
    ext p; by_cases h : p.val ∈ s
    · simp [g, h]
    · simp [g, last p h, show (x,y) ∉ s from last p h ▸ h]
  have e2 : (Sum.elim (fun p : s => p.val.2) fun _ : Fin 1 => y) ∘ g = fun p => p.val.2 := by
    ext p; by_cases h : p.val ∈ s
    · simp [g, h]
    · simp [g, last p h, show (x,y) ∉ s from last p h ▸ h]
  ext φ
  have := Set.ext_iff.mp h (φ.relabel g)
  simp only [tp, Set.mem_ofPred_eq, Formula.realize_relabel, e1, e2] at this
  exact this

/-- logic.types.saturated.proof, step 2: extend alternately on both sides. -/
theorem unique [Countable M] [Countable N] (sm : OmegaSaturated L M) (sn : OmegaSaturated L N)
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) (h : tp L a = tp L b) :
    ∃ e : M ≃[L] N, ∀ i, e (a i) = b i := by
  classical
  obtain ⟨x,hx⟩ := exists_surjective_nat M
  obtain ⟨y,hy⟩ := exists_surjective_nat N
  have forth (s : Finset (M × N)) (m : M) (hs : Good L s) : ∃ k, Good L (insert (m,k) s) :=
    let ⟨k,hk⟩ := oneMore sn hs m
    ⟨k,good_insert hk⟩
  have back (s : Finset (M × N)) (k : N) (hs : Good L s) : ∃ m, Good L (insert (m,k) s) :=
    let ⟨m,hm⟩ := oneMore sm hs.symm k
    ⟨m,good_insert hm.symm⟩
  choose! f hf using forth
  choose! g hg using back
  let first (k : ℕ) (s : Finset (M × N)) := insert (x k,f s (x k)) s
  let step (k : ℕ) (s : Finset (M × N)) := insert (g (first k s) (y k),y k) (first k s)
  let start : Finset (M × N) := Finset.univ.image fun i => (a i,b i)
  let S : ℕ → Finset (M × N) := fun k => Nat.rec start step k
  have good (k) : Good L (S k) := by
    induction k with
    | zero =>
      choose r hr using fun p : start => Finset.mem_image.mp p.property
      ext φ
      have := Set.ext_iff.mp h (φ.relabel r)
      simp only [tp, Set.mem_ofPred_eq, Formula.realize_relabel] at this
      rw [show a ∘ r = fun p => p.val.1 from funext fun p => congrArg Prod.fst (hr p).2,
        show b ∘ r = fun p => p.val.2 from funext fun p => congrArg Prod.snd (hr p).2] at this
      exact this
    | succ k ih => exact hg _ _ (hf _ _ ih)
  have mono : Monotone S := monotone_nat_of_le_succ fun k =>
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  -- the union of the finite maps
  let U := {p : M × N // ∃ k, p ∈ S k}
  have all : tp L (fun p : U => p.val.1) = tp L (fun p : U => p.val.2) := by
    ext φ
    choose r hr using fun p : U => p.property
    let k := φ.freeVarFinset.sup r
    have inS (p : φ.freeVarFinset) : p.val.val ∈ S k := mono (Finset.le_sup p.property) (hr p)
    let i (p : φ.freeVarFinset) : S k := ⟨p.val.val,inS p⟩
    have := Set.ext_iff.mp (good k) (BoundedFormula.restrictFreeVar φ i)
    exact (BoundedFormula.realize_restrictFreeVar (f := i) (v := fun p : S k => p.val.1)
      (fun p : U => p.val.1) (fun _ => rfl)).symm.trans
      (this.trans (BoundedFormula.realize_restrictFreeVar (f := i) (v := fun p : S k => p.val.2)
        (fun p : U => p.val.2) (fun _ => rfl)))
  obtain ⟨e,he⟩ := isomorphism (a := fun p : U => p.val.1) (b := fun p : U => p.val.2)
    (fun m => by
      obtain ⟨k,rfl⟩ := hx m
      exact ⟨⟨(_,_),k+1,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,rfl⟩)
    (fun m => by
      obtain ⟨k,rfl⟩ := hy m
      exact ⟨⟨(_,_),k+1,Finset.mem_insert_self _ _⟩,rfl⟩) all
  exact ⟨e,fun i => he ⟨(a i,b i),0,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

omit [Nonempty M] [Nonempty N] in
/-- For the empty tuple the assumption is elementary equivalence. -/
lemma tp_empty (a : Fin 0 → M) (b : Fin 0 → N) : tp L a = tp L b ↔ M ≅[L] N := by
  rw [elementarilyEquivalent_iff]
  have move {P : Type _} [L.Structure P] (φ : L.Formula (Fin 0)) (c : Fin 0 → P) :
      φ.Realize c ↔ P ⊨ (φ.relabel Fin.elim0 : L.Sentence) := by
    rw [Sentence.Realize, Formula.realize_relabel, Subsingleton.elim c]
  have move' (φ : L.Formula (Fin 0)) (c : Fin 0 → N) :
      φ.Realize c ↔ N ⊨ (φ.relabel Fin.elim0 : L.Sentence) := by
    rw [Sentence.Realize, Formula.realize_relabel, Subsingleton.elim c]
  constructor
  · intro h σ
    have := Set.ext_iff.mp h (σ.relabel Empty.elim)
    simp only [tp, Set.mem_ofPred_eq, Formula.realize_relabel] at this
    rw [Subsingleton.elim (a ∘ _) default, Subsingleton.elim (b ∘ _) default] at this
    exact this
  · intro h
    ext φ
    exact (move φ a).trans ((h _).trans (move' φ b).symm)
end
/-- Two models of a complete theory satisfy the same sentences. -/
lemma equivalent (complete : T.IsComplete) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    (N : Type w') [L.Structure N] [Nonempty N] [N ⊨ T] : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr fun φ =>
    (complete.realize_sentence_iff φ M).trans (complete.realize_sentence_iff φ N).symm

/-- logic.types.saturated.proof, step 3: an `ω`-saturated model realises all types without
parameters, one coordinate after the other. -/
lemma universal (complete : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (sat : OmegaSaturated L M) {N : Type w'} [L.Structure N] [Nonempty N] [N ⊨ T] {n : ℕ}
    (b : Fin n → N) : ∃ a : Fin n → M, tp L b = tp L a := by
  induction n with
  | zero => exact ⟨Fin.elim0,(tp_empty _ _).mpr (equivalent complete N M)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (Fin.init b)
    obtain ⟨y,hy⟩ := oneMore sat ha (b (Fin.last n))
    refine ⟨Fin.snoc a y,?_⟩
    let g : Fin (n+1) → Fin n ⊕ Fin 1 := Fin.snoc Sum.inl (Sum.inr 0)
    ext φ
    have := Set.ext_iff.mp hy (φ.relabel g)
    simp only [tp, Set.mem_ofPred_eq, Formula.realize_relabel] at this ⊢
    convert this using 2
    · refine funext (Fin.lastCases ?_ fun i => ?_) <;> simp [g, Fin.init]
    · refine funext (Fin.lastCases ?_ fun i => ?_) <;> simp [g]

/-- logic.types.saturated.proof, step 3: a countable model has a countable elementary extension
that solves all finitely solvable sets over its finite tuples. -/
lemma extend (hL : L.card ≤ ℵ₀) (count : ∀ n, 1 ≤ n → Countable (Sn T n))
    (M : Theory.ModelType.{u,v,max u v} T) [Countable M] [Infinite M] :
    ∃ (N : Theory.ModelType.{u,v,max u v} T) (f : M ↪ₑ[L] N), Countable N ∧
      ∀ (m : ℕ) (a : Fin m → M) (q : Set (L.Formula (Fin m ⊕ Fin 1))), Solvable a q →
        ∃ y : N, ∀ ψ ∈ q, ψ.Realize (Sum.elim (f ∘ a) fun _ => y) := by
  classical
  obtain ⟨N,_,f,hf⟩ := Realising.extension L M
  have : N ⊨ T := (f.theory_model_iff T).mp inferInstance
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  have : Infinite N := Infinite.of_injective f f.injective
  -- a type over the tuple `a` is determined by a type in `S (m+1)`
  let P (k : Σ m, (Fin m → M) × Sn T (m+1)) (y : N) : Prop :=
    T.typeOf (Fin.snoc (f ∘ k.2.1) y : Fin (k.1+1) → N) = k.2.2
  have few (m : ℕ) : Countable (Sn T (m+1)) := count _ (Nat.le_add_left _ _)
  let Y : Set N := Set.range f ∪ Set.range fun k => Classical.epsilon (P k)
  have cY : Y.Countable := (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨E,hE,cE⟩ := down hL Y cY
  have : E ⊨ T := (E.theory_model_iff T).mpr inferInstance
  have inE (x : M) : f x ∈ E := hE (.inl ⟨x,rfl⟩)
  let g : M ↪ₑ[L] E := ⟨fun x => ⟨f x,inE x⟩,fun n φ x => by
    rw [← E.subtype.map_formula, ← f.map_formula]; rfl⟩
  refine ⟨ModelType.of T E,g,cE,fun m a q h => ?_⟩
  obtain ⟨p,hp,sub⟩ := toOver a h
  obtain ⟨b,hb⟩ := hf _ _ p hp
  let k : Σ m, (Fin m → M) × Sn T (m+1) := ⟨m,a,T.typeOf (Fin.snoc (f ∘ a) (b 0) : Fin (m+1) → N)⟩
  have hy : P k (Classical.epsilon (P k)) := Classical.epsilon_spec (p := P k) ⟨b 0,rfl⟩
  have mem : Classical.epsilon (P k) ∈ E := hE (.inr ⟨k,rfl⟩)
  refine ⟨⟨_,mem⟩,fun ψ hψ => ?_⟩
  obtain ⟨φ,hφ,e⟩ := sub ψ hψ
  have one := hb φ hφ
  rw [e, Formula.realize_relabel] at one
  -- the two solutions have the same type over the tuple
  let r : Fin m ⊕ Fin 1 → Fin (m+1) := Sum.elim Fin.castSucc fun _ => Fin.last m
  have same := Set.ext_iff.mp (congrArg forms hy) (ψ.relabel r)
  rw [tp_forms] at same
  simp only [k, tp_forms, tp, Set.mem_ofPred_eq, Formula.realize_relabel] at same
  have two := same.mpr (by
    convert one using 1
    ext (i|i)
    · simp [r]
    · simpa [r] using congrArg b (Subsingleton.elim _ _))
  refine (E.subtype.map_formula ψ _).mp ?_
  convert two using 1
  ext (i|i)
  · simp [r]; rfl
  · simp [r]; rfl

/-- logic.types.saturated.proof, step 3: the union of the chain is `ω`-saturated. -/
lemma existence (hL : L.card ≤ ℵ₀) (complete : T.IsComplete)
    (inf : ∃ M : Theory.ModelType.{u,v,max u v} T, Infinite M)
    (count : ∀ n, 1 ≤ n → Countable (Sn T n)) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ OmegaSaturated L M := by
  obtain ⟨A,_⟩ := inf
  have large (M : Theory.ModelType.{u,v,max u v} T) : Infinite M :=
    (equivalent complete A M).infinite_iff.mp inferInstance
  obtain ⟨S,_,cS⟩ := down hL (∅ : Set A) Set.countable_empty
  have : S ⊨ T := (S.theory_model_iff T).mpr inferInstance
  let Stage := {M : Theory.ModelType.{u,v,max u v} T // Countable M}
  have next (M : Stage) : ∃ (N : Stage) (f : M.val ↪ₑ[L] N.val), ∀ (m : ℕ) (a : Fin m → M.val)
      (q : Set (L.Formula (Fin m ⊕ Fin 1))), Solvable a q →
        ∃ y : N.val, ∀ ψ ∈ q, ψ.Realize (Sum.elim (f ∘ a) fun _ => y) := by
    have := M.property
    have := large M.val
    obtain ⟨N,f,c,h⟩ := extend hL count M.val
    exact ⟨⟨N,c⟩,f,h⟩
  choose N f hf using next
  let G : ℕ → Stage := fun k => Nat.rec ⟨ModelType.of T S,cS⟩ (fun _ M => N M) k
  obtain ⟨U,_,g,hg,all⟩ := chain (L := L) (G := fun k => (G k).val) fun k => f (G k)
  have : U ⊨ T := ((g 0).theory_model_iff T).mp inferInstance
  have : Nonempty U := ⟨g 0 (Classical.arbitrary _)⟩
  have small (k : ℕ) : Countable (G k).val := (G k).property
  refine ⟨ModelType.of T U,?_,?_⟩
  · exact Function.Surjective.countable (f := fun z : Σ k, (G k).val => g z.1 z.2)
      fun y => let ⟨k,x,h⟩ := all y; ⟨⟨k,x⟩,h⟩
  · refine saturated_of_solve (M := U) fun m a q h => ?_
    -- the finitely many parameters lie in one member of the chain
    have up (k l) (le : k ≤ l) (x : (G k).val) : ∃ z : (G l).val, g l z = g k x := by
      induction l, le using Nat.le_induction with
      | base => exact ⟨x,rfl⟩
      | succ l _ ih => obtain ⟨z,hz⟩ := ih; exact ⟨f (G l) z,(hg l z).trans hz⟩
    choose k x hx using fun i => all (a i)
    choose z hz using fun i => up (k i) (Finset.univ.sup k) (Finset.le_sup (Finset.mem_univ i)) (x i)
    let K := Finset.univ.sup k
    have ea : a = g K ∘ z := funext fun i => ((hz i).trans (hx i)).symm
    have solv : Solvable z q := by
      intro s hs
      obtain ⟨y,hy⟩ := h s hs
      let φ : L.Formula (Fin m ⊕ Fin 1) := s.toList.foldr (· ⊓ ·) ⊤
      have val {P : Type _} [L.Structure P] (z : Fin m ⊕ Fin 1 → P) :
          φ.Realize z ↔ ∀ ψ ∈ s, ψ.Realize z := by
        simp only [φ, Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList]
      have : (exOne φ).Realize a := (exOne_iff φ a).mpr ⟨y,(val _).mpr hy⟩
      rw [ea, (g K).map_formula] at this
      obtain ⟨y',hy'⟩ := (exOne_iff φ z).mp this
      exact ⟨y',(val _).mp hy'⟩
    obtain ⟨y,hy⟩ := hf (G K) m z q solv
    refine ⟨g (K+1) y,fun ψ hψ => ?_⟩
    have := ((g (K+1)).map_formula ψ _).mpr (hy ψ hψ)
    refine (iff_of_eq (congrArg _ ?_)).mpr this
    ext (i|i)
    · simp only [ea, Sum.elim_inl, Function.comp_apply]
      exact (hg K (z i)).symm
    · rfl

/-- logic.types.saturated.proof. (a) Uniqueness, for tuples and for the empty tuple;
(b) existence exactly when there are countably many types. -/
theorem certificate :
    (∀ {L : FirstOrder.Language.{u,v}} (M : Type w) [L.Structure M] [Nonempty M] [Countable M]
      (N : Type w') [L.Structure N] [Nonempty N] [Countable N],
      OmegaSaturated L M → OmegaSaturated L N →
        (∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N), tp L a = tp L b →
          ∃ e : M ≃[L] N, ∀ i, e (a i) = b i) ∧ (M ≅[L] N → Nonempty (M ≃[L] N))) ∧
    (∀ {L : FirstOrder.Language.{u,v}} (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      (∃ M : Theory.ModelType.{u,v,max u v} T, Infinite M) →
        ((∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ OmegaSaturated L M) ↔
          ∀ n, 1 ≤ n → Countable (Sn T n))) := by
  refine ⟨fun M _ _ _ N _ _ _ sm sn => ⟨fun n a b h => unique sm sn a b h,fun h => ?_⟩,
    fun {L} T hL complete inf => ⟨?_,existence hL complete inf⟩⟩
  · obtain ⟨e,_⟩ := unique sm sn Fin.elim0 Fin.elim0 ((tp_empty _ _).mpr h)
    exact ⟨e⟩
  · rintro ⟨M,_,sat⟩ n _
    refine Function.Surjective.countable (f := fun a : Fin n → M => T.typeOf a) fun P => ?_
    obtain ⟨N,b,hb⟩ := exists_tuple P
    obtain ⟨a,ha⟩ := universal complete sat b
    exact ⟨a,forms_injective (by rw [tp_forms, hb, ha])⟩

end Arche.Lessons.TypesOfModels.Saturated
