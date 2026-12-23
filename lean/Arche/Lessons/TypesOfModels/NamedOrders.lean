import Arche.Lessons.TypesOfModels.Gluing
import Arche.Lessons.TypesOfModels.Saturated
import Mathlib.ModelTheory.Order

/-! Dense orders with an increasing sequence of names: the theory, the three kinds of models, and
steps 2 and 3 of `x.logic.types.three-models.solution`. -/

namespace Arche.Lessons.TypesOfModels.NamedOrders
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal Gluing
universe u v w

/-- The language with the order and the constants `c₀, c₁, …`. -/
abbrev Lan := Language.order[[ℕ]]

instance : IsOrdered Lan := ⟨Sum.inl leSymb⟩

/-- The constant `c_n`, and its value in a structure. -/
abbrev pt (n : ℕ) : Lan.Constants := Language.order.con n
abbrev val {M : Type u} [Lan.Structure M] (n : ℕ) : M := pt n

/-- Dense order without ends, and `c₀ < c₁ < …`. -/
def Th : Lan.Theory := Lan.dlo ∪ Set.range fun n => Term.lt (pt n).term (pt (n+1)).term

lemma card_le : Lan.card ≤ ℵ₀ := by
  rw [card_withConstants]; simp [one_le_aleph0]

/-- The strict order of a structure. -/
def Lt {M : Type u} [Lan.Structure M] (x y : M) : Prop :=
  ¬ Structure.RelMap (leSymb : Lan.Relations 2) ![y,x]

/-- `x` lies above all `c_n`. -/
def Over {M : Type u} [Lan.Structure M] (x : M) : Prop := ∀ n, Lt (val n) x

/-! A structure may be used with the order that it defines. -/
lemma ordered (M : Type u) [Lan.Structure M] [h : M ⊨ Th] :
    ∃ o : LinearOrder M, @OrderedStructure Lan M _ o.toLE _ := by
  classical
  have : M ⊨ Lan.dlo := h.mono Set.subset_union_left
  let o := Lan.linearOrderOfModels M
  exact ⟨o,inferInstance⟩

section
variable {P : Type u} [LinearOrder P] [Lan.Structure P] [Lan.OrderedStructure P]
variable {Q : Type v} [LinearOrder Q] [Lan.Structure Q] [Lan.OrderedStructure Q]

lemma lt_iff {x y : P} : Lt x y ↔ x < y := by
  rw [Lt, relMap_leSymb]; exact not_le

lemma over_iff {x : P} : Over x ↔ x ∈ Above (val : ℕ → P) := forall_congr' fun _ => lt_iff

lemma model_iff : P ⊨ Th ↔ DenselyOrdered P ∧ NoMinOrder P ∧ NoMaxOrder P ∧
    StrictMono (val : ℕ → P) := by
  have names : (P ⊨ (Set.range fun n => Term.lt (pt n).term (pt (n+1)).term : Lan.Theory)) ↔
      StrictMono (val : ℕ → P) := by
    rw [Theory.model_iff]
    simp only [Set.forall_mem_range, Sentence.Realize, Formula.Realize, Term.realize_lt,
      Term.realize_constants]
    exact ⟨strictMono_nat_of_lt_succ,fun h n => h n.lt_succ_self⟩
  rw [Th, Theory.model_union_iff, names]
  constructor
  · rintro ⟨_,h⟩
    have := noTopOrder_of_dlo Lan P
    have := noBotOrder_of_dlo Lan P
    exact ⟨denselyOrdered_of_dlo Lan P,
      ⟨fun x => (NoBotOrder.exists_not_ge x).imp fun _ => not_le.mp⟩,
      ⟨fun x => (NoTopOrder.exists_not_le x).imp fun _ => not_le.mp⟩,h⟩
  · rintro ⟨_,_,_,h⟩
    exact ⟨inferInstance,h⟩

/-- An isomorphism of orders that respects the names is an isomorphism of structures. -/
def isoOf (e : P ≃o Q) (h : ∀ n, e (val n) = val n) : P ≃[Lan] Q where
  toEquiv := e.toEquiv
  map_fun' := by
    rintro n (f|f) x
    · exact isEmptyElim f
    · match n, f with
      | 0, f =>
        have hx : x = default := Subsingleton.elim _ _
        have hx' : e ∘ x = default := Subsingleton.elim _ _
        subst hx
        change e _ = Structure.funMap _ (e ∘ default)
        rw [hx']; exact h f
      | 1, f => exact isEmptyElim f
      | k+2, f => exact isEmptyElim f
  map_rel' := by
    rintro n (r|r) x
    · obtain ⟨⟩ := r
      exact (relMap_leSymb (L := Lan) (e ∘ x)).trans
        ((e.le_iff_le).trans (relMap_leSymb (L := Lan) x).symm)
    · exact isEmptyElim r

/-- x.logic.types.three-models.solution, step 3: a sentence contains finitely many names, and with
finitely many names all countable models are isomorphic. -/
theorem same_sentence [Countable P] [Countable Q] (hP : P ⊨ Th) (hQ : Q ⊨ Th) (σ : Lan.Sentence)
    (h : P ⊨ σ) : Q ⊨ σ := by
  obtain ⟨_,_,_,cP⟩ := model_iff.mp hP
  obtain ⟨_,_,_,cQ⟩ := model_iff.mp hQ
  have : Nonempty P := ⟨val 0⟩
  have : Nonempty Q := ⟨val 0⟩
  let : Language.order.Structure P := (Language.order.lhomWithConstants ℕ).reduct P
  let : Language.order.Structure Q := (Language.order.lhomWithConstants ℕ).reduct Q
  have : Language.order.OrderedStructure P := ⟨fun x => relMap_leSymb (L := Lan) x⟩
  have : Language.order.OrderedStructure Q := ⟨fun x => relMap_leSymb (L := Lan) x⟩
  let φ : Language.order.Formula (ℕ ⊕ Empty) := vars σ
  let m := φ.freeVarFinset.sup (Sum.elim id Empty.elim) + 1
  obtain ⟨e,he⟩ := finite_names (a := fun i : Fin m => (val i : P)) (b := fun i => (val i : Q))
    fun i j => cP.lt_iff_lt.trans cQ.lt_iff_lt.symm
  have hp : φ.Realize (Sum.elim (val : ℕ → P) default) :=
    BoundedFormula.realize_constantsVarsEquiv.mpr h
  have hq : φ.Realize (Sum.elim (val : ℕ → Q) default) := by
    refine (agree φ fun i hi => ?_).mp ((StrongHomClass.realize_formula e φ).mpr hp)
    rcases i with i|i
    · exact he ⟨i,Nat.lt_succ_of_le (Finset.le_sup (f := Sum.elim id Empty.elim) hi)⟩
    · exact i.elim
  exact BoundedFormula.realize_constantsVarsEquiv.mp hq
end

/-! The three kinds of models. -/
def First (M : Type u) [Lan.Structure M] : Prop := ∀ x : M, ¬ Over x
def Second (M : Type u) [Lan.Structure M] : Prop := ∃ e : M, Over e ∧ ∀ x : M, Over x → ¬ Lt x e
def Third (M : Type u) [Lan.Structure M] : Prop :=
  (∃ x : M, Over x) ∧ ∀ x : M, Over x → ∃ y : M, Over y ∧ Lt y x

lemma kinds (M : Type u) [Lan.Structure M] : First M ∨ Second M ∨ Third M := by
  by_cases h : ∃ x : M, Over x
  · by_cases k : Second M
    · exact .inr (.inl k)
    · refine .inr (.inr ⟨h,fun x hx => ?_⟩)
      by_contra! no
      exact k ⟨x,hx,no⟩
  · exact .inl (not_exists.mp h)

section
variable {P : Type u} [LinearOrder P] [Lan.Structure P] [Lan.OrderedStructure P]
lemma first_iff : First P ↔ Above (val : ℕ → P) = ∅ := by
  simp only [First, over_iff, Set.eq_empty_iff_forall_notMem]
lemma second_iff : Second P ↔ ∃ e, IsLeast (Above (val : ℕ → P)) e := by
  simp only [Second, over_iff, lt_iff, not_lt]; rfl
lemma third_iff : Third P ↔ (Above (val : ℕ → P)).Nonempty ∧
    ∀ y ∈ Above (val : ℕ → P), ∃ z ∈ Above (val : ℕ → P), z < y := by
  simp only [Third, over_iff, lt_iff]; rfl
end

/-- x.logic.types.three-models.solution, step 2: countable models of the same case are isomorphic. -/
theorem isomorphic {M : Type u} {N : Type v} [Lan.Structure M] [Lan.Structure N] [hM : M ⊨ Th]
    [hN : N ⊨ Th] [Countable M] [Countable N]
    (h : (First M ∧ First N) ∨ (Second M ∧ Second N) ∨ (Third M ∧ Third N)) :
    Nonempty (M ≃[Lan] N) := by
  obtain ⟨_,_⟩ := ordered M
  obtain ⟨_,_⟩ := ordered N
  obtain ⟨_,_,_,cM⟩ := model_iff.mp hM
  obtain ⟨_,_,_,cN⟩ := model_iff.mp hN
  have plain (i j : ℕ) : (val i : M) < val j ↔ (val i : N) < val j :=
    cM.lt_iff_lt.trans cN.lt_iff_lt.symm
  rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · obtain ⟨e,he,_⟩ := sequence_names cM cN (a := (Empty.elim : Empty → M))
      (b := (Empty.elim : Empty → N)) (by rintro (i|⟨⟨⟩⟩) (j|⟨⟨⟩⟩); exact plain i j)
      (.inl ⟨first_iff.mp h,first_iff.mp k⟩)
    exact ⟨isoOf e he⟩
  · obtain ⟨x,hx⟩ := second_iff.mp h
    obtain ⟨y,hy⟩ := second_iff.mp k
    obtain ⟨e,he,_⟩ := sequence_names cM cN (a := fun _ : Unit => x) (b := fun _ : Unit => y) (by
      rintro (i|i) (j|j)
      · exact plain i j
      · exact iff_of_true (hx.1 i) (hy.1 i)
      · exact iff_of_false (hx.1 j).not_gt (hy.1 j).not_gt
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)) (.inr (.inl ⟨(),hx,hy⟩))
    exact ⟨isoOf e he⟩
  · obtain ⟨e,he,_⟩ := sequence_names cM cN (a := (Empty.elim : Empty → M))
      (b := (Empty.elim : Empty → N)) (by rintro (i|⟨⟨⟩⟩) (j|⟨⟨⟩⟩); exact plain i j)
      (.inr (.inr ⟨third_iff.mp h,third_iff.mp k⟩))
    exact ⟨isoOf e he⟩

/-! Maps that respect the structure respect the order and the names. -/
section
variable {M : Type u} {N : Type v} [Lan.Structure M] [Lan.Structure N]

lemma lt_map (f : M ↪[Lan] N) (x y : M) : Lt (f x) (f y) ↔ Lt x y := by
  rw [Lt, Lt, ← f.map_rel leSymb ![y,x] ]
  rw [show f ∘ ![y,x] = ![f y,f x] by ext i; fin_cases i <;> rfl]

lemma val_map (f : M ↪[Lan] N) (n : ℕ) : f (val n) = val n := HomClass.map_constants f (pt n)

lemma over_map (f : M ↪[Lan] N) (x : M) : Over (f x) ↔ Over x :=
  forall_congr' fun n => by rw [← val_map f, lt_map]

/-- The cases exclude each other. -/
lemma distinct (e : M ≃[Lan] N) : ¬ (First M ∧ Second N) ∧ ¬ (First M ∧ Third N) ∧
    ¬ (Second M ∧ Third N) := by
  have back (y : N) (h : Over y) : ∃ x : M, Over x ∧ e x = y :=
    ⟨e.symm y,(over_map e.symm.toEmbedding y).mpr h,e.apply_symm_apply y⟩
  refine ⟨fun ⟨h,y,hy,_⟩ => ?_,fun ⟨h,⟨y,hy⟩,_⟩ => ?_,fun ⟨⟨x,hx,least⟩,_,h⟩ => ?_⟩
  · obtain ⟨x,hx,_⟩ := back y hy; exact h x hx
  · obtain ⟨x,hx,_⟩ := back y hy; exact h x hx
  · obtain ⟨y,hy,l⟩ := h (e x) ((over_map e.toEmbedding x).mpr hx)
    obtain ⟨z,hz,rfl⟩ := back y hy
    exact least z hz ((lt_map e.toEmbedding z x).mp l)
end

/-! The formulas `c_n < y` and `y < x`. -/
section
variable {κ : Type}
def above (n : ℕ) : Lan.Formula (κ ⊕ Fin 1) := Term.lt (pt n).term (.var (.inl (.inr 0)))
def below (j : κ) : Lan.Formula (κ ⊕ Fin 1) :=
  Term.lt (.var (.inl (.inr 0))) (.var (.inl (.inl j)))

lemma above_iff {M : Type u} [Lan.Structure M] [M ⊨ Th] (n : ℕ) (a : κ → M) (y : M) :
    (above n).Realize (Sum.elim a fun _ => y) ↔ Lt (val n) y := by
  obtain ⟨_,_⟩ := ordered M
  rw [lt_iff]
  simp [above, Formula.Realize]

lemma below_iff {M : Type u} [Lan.Structure M] [M ⊨ Th] (j : κ) (a : κ → M) (y : M) :
    (below j).Realize (Sum.elim a fun _ => y) ↔ Lt y (a j) := by
  obtain ⟨_,_⟩ := ordered M
  rw [lt_iff]
  simp [below, Formula.Realize]

/-- The conditions "above all names, and below the elements `a`, which are above all names". -/
def cut (κ : Type) : Set (Lan.Formula (κ ⊕ Fin 1)) := Set.range above ∪ Set.range below

lemma cut_solvable {M : Type u} [Lan.Structure M] [h : M ⊨ Th] (a : κ → M) (ha : ∀ j, Over (a j)) :
    Saturated.Solvable a (cut κ) := by
  classical
  intro s hs
  obtain ⟨_,_⟩ := ordered M
  obtain ⟨_,_,_,mono⟩ := model_iff.mp h
  -- a constant with a large number solves finitely many of them
  have bound : ∃ N : ℕ, ∀ ψ ∈ s, (∃ n ≤ N, ψ = above n) ∨ ∃ j, ψ = below j := by
    have each (ψ : s) : ∃ N : ℕ, (∃ n ≤ N, ψ.val = above n) ∨ ∃ j, ψ.val = below j := by
      rcases hs ψ.property with ⟨n,hn⟩|⟨j,hj⟩
      · exact ⟨n,.inl ⟨n,le_rfl,hn.symm⟩⟩
      · exact ⟨0,.inr ⟨j,hj.symm⟩⟩
    choose N hN using each
    refine ⟨Finset.univ.sup N,fun ψ hψ => (hN ⟨ψ,hψ⟩).imp (fun ⟨n,l,e⟩ =>
      ⟨n,l.trans (Finset.le_sup (Finset.mem_univ _)),e⟩) id⟩
  obtain ⟨N,hN⟩ := bound
  refine ⟨val (N+1),fun ψ hψ => ?_⟩
  rcases hN ψ hψ with ⟨n,l,rfl⟩|⟨j,rfl⟩
  · exact (above_iff n a _).mpr (lt_iff.mpr (mono (Nat.lt_succ_of_le l)))
  · exact (below_iff j a _).mpr (ha j _)
end

end Arche.Lessons.TypesOfModels.NamedOrders
