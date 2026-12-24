import Arche.Lessons.Ramsey.Hypergraph
import Arche.Lessons.TypesOfModels.Realising
import Mathlib.ModelTheory.Skolem

namespace Arche.Lessons.TypesOfModels.Indiscernibles
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w w'

/-- A family of different elements is indiscernible if each formula has the same truth value for
all increasing tuples. -/
def Indiscernible (L : FirstOrder.Language.{u, v}) {M : Type*} [L.Structure M] {I : Type*}
    [LinearOrder I] (a : I → M) : Prop :=
  Function.Injective a ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n)) (s t : Fin n ↪o I),
    φ.Realize (a ∘ s) ↔ φ.Realize (a ∘ t)

variable {L : FirstOrder.Language.{u, v}}

/-- An increasing `k`-tuple in an infinite set can be completed to an increasing `n`-tuple. -/
lemma complete {Y : Set ℕ} (hY : Y.Infinite) {k n : ℕ} (h : k ≤ n) (s : Fin k ↪o ℕ)
    (hs : ∀ i, s i ∈ Y) :
    ∃ t : Fin n ↪o ℕ, (∀ i, t i ∈ Y) ∧ ∀ i, t (Fin.castLE h i) = s i := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨s, hs, fun _ => rfl⟩
  | succ n h ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨y, hy, big⟩ := hY.exists_gt (Finset.univ.sup t)
    have big' (i) : t i < y := (Finset.le_sup (Finset.mem_univ i)).trans_lt big
    have mono : StrictMono (Fin.snoc (α := fun _ => ℕ) t y) := by
      intro i j ij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact (lt_irrefl _ ij).elim
        | cast i => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact big' i
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) ij).elim
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact t.strictMono (Fin.castSucc_lt_castSucc_iff.mp ij)
    refine ⟨OrderEmbedding.ofStrictMono _ mono, fun i => ?_, fun i => ?_⟩
    · change Fin.snoc (α := fun _ => ℕ) t y i ∈ Y
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy
      | cast i => rw [Fin.snoc_castSucc]; exact ht i
    · change Fin.snoc (α := fun _ => ℕ) t y (Fin.castLE h i).castSucc = s i
      rw [Fin.snoc_castSucc]; exact e i

/-- Step 1 of logic.types.indiscernibles.proof. Each set of `n` indices is coloured with the list
of the truth values, and Ramsey's theorem gives a subsequence. -/
theorem finitelyMany {M : Type w} [L.Structure M] (m : ℕ → M)
    (F : Finset (Σ k, L.Formula (Fin k))) :
    ∃ Y : Set ℕ, Y.Infinite ∧ ∀ φ ∈ F, ∀ s t : Fin φ.1 ↪o ℕ, (∀ i, s i ∈ Y) → (∀ i, t i ∈ Y) →
      (φ.2.Realize (m ∘ s) ↔ φ.2.Realize (m ∘ t)) := by
  classical
  let n := F.sup Sigma.fst + 1
  have le (φ) (h : φ ∈ F) : φ.1 ≤ n := (Finset.le_sup (f := Sigma.fst) h).trans (Nat.le_succ _)
  let colour : Finset ℕ → F → Prop := fun S φ =>
    if h : S.card = n then φ.1.2.Realize (m ∘ S.orderEmbOfFin h ∘ Fin.castLE (le _ φ.2)) else True
  obtain ⟨Y, _, inf, c, hc⟩ :=
    Ramsey.Hypergraph.infinitePart n (Nat.succ_pos _) Set.univ Set.infinite_univ colour
  refine ⟨Y, inf, ?_⟩
  have value (φ) (hφ : φ ∈ F) (s : Fin φ.1 ↪o ℕ) (hs : ∀ i, s i ∈ Y) :
      φ.2.Realize (m ∘ s) ↔ c ⟨φ, hφ⟩ := by
    obtain ⟨t, ht, e⟩ := complete inf (le φ hφ) s hs
    let S := Finset.univ.map t.toEmbedding
    have card : S.card = n := by simp [S]
    have enum : ⇑t = S.orderEmbOfFin card :=
      Finset.orderEmbOfFin_unique card (fun i => by simp [S]) t.strictMono
    have col := congrFun (hc S (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact ht i) card) ⟨φ, hφ⟩
    rw [← col]
    simp only [colour, dite_eq_left card]
    rw [← enum]
    exact iff_of_eq (congrArg _ (funext fun i => congrArg m (e i).symm))
  exact fun φ hφ s t hs ht => (value φ hφ s hs).trans (value φ hφ t ht).symm

/-- Values for finitely many of the new constants, in the right order. -/
lemma place {I : Type*} [LinearOrder I] {Y : Set ℕ} (hY : Y.Infinite) (I₀ : Finset I) :
    ∃ ρ : I → ℕ, (∀ i, ρ i ∈ Y) ∧ ∀ i ∈ I₀, ∀ j ∈ I₀, i < j → ρ i < ρ j := by
  classical
  have := hY.to_subtype
  let e := Nat.orderEmbeddingOfSet Y
  refine ⟨fun i => e {j ∈ I₀ | j < i}.card, fun i => ?_, fun i hi j hj ij => ?_⟩
  · exact Nat.orderEmbeddingOfSet_range Y ▸ Set.mem_range_self _
  · refine e.strictMono (Finset.card_lt_card ?_)
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans ij⟩
    · have := sub (show i ∈ _ from Finset.mem_filter.mpr ⟨hi, ij⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp this).2

/-- Step 2 of logic.types.indiscernibles.proof, part (a). -/
theorem family (T : L.Theory) (M : Type w') [L.Structure M] [M ⊨ T] [Infinite M]
    (I : Type w) [LinearOrder I] :
    ∃ (N : Theory.ModelType.{u, v, max u v w} T) (a : I → N), Indiscernible L a := by
  classical
  let K := {p : I × I // p.1 ≠ p.2} ⊕
    Σ φ : (Σ k, L.Formula (Fin k)), (Fin φ.1 ↪o I) × (Fin φ.1 ↪o I)
  let g : K → L.Formula I := Sum.elim
    (fun p => ∼(Term.equal (Term.var p.1.1) (Term.var p.1.2)))
    fun q => (q.1.2.relabel q.2.1).iff (q.1.2.relabel q.2.2)
  -- the constants and the formulas in one sentence
  let used : K → Finset I := Sum.elim (fun p => {p.1.1, p.1.2})
    fun q => Finset.univ.image q.2.1 ∪ Finset.univ.image q.2.2
  let form : K → Finset (Σ k, L.Formula (Fin k)) := Sum.elim (fun _ => ∅) fun q => {q.1}
  obtain ⟨N, a, ha⟩ := Realising.compact (T := T) g (by
    intro t
    let m := Infinite.natEmbedding M
    obtain ⟨Y, inf, hom⟩ := finitelyMany (L := L) m (t.biUnion form)
    obtain ⟨ρ, mem, mono⟩ := place inf (t.biUnion used)
    refine ⟨M, inferInstance, inferInstance, inferInstance, m ∘ ρ, ?_⟩
    rintro (⟨⟨i, j⟩, ne⟩ | ⟨φ, r, s⟩) hk
    · have hi : i ∈ t.biUnion used := Finset.mem_biUnion.mpr ⟨_, hk, by simp [used]⟩
      have hj : j ∈ t.biUnion used := Finset.mem_biUnion.mpr ⟨_, hk, by simp [used]⟩
      simp only [g, Sum.elim_inl, Formula.realize_not, Formula.realize_equal, Term.realize_var]
      intro e
      have e' : ρ i = ρ j := m.injective e
      rcases lt_or_gt_of_ne ne with l | l
      · exact (mono i hi j hj l).ne e'
      · exact (mono j hj i hi l).ne' e'
    · have tuple (q : Fin φ.1 ↪o I) (hq : ∀ i, q i ∈ t.biUnion used) : StrictMono (ρ ∘ q) :=
        fun i j l => mono _ (hq i) _ (hq j) (q.strictMono l)
      have hr (i) : r i ∈ t.biUnion used := Finset.mem_biUnion.mpr ⟨_, hk, by simp [used]⟩
      have hs (i) : s i ∈ t.biUnion used := Finset.mem_biUnion.mpr ⟨_, hk, by simp [used]⟩
      simp only [g, Sum.elim_inr, Formula.realize_iff, Formula.realize_relabel]
      exact hom φ (Finset.mem_biUnion.mpr ⟨_, hk, by simp [form]⟩)
        (OrderEmbedding.ofStrictMono _ (tuple r hr)) (OrderEmbedding.ofStrictMono _ (tuple s hs))
        (fun i => mem _) (fun i => mem _))
  refine ⟨N, a, fun i j e => ?_, fun n φ s t => ?_⟩
  · by_contra ne
    have := ha (.inl ⟨(i, j), ne⟩)
    simp only [g, Sum.elim_inl, Formula.realize_not, Formula.realize_equal,
      Term.realize_var] at this
    exact this e
  · have := ha (.inr ⟨⟨n, φ⟩, s, t⟩)
    simpa only [g, Sum.elim_inr, Formula.realize_iff, Formula.realize_relabel] using this

/-! Step 3. Functions that choose witnesses. -/

/-- The language with a new function symbol `f_φ` for each formula `φ(x,y)` of `L`. -/
abbrev Star (L : FirstOrder.Language.{u, v}) := L.sum L.skolem₁

/-- The new function symbol `f_φ`. -/
def symbol {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : (Star L).Functions n := Sum.inr φ

/-- The sentence `∀ x (∃ y φ(x,y) → φ(x, f_φ(x)))`, written with a name for `f_φ(x)`. -/
noncomputable def witness {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : (Star L).Sentence :=
  let ψ : (Star L).BoundedFormula Empty (n + 1) := (LHom.sumInl : L →ᴸ Star L).onBoundedFormula φ
  let value : (Star L).Term (Empty ⊕ Fin (n + 1)) :=
    Term.func (symbol φ) fun i => Term.var (.inr i.castSucc)
  (ψ.ex.imp (Term.bdEqual (Term.var (.inr (Fin.last n))) value ⊓ ψ).ex).alls

/-- The theory `T*`. -/
noncomputable def starTheory (T : L.Theory) : (Star L).Theory :=
  (LHom.sumInl : L →ᴸ Star L).onTheory T ∪
    Set.range fun p : Σ n, L.BoundedFormula Empty (n + 1) => witness p.2

lemma witness_iff {M : Type*} [L.Structure M] [(Star L).Structure M]
    [(LHom.sumInl : L →ᴸ Star L).IsExpansionOn M] {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    M ⊨ witness φ ↔ ∀ x : Fin n → M, (∃ y, φ.Realize default (Fin.snoc x y : _ → M)) →
      φ.Realize default (Fin.snoc x (funMap (L := Star L) (symbol φ) x) : _ → M) := by
  rw [witness, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, LHom.realize_onBoundedFormula, Term.realize_var,
    Term.realize_func, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, exists_eq_left]

/-- An infinite model of `T` can be given such functions. -/
lemma expand (T : L.Theory) (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    M ⊨ starTheory T := by
  refine Theory.Model.union ((LHom.onTheory_model _ _).2 inferInstance) ⟨?_⟩
  rintro _ ⟨⟨n, φ⟩, rfl⟩
  refine (witness_iff φ).mpr fun x hx => ?_
  exact Classical.epsilon_spec (p := fun y => φ.Realize default (Fin.snoc x y : _ → M)) hx

/-- In each model of `T*` a subset that is closed under the functions is an elementary
substructure: it contains a witness for each existential formula. -/
theorem closed {T : L.Theory} {M : Type w} [L.Structure M] [(Star L).Structure M]
    [(LHom.sumInl : L →ᴸ Star L).IsExpansionOn M] (hM : M ⊨ starTheory T)
    (S : (Star L).Substructure M) :
    ((LHom.sumInl : L →ᴸ Star L).substructureReduct S).IsElementary := by
  apply Substructure.isElementary_of_exists
  intro n φ x a h
  have := (witness_iff φ).mp (hM.realize_of_mem _ (.inr ⟨⟨n, φ⟩, rfl⟩)) (Subtype.val ∘ x) ⟨a, h⟩
  exact ⟨⟨_, S.fun_mem (symbol φ) _ fun i => (x i).2⟩, this⟩

/-! Step 4. Symmetries. -/

section Symmetry
variable {M : Type w} [L.Structure M] {I : Type w'} [LinearOrder I] {a : I → M}

/-- The truth of a formula about members of the family does not change under a symmetry. -/
lemma Indiscernible.move (h : Indiscernible L a) (π : I ≃o I) (φ : L.Formula I) :
    φ.Realize (a ∘ π) ↔ φ.Realize a := by
  obtain ⟨s, ψ, hψ⟩ := Shared.support.{u, v, w} φ
  rw [hψ, hψ]
  -- the finitely many indices in increasing order
  let e := s.orderIsoOfFin rfl
  let r : Fin s.card ↪o I := s.orderEmbOfFin rfl
  have key (b : I → M) : ψ.Realize (fun i : s => b i) ↔ (ψ.relabel e.symm).Realize (b ∘ r) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    change b i = b (e (e.symm i))
    rw [e.apply_symm_apply]
  rw [key, key]
  exact h.2 _ _ (r.trans π.toOrderEmbedding) r

/-- The values of all terms at the members of the family. -/
def hull (L : FirstOrder.Language.{u, v}) [L.Structure M] (a : I → M) : L.Substructure M :=
  Substructure.closure L (Set.range a)

omit [LinearOrder I] in
lemma mem_hull {x : M} : x ∈ hull L a ↔ ∃ t : L.Term I, t.realize a = x := by
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.mp hx
    choose p hp using fun y : Set.range a => y.2
    refine ⟨t.relabel p, ?_⟩
    rw [Term.realize_relabel]
    exact congrArg (fun b => t.realize b) (funext hp)
  · rintro ⟨t, rfl⟩
    exact t.realize_mem a fun i => Substructure.subset_closure (Set.mem_range_self i)

/-- The value of `t` at `a_i` goes to the value of `t` at `a_{π(i)}`. -/
noncomputable def shift (L : FirstOrder.Language.{u, v}) [L.Structure M] (a : I → M) (π : I ≃o I)
    (x : hull L a) : hull L a :=
  ⟨(mem_hull.mp x.2).choose.realize (a ∘ π), by
    exact mem_hull.mpr ⟨(mem_hull.mp x.2).choose.relabel π, Term.realize_relabel⟩⟩

/-- The map is well defined. -/
lemma shift_value (h : Indiscernible L a) (π : I ≃o I) (t : L.Term I) (x : hull L a)
    (hx : t.realize a = x) : (shift L a π x : M) = t.realize (a ∘ π) := by
  have := (h.move π (Term.equal (mem_hull.mp x.2).choose t)).mpr (by
    rw [Formula.realize_equal, hx]; exact (mem_hull.mp x.2).choose_spec)
  exact Formula.realize_equal.mp this

lemma shift_inverse (h : Indiscernible L a) (π σ : I ≃o I) (e : ∀ i, σ (π i) = i)
    (x : hull L a) : shift L a σ (shift L a π x) = x := by
  obtain ⟨t, ht⟩ := mem_hull.mp x.2
  apply Subtype.ext
  rw [shift_value h σ (t.relabel π) _ (by rw [Term.realize_relabel, shift_value h π t x ht]),
    Term.realize_relabel, ← ht]
  exact congrArg (fun b => t.realize b) (funext fun i => congrArg a (e i))

/-- The map is an automorphism of the hull, and the inverse of `π` gives the inverse map. -/
noncomputable def symmetry (h : Indiscernible L a) (π : I ≃o I) : hull L a ≃[L] hull L a where
  toFun := shift L a π
  invFun := shift L a π.symm
  left_inv := shift_inverse h π π.symm π.symm_apply_apply
  right_inv := shift_inverse h π.symm π π.apply_symm_apply
  map_fun' := by
    intro n f x
    choose t ht using fun i => mem_hull.mp (x i).2
    apply Subtype.ext
    rw [shift_value h π (Term.func f t) _ (by
      rw [Term.realize_func]; exact congrArg _ (funext ht)), Term.realize_func]
    exact congrArg _ (funext fun i => (shift_value h π (t i) (x i) (ht i)).symm)
  map_rel' := by
    intro n R x
    choose t ht using fun i => mem_hull.mp (x i).2
    have := h.move π (R.formula t)
    rw [Formula.realize_rel, Formula.realize_rel] at this
    rw [show (fun i => (t i).realize a) = Subtype.val ∘ x from funext ht,
      show (fun i => (t i).realize (a ∘ π)) = Subtype.val ∘ (shift L a π ∘ x) from
        funext fun i => (shift_value h π (t i) (x i) (ht i)).symm] at this
    exact this

lemma symmetry_apply (h : Indiscernible L a) (π : I ≃o I) (i : I) (m : a i ∈ hull L a) :
    (symmetry h π ⟨a i, m⟩ : M) = a (π i) :=
  shift_value h π (Term.var i) ⟨a i, m⟩ rfl

end Symmetry

/-- Step 4 of logic.types.indiscernibles.proof, part (b). -/
theorem symmetric (T : L.Theory) (M : Type w') [L.Structure M] [M ⊨ T] [Infinite M]
    (I : Type w) [LinearOrder I] :
    ∃ (N : Theory.ModelType.{u, v, max u v w} T) (a : I → N), Indiscernible L a ∧
      ∀ π : I ≃o I, ∃ α : N ≃[L] N, ∀ i, α (a i) = a (π i) := by
  have := expand T M
  obtain ⟨P, a, ha⟩ := family (starTheory T) M I
  let _ : L.Structure P := (LHom.sumInl : L →ᴸ Star L).reduct P
  have : (LHom.sumInl : L →ᴸ Star L).IsExpansionOn P := LHom.isExpansionOn_reduct _ _
  let S := hull (Star L) a
  let N : L.ElementarySubstructure P := ⟨_, closed P.is_model S⟩
  have mem (i) : a i ∈ S := Substructure.subset_closure ⟨i, rfl⟩
  have old : P ⊨ T := (LHom.onTheory_model (LHom.sumInl : L →ᴸ Star L) T).mp
    (P.is_model.mono Set.subset_union_left)
  have new : N ⊨ T := (N.theory_model_iff T).mpr old
  let b : I → N := fun i => ⟨a i, mem i⟩
  have hb : Indiscernible L b := by
    refine ⟨fun i j e => ha.1 (congrArg Subtype.val e), fun n φ s t => ?_⟩
    have down (r : Fin n ↪o I) : φ.Realize (b ∘ r) ↔
        ((LHom.sumInl : L →ᴸ Star L).onFormula φ).Realize (a ∘ r) := by
      rw [LHom.realize_onFormula, ← N.subtype.map_formula]
      rfl
    rw [down, down]
    exact ha.2 n _ s t
  refine ⟨Theory.ModelType.of T N, b, hb, fun π => ?_⟩
  let β := symmetry ha π
  refine ⟨⟨β.toEquiv, fun f x => ?_, fun R x => ?_⟩, fun i => ?_⟩
  · exact β.map_fun (Sum.inl f : (Star L).Functions _) x
  · exact β.map_rel (Sum.inl R : (Star L).Relations _) x
  · exact Subtype.ext (symmetry_apply ha π i (mem i))

/-- logic.types.indiscernibles.proof, both parts. -/
theorem ehrenfeuchtMostowski (T : L.Theory)
    (inf : ∃ M : Theory.ModelType.{u, v, w'} T, Infinite M) (I : Type w) [LinearOrder I] :
    (∃ (N : Theory.ModelType.{u, v, max u v w} T) (a : I → N), Indiscernible L a) ∧
    ∃ (N : Theory.ModelType.{u, v, max u v w} T) (a : I → N), Indiscernible L a ∧
      ∀ π : I ≃o I, ∃ α : N ≃[L] N, ∀ i, α (a i) = a (π i) := by
  obtain ⟨M, _⟩ := inf
  exact ⟨family T M I, symmetric T M I⟩

end Arche.Lessons.TypesOfModels.Indiscernibles
