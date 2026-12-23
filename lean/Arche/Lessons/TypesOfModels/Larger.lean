import Arche.Lessons.TypesOfModels.Omitting

/-! The part "What is true" of `logic.types.false-uncountable.witness`: in a language of size `κ`
one omits a type that is not implied by fewer than `κ` formulas. -/

namespace Arche.Lessons.TypesOfModels.Larger
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal
universe u v
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory} {n : ℕ}

/-- Some consistent set of fewer than `κ` formulas implies all of `p` in all models. -/
def FewImply (T : L.Theory) (κ : Cardinal.{max u v}) (p : Set (L.Formula (Fin n))) : Prop :=
  ∃ Φ : Set (L.Formula (Fin n)), #Φ < κ ∧ IsType T Φ ∧
    ∀ ψ ∈ p, ∀ (M : Theory.ModelType.{u,v,max u v} T) (a : Fin n → M), Realises Φ a → ψ.Realize a

/-- An isolated type is implied by few formulas, so the new condition is stronger. -/
lemma fewImply_of_isolated {κ : Cardinal.{max u v}} (inf : ℵ₀ ≤ κ) {p : Set (L.Formula (Fin n))}
    (h : Isolated T p) : FewImply T κ p := by
  obtain ⟨φ,c,i⟩ := h
  exact ⟨{φ},by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf,c,
    fun ψ hψ M a ha => i ψ hψ M a (ha φ rfl)⟩

variable {W : Type max u v}

/-- A set of sentences about the names `W` that is consistent with the theory. -/
def Cons (T : L.Theory) (X : Set (L.Formula W)) : Prop :=
  ∃ (M : Theory.ModelType.{u,v,max u v} T) (c : W → M), Realises X c

lemma cons_of_finite {X : Set (L.Formula W)}
    (h : ∀ s : Finset X, Cons T ((fun φ : X => φ.val) '' (s : Set X))) : Cons T X := by
  obtain ⟨M,c,hc⟩ := Realising.compact (T := T) (fun φ : X => φ.val) (fun s => by
    obtain ⟨M,c,hc⟩ := h s
    exact ⟨M,inferInstance,inferInstance,inferInstance,c,fun k hk => hc _ ⟨k,hk,rfl⟩⟩)
  exact ⟨M,c,fun φ hφ => hc ⟨φ,hφ⟩⟩

/-- The requirements on the names: witnesses, and violated members of the type. -/
abbrev Demand (L : FirstOrder.Language.{u,v}) (W : Type max u v) (n : ℕ) :=
  L.Formula (W ⊕ Fin 1) ⊕ (Fin n → W)

/-- The sentences that meet a requirement. -/
def Meets (p : Set (L.Formula (Fin n))) (σ : L.Formula W) : Demand L W n → Prop
  | .inl χ => σ = (exOne χ).not ∨ ∃ c : W, σ = χ.relabel (Sum.elim id fun _ => c)
  | .inr d => ∃ ψ ∈ p, σ = (ψ.relabel d).not

lemma small_finsets {X : Type*} {κ : Cardinal} (big : ℵ₀ < κ) (h : #X < κ) :
    #(Finset X) < κ := by
  cases finite_or_infinite X
  · exact (mk_lt_aleph0 _).trans big
  · rwa [mk_finset_of_infinite]

/-- One more requirement, after fewer than `κ` sentences have been fixed. -/
lemma meet {κ : Cardinal.{max u v}} (big : ℵ₀ < κ) (size : #W = κ) {p : Set (L.Formula (Fin n))}
    (no : ¬ FewImply T κ p) {X : Set (L.Formula W)} (few : #X < κ) (con : Cons T X)
    (q : Demand L W n) : ∃ σ, Cons T (insert σ X) ∧ Meets p σ q := by
  classical
  rcases q with χ|d
  · by_cases h : Cons T (insert (exOne χ) X)
    · obtain ⟨M,c,hc⟩ := h
      obtain ⟨y,hy⟩ := (exOne_iff χ c).mp (hc _ (.inl rfl))
      -- fewer than `κ` names have been used
      let f : X ⊕ Unit → Set W := Sum.elim (fun φ => (φ.val.freeVarFinset : Set W))
        fun _ => {k | Sum.inl k ∈ χ.freeVarFinset}
      have fin (i) : #(f i) ≤ ℵ₀ := by
        rcases i with φ|_
        · exact (Finset.finite_toSet _).countable.le_aleph0
        · exact ((Finset.finite_toSet χ.freeVarFinset).preimage
            Sum.inl_injective.injOn).countable.le_aleph0
      have used : #(⋃ i, f i) < κ := by
        refine (mk_iUnion_le f).trans_lt (mul_lt_of_lt big.le ?_ ((ciSup_le' fin).trans_lt big))
        rw [mk_sum, lift_uzero, mk_unit, lift_one]
        exact add_lt_of_lt big.le few (one_lt_aleph0.trans big)
      obtain ⟨k,hk⟩ : ∃ k, k ∉ ⋃ i, f i := by
        by_contra! all
        rw [Set.eq_univ_of_forall all, mk_univ, size] at used
        exact lt_irrefl _ used
      refine ⟨χ.relabel (Sum.elim id fun _ => k),⟨M,Function.update c k y,?_⟩,.inr ⟨k,rfl⟩⟩
      rintro φ (rfl|hφ)
      · rw [Formula.realize_relabel]
        refine (agree χ fun i hi => ?_).mp hy
        rcases i with i|i
        · have : i ≠ k := by
            rintro rfl
            exact hk (Set.mem_iUnion.mpr ⟨.inr (),hi⟩)
          simp [this]
        · simp
      · refine (agree φ fun i hi => ?_).mp (hc φ (.inr hφ))
        have : i ≠ k := by
          rintro rfl
          exact hk (Set.mem_iUnion.mpr ⟨.inl ⟨φ,hφ⟩,hi⟩)
        simp [this]
    · refine ⟨(exOne χ).not,?_,.inl rfl⟩
      obtain ⟨M,c,hc⟩ := con
      refine ⟨M,c,?_⟩
      rintro φ (rfl|hφ)
      · exact fun e => h ⟨M,c,by rintro φ (rfl|hφ) <;> [exact e; exact hc φ hφ]⟩
      · exact hc φ hφ
  · -- what each finite part of `X` says about the names `d`
    have parts (s : Finset X) : ∃ φ : L.Formula (Fin n), ∀ {P : Type max u v} [L.Structure P]
        [Nonempty P] (a : Fin n → P), φ.Realize a ↔
          ∃ v : W → P, (∀ σ ∈ s, σ.val.Realize v) ∧ ∀ i, a i = v (d i) := by
      obtain ⟨θ,hθ⟩ := conj.{u,v,max u v} (s.image Subtype.val)
      obtain ⟨φ,hφ⟩ := projection.{u,v,max u v} θ d
      refine ⟨φ,fun a => (hφ a).trans ?_⟩
      simp only [hθ, Finset.forall_mem_image]
    choose F hF using parts
    have : ∃ ψ ∈ p, ∃ (M : Theory.ModelType.{u,v,max u v} T) (a : Fin n → M),
        Realises (Set.range F) a ∧ ¬ ψ.Realize a := by
      by_contra! h
      obtain ⟨M,c,hc⟩ := con
      refine no ⟨Set.range F,mk_range_le.trans_lt (small_finsets big few),⟨M,c ∘ d,?_⟩,h⟩
      rintro _ ⟨s,rfl⟩
      exact (hF s _).mpr ⟨c,fun σ _ => hc _ σ.property,fun _ => rfl⟩
    obtain ⟨ψ,hψ,M,a,ha,na⟩ := this
    refine ⟨(ψ.relabel d).not,cons_of_finite fun s => ?_,ψ,hψ,rfl⟩
    let t : Finset X := s.biUnion fun σ => if h : σ.val ∈ X then {⟨σ.val,h⟩} else ∅
    obtain ⟨v,hv,e⟩ := (hF t a).mp (ha _ ⟨t,rfl⟩)
    refine ⟨M,v,?_⟩
    rintro _ ⟨⟨σ,h⟩,hσ,rfl⟩
    by_cases m : σ ∈ X
    · exact hv ⟨σ,m⟩ (Finset.mem_biUnion.mpr ⟨_,hσ,by simp [m]⟩)
    · obtain rfl := h.resolve_right m
      rw [Formula.realize_not, Formula.realize_relabel,
        show v ∘ d = a from funext fun i => (e i).symm]
      exact na

/-- For each `κ > ℵ₀` and each language of size at most `κ`, a set of formulas that no consistent
set of fewer than `κ` formulas implies is omitted in a model. -/
theorem omitting {κ : Cardinal.{max u v}} (big : ℵ₀ < κ) (hL : L.card ≤ κ) (sat : T.IsSatisfiable)
    {p : Set (L.Formula (Fin n))} (no : ¬ FewImply T κ p) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, #M ≤ κ ∧ Omits M p := by
  classical
  let W := κ.ord.ToType
  have size : #W = κ := mk_ord_toType κ
  have : Infinite W := by rw [infinite_iff, size]; exact big.le
  have number : #(Demand L W n) ≤ #W := by
    have forms : #(L.Formula (W ⊕ Fin 1)) ≤ κ := by
      refine (mk_le_of_injective (f := fun φ : L.Formula (W ⊕ Fin 1) =>
        (⟨0,φ⟩ : Σ n, L.BoundedFormula (W ⊕ Fin 1) n)) fun _ _ e => by simpa using e).trans
          (BoundedFormula.card_le.trans (max_le big.le ?_))
      refine add_le_of_le big.le ?_ (by simpa using hL)
      rw [lift_id', mk_sum, lift_id', size]
      exact add_le_of_le big.le le_rfl (by simpa using one_le_aleph0.trans big.le)
    rw [mk_sum, lift_id, lift_id, size]
    refine add_le_of_le big.le forms ?_
    rw [mk_arrow, lift_uzero, size]
    simpa using power_nat_le (n := n) big.le
  have : Nonempty (Demand L W n) := ⟨.inl ⊥⟩
  obtain ⟨g⟩ := (le_def _ _).mp number
  let r : W → Demand L W n := Function.invFun g
  have hr : Function.Surjective r := Function.invFun_surjective g.injective
  -- the sentences are chosen by recursion along a well-order of length `κ`
  let next (q : Demand L W n) (X : Set (L.Formula W)) : L.Formula W :=
    if h : ∃ σ, Cons T (insert σ X) ∧ Meets p σ q then h.choose else ⊤
  let θ : W → L.Formula W := WellFounded.fix (wellFounded_lt (α := W)) fun x ih =>
    next (r x) (Set.range fun y : Set.Iio x => ih y y.property)
  have θ_eq (x : W) : θ x = next (r x) (θ '' Set.Iio x) := by
    rw [show θ x = _ from WellFounded.fix_eq _ _ x, Set.image_eq_range]
  have few (x : W) : #(θ '' Set.Iio x) < κ := mk_image_le.trans_lt
    ((Ordinal.card_typein (α := κ.ord.ToType) (r := (· < ·)) x).trans_lt (lt_ord.mp (Ordinal.typein_lt_self x)))
  have limit (I : Set W) (h : ∀ x ∈ I, Cons T (θ '' Set.Iic x)) : Cons T (θ '' I) := by
    apply cons_of_finite
    intro s
    choose z hz e using fun φ : ↥(θ '' I) => φ.property
    rcases s.eq_empty_or_nonempty with rfl|ne
    · obtain ⟨M⟩ := sat
      exact ⟨M,fun _ => Classical.arbitrary M,by simp [Realises]⟩
    · obtain ⟨m,_,hm⟩ := s.exists_max_image z ne
      obtain ⟨M,c,hc⟩ := h (z m) (hz m)
      refine ⟨M,c,?_⟩
      rintro _ ⟨φ,hφ,rfl⟩
      exact hc _ ⟨z φ,hm φ hφ,e φ⟩
  have step (x : W) (h : Cons T (θ '' Set.Iio x)) :
      Cons T (insert (θ x) (θ '' Set.Iio x)) ∧ Meets p (θ x) (r x) := by
    have ex := meet big size no (few x) h (r x)
    rw [θ_eq]
    simp only [next, dite_eq_left ex]
    exact ex.choose_spec
  have cons (x : W) : Cons T (θ '' Set.Iic x) := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      have := (step x (limit _ ih)).1
      rwa [← Set.image_insert_eq, Set.insert_eq, Set.union_comm, Set.Iio_union_right] at this
  obtain ⟨N,c,hc⟩ := limit Set.univ fun x _ => cons x
  have met (q) : ∃ σ, σ.Realize c ∧ Meets p σ q := by
    obtain ⟨x,rfl⟩ := hr q
    exact ⟨θ x,hc _ ⟨x,trivial,rfl⟩,(step x (limit _ fun y _ => cons y)).2⟩
  obtain ⟨E,hE⟩ := Omitting.namesElementary (L := L) c (fun χ y hy => by
    obtain ⟨σ,hσ,rfl|⟨k,rfl⟩⟩ := met (.inl χ)
    · exact (hσ ((exOne_iff χ c).mpr ⟨y,hy⟩)).elim
    · refine ⟨k,?_⟩
      rw [Formula.realize_relabel] at hσ
      convert hσ using 1
      ext (i|i) <;> rfl)
  have : E ⊨ T := (E.theory_model_iff T).mpr inferInstance
  refine ⟨ModelType.of T E,?_,?_⟩
  · change #(E : Set N) ≤ κ
    rw [hE]; exact mk_range_le.trans size.le
  rintro ⟨a,ha⟩
  have named (x : E) : ∃ k, c k = x := by
    have : (x : N) ∈ (E : Set N) := x.property
    rwa [hE] at this
  choose d hd using fun i => named (a i)
  obtain ⟨_,hσ,ψ,hψ,rfl⟩ := met (.inr d)
  rw [Formula.realize_not, Formula.realize_relabel, show c ∘ d = E.subtype ∘ a from funext hd] at hσ
  exact hσ ((E.subtype.map_formula ψ a).mpr (ha ψ hψ))

end Arche.Lessons.TypesOfModels.Larger
