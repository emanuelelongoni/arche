import Arche.Lessons.ModelsOfSetTheory.CohenOrder
import TauCeti.ModelTheory.SetTheory.Ordinal

/-! The sentences "`2^ℵ₀ ≥ ℵ₂`" and "`2^ℵ₀ = ℵ₁`" in the language of set theory, and what they say
in a transitive set in which the axioms of ZF are true. -/

namespace Arche.Lessons.ModelsOfSetTheory.ContinuumSentences

open ZFSet FirstOrder Language Structure Order Counting CohenOrder

universe u

/-! ### The formulas -/

section Formulas

/-- `(x, y) ∈ r` for three variables, free or bound. -/
def pairIn {m n : ℕ} (v : Fin 3 → Fin m ⊕ Fin n) : Language.set.BoundedFormula (Fin m) n :=
  BoundedFormula.relabel (k := 0) v set.pairMemFormula

/-- `f` is a function from `x` to `y`, for three variables, free or bound. -/
def funcIn {m n : ℕ} (v : Fin 3 → Fin m ⊕ Fin n) : Language.set.BoundedFormula (Fin m) n :=
  BoundedFormula.relabel (k := 0) v set.isFuncFormula

/-- `o = ω`: `o` is transitive, has an element, contains `x ∪ {x}` for each `x ∈ o`, and each
`x ∈ o` is empty or `p ∪ {p}` for some `p ∈ o`. -/
def omF : Language.set.Formula (Fin 1) :=
  (∃' mem.boundedFormula₂ &0 (Term.var (Sum.inl 0))) ⊓
  (∀' ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 0)) ⟹ (mem.boundedFormula₂ &1 &0 ⟹
    mem.boundedFormula₂ &1 (Term.var (Sum.inl 0))))) ⊓
  (∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 0)) ⟹ ∃' (mem.boundedFormula₂ &1
    (Term.var (Sum.inl 0)) ⊓ ∀' (mem.boundedFormula₂ &2 &1 ⇔
      (&2 =' &0 ⊔ mem.boundedFormula₂ &2 &0))))) ⊓
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 0)) ⟹ ((∃' mem.boundedFormula₂ &1 &0) ⟹
    ∃' (mem.boundedFormula₂ &1 (Term.var (Sum.inl 0)) ⊓ ∀' (mem.boundedFormula₂ &2 &0 ⇔
      (&2 =' &1 ⊔ mem.boundedFormula₂ &2 &1)))))

/-- `c` is not the image of one of its elements under a function on a part of this element. For an
ordinal `c` this says that `c` is a cardinal number. -/
def cardF : Language.set.Formula (Fin 1) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 0)) ⟹ ∀' (
    (∀' ∀' ∀' (pairIn ![.inr 2, .inr 3, .inr 1] ⟹ (pairIn ![.inr 2, .inr 4, .inr 1] ⟹
      &3 =' &4))) ⟹
    ∃' (mem.boundedFormula₂ &2 (Term.var (Sum.inl 0)) ⊓ ∀' (mem.boundedFormula₂ &3 &0 ⟹
      ∼(pairIn ![.inr 3, .inr 2, .inr 1])))))

/-- `cardF` for a variable, free or bound. -/
def cardIn {m n : ℕ} (v : Fin m ⊕ Fin n) : Language.set.BoundedFormula (Fin m) n :=
  BoundedFormula.relabel (k := 0) ![v] cardF

/-- `t = {∅, {∅}}`. -/
def twoF : Language.set.Formula (Fin 1) :=
  ∃' ∃' ((∀' ∼(mem.boundedFormula₂ &2 &0)) ⊓ (∀' (mem.boundedFormula₂ &2 &1 ⇔ &2 =' &0)) ⊓
    ∀' (mem.boundedFormula₂ &2 (Term.var (Sum.inl 0)) ⇔ (&2 =' &0 ⊔ &2 =' &1)))

/-- For the variables `o, c, κ`: `o = ω`, and `c` and `κ` are cardinal numbers with
`o ∈ c ∈ κ`. -/
def towerF : Language.set.Formula (Fin 3) :=
  omF.relabel ![0] ⊓ set.isOrdinalFormula.relabel ![2] ⊓
    mem.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⊓
    mem.boundedFormula₂ (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2)) ⊓
    cardF.relabel ![1] ⊓ cardF.relabel ![2]

/-- There are two cardinal numbers above `ω`. -/
noncomputable def twoCardinals : Language.set.Sentence := (towerF.relabel Sum.inr).iExs (Fin 3)

/-- The sentence `2^ℵ₀ ≥ ℵ₂`: there are `o, c, κ, t, S, j` such that `o = ω`, `c` and `κ` are
cardinal numbers with `ω < c < κ`, `t = {0, 1}`, every element of `S` is a function `ω → {0, 1}`,
and `j` is an injective function `κ → S`. -/
noncomputable def geAleph2 : Language.set.Sentence :=
  ((towerF.relabel ![0, 1, 2] ⊓ twoF.relabel ![3] ⊓
    (∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 4)) ⟹
      funcIn ![.inl 0, .inl 3, .inr 0])) ⊓
    set.isInjFuncFormula.relabel ![2, 4, 5] : Language.set.Formula (Fin 6)).relabel
      Sum.inr).iExs (Fin 6)

/-- The continuum hypothesis `2^ℵ₀ = ℵ₁`: there are `o, c, t, S, f` such that `o = ω`, `c` is a
cardinal number above `ω` with no cardinal number between `ω` and `c`, `t = {0, 1}`, `S` is the set
of all functions `ω → {0, 1}`, and `f` is a bijection `c → S`. -/
noncomputable def ch : Language.set.Sentence :=
  ((omF.relabel ![0] ⊓ set.isOrdinalFormula.relabel ![1] ⊓
    mem.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⊓ cardF.relabel ![1] ⊓
    (∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 1)) ⟹
      (mem.boundedFormula₂ (Term.var (Sum.inl 0)) &0 ⟹
        ∼(cardIn (.inr 0))))) ⊓
    twoF.relabel ![2] ⊓
    (∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 3)) ⇔
      funcIn ![.inl 0, .inl 2, .inr 0])) ⊓
    set.isInjFuncFormula.relabel ![1, 3, 4] ⊓ set.isSurjFuncFormula.relabel ![1, 3, 4] :
      Language.set.Formula (Fin 5)).relabel Sum.inr).iExs (Fin 5)

end Formulas

/-! ### Their meaning, for `ZFSet` and for its transitive subsets at once -/

section Realize
variable {U : Type*} [Language.set.Structure U] {i : U → ZFSet.{u}}

/-- `(U, ∈)` is a structure of sets in which ordered pairs have their usual meaning. -/
structure Nice (i : U → ZFSet.{u}) : Prop where
  inj : Function.Injective i
  mem : ∀ x : Fin 2 → U, RelMap Language.mem x ↔ i (x 0) ∈ i (x 1)
  pair : ∀ v : Fin 3 → U, set.pairMemFormula.Realize v ↔ pair (i (v 0)) (i (v 1)) ∈ i (v 2)
  trans : ∀ x : U, ∀ y ∈ i x, ∃ z, i z = y

lemma nice_coe {N : ZFSet.{u}} (hN : N.IsTransitive) : Nice (fun x : N ↦ x.1) :=
  ⟨Subtype.val_injective, relMap_mem_coe, hN.realize_pairMemFormula,
    fun x y hy ↦ ⟨⟨y, hN.mem_trans hy x.2⟩, rfl⟩⟩

lemma nice_univ : Nice (id : ZFSet.{u} → ZFSet.{u}) := by
  refine ⟨Function.injective_id, relMap_mem, fun v ↦ ?_, fun _ y _ ↦ ⟨y, rfl⟩⟩
  have h0 : ∀ (d : Fin 0 → ZFSet.{u}) (a : ZFSet.{u}),
      (Fin.snoc d a : Fin 1 → ZFSet.{u}) 0 = a := fun _ _ ↦ rfl
  have h1 : ∀ v : Fin 2 → ZFSet.{u}, set.singletonFormula.Realize v ↔ v 1 = {v 0} := fun v ↦ by
    rw [set.realize_singletonFormula, ZFSet.ext_iff]; simp
  have h2 : ∀ v : Fin 3 → ZFSet.{u}, set.upairFormula.Realize v ↔ v 2 = {v 0, v 1} := fun v ↦ by
    rw [set.realize_upairFormula, ZFSet.ext_iff]; simp
  have h3 : ∀ v : Fin 3 → ZFSet.{u}, set.pairFormula.Realize v ↔ v 2 = pair (v 0) (v 1) := by
    intro v
    rw [set.pairFormula, Formula.Realize]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      Formula.boundedFormula_realize_relabel, h1, h2]
    simp [h0]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      ext z
      rw [pair, mem_pair]
      exact ⟨c z, by rintro (rfl | rfl) <;> assumption⟩
    · intro h
      rw [h]; simp [pair]
  rw [set.pairMemFormula, Formula.Realize]
  simp [Formula.boundedFormula_realize_relabel, h3, h0]

variable (hi : Nice i)
include hi

lemma realize_pairIn {m n : ℕ} (v : Fin 3 → Fin m ⊕ Fin n) (e : Fin m → U) (xs : Fin n → U) :
    (pairIn v).Realize e xs ↔ pair (i (Sum.elim e xs (v 0))) (i (Sum.elim e xs (v 1))) ∈
      i (Sum.elim e xs (v 2)) := by
  rw [pairIn, Formula.boundedFormula_realize_relabel, hi.pair]
  simp

lemma ext_nice {x y : U} : x = y ↔ ∀ t, i t ∈ i x ↔ i t ∈ i y := by
  refine ⟨fun h t ↦ by rw [h], fun h ↦ hi.inj (ZFSet.ext fun z ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩)⟩
  · obtain ⟨t, rfl⟩ := hi.trans _ _ k; exact (h t).1 k
  · obtain ⟨t, rfl⟩ := hi.trans _ _ k; exact (h t).2 k

lemma realize_cardF (v : Fin 1 → U) : cardF.Realize v ↔ ∀ l : U, i l ∈ i (v 0) → ∀ f : U,
    (∀ x y y' : U, pair (i x) (i y) ∈ i f → pair (i x) (i y') ∈ i f → y = y') →
    ∃ y : U, i y ∈ i (v 0) ∧ ∀ x : U, i x ∈ i l → pair (i x) (i y) ∉ i f := by
  simp only [cardF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_pairIn hi]
  simp [Matrix.empty_eq (default : Fin 0 → U), hi.mem]

lemma realize_omF (v : Fin 1 → U) : omF.Realize v ↔
    i (v 0) = Ordinal.omega0.toZFSet := by
  have h : omF.Realize v ↔ (∃ x : U, i x ∈ i (v 0)) ∧
      (∀ x y : U, i x ∈ i (v 0) → i y ∈ i x → i y ∈ i (v 0)) ∧
      (∀ x : U, i x ∈ i (v 0) → ∃ s : U, i s ∈ i (v 0) ∧ ∀ t : U, i t ∈ i s ↔ t = x ∨ i t ∈ i x) ∧
      ∀ x : U, i x ∈ i (v 0) → (∃ y : U, i y ∈ i x) →
        ∃ p : U, i p ∈ i (v 0) ∧ ∀ t : U, i t ∈ i x ↔ t = p ∨ i t ∈ i p := by
    simp only [omF, Formula.Realize, BoundedFormula.realize_inf, and_assoc]
    simp [Matrix.empty_eq (default : Fin 0 → U), hi.mem]
  have hins : ∀ s x : U, (∀ t : U, i t ∈ i s ↔ t = x ∨ i t ∈ i x) ↔ i s = insert (i x) (i x) := by
    intro s x
    constructor
    · intro h
      ext z
      rw [mem_insert_iff]
      constructor
      · intro hz
        obtain ⟨t, rfl⟩ := hi.trans _ _ hz
        exact ((h t).1 hz).imp (congrArg i) id
      · intro hz
        have : ∃ t, i t = z := hz.elim (fun e ↦ ⟨x, e.symm⟩) (hi.trans _ _)
        obtain ⟨t, rfl⟩ := this
        exact (h t).2 (hz.imp (fun e ↦ hi.inj e) id)
    · intro e t
      rw [e, mem_insert_iff, hi.inj.eq_iff]
  simp only [hins] at h
  have hsuc : ∀ n : ℕ, insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet =
      ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := fun n ↦ by
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
  have hom : ∀ z : ZFSet.{u}, z ∈ Ordinal.omega0.{u}.toZFSet ↔
      ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet := by
    intro z
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩
  rw [h]
  constructor
  · rintro ⟨⟨x, hx⟩, h1, h2, h3⟩
    have key : ∀ z : ZFSet.{u}, z ∈ i (v 0) → ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet := by
      intro z
      induction z using ZFSet.inductionOn with
      | h z ih =>
        intro hz
        obtain ⟨y, rfl⟩ := hi.trans _ _ hz
        rcases ZFSet.eq_empty_or_nonempty (i y) with e | ⟨w, hw⟩
        · exact ⟨0, by simpa using e⟩
        · obtain ⟨w, rfl⟩ := hi.trans _ _ hw
          obtain ⟨p, hp, e⟩ := h3 y hz ⟨w, hw⟩
          obtain ⟨n, hn⟩ := ih (i p) (e ▸ mem_insert _ _) hp
          exact ⟨n + 1, by rw [e, hn, hsuc]⟩
    have hall : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ i (v 0) := by
      intro n
      induction n with
      | zero =>
        obtain ⟨m, hm⟩ := key _ hx
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact hm ▸ hx
        · have h0 : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ i x := by
            rw [hm]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 hm0)
          obtain ⟨y, hy⟩ := hi.trans _ _ h0
          rw [← hy] at h0 ⊢
          exact h1 x y hx h0
      | succ n ih =>
        obtain ⟨y, hy⟩ := hi.trans _ _ ih
        obtain ⟨s, hs, e⟩ := h2 y (hy ▸ ih)
        rw [← hsuc, ← hy, ← e]; exact hs
    ext z
    rw [hom]
    exact ⟨key z, by rintro ⟨n, rfl⟩; exact hall n⟩
  · intro e
    have hat : ∀ n : ℕ, ∃ x : U, i x = (n : Ordinal.{u}).toZFSet := fun n ↦
      hi.trans (v 0) _ (e ▸ (hom _).2 ⟨n, rfl⟩)
    simp only [e, hom]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hat 0; exact ⟨x, 0, hx⟩
    · rintro x y ⟨n, hn⟩ hy
      rw [hn] at hy
      obtain ⟨a, ha, e'⟩ := Ordinal.mem_toZFSet_iff.1 hy
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 n))
      exact ⟨m, e'.symm⟩
    · rintro x ⟨n, hn⟩
      obtain ⟨s, hs⟩ := hat (n + 1)
      exact ⟨s, ⟨_, hs⟩, by rw [hs, hn, hsuc]⟩
    · rintro x ⟨n, hn⟩ ⟨y, hy⟩
      cases n with
      | zero => rw [hn] at hy; simp at hy
      | succ n =>
        obtain ⟨p, hp⟩ := hat n
        exact ⟨p, ⟨n, hp⟩, by rw [hn, hp, hsuc]⟩

lemma realize_twoF (v : Fin 1 → U) : twoF.Realize v ↔ i (v 0) = two := by
  have h : twoF.Realize v ↔ ∃ z o : U, (∀ x : U, i x ∉ i z) ∧ (∀ x : U, i x ∈ i o ↔ x = z) ∧
      ∀ x : U, i x ∈ i (v 0) ↔ x = z ∨ x = o := by
    simp only [twoF, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      and_assoc]
    simp [Matrix.empty_eq (default : Fin 0 → U), hi.mem]
  rw [h]
  constructor
  · rintro ⟨z, o, h1, h2, h3⟩
    have hz : i z = ∅ := (eq_empty _).2 fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hi.trans _ _ hy; exact h1 x hy
    have ho : i o = {∅} := by
      ext y
      rw [mem_singleton, ← hz]
      constructor
      · intro hy; obtain ⟨x, rfl⟩ := hi.trans _ _ hy; rw [(h2 x).1 hy]
      · rintro rfl; exact (h2 z).2 rfl
    ext y
    rw [two, mem_pair, ← ho, ← hz]
    constructor
    · intro hy; obtain ⟨x, rfl⟩ := hi.trans _ _ hy
      exact ((h3 x).1 hy).imp (congrArg i) (congrArg i)
    · rintro (rfl | rfl)
      exacts [(h3 z).2 (.inl rfl), (h3 o).2 (.inr rfl)]
  · intro e
    obtain ⟨z, hz⟩ := hi.trans (v 0) ∅ (by rw [e]; simp [two])
    obtain ⟨o, ho⟩ := hi.trans (v 0) {∅} (by rw [e]; simp [two])
    refine ⟨z, o, fun x ↦ by rw [hz]; exact notMem_empty _, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [ho, mem_singleton, ← hz, hi.inj.eq_iff]
    · rw [e, two, mem_pair, ← ho, ← hz, hi.inj.eq_iff, hi.inj.eq_iff]

lemma realize_towerF (ho : ∀ w : Fin 1 → U, set.isOrdinalFormula.Realize w ↔ (i (w 0)).IsOrdinal)
    (v : Fin 3 → U) : towerF.Realize v ↔ i (v 0) = Ordinal.omega0.toZFSet ∧
      (i (v 2)).IsOrdinal ∧ i (v 0) ∈ i (v 1) ∧ i (v 1) ∈ i (v 2) ∧
      cardF.Realize ![v 1] ∧ cardF.Realize ![v 2] := by
  have e : ∀ k : Fin 3, v ∘ ![k] = ![v k] := fun k ↦ by ext j; fin_cases j; rfl
  simp only [towerF, Formula.realize_inf, Formula.realize_relabel, e, realize_omF hi, ho,
    and_assoc]
  simp [Formula.Realize, hi.mem]

end Realize

/-! ### Transitive sets in which the axioms of ZF are true -/

section
variable {N : ZFSet.{u}} [Fact N.IsTransitive] [N ⊨ Theory.zf]

omit [N ⊨ Theory.zf] in
lemma realize_funcIn {m n : ℕ} (v : Fin 3 → Fin m ⊕ Fin n) (e : Fin m → N) (xs : Fin n → N) :
    (funcIn v).Realize e xs ↔ IsFunc (Sum.elim e xs (v 0)).1 (Sum.elim e xs (v 1)).1
      (Sum.elim e xs (v 2)).1 := by
  rw [funcIn, Formula.boundedFormula_realize_relabel, tr.realize_isFuncFormula]
  simp

omit [Fact N.IsTransitive] [N ⊨ Theory.zf] in
lemma realize_cardIn {m n : ℕ} (v : Fin m ⊕ Fin n) (e : Fin m → N) (xs : Fin n → N) :
    (cardIn v).Realize e xs ↔ cardF.Realize ![Sum.elim e xs v] := by
  rw [cardIn, Formula.boundedFormula_realize_relabel]
  refine iff_of_eq (congrArg cardF.Realize (funext fun j ↦ ?_))
  fin_cases j; simp

/-- For an ordinal the formula `cardF` says that it is a cardinal number. -/
lemma cardF_iff {κ : N} (hκ : κ.1.IsOrdinal) : cardF.Realize ![κ] ↔ CardIn N κ.1 := by
  rw [realize_cardF (nice_coe tr)]
  constructor
  · intro h
    refine ⟨κ.2, hκ, fun l hl f hf hs ↦ ?_⟩
    obtain ⟨y, hy, h'⟩ := h (el (y := κ) hl) hl ⟨f, hf⟩ fun x y y' h h' ↦
      Subtype.ext (hs.1.eq_of_pair_mem h h')
    obtain ⟨x, hx, hxy⟩ := hs.exists_mem hy
    exact h' (el (y := el (y := κ) hl) hx) hx hxy
  · intro h l hl f hf
    by_contra hno
    simp only [not_exists, not_and, not_forall, not_not] at hno
    refine no_onto (κ := κ) h (l := l) hl (R := fun x y ↦ (pr x y).1 ∈ f.1)
      (by dfb [DfbF.const (Set.mem_univ f)]) hf fun y hy ↦ ?_
    obtain ⟨x, hx, h'⟩ := hno y hy
    exact ⟨x, hx, h'⟩

lemma realize_tower {v : Fin 3 → N} : towerF.Realize v ↔ (v 0).1 = Ordinal.omega0.toZFSet ∧
    (v 0).1 ∈ (v 1).1 ∧ (v 1).1 ∈ (v 2).1 ∧ CardIn N (v 1).1 ∧ CardIn N (v 2).1 := by
  rw [realize_towerF (nice_coe tr) tr.realize_isOrdinalFormula]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h3, h4, (cardF_iff (h2.mem h4)).1 h5, (cardF_iff h2).1 h6⟩
  · rintro ⟨h1, h3, h4, h5, h6⟩
    exact ⟨h1, h6.2.1, h3, h4, (cardF_iff h5.2.1).2 h5, (cardF_iff h6.2.1).2 h6⟩

lemma realize_twoCardinals : N ⊨ twoCardinals ↔ ∃ c κ, Ordinal.omega0.toZFSet ∈ c ∧ c ∈ κ ∧
    CardIn N c ∧ CardIn N κ := by
  rw [twoCardinals, Sentence.Realize, Formula.realize_iExs]
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, realize_tower]
  constructor
  · rintro ⟨v, h1, h2, h3, h4, h5⟩
    exact ⟨_, _, h1 ▸ h2, h3, h4, h5⟩
  · rintro ⟨c, κ, h1, h2, h3, h4⟩
    exact ⟨![om, ⟨c, h3.1⟩, ⟨κ, h4.1⟩], rfl, h1, h2, h3, h4⟩

/-- What `2^ℵ₀ ≥ ℵ₂` says in `N`. -/
lemma realize_geAleph2 : N ⊨ geAleph2 ↔ ∃ c κ, Ordinal.omega0.toZFSet ∈ c ∧ c ∈ κ ∧
    CardIn N c ∧ CardIn N κ ∧ ∃ S ∈ N, (∀ f ∈ S, IsFunc Ordinal.omega0.toZFSet two f) ∧
      ∃ j ∈ N, IsInjFunc κ S j := by
  rw [geAleph2, Sentence.Realize, Formula.realize_iExs]
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf, realize_tower,
    realize_twoF (nice_coe tr), (tr (M := N)).realize_isInjFuncFormula, and_assoc]
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_funcIn]
  simp [Matrix.empty_eq (default : Fin 0 → N)]
  constructor
  · rintro ⟨v, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨(v 1).1, h1 ▸ h2, (v 2).1, h3, h4, h5, (v 4).1, (v 4).2, fun f hf ↦ ?_, (v 5).1, (v 5).2, h8⟩
    rw [← h1, ← h6]
    exact h7 f (tr.mem_trans hf (v 4).2) hf
  · rintro ⟨c, h1, κ, h2, h3, h4, S, hS, h5, j, hj, h6⟩
    exact ⟨![om, ⟨c, h3.1⟩, ⟨κ, h4.1⟩, ⟨two, two_mem⟩, ⟨S, hS⟩, ⟨j, hj⟩], rfl, h1, h2, h3, h4,
      rfl, fun f _ hf ↦ h5 f hf, h6⟩

/-- What the continuum hypothesis says in `N`. -/
lemma realize_ch : N ⊨ ch ↔ ∃ c, Ordinal.omega0.toZFSet ∈ c ∧ CardIn N c ∧
    (∀ l ∈ c, Ordinal.omega0.toZFSet ∈ l → ¬ CardIn N l) ∧
    ∃ S ∈ N, (∀ f, f ∈ S ↔ f ∈ N ∧ IsFunc Ordinal.omega0.toZFSet two f) ∧
      ∃ f ∈ N, IsInjFunc c S f ∧ IsSurjFunc c S f := by
  have e : ∀ v : Fin 5 → N, v ∘ ![1] = ![v 1] := fun v ↦ by ext j; fin_cases j; rfl
  rw [ch, Sentence.Realize, Formula.realize_iExs]
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf, e,
    realize_twoF (nice_coe tr), realize_omF (nice_coe tr), (tr (M := N)).realize_isInjFuncFormula,
    (tr (M := N)).realize_isSurjFuncFormula, (tr (M := N)).realize_isOrdinalFormula, and_assoc]
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_not, realize_funcIn, realize_cardIn]
  simp [Matrix.empty_eq (default : Fin 0 → N)]
  constructor
  · rintro ⟨v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨(v 1).1, h1 ▸ h3, (cardF_iff h2).1 h4, fun l hl hol hc ↦ ?_, (v 3).1, (v 3).2,
      fun f ↦ ?_, (v 4).1, (v 4).2, h8, h9⟩
    · exact h5 l hc.1 hl (h1 ▸ hol) ((cardF_iff (κ := ⟨l, hc.1⟩) hc.2.1).2 hc)
    · rw [← h1, ← h6]
      exact ⟨fun hf ↦ ⟨tr.mem_trans hf (v 3).2, (h7 f (tr.mem_trans hf (v 3).2)).1 hf⟩,
        fun hf ↦ (h7 f hf.1).2 hf.2⟩
  · rintro ⟨c, h1, h2, h3, S, hS, h4, f, hf, h5, h6⟩
    refine ⟨![om, ⟨c, h2.1⟩, ⟨two, two_mem⟩, ⟨S, hS⟩, ⟨f, hf⟩], rfl, h2.2.1, h1,
      (cardF_iff (κ := ⟨c, h2.1⟩) h2.2.1).2 h2, fun l hl hlc hol hc ↦ ?_, rfl, fun g hg ↦ ?_,
      h5, h6⟩
    · exact h3 l hlc hol ((cardF_iff (κ := ⟨l, hl⟩) (h2.2.1.mem hlc)).1 hc)
    · exact (h4 g).trans (and_iff_right hg)

/-- If `j` is injective on a cardinal number `κ` with values in `S`, then no function maps a smaller
ordinal onto `S`. -/
lemma no_surj {κ l S S' j f : ZFSet.{u}} (hκ : CardIn N κ) (hl : l ∈ κ) (hj : j ∈ N) (hf : f ∈ N)
    (hS : S ⊆ S') (hjS : IsInjFunc κ S j) (hfS : IsSurjFunc l S' f) : False := by
  let K : N := ⟨κ, hκ.1⟩
  let j' : N := ⟨j, hj⟩
  let f' : N := ⟨f, hf⟩
  refine no_onto (κ := K) hκ (l := el (y := K) hl) hl
    (R := fun x y ↦ ∃ s : N, (pr x s).1 ∈ f'.1 ∧ (pr y s).1 ∈ j'.1)
    (by dfb [DfbF.const (Set.mem_univ _)]) ?_ fun y hy ↦ ?_
  · rintro x y y' ⟨s, h1, h2⟩ ⟨s', h3, h4⟩
    obtain rfl : s = s' := Subtype.ext (hfS.1.eq_of_pair_mem h1 h3)
    exact Subtype.ext (hjS.eq_of_pair_mem h2 h4)
  · obtain ⟨s, hs, h1⟩ := hjS.1.exists_mem hy
    obtain ⟨x, hx, h2⟩ := hfS.exists_mem (hS hs)
    obtain ⟨hxN, hsN⟩ := comp_mem (z := f') h2
    exact ⟨⟨x, hxN⟩, hx, ⟨s, hsN⟩, h2, h1⟩

/-- `2^ℵ₀ ≥ ℵ₂` contradicts the continuum hypothesis. -/
theorem not_ch_of_geAleph2 (h : N ⊨ geAleph2) : ¬ N ⊨ ch := by
  rw [realize_geAleph2] at h
  rw [realize_ch]
  obtain ⟨c, κ, h1, h2, h3, h4, S, -, h5, j, hj, h6⟩ := h
  rintro ⟨d, k1, k2, k3, S', hS', k4, f, hf, -, k5⟩
  have hd : d ∈ κ := by
    rcases k2.2.1.mem_trichotomous h3.2.1 with h | rfl | h
    · exact h4.2.1.mem_trans h h2
    · exact h2
    · exact absurd h3 (k3 c h h1)
  -- the values of `j` are functions in `N`
  have hval : ∀ s, (∃ y, pair y s ∈ j) → s ∈ S' := by
    rintro s ⟨y, hy⟩
    exact (k4 s).2 ⟨(comp_mem (z := (⟨j, hj⟩ : N)) hy).2, h5 s (pair_mem_prod.1 (h6.1.1 hy)).2⟩
  have hj' : IsInjFunc κ S' j := by
    refine ⟨⟨fun w hw ↦ ?_, h6.1.2⟩, h6.2⟩
    obtain ⟨y, hy, s, -, rfl⟩ := mem_prod.1 (h6.1.1 hw)
    exact pair_mem_prod.2 ⟨hy, hval s ⟨y, hw⟩⟩
  exact no_surj h4 hd hj hf (fun _ h ↦ h) hj' k5

end

end Arche.Lessons.ModelsOfSetTheory.ContinuumSentences
