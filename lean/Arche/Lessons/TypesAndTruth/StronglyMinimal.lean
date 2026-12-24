import Arche.Lessons.TypesAndTruth.Dimension
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps

/-!
# Strongly minimal theories

`logic.types.strongly-minimal.proof`. The set of all models is taken in one universe. The elements
`x` with `φ(x, a)` are described by a formula `φ` whose variables are `α` for the tuple `a` and one
further variable for `x`.
-/

namespace Arche.Lessons.TypesAndTruth.StronglyMinimal
open FirstOrder FirstOrder.Language Set Cardinal Dimension

universe u
variable {L : FirstOrder.Language.{u, u}} {M N : Type u} [L.Structure M] [L.Structure N]
variable {α β : Type} {m n : ℕ}

/-- `φ(M, a) = {x | M ⊨ φ(x, a)}` -/
def fib (φ : L.Formula (α ⊕ Unit)) (a : α → M) : Set M := {x | φ.Realize (Sum.elim a fun _ => x)}

set_option linter.dupNamespace false in
/-- `T` is strongly minimal: in every model the definable sets of elements are finite or have a
finite complement. -/
def StronglyMinimal (T : L.Theory) : Prop :=
  ∀ (M : Type u) [L.Structure M] [M ⊨ T] (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (c : Fin m → M),
    (fib φ c).Finite ∨ (fib φ c)ᶜ.Finite

variable (L) in
/-- The union of the finite sets `φ(M, c)` with `c` in `A`. -/
def acl (A : Set M) : Set M :=
  {x | ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (c : Fin m → M),
    (∀ i, c i ∈ A) ∧ (fib φ c).Finite ∧ x ∈ fib φ c}

/-! ### Formulas -/

/-- Change the variables of the tuple. -/
def ren (g : α → β) (φ : L.Formula (α ⊕ Unit)) : L.Formula (β ⊕ Unit) := φ.relabel (Sum.map g id)

lemma fib_ren (g : α → β) (φ : L.Formula (α ⊕ Unit)) (a : β → M) :
    fib (ren g φ) a = fib φ (a ∘ g) := by
  ext x
  simp only [fib, ren, mem_ofPred_eq, Formula.realize_relabel]
  rw [Sum.elim_comp_map]; rfl

lemma fib_inf (φ ψ : L.Formula (α ⊕ Unit)) (a : α → M) : fib (φ ⊓ ψ) a = fib φ a ∩ fib ψ a := by
  ext x; exact Formula.realize_inf
lemma fib_not (φ : L.Formula (α ⊕ Unit)) (a : α → M) : fib φ.not a = (fib φ a)ᶜ := by
  ext x; exact Formula.realize_not

/-- The formula "at most `n` elements `x` satisfy `φ(x, y)`". -/
noncomputable def atMost (n : ℕ) (φ : L.Formula (α ⊕ Unit)) : L.Formula α :=
  Formula.iExs (Fin n) (Formula.iAlls Unit ((ren Sum.inl φ).imp
    (Formula.iSup fun i : Fin n => Term.equal (var (.inr ())) (var (.inl (.inr i))))))

lemma realize_atMost [Nonempty M] (φ : L.Formula (α ⊕ Unit)) (a : α → M) :
    (atMost n φ).Realize a ↔ (fib φ a).encard ≤ n := by
  have key : (atMost n φ).Realize a ↔ ∃ x : Fin n → M, ∀ y ∈ fib φ a, ∃ i, y = x i := by
    rw [atMost, Formula.realize_iExs]
    refine exists_congr fun x => ?_
    rw [Formula.realize_iAlls]
    constructor
    · intro h y hy
      have := h fun _ => y
      rw [Formula.realize_imp, Formula.realize_iSup] at this
      have h2 : y ∈ fib (ren Sum.inl φ) (Sum.elim a x) := by rw [fib_ren]; exact hy
      obtain ⟨i, hi⟩ := this h2
      exact ⟨i, by simpa using hi⟩
    · intro h y
      rw [Formula.realize_imp, Formula.realize_iSup]
      intro hy
      have h2 : y () ∈ fib (ren Sum.inl φ) (Sum.elim a x) := hy
      rw [fib_ren] at h2
      obtain ⟨i, hi⟩ := h _ h2
      exact ⟨i, by simpa using hi⟩
  rw [key]
  constructor
  · rintro ⟨x, hx⟩
    calc (fib φ a).encard ≤ (range x).encard := encard_le_encard fun y hy => by
          obtain ⟨i, rfl⟩ := hx y hy; exact ⟨i, rfl⟩
      _ ≤ (Set.univ : Set (Fin n)).encard := by rw [← image_univ]; exact encard_image_le _ _
      _ = n := by simp
  · intro h
    have f : (fib φ a).Finite := finite_of_encard_le_coe h
    rcases (fib φ a).eq_empty_or_nonempty with h0 | ⟨y₀, h0⟩
    · exact ⟨fun _ => Classical.arbitrary M, by simp [h0]⟩
    · -- list the elements, and repeat one of them
      have hc : f.toFinset.card ≤ n := by
        rw [← Nat.cast_le (α := ℕ∞), ← f.encard_eq_coe_toFinset_card]; exact h
      let e := f.toFinset.equivFin
      refine ⟨fun i => if hi : i.val < f.toFinset.card then (e.symm ⟨i, hi⟩).1 else y₀,
        fun y hy => ?_⟩
      have hy' : y ∈ f.toFinset := by simpa using hy
      exact ⟨⟨(e ⟨y, hy'⟩).val, (e ⟨y, hy'⟩).2.trans_le hc⟩, by simp⟩

/-- In the definition of `acl` the tuples may be indexed by any finite set. -/
lemma mem_acl [Finite α] {A : Set M} {φ : L.Formula (α ⊕ Unit)} {a : α → M} (ha : ∀ i, a i ∈ A)
    (hf : (fib φ a).Finite) {x : M} (hx : x ∈ fib φ a) : x ∈ acl L A := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have : fib (ren e φ) (a ∘ e.symm) = fib φ a := by
    rw [fib_ren]; congr 1; funext i; simp
  exact ⟨m, ren e φ, a ∘ e.symm, fun i => ha _, this ▸ hf, this ▸ hx⟩

/-! ### Step 1 -/

/-- An algebraic element satisfies a formula that has at most `n` solutions for all parameters. -/
lemma bounded [Nonempty M] {A : Set M} {c : M} (h : c ∈ acl L A) :
    ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (a : Fin m → M) (n : ℕ), (∀ i, a i ∈ A) ∧
      c ∈ fib φ a ∧ ∀ a' : Fin m → M, (fib φ a').encard ≤ n := by
  obtain ⟨m, ψ, a, ha, hf, hc⟩ := h
  have hle : (fib ψ a).encard ≤ (fib ψ a).ncard := hf.cast_ncard_eq.ge
  have e : ∀ a' : Fin m → M, fib (ψ ⊓ (atMost (fib ψ a).ncard ψ).relabel Sum.inl) a' =
      {x | x ∈ fib ψ a' ∧ (fib ψ a').encard ≤ (fib ψ a).ncard} := by
    intro a'
    rw [fib_inf]; ext x
    refine and_congr_right fun _ => ?_
    rw [← realize_atMost]
    simp only [fib, mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_inl]
  refine ⟨m, _, a, (fib ψ a).ncard, ha, by rw [e]; exact ⟨hc, hle⟩, fun a' => ?_⟩
  rw [e]
  by_cases h : (fib ψ a').encard ≤ (fib ψ a).ncard
  · exact (encard_le_encard (by intro x hx; exact hx.1)).trans h
  · simp [h]

lemma acl_idem [Nonempty M] (A : Set M) : acl L (acl L A) ⊆ acl L A := by
  intro c hc
  obtain ⟨m, φ, d, n, hd, hc, hn⟩ := bounded hc
  choose k θ a ha hf hθ using hd
  -- there are `y₁, …, yₘ` with `θᵢ(yᵢ, a)` and `φ(x, y)`
  let χ : L.Formula ((Σ i, Fin (k i)) ⊕ Unit) := Formula.iExs (Fin m)
    ((Formula.iInf fun i => (θ i).relabel
      (Sum.elim (fun j => .inl (.inl ⟨i, j⟩)) fun _ => .inr i)) ⊓
      φ.relabel (Sum.elim .inr fun _ => .inl (.inr ())))
  have e : fib χ (fun p => a p.1 p.2) =
      ⋃ y ∈ {y : Fin m → M | ∀ i, y i ∈ fib (θ i) (a i)}, fib φ y := by
    ext x
    simp only [fib, χ, mem_ofPred_eq, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_iInf, Formula.realize_relabel, mem_iUnion, exists_prop]
    refine exists_congr fun y => and_congr (forall_congr' fun i => iff_of_eq ?_) (iff_of_eq ?_)
    · congr 1; funext j; rcases j with j | j <;> rfl
    · congr 1; funext j; rcases j with j | j <;> rfl
  refine mem_acl (a := fun p : Σ i, Fin (k i) => a p.1 p.2) (φ := χ) (fun p => ha _ _) ?_ ?_
  · rw [e]
    refine Set.Finite.biUnion ?_ fun y _ => finite_of_encard_le_coe (hn y)
    have := Set.Finite.pi' hf
    exact this
  · rw [e]; exact mem_iUnion₂.2 ⟨d, hθ, hc⟩

/-! ### Step 2: the exchange property -/

omit [L.Structure M] in
open Classical in
/-- `φ(x, a)`, where those members of `a` that are equal to `b` are regarded as a variable `y`. -/
lemma split (φ : L.Formula (Fin m ⊕ Unit)) (a : Fin m → M) (b : M) :
    ∃ (ψ : L.Formula ({i // a i ≠ b} ⊕ (Unit ⊕ Unit))), ∀ (K : Type u) [L.Structure K]
      (a' : {i // a i ≠ b} → K) (y x : K), ψ.Realize (Sum.elim a' (Sum.elim (fun _ => y) fun _ => x)) ↔
        x ∈ fib φ fun i => if h : a i ≠ b then a' ⟨i, h⟩ else y := by
  refine ⟨φ.relabel (Sum.elim (fun i => if h : a i ≠ b then .inl ⟨i, h⟩ else .inr (.inl ()))
    fun _ => .inr (.inr ())), fun K _ a' y x => ?_⟩
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  rcases j with i | i
  · by_cases h : a i = b <;> simp [h]
  · rfl

lemma exchange [Infinite M]
    (hM : ∀ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (c : Fin m → M),
      (fib φ c).Finite ∨ (fib φ c)ᶜ.Finite) {A : Set M} {b c : M}
    (h : c ∈ acl L (insert b A)) (h' : c ∉ acl L A) : b ∈ acl L (insert c A) := by
  classical
  obtain ⟨m, φ, a, n, ha, hc, hn⟩ := bounded h
  obtain ⟨ψ, hψ⟩ := split φ a b
  let a₀ : {i // a i ≠ b} → M := fun i => a i
  have ha₀ : ∀ i, a₀ i ∈ A := fun i => (ha i).resolve_left i.2
  let S : M → Set M := fun y => fib φ fun i => if h : a i ≠ b then a₀ ⟨i, h⟩ else y
  have hc : c ∈ S b := by
    convert hc using 2; funext i; by_cases h : a i ≠ b <;> simp_all [a₀]
  -- the set of all `y` with `φ(c, y)`
  let ψ₁ : L.Formula (({i // a i ≠ b} ⊕ Unit) ⊕ Unit) :=
    ψ.relabel (Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun _ => .inr ()) fun _ => .inl (.inr ())))
  have h1 : ∀ x, fib ψ₁ (Sum.elim a₀ fun _ => x) = {y | x ∈ S y} := by
    intro x; ext y
    refine Iff.trans ?_ (hψ M a₀ y x)
    simp only [fib, ψ₁, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    rcases j with j | j | j <;> rfl
  have mem1 : ∀ i, (Sum.elim a₀ fun _ : Unit => c) i ∈ insert c A := by
    rintro (i | i)
    · exact .inr (ha₀ i)
    · exact .inl rfl
  by_cases f : {y | c ∈ S y}.Finite
  · exact mem_acl (φ := ψ₁) mem1 (by rw [h1]; exact f) (by rw [h1]; exact hc)
  exfalso
  -- otherwise the complement has `l` elements
  have f' : {y | c ∈ S y}ᶜ.Finite := by
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ({i // a i ≠ b} ⊕ Unit)
    have := hM k (ren e ψ₁) ((Sum.elim a₀ fun _ => c) ∘ e.symm)
    rw [fib_ren, Function.comp_assoc, e.symm_comp_self, Function.comp_id, h1] at this
    exact this.resolve_left f
  -- the formula `∃^{≤ l} y ¬ φ(x, y)`
  let χ : L.Formula ({i // a i ≠ b} ⊕ Unit) := atMost {y | c ∈ S y}ᶜ.ncard ψ₁.not
  have h2 : ∀ x, x ∈ fib χ a₀ ↔ {y | x ∈ S y}ᶜ.encard ≤ {y | c ∈ S y}ᶜ.ncard := by
    intro x
    rw [← h1 x, ← fib_not, ← realize_atMost]; rfl
  have inf : (fib χ a₀).Infinite := fun k =>
    h' (mem_acl ha₀ k ((h2 c).2 f'.cast_ncard_eq.ge))
  obtain ⟨X, hX, hcard⟩ := inf.exists_subset_card_eq (n + 1)
  -- some `b'` lies in all of the sets `{y | φ(xᵢ, y)}`
  have fU : (⋃ x ∈ (X : Set M), {y | x ∈ S y}ᶜ).Finite :=
    X.finite_toSet.biUnion fun x hx => finite_of_encard_le_coe ((h2 x).1 (hX hx))
  obtain ⟨b', hb'⟩ := fU.exists_notMem
  have hXb : (X : Set M) ⊆ S b' := fun x hx => by
    by_contra h; exact hb' (mem_iUnion₂.2 ⟨x, hx, h⟩)
  have := (encard_le_encard hXb).trans (hn _)
  rw [encard_coe_eq_coe_finsetCard, hcard, Nat.cast_le] at this
  omega

lemma closure [Infinite M]
    (hM : ∀ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (c : Fin m → M),
      (fib φ c).Finite ∨ (fib φ c)ᶜ.Finite) : Closure (acl L (M := M)) where
  subset A x hx := by
    have e : fib (L := L) (Term.equal (var (.inr ())) (var (.inl ()))) (fun _ : Unit => x) = {x} := by
      ext y; simp [fib]
    exact mem_acl (fun _ => hx) (e ▸ finite_singleton x) (e ▸ mem_singleton x)
  mono s := fun x ⟨m, φ, c, h, k⟩ => ⟨m, φ, c, fun i => s (h i), k⟩
  idem := acl_idem
  finitary := fun {A c} ⟨m, φ, a, h, k⟩ => ⟨range a, by rintro _ ⟨i, rfl⟩; exact h i,
    finite_range a, m, φ, a, fun i => ⟨i, rfl⟩, k⟩
  exchange := exchange hM

/-! ### Step 4: independent tuples satisfy the same formulas -/

/-- The truth of a formula with a tuple and one further element, by the number of solutions. -/
lemma generic [Infinite M]
    (hM : ∀ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (c : Fin m → M),
      (fib φ c).Finite ∨ (fib φ c)ᶜ.Finite) (φ : L.Formula (Fin n ⊕ Unit)) (b : Fin n → M) {x : M}
    (hx : x ∉ acl L (range b)) : x ∈ fib φ b ↔ ∃ l, (atMost l φ.not).Realize b := by
  simp only [realize_atMost, fib_not]
  constructor
  · intro h
    have : ¬ (fib φ b).Finite := fun f => hx (mem_acl (a := b) mem_range_self f h)
    have := (hM _ φ b).resolve_left this
    exact ⟨_, this.cast_ncard_eq.ge⟩
  · rintro ⟨l, hl⟩
    by_contra h
    have h : x ∈ fib φ.not b := by rw [fib_not]; exact h
    exact hx (mem_acl (a := b) mem_range_self (by
      rw [fib_not]; exact finite_of_encard_le_coe hl) h)

lemma same_formulas {T : L.Theory} (hT : T.IsComplete) (inf : ∀ (M : Type u) [L.Structure M]
    [M ⊨ T] [Nonempty M], Infinite M) (sm : StronglyMinimal T) [M ⊨ T] [N ⊨ T] [Nonempty M]
    [Nonempty N] : ∀ (n : ℕ) (b : Fin n → M) (b' : Fin n → N), Function.Injective b →
      Function.Injective b' → Indep (acl L) (range b) → Indep (acl L) (range b') →
        ∀ φ : L.Formula (Fin n), φ.Realize b ↔ φ.Realize b'
  | 0, b, b', _, _, _, _, φ => by
    -- formulas without free variables
    have key : ∀ (K : Type u) [L.Structure K] (c : Fin 0 → K),
        K ⊨ (φ.relabel Fin.elim0 : L.Sentence) ↔ φ.Realize c := by
      intro K _ c
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
    rw [← key M b, ← key N b', hT.realize_sentence_iff, hT.realize_sentence_iff]
  | n + 1, b, b', hb, hb', ib, ib', φ => by
    have := inf M; have := inf N
    have cM := closure (L := L) (sm M); have cN := closure (L := L) (sm N)
    -- the last element is not algebraic over the others
    have out : ∀ {K : Type u} [L.Structure K] (_ : Closure (acl L (M := K))) (c : Fin (n + 1) → K),
        Function.Injective c → Indep (acl L) (range c) →
        c (Fin.last n) ∉ acl L (range (Fin.init c)) ∧ Function.Injective (Fin.init c) ∧
          Indep (acl L) (range (Fin.init c)) := by
      intro K _ cl c hc ic
      refine ⟨fun h => ic _ ⟨_, rfl⟩ (cl.mono ?_ h), hc.comp (Fin.castSucc_injective n),
        ic.mono cl (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, rfl⟩, fun h => (Fin.castSucc_lt_last i).ne (hc h)⟩
    obtain ⟨o, i, k⟩ := out cM b hb ib
    obtain ⟨o', i', k'⟩ := out cN b' hb' ib'
    let ψ : L.Formula (Fin n ⊕ Unit) :=
      φ.relabel (Fin.snoc (α := fun _ => Fin n ⊕ Unit) Sum.inl (Sum.inr ()))
    have e : ∀ {K : Type u} [L.Structure K] (c : Fin (n + 1) → K),
        φ.Realize c ↔ c (Fin.last n) ∈ fib ψ (Fin.init c) := by
      intro K _ c
      simp only [fib, ψ, mem_ofPred_eq, Formula.realize_relabel]
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Fin.init]
    rw [e b, e b', generic (sm M) ψ _ o, generic (sm N) ψ _ o']
    exact exists_congr fun l => same_formulas hT inf sm n _ _ i i' k k' _

/-! ### Step 5: elementary maps -/

variable (L) in
/-- An elementary map from a part of `M` to `N`, as a set of pairs: the same formulas hold. -/
def Elem (G : Set (M × N)) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin m)) (p : Fin m → M × N), (∀ i, p i ∈ G) →
    (φ.Realize (fun i => (p i).1) ↔ φ.Realize fun i => (p i).2)

lemma Elem.any {G : Set (M × N)} (h : Elem L G) [Finite α] (φ : L.Formula α) (p : α → M × N)
    (hp : ∀ i, p i ∈ G) : φ.Realize (fun i => (p i).1) ↔ φ.Realize fun i => (p i).2 := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have := h m (φ.relabel e) (p ∘ e.symm) fun i => hp _
  simpa [Formula.realize_relabel, Function.comp_def] using this

lemma Elem.encard [Nonempty M] [Nonempty N] {G : Set (M × N)} (h : Elem L G) [Finite α]
    (φ : L.Formula (α ⊕ Unit)) (p : α → M × N) (hp : ∀ i, p i ∈ G) :
    (fib φ fun i => (p i).1).encard = (fib φ fun i => (p i).2).encard := by
  have key : ∀ n : ℕ, (fib φ fun i => (p i).1).encard ≤ n ↔ (fib φ fun i => (p i).2).encard ≤ n :=
    fun n => by rw [← realize_atMost, ← realize_atMost]; exact h.any _ p hp
  exact le_antisymm (ENat.forall_natCast_le_iff_le.1 fun n hn => by
      by_contra hc
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hc))
      exact absurd (hn.trans ((key k).2 hk.ge)) (by rw [hk]; exact not_le.2 (not_le.1 hc)))
    (ENat.forall_natCast_le_iff_le.1 fun n hn => by
      by_contra hc
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hc))
      exact absurd (hn.trans ((key k).1 hk.ge)) (by rw [hk]; exact not_le.2 (not_le.1 hc)))

/-- An elementary map can be extended to each algebraic element. -/
lemma Elem.extend [Nonempty M] [Nonempty N] {G : Set (M × N)} (h : Elem L G) {c : M}
    (hc : c ∈ acl L (Prod.fst '' G)) : ∃ d, Elem L (insert (c, d) G) := by
  classical
  -- a finite set `φ(M, a)` that contains `c`, with the smallest number of elements
  let Q : ℕ → Prop := fun n => ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Unit)) (p : Fin m → M × N),
    (∀ i, p i ∈ G) ∧ c ∈ fib φ (fun i => (p i).1) ∧ (fib φ fun i => (p i).1).encard = n
  have ex : ∃ n, Q n := by
    obtain ⟨m, φ, a, ha, hf, hx⟩ := hc
    choose p hp hpa using ha
    obtain rfl : (fun i => (p i).1) = a := funext hpa
    exact ⟨_, m, φ, p, hp, hx, hf.cast_ncard_eq.symm⟩
  obtain ⟨m, φ, p, hp, hx, hn⟩ := Nat.find_spec ex
  have least := fun n => Nat.find_min ex (m := n)
  generalize Nat.find ex = n at *
  have hn' := h.encard φ p hp
  obtain ⟨d, hd⟩ : (fib φ fun i => (p i).2).Nonempty := by
    rw [← encard_ne_zero, ← hn', encard_ne_zero]; exact ⟨c, hx⟩
  refine ⟨d, ?_⟩
  -- each formula with parameters in `A` that holds for `c` holds for `d`
  have key : ∀ (β : Type) [Finite β] (ψ : L.Formula (β ⊕ Unit)) (q : β → M × N), (∀ i, q i ∈ G) →
      c ∈ fib ψ (fun i => (q i).1) → d ∈ fib ψ fun i => (q i).2 := by
    intro β _ ψ q hq hψ
    let χ : L.Formula ((Fin m ⊕ β) ⊕ Unit) := ren Sum.inl φ ⊓ ren Sum.inr ψ
    let r : Fin m ⊕ β → M × N := Sum.elim p q
    have hr : ∀ i, r i ∈ G := by rintro (i | i); exacts [hp i, hq i]
    have e1 : fib χ (fun i => (r i).1) = fib φ (fun i => (p i).1) ∩ fib ψ fun i => (q i).1 := by
      rw [fib_inf, fib_ren, fib_ren]; rfl
    have e2 : fib χ (fun i => (r i).2) = fib φ (fun i => (p i).2) ∩ fib ψ fun i => (q i).2 := by
      rw [fib_inf, fib_ren, fib_ren]; rfl
    have hle : (fib χ fun i => (r i).1).encard ≤ n := by
      rw [e1, ← hn]; exact encard_le_encard inter_subset_left
    have eq : (fib χ fun i => (r i).1).encard = n := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) hle)
      rw [← hk, Nat.cast_le] at hle
      rw [← hk]
      by_contra hne
      have hlt : k < n := lt_of_le_of_ne hle fun e => hne (by rw [e])
      obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m ⊕ β)
      refine least k hlt ⟨s, ren e χ, r ∘ e.symm, fun i => hr _, ?_, ?_⟩
      · rw [fib_ren]
        have : ((fun i => ((r ∘ e.symm) i).1) ∘ e) = fun i => (r i).1 := by funext i; simp
        rw [this, e1]; exact ⟨hx, hψ⟩
      · rw [fib_ren]
        have : ((fun i => ((r ∘ e.symm) i).1) ∘ e) = fun i => (r i).1 := by funext i; simp
        rw [this, hk]
    -- so `φ(N, f(a))` is contained in `ψ(N, f(a'))`
    have e3 : fib φ (fun i => (p i).2) ∩ fib ψ (fun i => (q i).2) = fib φ fun i => (p i).2 := by
      have f : (fib φ fun i => (p i).2).Finite :=
        finite_of_encard_le_coe (k := n) (by rw [← hn', hn])
      refine f.eq_of_subset_of_encard_le' inter_subset_left ?_
      rw [← e2, ← h.encard χ r hr, eq, ← hn', hn]
    rw [← e3] at hd; exact hd.2
  -- hence the same formulas hold for `c` and `d`
  intro s ψ q hq
  let c' : Fin s → M := fun i => (q i).1
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : L.Formula ({i // q i ≠ (c, d)} ⊕ Unit),
      ∀ (K : Type u) [L.Structure K] (π : M × N → K),
        ψ.Realize (fun i => π (q i)) ↔ π (c, d) ∈ fib ψ' fun i => π (q i) := by
    refine ⟨ψ.relabel fun i => if h : q i ≠ (c, d) then .inl ⟨i, h⟩ else .inr (), fun K _ π => ?_⟩
    simp only [fib, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    by_cases h : q i ≠ (c, d)
    · simp [h]
    · have := not_not.1 h; simp [this]
  have mem : ∀ i : {i // q i ≠ (c, d)}, q i ∈ G := fun i => (hq i).resolve_left i.2
  rw [hψ' M Prod.fst, hψ' N Prod.snd]
  refine ⟨key _ ψ' (fun i => q i) mem, fun hd' => ?_⟩
  by_contra hc'
  have := key _ ψ'.not (fun i => q i) mem (by rw [fib_not]; exact hc')
  rw [fib_not] at this
  exact this hd'

/-! ### Step 6: models of the same dimension -/

lemma iso {T : L.Theory} (hT : T.IsComplete) (inf : ∀ (M : Type u) [L.Structure M] [M ⊨ T]
    [Nonempty M], Infinite M) (sm : StronglyMinimal T) [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
    {B : Set M} {B' : Set N} (hB : IsBasis (acl L) B) (hB' : IsBasis (acl L) B') (f : B ≃ B') :
    Nonempty (M ≃[L] N) := by
  classical
  have := inf M; have := inf N
  have cM := closure (L := L) (sm M); have cN := closure (L := L) (sm N)
  -- the map between the bases is elementary
  let G₀ : Set (M × N) := range fun b : B => (b.1, (f b).1)
  have h₀ : Elem L G₀ := by
    intro m φ p hp
    choose b hb using hp
    -- list the different members of the tuple
    let e := (Finset.univ.image b).equivFin
    let c : Fin (Finset.univ.image b).card → B := fun j => (e.symm j).1
    have hc : Function.Injective c := Subtype.val_injective.comp e.symm.injective
    let g : Fin m → Fin (Finset.univ.image b).card := fun i => e ⟨b i, by simp⟩
    have hg : ∀ i, c (g i) = b i := fun i => by simp [c, g]
    have := same_formulas hT inf sm _ (fun j => (c j).1) (fun j => (f (c j)).1)
      (Subtype.val_injective.comp hc) (Subtype.val_injective.comp (f.injective.comp hc))
      (hB.1.mono cM (by rintro _ ⟨j, rfl⟩; exact (c j).2))
      (hB'.1.mono cN (by rintro _ ⟨j, rfl⟩; exact (f (c j)).2)) (φ.relabel g)
    simp only [Formula.realize_relabel, Function.comp_def, hg] at this
    simpa only [← hb] using this
  obtain ⟨G, hG0, hG⟩ := zorn_subset_nonempty {G : Set (M × N) | Elem L G} (by
    intro C hC chain ne
    refine ⟨⋃₀ C, fun m φ p hp => ?_, fun s hs => subset_sUnion_of_mem hs⟩
    obtain ⟨G, hG, hr⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion ne
      chain.directedOn (finite_range p) (by rintro _ ⟨i, rfl⟩; exact hp i)
    exact hC hG m φ p fun i => hr ⟨i, rfl⟩) G₀ h₀
  have eG : Elem L G := hG.prop
  -- it is defined on `acl(B) = M`
  have dom : ∀ c : M, ∃ d, (c, d) ∈ G := by
    intro c
    have : c ∈ acl L (Prod.fst '' G) := by
      refine cM.mono ?_ (hB.2 ▸ mem_univ c)
      intro b hb; exact ⟨_, hG0 ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    obtain ⟨d, hd⟩ := eG.extend this
    exact ⟨d, hG.le_of_ge hd (subset_insert _ _) (mem_insert _ _)⟩
  choose g hg using dom
  have form : ∀ (m : ℕ) (φ : L.Formula (Fin m)) (x : Fin m → M),
      φ.Realize (g ∘ x) ↔ φ.Realize x := fun m φ x => (eG m φ (fun i => (x i, g (x i)))
        fun i => hg _).symm
  let F : M ↪ₑ[L] N := ⟨g, fun n φ x => form n φ x⟩
  have inj : Function.Injective g := F.injective
  have fun_ : ∀ c d, (c, d) ∈ G → d = g c := by
    intro c d h
    have := (eG 2 (Term.equal (var 0) (var 1)) ![(c, d), (c, g c)] (by
      intro i; fin_cases i; exacts [h, hg c])).1 (by simp)
    simpa using this
  -- each element of `N` is a value
  have surj : Function.Surjective g := by
    intro d
    obtain ⟨m, φ, b, hb, hf, hd⟩ := (hB'.2 ▸ mem_univ d : d ∈ acl L B')
    let a : Fin m → M := fun i => (f.symm ⟨b i, hb i⟩).1
    have ha : (fun i => g (a i)) = b := funext fun i => (fun_ _ _ (hG0
      ⟨f.symm ⟨b i, hb i⟩, by simp [a]⟩)).symm
    have card := eG.encard φ (fun i => (a i, g (a i))) fun i => hg _
    simp only [ha] at card
    have sub : g '' fib φ a ⊆ fib φ b := by
      rintro _ ⟨x, hx, rfl⟩
      have := (eG.any φ (Sum.elim (fun i => (a i, g (a i))) fun _ => (x, g x)) (by
        rintro (i | i) <;> exact hg _)).1 (by
          change φ.Realize _ at hx
          convert hx using 1; funext i; rcases i with i | i <;> rfl)
      change φ.Realize _
      convert this using 1
      funext i; rcases i with i | i
      · exact (congrFun ha i).symm
      · rfl
    have := hf.eq_of_subset_of_encard_le' sub (by rw [inj.encard_image, card])
    rw [← this] at hd
    obtain ⟨x, _, rfl⟩ := hd; exact ⟨x, rfl⟩
  exact ⟨{ Equiv.ofBijective g ⟨inj, surj⟩ with
    map_fun' := fun s x => F.map_fun s x
    map_rel' := fun s x => F.map_rel s x }⟩

/-! ### Step 7: uncountable models -/

lemma card_acl [Countable L.Symbols] (B : Set M) : #(acl L B) ≤ max #B ℵ₀ := by
  classical
  let J := Σ m : ℕ, L.Formula (Fin m ⊕ Unit) × (Fin m → B)
  have h0 : ℵ₀ ≤ max #B ℵ₀ := le_max_right _ _
  have cJ : #J ≤ max #B ℵ₀ := by
    have h : ∀ m : ℕ, #(L.Formula (Fin m ⊕ Unit) × (Fin m → B)) ≤ max #B ℵ₀ := by
      intro m
      rw [mk_prod, lift_id, lift_id]
      refine mul_le_of_le h0 (mk_le_aleph0.trans h0) ?_
      simpa using power_nat_le_max (c := #B) (n := m)
    rw [mk_sigma]
    refine (sum_le_lift_mk_mul_iSup _).trans (mul_le_of_le h0 (by simp) (ciSup_le' h))
  let S : J → Set M := fun p =>
    if (fib p.2.1 fun i => (p.2.2 i).1).Finite then fib p.2.1 fun i => (p.2.2 i).1 else ∅
  have hS : ∀ p, #(S p) ≤ max #B ℵ₀ := by
    intro p
    refine le_trans ?_ h0
    by_cases h : (fib p.2.1 fun i => (p.2.2 i).1).Finite
    · simp only [S, h, ite_true]; exact h.mk_lt_aleph0.le
    · simp [S, h]
  have sub : acl L B ⊆ ⋃ p, S p := by
    rintro x ⟨m, φ, c, hc, hf, hx⟩
    refine mem_iUnion.2 ⟨⟨m, φ, fun i => ⟨c i, hc i⟩⟩, ?_⟩
    simp only [S, hf, ite_true]; exact hx
  exact (mk_le_mk_of_subset sub).trans ((mk_iUnion_le _).trans (mul_le_of_le h0 cJ (ciSup_le' hS)))

/-- `logic.types.strongly-minimal.proof`: for a complete strongly minimal theory in a countable
language, all of whose models are infinite, (a) the exchange property, (b) existence and
cardinality of bases, (c) models of the same dimension are isomorphic, (d) for each uncountable
cardinal there is up to isomorphism exactly one model. -/
theorem stronglyMinimal [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (inf : ∀ (M : Type u) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M)
    (sm : StronglyMinimal T) :
    (∀ (M : Type u) [L.Structure M] [M ⊨ T] [Nonempty M],
      (∀ (A : Set M) (b c : M), c ∈ acl L (A ∪ {b}) → c ∉ acl L A → b ∈ acl L (A ∪ {c})) ∧
      (∃ B : Set M, IsBasis (acl L) B) ∧
      ∀ B B' : Set M, IsBasis (acl L) B → IsBasis (acl L) B' → #B = #B') ∧
    (∀ (M N : Type u) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
      (B : Set M) (B' : Set N), IsBasis (acl L) B → IsBasis (acl L) B' → #B = #B' →
        Nonempty (M ≃[L] N)) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ < κ → (∃ M : Theory.ModelType.{u, u, u} T, #M = κ) ∧
      ∀ M N : Theory.ModelType.{u, u, u} T, #M = κ → #N = κ → Nonempty (M ≃[L] N) := by
  refine ⟨fun M _ _ _ => ?_, fun M N _ _ _ _ _ _ B B' hB hB' h => ?_, fun κ hκ => ⟨?_, ?_⟩⟩
  · have := inf M
    have c := closure (L := L) (sm M)
    exact ⟨fun A b x h h' => by rw [union_singleton] at h ⊢; exact c.exchange h h',
      exists_basis c, fun B B' => basis_card c⟩
  · obtain ⟨f⟩ := Cardinal.eq.1 h; exact iso hT inf sm hB hB' f
  · obtain ⟨M⟩ := hT.1
    exact Theory.exists_model_card_eq ⟨M, inf M⟩ κ hκ.le
      (by
        rw [lift_id, lift_id]; exact (mk_le_aleph0 (α := L.Symbols)).trans hκ.le)
  · intro M N hM hN
    have dim : ∀ M : Theory.ModelType.{u, u, u} T, #M = κ → ∃ B : Set M, IsBasis (acl L) B ∧ #B = κ := by
      intro M hM
      have := inf M
      obtain ⟨B, hB⟩ := exists_basis (closure (L := L) (sm M))
      refine ⟨B, hB, le_antisymm (hM ▸ mk_set_le B) ?_⟩
      have := card_acl (L := L) B
      rw [hB.2, mk_univ, hM] at this
      exact (le_max_iff.1 this).resolve_right (not_le.2 hκ)
    obtain ⟨B, hB, h1⟩ := dim M hM
    obtain ⟨B', hB', h2⟩ := dim N hN
    obtain ⟨f⟩ := Cardinal.eq.1 (h1.trans h2.symm)
    exact iso hT inf sm hB hB' f

end Arche.Lessons.TypesAndTruth.StronglyMinimal
