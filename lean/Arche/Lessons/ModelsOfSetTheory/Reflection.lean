import Arche.Lessons.ModelsOfSetTheory.Collapse
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.ZFC.VonNeumann
import TauCeti.ModelTheory.SetTheory.ZFSet

/-! The reflection principle for a continuous increasing sequence of sets, and countable transitive
models of finitely many true sentences. The language of set theory, and the structure of a set with
the relation `∈`, are those of TauCeti (`FirstOrder.Language.set`). -/

namespace Arche.Lessons.ModelsOfSetTheory.Reflection

open ZFSet FirstOrder Language Structure Cardinal Order

universe u

/-- The class `W`, the union of all sets `W α`. -/
def Cls (W : Ordinal.{u} → ZFSet.{u}) : Type (u + 1) := {x : ZFSet.{u} // ∃ α, x ∈ W α}

/-- The class with the relation `∈`: here quantifiers run over the elements of the class. -/
instance (W : Ordinal.{u} → ZFSet.{u}) : Language.set.Structure (Cls W) where
  RelMap | .mem => fun x ↦ (x 0).1 ∈ (x 1).1

variable {W : Ordinal.{u} → ZFSet.{u}}

/-- The inclusion of `W β` into the class. -/
def incl (W : Ordinal.{u} → ZFSet.{u}) (β : Ordinal.{u}) : W β ↪[Language.set] Cls W where
  toFun x := ⟨x.1, β, x.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : Cls W ↦ z.1) h)
  map_rel' := by rintro _ ⟨⟩ x; rfl

/-- The formulas `ψ` for which `∀ x ψ` is a part of `φ`. (Mathlib builds formulas from `⊥`, `→`
and `∀`; the prose has `¬`, `∧` and `∃`.) -/
def bodies {α : Type} : ∀ {n}, Language.set.BoundedFormula α n →
    List (Σ k, Language.set.BoundedFormula α (k + 1))
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel _ _ => []
  | _, .imp φ ψ => bodies φ ++ bodies ψ
  | n, .all φ => ⟨n, φ⟩ :: bodies φ

/-- For all values in `W α` for which there is a witness in the class, that is an `x` for which
`ψ` is false, there is one in `W γ`. -/
def Wit (W : Ordinal.{u} → ZFSet.{u}) (α γ : Ordinal.{u}) {m n : ℕ}
    (ψ : Language.set.BoundedFormula (Fin m) (n + 1)) : Prop :=
  ∀ (v : Fin m → W α) (xs : Fin n → W α),
    (∃ x : Cls W, ¬ ψ.Realize (incl W α ∘ v) (Fin.snoc (incl W α ∘ xs) x)) →
    ∃ x : Cls W, x.1 ∈ W γ ∧ ¬ ψ.Realize (incl W α ∘ v) (Fin.snoc (incl W α ∘ xs) x)

section
variable {k : ℕ} (φ : Fin k → Σ m, Language.set.Formula (Fin m))

/-- The finite list of all parts that begin with a quantifier. -/
abbrev Parts := Σ i, {b // b ∈ bodies (φ i).2}

instance (i : Fin k) : Finite {b // b ∈ bodies (φ i).2} :=
  (List.finite_toSet (bodies (φ i).2)).to_subtype

/-- Step 1. The least stages with a witness are bounded, since the values form a set. -/
lemma step1 (mono : Monotone W) (α : Ordinal.{u}) :
    ∃ g, α ≤ g ∧ ∀ j : Parts φ, Wit W α g j.2.1.2 := by
  classical
  let I := Σ j : Parts φ, (Fin (φ j.1).1 → W α) × (Fin j.2.1.1 → W α)
  let P : I → Ordinal.{u} → Prop := fun t γ ↦ ∃ x : Cls W, x.1 ∈ W γ ∧
    ¬ t.1.2.1.2.Realize (incl W α ∘ t.2.1) (Fin.snoc (incl W α ∘ t.2.2) x)
  let least : I → Ordinal.{u} := fun t ↦ if h : ∃ γ, P t γ then
    WellFounded.min (wellFounded_lt (α := Ordinal.{u})) {γ | P t γ} h else 0
  have hs : Small.{u} I := inferInstance
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range least)
  refine ⟨max α B, le_max_left _ _, fun j v xs ⟨x, hx⟩ ↦ ?_⟩
  have h : ∃ γ, P ⟨j, v, xs⟩ γ := by
    obtain ⟨γ, hγ⟩ := x.2
    exact ⟨γ, x, hγ, hx⟩
  obtain ⟨y, hy, hy'⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u}))
    {γ | P ⟨j, v, xs⟩ γ} h
  have hle : least ⟨j, v, xs⟩ ≤ max α B := (hB ⟨_, rfl⟩).trans (le_max_right _ _)
  refine ⟨y, mono hle ?_, hy'⟩
  simpa only [least, dite_eq_left h] using hy

/-- Step 2. The limit of countably many steps is closed under witnesses. -/
lemma step2 (mono : Monotone W)
    (cont : ∀ l, IsSuccLimit l → ∀ x ∈ W l, ∃ α < l, x ∈ W α)
    (hne : ∃ α, (W α).Nonempty) (α₀ : Ordinal.{u}) :
    ∃ β, IsSuccLimit β ∧ α₀ < β ∧ (W β).Nonempty ∧ ∀ j : Parts φ, Wit W β β j.2.1.2 := by
  choose g hg hw using step1 φ mono
  obtain ⟨α₁, hα₁⟩ := hne
  let b : ℕ → Ordinal.{u} := fun i ↦ Nat.rec (max α₀ α₁ + 1) (fun _ β ↦ g β + 1) i
  have hb : ∀ i, b i < b (i + 1) := fun i ↦ (hg (b i)).trans_lt (lt_add_one (g (b i)))
  have hbm : StrictMono b := strictMono_nat_of_lt_succ hb
  have hbd : BddAbove (Set.range b) := Ordinal.bddAbove_of_small
  let β := ⨆ i, b i
  have hlt : ∀ i, b i < β := fun i ↦ (hb i).trans_le (le_ciSup hbd (i + 1))
  have hex : ∀ γ < β, ∃ i, γ < b i := fun γ h ↦ exists_lt_of_lt_ciSup h
  have h0 : max α₀ α₁ < b 0 := lt_add_one _
  have hlim : IsSuccLimit β := by
    refine (Order.isSuccLimit_iff _).2 ⟨fun h ↦ not_lt_bot (h.eq_bot ▸ hlt 0), ?_⟩
    refine (Order.isSuccPrelimit_iff_succ_lt).2 fun γ h ↦ ?_
    obtain ⟨i, hi⟩ := hex γ h
    exact (Order.succ_le_of_lt hi).trans_lt (hlt i)
  -- `W β` is the union of the sets `W (b i)`
  have hun : ∀ x ∈ W β, ∃ i, x ∈ W (b i) := fun x hx ↦ by
    obtain ⟨γ, h, hx⟩ := cont β hlim x hx
    obtain ⟨i, hi⟩ := hex γ h
    exact ⟨i, mono hi.le hx⟩
  -- finitely many values lie in one of these sets
  have hfin : ∀ {n : ℕ} (v : Fin n → W β), ∃ i, ∀ t, (v t).1 ∈ W (b i) := fun v ↦ by
    choose i hi using fun t ↦ hun _ (v t).2
    exact ⟨Finset.univ.sup i, fun t ↦
      mono (hbm.monotone (Finset.le_sup (Finset.mem_univ t))) (hi t)⟩
  refine ⟨β, hlim, (le_max_left _ _).trans_lt (h0.trans (hlt 0)), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hα₁
    exact ⟨x, mono (((le_max_right _ _).trans_lt (h0.trans (hlt 0))).le) hx⟩
  · intro j v xs hx
    obtain ⟨i, hi⟩ := hfin v
    obtain ⟨i', hi'⟩ := hfin xs
    let l := max i i'
    have hv : ∀ t, (v t).1 ∈ W (b l) := fun t ↦ mono (hbm.monotone (le_max_left _ _)) (hi t)
    have hxs : ∀ t, (xs t).1 ∈ W (b l) := fun t ↦ mono (hbm.monotone (le_max_right _ _)) (hi' t)
    obtain ⟨x, h1, h2⟩ := hw (b l) j (fun t ↦ ⟨_, hv t⟩) (fun t ↦ ⟨_, hxs t⟩) hx
    exact ⟨x, mono ((lt_add_one _).le.trans (hlt (l + 1)).le) h1, h2⟩
end

/-- Step 3. Induction on the structure of the formulas. -/
lemma step3 {β : Ordinal.{u}} {m n : ℕ} (φ : Language.set.BoundedFormula (Fin m) n) :
    (∀ b ∈ bodies φ, Wit W β β b.2) → ∀ (v : Fin m → W β) (xs : Fin n → W β),
      φ.Realize v xs ↔ φ.Realize (incl W β ∘ v) (incl W β ∘ xs) := by
  induction φ with
  | falsum => intro _ v xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro _ v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact (incl W β).injective.eq_iff.symm
  | rel R ts =>
    intro _ v xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact ((incl W β).map_rel R _).symm
  | imp φ ψ h₁ h₂ =>
    intro h v xs
    simp only [bodies, List.mem_append] at h
    simp only [BoundedFormula.Realize]
    rw [h₁ (fun b hb ↦ h b (.inl hb)) v xs, h₂ (fun b hb ↦ h b (.inr hb)) v xs]
  | all ψ ih =>
    intro h v xs
    simp only [bodies, List.mem_cons] at h
    have ih' := ih (fun b hb ↦ h b (.inr hb)) v
    have hs : ∀ x : W β, incl W β ∘ (Fin.snoc xs x : Fin _ → W β) =
        Fin.snoc (incl W β ∘ xs) (incl W β x) := fun x ↦ Fin.comp_snoc _ _ _
    simp only [BoundedFormula.Realize]
    constructor
    · -- a witness in the class gives one in `W β`
      intro hβ
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := h ⟨_, ψ⟩ (.inl rfl) v xs (not_forall.1 hne)
      refine hx' ?_
      have := (ih' _).1 (hβ ⟨x.1, hx⟩)
      rwa [hs] at this
    · intro hW x
      rw [ih', hs]
      exact hW _

/-- `logic.sets.reflection.proof`, part (a). -/
theorem reflection_a (W : Ordinal.{u} → ZFSet.{u}) (mono : ∀ α β, α ≤ β → W α ⊆ W β)
    (cont : ∀ l, IsSuccLimit l → ∀ x, x ∈ W l ↔ ∃ α < l, x ∈ W α)
    (hne : Nonempty (Cls W)) {k : ℕ} (φ : Fin k → Σ m, Language.set.Formula (Fin m))
    (α₀ : Ordinal.{u}) :
    ∃ β, IsSuccLimit β ∧ α₀ < β ∧ (W β).Nonempty ∧
      ∀ (i : Fin k) (v : Fin (φ i).1 → W β),
        (φ i).2.Realize v ↔ (φ i).2.Realize (incl W β ∘ v) := by
  obtain ⟨⟨x, α, hx⟩⟩ := hne
  obtain ⟨β, h1, h2, h3, h4⟩ := step2 φ (fun α β h ↦ mono α β h)
    (fun l hl x hx ↦ (cont l hl x).1 hx) ⟨α, x, hx⟩ α₀
  refine ⟨β, h1, h2, h3, fun i v ↦ ?_⟩
  have := step3 (φ i).2 (fun b hb ↦ h4 ⟨i, b, hb⟩) v default
  rwa [Subsingleton.elim (incl W β ∘ default) default] at this

/-- The theorem of Löwenheim and Skolem, and the collapse: an infinite structure `A` of sets with the
relation `∈`, in which the axiom of extensionality is true, has the same true sentences as some
countable transitive set. -/
theorem countable_transitive {A : Type (u + 1)} [Language.set.Structure A] [Infinite A]
    (ι : A → ZFSet.{u}) (hι : Function.Injective ι)
    (hmem : ∀ x : Fin 2 → A, RelMap Language.mem x ↔ ι (x 0) ∈ ι (x 1))
    (hext : A ⊨ set.extensionality) :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ (M : Set ZFSet.{u}).Countable ∧ M.Nonempty ∧
      ∀ σ : Language.set.Sentence, M ⊨ σ ↔ A ⊨ σ := by
  -- the theorem of Löwenheim and Skolem
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq Language.set (M := A) ∅
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by
      have : Countable Language.set.Symbols := by
        have : ∀ n, Countable (Language.set.Relations n) := fun n ↦ Finite.to_countable
        have : ∀ n, Countable (Language.set.Functions n) := fun n ↦
          inferInstanceAs (Countable Empty)
        exact inferInstanceAs (Countable ((Σ n, Language.set.Functions n) ⊕
          Σ n, Language.set.Relations n))
      simpa [Language.card] using Cardinal.mk_le_aleph0 (α := Language.set.Symbols))
    (by simp)
  have hSc : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hS.le
  -- the same substructure as a set
  let N : ZFSet.{u} := range fun x : S ↦ ι x.1
  have hN : ∀ x : S, ι x.1 ∈ N := fun x ↦ mem_range.2 ⟨x, rfl⟩
  have hN' : ∀ x ∈ N, ∃ y : S, ι y.1 = x := fun x hx ↦ mem_range.1 hx
  have hmemS : ∀ x y : S, RelMap Language.mem ![x, y] ↔ ι x.1 ∈ ι y.1 := fun x y ↦ by
    rw [← S.subtype.map_rel]
    exact hmem _
  -- by extensionality in `N` different elements of `N` differ by an element of `N`
  have hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y →
      ∃ z ∈ N, (z ∈ x ∧ z ∉ y) ∨ (z ∈ y ∧ z ∉ x) := by
    intro x hx y hy hxy
    obtain ⟨x, rfl⟩ := hN' x hx
    obtain ⟨y, rfl⟩ := hN' y hy
    have h := set.realize_extensionality.1 ((S.realize_sentence _).2 hext) x y
    by_contra hz
    refine hxy (congrArg (fun s : S ↦ ι s.1) (h fun z ↦ ?_))
    rw [hmemS, hmemS]
    by_contra hiff
    exact hz ⟨ι z.1, hN z, by tauto⟩
  obtain ⟨⟨M, ⟨f, hf⟩, -⟩, -, -⟩ := Collapse.collapse N hsep
  have hfM : ∀ x, f x ∈ M := fun x ↦ (hf.image _).2 ⟨x, rfl⟩
  let g : S → M := fun x ↦ ⟨f ⟨ι x.1, hN x⟩, hfM _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have := hf.injective (congrArg Subtype.val h)
      exact Subtype.ext (hι (congrArg (fun z : N ↦ z.1) this))
    · rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := (hf.image w).1 hw
      obtain ⟨y, hy⟩ := hN' x.1 x.2
      exact ⟨y, Subtype.ext (congrArg f (Subtype.ext hy))⟩
  let E : S ≃[Language.set] M :=
    { Equiv.ofBijective g hg with
      map_fun' := fun {n} F ↦ by cases F
      map_rel' := by
        rintro _ ⟨⟩ x
        have h1 := hmemS (x 0) (x 1)
        have h2 : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        rw [h2] at h1
        exact (hf.mem_iff _ _).symm.trans h1.symm }
  have hc : Countable M := hg.surjective.countable
  refine ⟨M, hf.transitive, Set.countable_coe_iff.1 hc, ?_, fun σ ↦
    (StrongHomClass.realize_sentence E σ).symm.trans (S.realize_sentence σ)⟩
  have : Nonempty S := inferInstance
  obtain ⟨x⟩ := this
  exact ⟨_, (g x).2⟩

/-- `logic.sets.reflection.proof`, part (b). -/
theorem reflection_b {k : ℕ} (σ : Fin k → Language.set.Sentence)
    (true : ∀ i, ZFSet.{u} ⊨ σ i) (hext : ∃ i, σ i = set.extensionality) :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ (M : Set ZFSet.{u}).Countable ∧ M.Nonempty ∧
      ∀ i, M ⊨ σ i := by
  let V : Ordinal.{u} → ZFSet.{u} := fun α ↦ V_ α
  -- the class for the sequence `V` is the class of all sets
  let e : Cls V ≃[Language.set] ZFSet.{u} :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, exists_mem_vonNeumann x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel' := by rintro _ ⟨⟩ x; rfl }
  -- a sentence, read as a formula with no free variables
  let φ : Fin k → Σ m, Language.set.Formula (Fin m) := fun i ↦ ⟨0, (σ i).relabel Empty.elim⟩
  have hφ : ∀ (A : Type (u + 1)) [Language.set.Structure A] (i) (v : Fin 0 → A),
      (φ i).2.Realize v ↔ A ⊨ σ i := fun A _ i v ↦ by
    refine Formula.realize_relabel.trans ?_
    rw [Subsingleton.elim (v ∘ Empty.elim) default]
    exact Iff.rfl
  obtain ⟨β, -, hβ, -, h⟩ := reflection_a V
    (fun α β h ↦ (vonNeumann_subset_vonNeumann_iff).2 h)
    (fun l hl x ↦ by
      simp only [V, mem_vonNeumann]
      exact ⟨fun h ↦ ⟨_, hl.succ_lt h, lt_succ _⟩, fun ⟨α, h1, h2⟩ ↦ h2.trans h1⟩)
    ⟨⟨∅, exists_mem_vonNeumann ∅⟩⟩ φ Ordinal.omega0
  have hV : ∀ i, (V β) ⊨ σ i := fun i ↦ by
    rw [← hφ (V β) i Fin.elim0, h, hφ]
    exact (StrongHomClass.realize_sentence e _).2 (true i)
  -- `V β` is infinite
  have hinf : Infinite (V β) := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨(n : Ordinal.{u}).toZFSet, ?_⟩ : V β)) ?_
    · exact mem_vonNeumann.2 (by
        rw [Ordinal.rank_toZFSet]; exact (Ordinal.natCast_lt_omega0 n).trans hβ)
    · intro m n h
      exact Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h))
  obtain ⟨M, h1, h2, h3, h4⟩ := countable_transitive (A := V β) Subtype.val Subtype.val_injective
    relMap_mem_coe (by obtain ⟨i, hi⟩ := hext; exact hi ▸ hV i)
  exact ⟨M, h1, h2, h3, fun i ↦ (h4 _).2 (hV i)⟩

/-- `logic.sets.reflection.proof`. The reflection principle, parts (a) and (b). -/
theorem reflection :
    (∀ W : Ordinal.{u} → ZFSet.{u}, (∀ α β, α ≤ β → W α ⊆ W β) →
      (∀ l, IsSuccLimit l → ∀ x, x ∈ W l ↔ ∃ α < l, x ∈ W α) → Nonempty (Cls W) →
      ∀ (k : ℕ) (φ : Fin k → Σ m, Language.set.Formula (Fin m)) (α₀ : Ordinal.{u}),
        ∃ β, IsSuccLimit β ∧ α₀ < β ∧ (W β).Nonempty ∧ ∀ (i : Fin k) (v : Fin (φ i).1 → W β),
          (φ i).2.Realize v ↔ (φ i).2.Realize (incl W β ∘ v)) ∧
    ∀ (k : ℕ) (σ : Fin k → Language.set.Sentence), (∀ i, ZFSet.{u} ⊨ σ i) →
      (∃ i, σ i = set.extensionality) →
      ∃ M : ZFSet.{u}, M.IsTransitive ∧ (M : Set ZFSet.{u}).Countable ∧ M.Nonempty ∧
        ∀ i, M ⊨ σ i :=
  ⟨fun W mono cont hne _ φ α₀ ↦ reflection_a W mono cont hne φ α₀,
    fun _ σ h hext ↦ reflection_b σ h hext⟩

end Arche.Lessons.ModelsOfSetTheory.Reflection
