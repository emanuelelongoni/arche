import Arche.Lessons.ProofTheory.Calculus

/-!
`logic.proof-theory.interpolation.proof`: Craig's theorem by Maehara's method. A cut-free
derivation is divided into two parts and the interpolant is built from the axioms downwards.
-/

namespace Arche.Lessons.ProofTheory.Interpolation

open FirstOrder Sequents Calculus

universe u v w

variable {L : Language.{u, v}} {n m : ℕ}

/-! ### A symbol is replaced by a variable: from `I(c)` to `I(z)` -/

open Classical in
/-- Replace the constant or parameter `s` in a term by a new variable with the number `0`. -/
noncomputable def absT (s : Sym L) : Tm L n → Tm L (n + 1)
  | .var (.inl k) => if Sym.par k = s then bv 0 else par k
  | .var (.inr i) => bv i.succ
  | .func f ts => if Sym.fn f = s then bv 0 else .func f fun i => absT s (ts i)

/-- Replace the constant or parameter `s` in a formula by a new variable with the number `0`. -/
noncomputable def _root_.Arche.Lessons.ProofTheory.Sequents.Fm.abs (s : Sym L) :
    {n : ℕ} → Fm L n → Fm L (n + 1)
  | _, .top => .top
  | _, .bot => .bot
  | _, .rel R ts => .rel R fun i => absT s (ts i)
  | _, .nrel R ts => .nrel R fun i => absT s (ts i)
  | _, .and A B => .and (A.abs s) (B.abs s)
  | _, .or A B => .or (A.abs s) (B.abs s)
  | _, .all A => .all (A.abs s)
  | _, .ex A => .ex (A.abs s)

open Classical in
/-- The structure with the new value `a` for the symbol `s`. -/
@[instance_reducible]
noncomputable def updS {M : Type w} (S : L.Structure M) (s : Sym L) (a : M) : L.Structure M where
  funMap f x := if Sym.fn f = s then a else S.funMap f x
  RelMap R x := S.RelMap R x

open Classical in
/-- The parameters with the new value `a` for the symbol `s`. -/
noncomputable def updE {M : Type w} (e : ℕ → M) (s : Sym L) (a : M) (k : ℕ) : M :=
  if Sym.par k = s then a else e k

open Classical in
theorem val_abs {M : Type w} (S : L.Structure M) (e : ℕ → M) (s : Sym L) (a : M)
    (x : Fin n → M) (t : Tm L n) :
    val S e (Fin.cons a x : Fin (n + 1) → M) (absT s t) = val (updS S s a) (updE e s a) x t := by
  induction t with
  | var b =>
    rcases b with k | i
    · change _ = updE e s a k
      unfold absT updE
      split_ifs <;> rfl
    · rfl
  | func f ts ih =>
    change _ = (updS S s a).funMap f fun i => val (updS S s a) (updE e s a) x (ts i)
    rw [absT]
    change _ = if Sym.fn f = s then a else S.funMap f _
    split_ifs with h
    · rfl
    · change S.funMap f _ = _
      exact congrArg _ (funext ih)

theorem holds_abs {M : Type w} (S : L.Structure M) (e : ℕ → M) (s : Sym L) (a : M) (A : Fm L n) :
    ∀ x : Fin n → M, (A.abs s).Holds S e (Fin.cons a x : Fin (n + 1) → M) ↔
      A.Holds (updS S s a) (updE e s a) x := by
  induction A with
  | top | bot => intros; rfl
  | rel R ts | nrel R ts => intros; simp only [Fm.abs, Fm.Holds, val_abs]; rfl
  | and A B hA hB | or A B hA hB => intros; simp only [Fm.abs, Fm.Holds, hA, hB]
  | all A h | ex A h =>
    intro x
    simp only [Fm.abs, Fm.Holds, ← h, Fin.cons_snoc_eq_snoc_cons]

theorem symT_abs (s : Sym L) (t : Tm L n) : symT (absT s t) ⊆ symT t \ {s} := by
  induction t with
  | var b =>
    rcases b with k | i
    · unfold absT
      split_ifs with h
      · exact Set.empty_subset _
      · rintro _ rfl
        exact ⟨rfl, h⟩
    · exact Set.empty_subset _
  | func f ts ih =>
    rw [absT]
    split_ifs with h
    · exact Set.empty_subset _
    · rintro r (rfl | hr)
      · exact ⟨.inl rfl, h⟩
      · obtain ⟨i, hr⟩ := Set.mem_iUnion.1 hr
        exact ⟨.inr (Set.mem_iUnion.2 ⟨i, (ih i hr).1⟩), (ih i hr).2⟩

theorem sym_abs {s : Sym L} (hs : ∀ (k : ℕ) (R : L.Relations k), Sym.rel R ≠ s) (A : Fm L n) :
    (A.abs s).sym ⊆ A.sym \ {s} := by
  induction A with
  | top | bot => exact Set.empty_subset _
  | rel R ts | nrel R ts =>
    rintro r (rfl | hr)
    · exact ⟨.inl rfl, hs _ R⟩
    · obtain ⟨i, hr⟩ := Set.mem_iUnion.1 hr
      have := symT_abs s _ hr
      exact ⟨.inr (Set.mem_iUnion.2 ⟨i, this.1⟩), this.2⟩
  | and A B hA hB | or A B hA hB =>
    rintro r (hr | hr)
    · exact ⟨.inl (hA hr).1, (hA hr).2⟩
    · exact ⟨.inr (hB hr).1, (hB hr).2⟩
  | all A h | ex A h => exact h

/-- A new value for a symbol that does not occur changes nothing. -/
theorem same_upd {M : Type w} (S : L.Structure M) (e : ℕ → M) (s : Sym L) (a : M) {r : Sym L}
    (h : r ≠ s) : Same (updS S s a) (updE e s a) S e r := by
  cases r with
  | rel R => exact fun _ => Iff.rfl
  | fn f => exact fun x => ite_eq_right h
  | par k => simp [Same, updE, h]

/-- Truth of `∀ z, I(z)`: truth of `I(c)` for all values of `c`. -/
theorem true_all_abs {M : Type w} (S : L.Structure M) (e : ℕ → M) (s : Sym L) (I : Fm L 0) :
    (Fm.all (I.abs s)).True S e ↔ ∀ a, I.True (updS S s a) (updE e s a) := by
  have h : ∀ a : M, (Fin.snoc ![] a : Fin 1 → M) = Fin.cons a ![] := by
    intro a; ext i; fin_cases i; rfl
  simp only [Fm.True, Fm.Holds, h, holds_abs]

/-- Without function symbols a closed term is a constant or a parameter. -/
theorem closed_term [∀ n, IsEmpty (L.Functions (n + 1))] (t : Tm L 0) :
    ∃ s : Sym L, symT t = {s} ∧ (∀ (k : ℕ) (R : L.Relations k), Sym.rel R ≠ s) ∧
      ∀ {M : Type w} (S : L.Structure M) (e : ℕ → M) (r : Sym L),
        Same (updS S s (val S e ![] t)) (updE e s (val S e ![] t)) S e r := by
  cases t with
  | var b =>
    rcases b with k | i
    · refine ⟨.par k, rfl, by simp, fun S e r => ?_⟩
      by_cases h : r = .par k
      · subst h
        simp only [Same, updE, ite_true]
        rfl
      · exact same_upd S e _ _ h
    · exact i.elim0
  | @func l f ts =>
    cases l with
    | succ l => exact isEmptyElim f
    | zero =>
      refine ⟨.fn f, by simp [symT], by simp, fun S e r => ?_⟩
      by_cases h : r = .fn f
      · subst h
        intro x
        exact (ite_eq_left rfl).trans (congrArg (S.funMap f) (Subsingleton.elim _ _))
      · exact same_upd S e _ _ h

/-! ### Step 1: the claim for sequents -/

/-- `I` lies between the two parts of a sequent: `Γ, I` and `¬I, Δ` are valid, and each relation
symbol, constant and parameter in `I` occurs in `Γ` and in `Δ`. -/
structure Between (Γ Δ : Set (Fm L 0)) (I : Fm L 0) : Prop where
  left : Valid (insert I Γ)
  right : Valid (insert I.neg Δ)
  sym : I.sym ⊆ symS Γ ∩ symS Δ

theorem trueSeq_insert {M : Type w} {S : L.Structure M} {e : ℕ → M} {F : Fm L 0}
    {Γ : Set (Fm L 0)} : TrueSeq S e (insert F Γ) ↔ F.True S e ∨ TrueSeq S e Γ := by
  simp [TrueSeq]

theorem _root_.Arche.Lessons.ProofTheory.Sequents.TrueSeq.mono {M : Type w} {S : L.Structure M} {e : ℕ → M} {Γ Γ' : Set (Fm L 0)}
    (h : TrueSeq S e Γ) (h' : Γ ⊆ Γ') : TrueSeq S e Γ' :=
  let ⟨F, hF, ht⟩ := h; ⟨F, h' hF, ht⟩

theorem neg_neg (A : Fm L n) : A.neg.neg = A := by
  induction A <;> simp_all [Fm.neg]

/-- The roles of the two parts can be exchanged. -/
theorem Between.symm {Γ Δ : Set (Fm L 0)} {I : Fm L 0} (h : Between Γ Δ I) :
    Between Δ Γ I.neg :=
  ⟨h.right, by rw [neg_neg]; exact h.left, by rw [Fm.sym_neg, Set.inter_comm]; exact h.sym⟩

theorem sym_subset_symS {Γ : Set (Fm L 0)} {F : Fm L 0} (h : F ∈ Γ) : F.sym ⊆ symS Γ :=
  Set.subset_biUnion_of_mem (u := fun F : Fm L 0 => F.sym) h

theorem symS_mono {Γ Γ' : Set (Fm L 0)} (h : Γ ⊆ Γ') : symS Γ ⊆ symS Γ' :=
  Set.biUnion_subset_biUnion_left h

theorem symS_insert (F : Fm L 0) (Γ : Set (Fm L 0)) : symS (insert F Γ) = F.sym ∪ symS Γ :=
  Set.biUnion_insert _ _ _

/-! ### Step 2: axioms -/

theorem between_top {Γ Δ : Set (Fm L 0)} (h : .top ∈ Γ) : Between Γ Δ .bot :=
  ⟨fun _ _ _ _ => ⟨.top, .inr h, trivial⟩, fun _ _ _ _ => ⟨.top, .inl rfl, trivial⟩,
    Set.empty_subset _⟩

theorem between_pair {Γ Δ : Set (Fm L 0)} {P : Fm L 0} (h : P ∈ Γ) (h' : P.neg ∈ Γ) :
    Between Γ Δ .bot := by
  refine ⟨fun M _ S e => ?_, fun _ _ _ _ => ⟨.top, .inl rfl, trivial⟩, Set.empty_subset _⟩
  by_cases hp : P.True S e
  · exact ⟨P, .inr h, hp⟩
  · exact ⟨P.neg, .inr h', (Fm.holds_neg S e P _).2 hp⟩

theorem between_split {Γ Δ : Set (Fm L 0)} {P : Fm L 0} (h : P ∈ Γ) (h' : P.neg ∈ Δ) :
    Between Γ Δ P.neg := by
  have key : ∀ {M : Type (max u v)} (S : L.Structure M) (e : ℕ → M),
      P.True S e ∨ P.neg.True S e := fun S e => by
    rw [Fm.True, Fm.True, Fm.holds_neg]; exact em _
  refine ⟨fun M _ S e => ?_, fun M _ S e => ?_, ?_⟩
  · exact (key S e).elim (fun hp => ⟨P, .inr h, hp⟩) fun hp => ⟨P.neg, .inl rfl, hp⟩
  · rw [neg_neg]
    exact (key S e).elim (fun hp => ⟨P, .inl rfl, hp⟩) fun hp => ⟨P.neg, .inr h', hp⟩
  · exact Set.subset_inter (by rw [Fm.sym_neg]; exact sym_subset_symS h) (sym_subset_symS h')

/-! ### Step 3: connectives -/

variable {Γ Γ' Δ Δ' : Set (Fm L 0)}

theorem between_and {A B I₁ I₂ : Fm L 0} (h₁ : Between (insert A Γ') Δ' I₁)
    (h₂ : Between (insert B Γ') Δ' I₂) (hF : .and A B ∈ Γ) (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) :
    Between Γ Δ (.or I₁ I₂) := by
  refine ⟨fun M _ S e => ?_, fun M _ S e => ?_, ?_⟩
  · have a := h₁.left M S e
    have b := h₂.left M S e
    simp only [trueSeq_insert] at a b ⊢
    rcases a with a | a | a
    · exact .inl (.inl a)
    · rcases b with b | b | b
      · exact .inl (.inr b)
      · exact .inr ⟨_, hF, a, b⟩
      · exact .inr (b.mono hΓ)
    · exact .inr (a.mono hΓ)
  · have a := h₁.right M S e
    have b := h₂.right M S e
    simp only [trueSeq_insert] at a b ⊢
    rcases a with a | a
    · exact b.imp (fun b => ⟨a, b⟩) fun b => b.mono hΔ
    · exact .inr (a.mono hΔ)
  · have hs := sym_subset_symS hF
    have hs' := symS_mono hΓ
    refine Set.union_subset (h₁.sym.trans ?_) (h₂.sym.trans ?_) <;>
      refine Set.inter_subset_inter ?_ (symS_mono hΔ) <;>
      rw [symS_insert] <;> refine Set.union_subset ?_ hs'
    · exact Set.subset_union_left.trans hs
    · exact Set.subset_union_right.trans hs

theorem between_or {A B I : Fm L 0} (h : Between (insert A (insert B Γ')) Δ' I)
    (hF : .or A B ∈ Γ) (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) : Between Γ Δ I := by
  refine ⟨fun M _ S e => ?_, fun M _ S e => ?_, ?_⟩
  · have a := h.left M S e
    simp only [trueSeq_insert] at a ⊢
    rcases a with a | a | a | a
    · exact .inl a
    · exact .inr ⟨_, hF, .inl a⟩
    · exact .inr ⟨_, hF, .inr a⟩
    · exact .inr (a.mono hΓ)
  · exact (h.right M S e).mono (Set.insert_subset_insert hΔ)
  · have hs := sym_subset_symS hF
    refine h.sym.trans (Set.inter_subset_inter ?_ (symS_mono hΔ))
    rw [symS_insert, symS_insert, ← Set.union_assoc]
    exact Set.union_subset hs (symS_mono hΓ)

/-! ### Step 4: quantifiers -/

theorem between_all {A : Fm L 1} {c : ℕ} {I : Fm L 0} (h : Between (insert (A.inst (par c)) Γ') Δ' I)
    (hF : .all A ∈ Γ) (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) (hA : Sym.par c ∉ A.sym)
    (hcΓ : Sym.par c ∉ symS Γ') (hcΔ : Sym.par c ∉ symS Δ') : Between Γ Δ I := by
  -- `c` occurs only in one of the two parts, so not in `I`
  have hI : Sym.par c ∉ I.sym := fun hc => hcΔ (h.sym hc).2
  refine ⟨fun M _ S e => ?_, fun M _ S e => (h.right M S e).mono (Set.insert_subset_insert hΔ), ?_⟩
  · by_contra hn
    simp only [trueSeq_insert, not_or] at hn
    have h1 : ¬ (Fm.all A).True S e := fun h' => hn.2 ⟨_, hF, h'⟩
    obtain ⟨a, ha⟩ := not_forall.1 h1
    have b := h.left M S (Function.update e c a)
    simp only [trueSeq_insert] at b
    rcases b with b | b | ⟨F, hF', b⟩
    · exact hn.1 ((Fm.holds_congr I _ (same_update S e c a hI)).1 b)
    · rw [Fm.true_inst] at b
      have hv : val S (Function.update e c a) ![] (par c : Tm L 0) = a := by
        change Function.update e c a c = a
        simp
      rw [hv, Fm.holds_congr A _ (same_update S e c a hA)] at b
      exact ha b
    · have hc : Sym.par c ∉ F.sym := fun hc => hcΓ (sym_subset_symS hF' hc)
      exact hn.2 ⟨F, hΓ hF', (Fm.holds_congr F _ (same_update S e c a hc)).1 b⟩
  · intro s hs
    refine ⟨?_, symS_mono hΔ (h.sym hs).2⟩
    have h1 := (h.sym hs).1
    rw [symS_insert] at h1
    rcases h1 with h1 | h1
    · rcases A.sym_inst _ h1 with h1 | h1
      · exact sym_subset_symS hF h1
      · exact absurd (show Sym.par c ∈ I.sym by rwa [← show s = Sym.par c from h1]) hI
    · exact symS_mono hΓ h1

theorem between_ex [∀ n, IsEmpty (L.Functions (n + 1))] {A : Fm L 1} {t : Tm L 0} {I : Fm L 0}
    (h : Between (insert (A.inst t) Γ') Δ' I) (hF : .ex A ∈ Γ) (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) :
    ∃ I', Between Γ Δ I' := by
  obtain ⟨s, hst, hs, hsame⟩ := closed_term.{u, v, max u v} t
  -- `Γ, I(c)` is valid for the new `Γ`
  have left : Valid (insert I Γ) := by
    intro M _ S e
    have a := h.left M S e
    simp only [trueSeq_insert] at a ⊢
    rcases a with a | a | a
    · exact .inl a
    · exact .inr ⟨_, hF, _, (Fm.true_inst S e A t).1 a⟩
    · exact .inr (a.mono hΓ)
  have right : Valid (insert I.neg Δ) := fun M _ S e =>
    (h.right M S e).mono (Set.insert_subset_insert hΔ)
  have hsym : I.sym ⊆ (symS Γ ∪ {s}) ∩ symS Δ := by
    refine h.sym.trans (Set.inter_subset_inter ?_ (symS_mono hΔ))
    rw [symS_insert]
    refine Set.union_subset ((A.sym_inst t).trans ?_)
      ((symS_mono hΓ).trans Set.subset_union_left)
    rw [hst]
    exact Set.union_subset_union_left _ (sym_subset_symS (F := .ex A) hF)
  by_cases hc : s ∈ I.sym → s ∈ symS Γ
  · -- the constant does not occur in `I` or still occurs in the new `Γ`
    refine ⟨I, left, right, fun r hr => ⟨?_, (hsym hr).2⟩⟩
    rcases (hsym hr).1 with h1 | rfl
    exacts [h1, hc hr]
  · -- otherwise the interpolant is `∀ z, I(z)`
    push Not at hc
    refine ⟨.all (I.abs s), fun M _ S e => ?_, fun M _ S e => ?_, ?_⟩
    · rw [trueSeq_insert, true_all_abs]
      by_contra hn
      rw [not_or, not_forall] at hn
      obtain ⟨⟨a, ha⟩, hn⟩ := hn
      rcases trueSeq_insert.1 (left M (updS S s a) (updE e s a)) with b | ⟨F, hF', b⟩
      · exact ha b
      · refine hn ⟨F, hF', (Fm.holds_congr F _ fun r hr => same_upd S e s a ?_).1 b⟩
        rintro rfl
        exact hc.2 (sym_subset_symS hF' hr)
    · refine trueSeq_insert.2 ((trueSeq_insert.1 (right M S e)).imp (fun b => ?_) id)
      rw [Fm.True, Fm.holds_neg] at b ⊢
      refine fun h' => b ?_
      have := (true_all_abs S e s I).1 h' (val S e ![] t)
      exact (Fm.holds_congr I _ fun r _ => hsame S e r).1 this
    · intro r hr
      have h1 := sym_abs hs I hr
      exact ⟨(hsym h1.1).1.resolve_right h1.2, (hsym h1.1).2⟩

/-! ### The induction on the derivation -/

/-- The claim of Step 1: if `Γ ∪ Δ` is provable without cuts, there is a formula between. -/
theorem exists_between [∀ n, IsEmpty (L.Functions (n + 1))] {Ψ : Sequent L}
    (d : Deriv False Ψ) : ∀ Γ Δ : Set (Fm L 0), Γ ∪ Δ = Ψ → ∃ I, Between Γ Δ I := by
  -- it is enough to treat the case that the formula given by the last rule belongs to `Γ`
  have wlog : ∀ (F : Fm L 0) (Φ : Sequent L),
      (∀ Γ Δ : Set (Fm L 0), Γ ∪ Δ = (insert F Φ : Sequent L) → F ∈ Γ → ∃ I, Between Γ Δ I) →
      ∀ Γ Δ : Set (Fm L 0), Γ ∪ Δ = (insert F Φ : Sequent L) → ∃ I, Between Γ Δ I := by
    intro F Φ h Γ Δ hu
    have hF : F ∈ Γ ∪ Δ := by rw [hu]; simp
    rcases hF with hF | hF
    · exact h Γ Δ hu hF
    · obtain ⟨I, hI⟩ := h Δ Γ (by rw [Set.union_comm, hu]) hF
      exact ⟨_, hI.symm⟩
  -- the formulas other than the one given by the last rule stay in their parts
  have rest : ∀ {F : Fm L 0} {Φ : Sequent L} {Γ Δ : Set (Fm L 0)},
      Γ ∪ Δ = (insert F Φ : Sequent L) → (Γ ∩ Φ) ∪ (Δ ∩ Φ) = (Φ : Set (Fm L 0)) := by
    intro F Φ Γ Δ hu
    rw [← Set.union_inter_distrib_right, hu, Finset.coe_insert]
    exact Set.inter_eq_right.2 (Set.subset_insert _ _)
  induction d with
  | top Φ => exact wlog _ _ fun Γ Δ _ h => ⟨_, between_top h⟩
  | ax Φ R ts =>
    refine wlog _ _ fun Γ Δ hu h => ?_
    have h' : .nrel R ts ∈ Γ ∪ Δ := by rw [hu]; simp
    rcases h' with h' | h'
    · exact ⟨_, between_pair h h'⟩
    · exact ⟨_, between_split h h'⟩
  | and Φ A B _ _ hA hB =>
    refine wlog _ _ fun Γ Δ hu h => ?_
    obtain ⟨I₁, h₁⟩ := hA (insert A (Γ ∩ Φ)) (Δ ∩ Φ)
      (by rw [Set.insert_union, rest hu, Finset.coe_insert])
    obtain ⟨I₂, h₂⟩ := hB (insert B (Γ ∩ Φ)) (Δ ∩ Φ)
      (by rw [Set.insert_union, rest hu, Finset.coe_insert])
    exact ⟨_, between_and h₁ h₂ h Set.inter_subset_left Set.inter_subset_left⟩
  | or Φ A B _ ih =>
    refine wlog _ _ fun Γ Δ hu h => ?_
    obtain ⟨I, h₁⟩ := ih (insert A (insert B (Γ ∩ Φ))) (Δ ∩ Φ)
      (by rw [Set.insert_union, Set.insert_union, rest hu, Finset.coe_insert, Finset.coe_insert])
    exact ⟨_, between_or h₁ h Set.inter_subset_left Set.inter_subset_left⟩
  | all Φ A c hc hA _ ih =>
    refine wlog _ _ fun Γ Δ hu h => ?_
    obtain ⟨I, h₁⟩ := ih (insert (A.inst (par c)) (Γ ∩ Φ)) (Δ ∩ Φ)
      (by rw [Set.insert_union, rest hu, Finset.coe_insert])
    have fresh : ∀ X : Set (Fm L 0), Sym.par c ∉ symS (X ∩ Φ) := by
      intro X h'
      obtain ⟨F, hF, h'⟩ := Set.mem_iUnion₂.1 h'
      exact hc F hF.2 h'
    exact ⟨_, between_all h₁ h Set.inter_subset_left Set.inter_subset_left hA (fresh _) (fresh _)⟩
  | ex Φ A t _ ih =>
    refine wlog _ _ fun Γ Δ hu h => ?_
    obtain ⟨I, h₁⟩ := ih (insert (A.inst t) (Γ ∩ Φ)) (Δ ∩ Φ)
      (by rw [Set.insert_union, rest hu, Finset.coe_insert])
    exact between_ex h₁ h Set.inter_subset_left Set.inter_subset_left
  | cut _ _ h => exact h.elim

/-! ### Formulas in different languages -/

section Map
variable {L' : Language.{u, v}} (φ : L' →ᴸ L)

/-- Rename the symbols of a term. -/
def mapT (t : Tm L' n) : Tm L n := φ.onTerm t

/-- Rename the symbols of a formula. -/
def _root_.Arche.Lessons.ProofTheory.Sequents.Fm.map : {n : ℕ} → Fm L' n → Fm L n
  | _, .top => .top
  | _, .bot => .bot
  | _, .rel R ts => .rel (φ.onRelation R) fun i => mapT φ (ts i)
  | _, .nrel R ts => .nrel (φ.onRelation R) fun i => mapT φ (ts i)
  | _, .and A B => .and A.map B.map
  | _, .or A B => .or A.map B.map
  | _, .all A => .all A.map
  | _, .ex A => .ex A.map

/-- Rename a symbol. -/
def mapSym : Sym L' → Sym L
  | .rel R => .rel (φ.onRelation R)
  | .fn f => .fn (φ.onFunction f)
  | .par k => .par k

/-- The structure for the first language that is given by one for the second. -/
@[instance_reducible]
def red {M : Type w} (S : L.Structure M) : L'.Structure M where
  funMap f x := S.funMap (φ.onFunction f) x
  RelMap R x := S.RelMap (φ.onRelation R) x

theorem val_map {M : Type w} (S : L.Structure M) (e : ℕ → M) (x : Fin n → M) (t : Tm L' n) :
    val S e x (mapT φ t) = val (red φ S) e x t := by
  induction t with
  | var b => rfl
  | func f ts ih => exact congrArg (S.funMap (φ.onFunction f)) (funext ih)

theorem holds_map {M : Type w} (S : L.Structure M) (e : ℕ → M) (A : Fm L' n) :
    ∀ x : Fin n → M, (A.map φ).Holds S e x ↔ A.Holds (red φ S) e x := by
  induction A with
  | top | bot => intros; rfl
  | rel R ts | nrel R ts => intros; simp only [Fm.map, Fm.Holds, val_map]; rfl
  | and A B hA hB | or A B hA hB => intros; simp only [Fm.map, Fm.Holds, hA, hB]
  | all A h | ex A h => intros; simp only [Fm.map, Fm.Holds, h]

theorem symT_map (t : Tm L' n) : symT (mapT φ t) = mapSym φ '' symT t := by
  induction t with
  | var b => rcases b with k | i <;> simp [mapT, symT, Language.LHom.onTerm, mapSym]
  | func f ts ih =>
    change {_} ∪ ⋃ i, symT (mapT φ (ts i)) = _
    simp only [ih, symT, Set.image_union, Set.image_singleton, Set.image_iUnion, mapSym]

theorem sym_map (A : Fm L' n) : (A.map φ).sym = mapSym φ '' A.sym := by
  induction A with
  | top | bot => simp [Fm.map, Fm.sym]
  | rel R ts | nrel R ts =>
    simp only [Fm.map, Fm.sym, symT_map, Set.image_union, Set.image_singleton, Set.image_iUnion,
      mapSym]
  | and A B hA hB | or A B hA hB => simp only [Fm.map, Fm.sym, hA, hB, Set.image_union]
  | all A h | ex A h => exact h

end Map

/-! ### Step 5: the theorem -/

/-- `A → B` is true in all structures. If `A` and `B` contain no parameters, their
interpretation `e` has no influence, see `true_of_noPar`. -/
def Entails (A B : Fm L 0) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] (S : L.Structure M) (e : ℕ → M), A.True S e → B.True S e

/-- The truth of a formula without parameters does not depend on their interpretation. -/
theorem true_of_noPar {A : Fm L 0} (h : A.NoPar) {M : Type w} (S : L.Structure M) (e e' : ℕ → M) :
    A.True S e ↔ A.True S e' := by
  refine Fm.holds_congr A _ fun s hs => ?_
  cases s with
  | rel R => exact fun _ => Iff.rfl
  | fn f => exact fun _ => rfl
  | par k => exact absurd hs (h k)

theorem entails_iff {A B : Fm L 0} : Entails A B ↔ Valid {A.neg, B} := by
  refine forall_congr' fun M => forall_congr' fun _ => forall_congr' fun S => forall_congr' fun e => ?_
  simp only [TrueSeq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Fm.True, Fm.holds_neg]
  exact imp_iff_not_or

/-- The theorem for a countable language. -/
theorem countable_case [∀ n, IsEmpty (L.Functions (n + 1))] [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] {A B : Fm L 0} (h : Entails A B) :
    ∃ I : Fm L 0, Entails A I ∧ Entails I B ∧ I.sym ⊆ A.sym ∩ B.sym := by
  have hv : Valid (({A.neg, B} : Sequent L) : Set (Fm L 0)) := by simpa using entails_iff.1 h
  obtain ⟨d⟩ := (calculus.1 _).1 hv
  obtain ⟨I, hI⟩ := exists_between d {A.neg} {B} (by simp [Set.pair_comm])
  refine ⟨I, entails_iff.2 ?_, entails_iff.2 hI.right, ?_⟩
  · rw [Set.pair_comm]; exact hI.left
  · simpa [symS] using hI.sym

/-- The language with only the symbols in `X`. -/
def subLang (X : Set (Sym L)) : Language.{u, v} where
  Functions n := {f : L.Functions n // Sym.fn f ∈ X}
  Relations n := {R : L.Relations n // Sym.rel R ∈ X}

/-- The inclusion of the language with only the symbols in `X`. -/
def incl (X : Set (Sym L)) : subLang X →ᴸ L where
  onFunction _ f := f.1
  onRelation _ R := R.1

theorem exists_mapT {X : Set (Sym L)} (t : Tm L n) (h : symT t ⊆ X) :
    ∃ t' : Tm (subLang X) n, mapT (incl X) t' = t := by
  induction t with
  | var b => exact ⟨.var b, rfl⟩
  | func f ts ih =>
    choose ts' h' using fun i => ih i
      ((Set.subset_iUnion (fun i => symT (ts i)) i).trans (Set.subset_union_right.trans h))
    exact ⟨.func ⟨f, h (.inl rfl)⟩ ts', congrArg (Language.Term.func f) (funext h')⟩

theorem exists_map {X : Set (Sym L)} (A : Fm L n) (h : A.sym ⊆ X) :
    ∃ A' : Fm (subLang X) n, A'.map (incl X) = A := by
  have terms : ∀ {n k : ℕ} (ts : Fin k → Tm L n), (⋃ i, symT (ts i)) ⊆ X →
      ∃ ts' : Fin k → Tm (subLang X) n, (fun i => mapT (incl X) (ts' i)) = ts := by
    intro n k ts h
    choose ts' h' using fun i => exists_mapT (ts i)
      ((Set.subset_iUnion (fun i => symT (ts i)) i).trans h)
    exact ⟨ts', funext h'⟩
  induction A with
  | top => exact ⟨.top, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | rel R ts =>
    obtain ⟨ts', h'⟩ := terms ts (Set.subset_union_right.trans h)
    exact ⟨.rel ⟨R, h (.inl rfl)⟩ ts', congrArg (Fm.rel R) h'⟩
  | nrel R ts =>
    obtain ⟨ts', h'⟩ := terms ts (Set.subset_union_right.trans h)
    exact ⟨.nrel ⟨R, h (.inl rfl)⟩ ts', congrArg (Fm.nrel R) h'⟩
  | and A B hA hB =>
    obtain ⟨A', rfl⟩ := hA (Set.subset_union_left.trans h)
    obtain ⟨B', rfl⟩ := hB (Set.subset_union_right.trans h)
    exact ⟨.and A' B', rfl⟩
  | or A B hA hB =>
    obtain ⟨A', rfl⟩ := hA (Set.subset_union_left.trans h)
    obtain ⟨B', rfl⟩ := hB (Set.subset_union_right.trans h)
    exact ⟨.or A' B', rfl⟩
  | all A ih => obtain ⟨A', rfl⟩ := ih h; exact ⟨.all A', rfl⟩
  | ex A ih => obtain ⟨A', rfl⟩ := ih h; exact ⟨.ex A', rfl⟩

open Classical in
/-- A structure for the symbols in `X` becomes one for the whole language if the other symbols
are interpreted in any way. -/
theorem exists_red {X : Set (Sym L)} {M : Type w} [Nonempty M] (S' : (subLang X).Structure M) :
    ∃ S : L.Structure M, red (incl X) S = S' := by
  refine ⟨⟨fun f x => if h : Sym.fn f ∈ X then S'.funMap ⟨f, h⟩ x else Classical.arbitrary M,
    fun R x => if h : Sym.rel R ∈ X then S'.RelMap ⟨R, h⟩ x else False⟩, ?_⟩
  ext k f x
  · exact dite_eq_left f.2
  · exact iff_of_eq (dite_eq_left f.2)

/-- The theorem for closed formulas in which parameters may occur as further constants. -/
theorem interpolation_par [∀ n, IsEmpty (L.Functions (n + 1))] {A B : Fm L 0}
    (h : Entails A B) :
    ∃ I : Fm L 0, Entails A I ∧ Entails I B ∧ I.sym ⊆ A.sym ∩ B.sym := by
  -- only finitely many symbols occur in `A` and `B`
  have hX := A.sym_finite.union B.sym_finite
  generalize hXdef : A.sym ∪ B.sym = X at hX
  have := hX.to_subtype
  have : ∀ n, IsEmpty ((subLang X).Functions (n + 1)) := fun n => ⟨fun f => isEmptyElim f.1⟩
  have : Countable (Σ n, (subLang X).Functions n) := by
    refine Function.Injective.countable (f := fun p => (⟨.fn p.2.1, p.2.2⟩ : X)) ?_
    rintro ⟨k, f, hf⟩ ⟨l, g, hg⟩ h
    simp only [Subtype.mk.injEq, Sym.fn.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    rfl
  have : Countable (Σ n, (subLang X).Relations n) := by
    refine Function.Injective.countable (f := fun p => (⟨.rel p.2.1, p.2.2⟩ : X)) ?_
    rintro ⟨k, f, hf⟩ ⟨l, g, hg⟩ h
    simp only [Subtype.mk.injEq, Sym.rel.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    rfl
  obtain ⟨A', rfl⟩ := exists_map (X := X) A (hXdef ▸ Set.subset_union_left)
  obtain ⟨B', rfl⟩ := exists_map (X := X) B (hXdef ▸ Set.subset_union_right)
  have down : Entails A' B' := by
    intro M _ S' e hA
    obtain ⟨S, rfl⟩ := exists_red S'
    exact (holds_map _ S e B' _).1 (h M S e ((holds_map _ S e A' _).2 hA))
  obtain ⟨I, h₁, h₂, hs⟩ := countable_case down
  refine ⟨I.map (incl X), fun M _ S e hA => ?_, fun M _ S e hI => ?_, ?_⟩
  · exact (holds_map _ S e I _).2 (h₁ M _ e ((holds_map _ S e A' _).1 hA))
  · exact (holds_map _ S e B' _).2 (h₂ M _ e ((holds_map _ S e I _).1 hI))
  · simp only [sym_map]
    exact Set.subset_inter (Set.image_mono fun s hs' => (hs hs').1)
      (Set.image_mono fun s hs' => (hs hs').2)

/-- `logic.proof-theory.interpolation.proof`. If `A → B` is true in all structures, there is a
closed `I` without parameters such that `A → I` and `I → B` are true in all structures and every
relation symbol and every constant of `I` occurs both in `A` and in `B`. The language is arbitrary,
without function symbols. -/
theorem interpolation [∀ n, IsEmpty (L.Functions (n + 1))] (A B : Fm L 0) (hA : A.NoPar)
    (_hB : B.NoPar) (h : Entails A B) :
    ∃ I : Fm L 0, I.NoPar ∧ Entails A I ∧ Entails I B ∧
      (∀ (k : ℕ) (R : L.Relations k), Sym.rel R ∈ I.sym → Sym.rel R ∈ A.sym ∧ Sym.rel R ∈ B.sym) ∧
      ∀ c : L.Functions 0, Sym.fn c ∈ I.sym → Sym.fn c ∈ A.sym ∧ Sym.fn c ∈ B.sym := by
  obtain ⟨I, h₁, h₂, hs⟩ := interpolation_par h
  exact ⟨I, fun k hk => hA k (hs hk).1, h₁, h₂, fun k R hR => hs hR, fun c hc => hs hc⟩

end Arche.Lessons.ProofTheory.Interpolation
