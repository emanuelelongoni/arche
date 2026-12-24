import Arche.Lessons.ProofTheory.Interpolation
import Mathlib.ModelTheory.Satisfiability

/-!
`logic.proof-theory.beth.proof`: two names for the same relation, compactness and interpolation.
-/

namespace Arche.Lessons.ProofTheory.Beth

open FirstOrder Sequents Calculus Interpolation

universe u v w

variable {L : Language.{u, v}} {n k : ℕ}

/-! ### Compactness for the formulas of the text -/

/-- The formula as a formula of Mathlib. -/
def toBF : {n : ℕ} → Fm L n → L.BoundedFormula ℕ n
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .rel R ts => R.boundedFormula ts
  | _, .nrel R ts => (R.boundedFormula ts).not
  | _, .and A B => toBF A ⊓ toBF B
  | _, .or A B => toBF A ⊔ toBF B
  | _, .all A => (toBF A).all
  | _, .ex A => (toBF A).ex

theorem realize_toBF {M : Type w} [S : L.Structure M] (e : ℕ → M) (A : Fm L n) :
    ∀ x : Fin n → M, (toBF A).Realize e x ↔ A.Holds S e x := by
  induction A with
  | top | bot => intro x; simp [toBF, Fm.Holds]
  | rel R ts | nrel R ts => intro x; rfl
  | and A B hA hB | or A B hA hB => intro x; simp [toBF, Fm.Holds, hA, hB]
  | all A h | ex A h => intro x; simp [toBF, Fm.Holds, h]

/-- The set of closed formulas has a common model; the parameters are interpreted too. -/
def HasModel (T : Set (Fm L 0)) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (S : L.Structure M) (e : ℕ → M), ∀ F ∈ T, F.True S e

/-- `logic.models.compactness` for the formulas of the text. -/
theorem compactness {T : Set (Fm L 0)} (h : ∀ s : Finset (Fm L 0), ↑s ⊆ T → HasModel (s : Set (Fm L 0))) :
    HasModel T := by
  classical
  let f : Fm L 0 → L[[ℕ]].Sentence := fun F => Language.Formula.equivSentence (toBF F)
  have hsat : Language.Theory.IsSatisfiable (f '' T) := by
    rw [Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 hT₀
    obtain ⟨M, _, S, e, hM⟩ := h s hs
    let _ : (Language.constantsOn ℕ).Structure M := Language.constantsOn.structure e
    have : M ⊨ ((s.image f : Finset (L[[ℕ]].Sentence)) : L[[ℕ]].Theory) := by
      refine Language.Theory.model_iff _ |>.2 fun φ hφ => ?_
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hφ)
      refine (Language.Formula.realize_equivSentence M _).2 ?_
      have := (realize_toBF e F ![]).2 (hM F hF)
      rwa [Subsingleton.elim ![] (default : Fin 0 → M)] at this
    exact Language.Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hsat
  let S : L.Structure N := (L.lhomWithConstants ℕ).reduct N
  refine ⟨N, inferInstance, S, fun a => (L.con a : N), fun F hF => ?_⟩
  have h1 : (N : Type (max u v)) ⊨ f F :=
    Language.Theory.realize_sentence_of_mem (f '' T) ⟨F, hF, rfl⟩
  have h2 := (Language.Formula.realize_equivSentence N _).1 h1
  have := (realize_toBF (S := S) _ F default).1 h2
  rwa [Subsingleton.elim (default : Fin 0 → N) ![] ] at this

/-! ### The language with the second name `P'` -/

/-- One new relation symbol with `k` places. -/
structure Extra (k n : ℕ) : Type v where
  /-- The number of places is `k`. -/
  arity : n = k

/-- The language with an additional relation symbol `P'` with `k` places. -/
def Ext (L : Language.{u, v}) (k : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ Extra.{v} k n

/-- The relation symbol `P'`. -/
def P' (L : Language.{u, v}) (k : ℕ) : (Ext L k).Relations k := .inr ⟨rfl⟩

/-- `T(P)`: every symbol stands for itself. -/
def fst : L →ᴸ Ext L k where
  onFunction _ f := f
  onRelation _ R := .inl R

open Classical in
/-- `T(P')`: write `P'` for `P`. -/
noncomputable def snd (P : L.Relations k) : L →ᴸ Ext L k where
  onFunction _ f := f
  onRelation _ R := if h : Sym.rel R = Sym.rel P then .inr ⟨by cases h; rfl⟩ else .inl R

/-- Write `P` for `P'`. -/
def back (P : L.Relations k) : Ext L k →ᴸ L where
  onFunction _ f := f
  onRelation n R := Sum.elim (fun R => R) (fun h : Extra k n => (h.arity.symm ▸ P : L.Relations n)) R

/-- The symbol of the first language, if the symbol is not `P'`. -/
def old : Sym (Ext L k) → Option (Sym L)
  | .rel R => Sum.elim (fun R => some (.rel R)) (fun _ => none) R
  | .fn f => some (.fn (L := L) f)
  | .par c => some (.par c)

theorem new_eq (h : Extra k n) : Sym.rel (L := Ext L k) (.inr h) = Sym.rel (P' L k) := by
  cases h with
  | mk h => cases h; rfl

theorem snd_self (P : L.Relations k) : (snd P).onRelation P = P' L k := dite_eq_left rfl

theorem snd_ne {P : L.Relations k} {R : L.Relations n} (h : Sym.rel R ≠ Sym.rel P) :
    (snd P).onRelation R = .inl R := dite_eq_right h

theorem red_fst_back {M : Type w} (P : L.Relations k) (S : L.Structure M) :
    red fst (red (back P) S) = S := rfl

theorem red_snd_back {M : Type w} (P : L.Relations k) (S : L.Structure M) :
    red (snd P) (red (back P) S) = S := by
  ext n R x
  · rfl
  · change S.RelMap ((back P).onRelation ((snd P).onRelation R)) x ↔ _
    by_cases h : Sym.rel R = Sym.rel P
    · cases h
      rw [snd_self]
      rfl
    · rw [snd_ne h]
      rfl

/-! ### Conjunctions, and new constants as variables -/

/-- The conjunction of the formulas in a list. -/
def conj : List (Fm L 0) → Fm L 0
  | [] => .top
  | F :: l => .and F (conj l)

theorem true_conj {M : Type w} (S : L.Structure M) (e : ℕ → M) (l : List (Fm L 0)) :
    (conj l).True S e ↔ ∀ F ∈ l, F.True S e := by
  induction l with
  | nil => simp [conj, Fm.Holds]
  | cons F l ih => simp only [conj, List.forall_mem_cons, ← ih]; rfl

theorem noPar_conj {l : List (Fm L 0)} (h : ∀ F ∈ l, F.NoPar) : (conj l).NoPar := by
  induction l with
  | nil => exact fun _ => id
  | cons F l ih =>
    rw [List.forall_mem_cons] at h
    exact fun c hc => hc.elim (h.1 c) (ih h.2 c)

theorem updS_par {M : Type w} (S : L.Structure M) (c : ℕ) (a : M) : updS S (.par c) a = S := by
  ext n f x
  · exact ite_eq_right (by simp)
  · rfl

/-- Write the variables `x_i` for the constants `c_i`, here for the parameters `q i`. -/
theorem exists_vars (F : Fm L 0) : ∀ {k : ℕ} (q : Fin k → ℕ), ∃ F' : Fm L k,
    (∀ s ∈ F'.sym, s ∈ F.sym ∧ ∀ i, s ≠ .par (q i)) ∧
    ∀ {M : Type w} (S : L.Structure M) (e e' : ℕ → M) (x : Fin k → M), (∀ i, e' (q i) = x i) →
      (∀ j, (∀ i, j ≠ q i) → e' j = e j) → (F'.Holds S e x ↔ F.True S e') := by
  intro k
  induction k with
  | zero =>
    refine fun q => ⟨F, fun s hs => ⟨hs, fun i => i.elim0⟩, fun S e e' x _ h => ?_⟩
    rw [Subsingleton.elim x ![], show e' = e from funext fun j => h j fun i => i.elim0]
  | succ k ih =>
    intro q
    obtain ⟨F₁, hs, h⟩ := ih (Fin.tail q)
    refine ⟨F₁.abs (.par (q 0)), fun s hs' => ?_, fun S e e' x h1 h2 => ?_⟩
    · have := sym_abs (by simp) F₁ hs'
      refine ⟨(hs s this.1).1, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact this.2
      | succ i => exact (hs s this.1).2 i
    · rw [← Fin.cons_self_tail x, holds_abs, updS_par]
      refine h S _ e' _ (fun i => h1 i.succ) fun j hj => ?_
      by_cases h0 : j = q 0
      · subst h0
        exact (h1 0).trans (ite_eq_left rfl).symm
      · refine (h2 j fun i => ?_).trans (ite_eq_right (by simpa using h0)).symm
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact hj i

/-! ### The theorem -/

/-- `S` is a model of the set `T` of sentences. -/
def Model {M : Type w} (S : L.Structure M) (T : Set (Fm L 0)) : Prop :=
  ∀ F ∈ T, ∀ e : ℕ → M, F.True S e

/-- Two models of `T` with the same elements that agree in all symbols except `P` agree in `P`. -/
def Determines (T : Set (Fm L 0)) (P : L.Relations k) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] (S S' : L.Structure M), Model S T → Model S' T →
    (∀ (n : ℕ) (f : L.Functions n) (x : Fin n → M), S.funMap f x = S'.funMap f x) →
    (∀ (n : ℕ) (R : L.Relations n), Sym.rel R ≠ Sym.rel P →
      ∀ x : Fin n → M, S.RelMap R x ↔ S'.RelMap R x) →
    ∀ x : Fin k → M, S.RelMap P x ↔ S'.RelMap P x

/-- `P(c)` with the new constants `c`. -/
def Pc (P : L.Relations k) : Fm (Ext L k) 0 := .rel (k := k) (.inl P) fun i => par i

/-- `P'(c)` with the new constants `c`. -/
def P'c (L : Language.{u, v}) (k : ℕ) : Fm (Ext L k) 0 := .rel (P' L k) fun i => par i

/-- Step 1. There is a finite conjunction `τ(P)` of sentences in `T` such that
`τ(P) ∧ P(c) → (τ(P') → P'(c))` is valid. -/
theorem exists_conj {T : Set (Fm L 0)} (hT : ∀ F ∈ T, F.NoPar) {P : L.Relations k}
    (h : Determines T P) : ∃ l : List (Fm L 0), (∀ F ∈ l, F ∈ T) ∧
      Entails (.and ((conj l).map fst) (Pc P)) (.or ((conj l).map (snd P)).neg (P'c L k)) := by
  classical
  -- the two versions of `T` with `P(c)` and `¬P'(c)` have no common model
  have none : ¬ HasModel (Fm.map fst '' T ∪ Fm.map (snd P) '' T ∪ {Pc P, (P'c L k).neg}) := by
    rintro ⟨M, _, S, e, hM⟩
    have m1 : Model (red fst S) T := fun F hF e' =>
      (true_of_noPar (hT F hF) _ e' e).2
        ((holds_map _ S e F _).1 (hM _ (.inl (.inl ⟨F, hF, rfl⟩))))
    have m2 : Model (red (snd P) S) T := fun F hF e' =>
      (true_of_noPar (hT F hF) _ e' e).2
        ((holds_map _ S e F _).1 (hM _ (.inl (.inr ⟨F, hF, rfl⟩))))
    have key := h M _ _ m1 m2 (fun _ _ _ => rfl) (fun n R hR x => by
      change S.RelMap (Sum.inl R) x ↔ S.RelMap ((snd P).onRelation R) x
      rw [snd_ne hR]) fun i => e i
    have p1 : S.RelMap (Sum.inl P) fun i : Fin k => e i := hM (Pc P) (.inr (.inl rfl))
    have p2 : ¬ S.RelMap (P' L k) fun i : Fin k => e i := hM (P'c L k).neg (.inr (.inr rfl))
    have p3 : S.RelMap ((snd P).onRelation P) fun i : Fin k => e i := key.1 p1
    rw [snd_self] at p3
    exact p2 p3
  -- finitely many of them have none
  have hfin := mt compactness none
  push Not at hfin
  obtain ⟨s, hs, hn⟩ := hfin
  obtain ⟨t₁, ht₁, h₁⟩ := Finset.subset_set_image_iff.1
    (show ((s.filter (· ∈ Fm.map fst '' T) : Finset (Fm (Ext L k) 0)) : Set (Fm (Ext L k) 0)) ⊆
      Fm.map fst '' T from fun F hF => (Finset.mem_filter.1 hF).2)
  obtain ⟨t₂, ht₂, h₂⟩ := Finset.subset_set_image_iff.1
    (show ((s.filter (· ∈ Fm.map (snd P) '' T) : Finset (Fm (Ext L k) 0)) :
      Set (Fm (Ext L k) 0)) ⊆ Fm.map (snd P) '' T from fun F hF => (Finset.mem_filter.1 hF).2)
  -- `τ` is the conjunction of the sentences that are used in one of the two versions
  refine ⟨(t₁ ∪ t₂).toList, fun F hF => ?_, fun M _ S e hA => ?_⟩
  · rw [Finset.mem_toList, Finset.mem_union] at hF
    exact hF.elim (fun hF => ht₁ hF) fun hF => ht₂ hF
  · by_contra hB
    simp only [Fm.True, Fm.Holds, not_or, Fm.holds_neg, not_not] at hA hB
    refine hn ⟨M, inferInstance, S, e, fun G hG => ?_⟩
    rcases hs hG with (hG' | hG') | rfl | rfl
    · have : G ∈ t₁.image (Fm.map fst) := by rw [h₁]; exact Finset.mem_filter.2 ⟨hG, hG'⟩
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 this
      exact (holds_map _ S e F _).2
        ((true_conj _ e _).1 ((holds_map _ S e _ _).1 hA.1) F (by simp [hF]))
    · have : G ∈ t₂.image (Fm.map (snd P)) := by rw [h₂]; exact Finset.mem_filter.2 ⟨hG, hG'⟩
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 this
      exact (holds_map _ S e F _).2
        ((true_conj _ e _).1 ((holds_map _ S e _ _).1 hB.1) F (by simp [hF]))
    · exact hA.2
    · exact (Fm.holds_neg S e _ _).2 hB.2

/-- `logic.proof-theory.beth.proof`. Let `T` be any set of sentences in a language without function
symbols that has the relation symbol `P` with `k` places. If any two models of `T` with the same
elements that agree in all symbols except `P` also agree in `P`, there is a formula
`ψ(x₁, …, x_k)` without `P` such that `∀ x, P(x) ↔ ψ(x)` is true in all models of `T`. -/
theorem beth [hL : ∀ n, IsEmpty (L.Functions (n + 1))] (T : Set (Fm L 0))
    (hT : ∀ F ∈ T, F.NoPar) (P : L.Relations k) (h : Determines T P) :
    ∃ ψ : Fm L k, ψ.NoPar ∧ Sym.rel P ∉ ψ.sym ∧
      ∀ (M : Type (max u v)) [Nonempty M] (S : L.Structure M), Model S T →
        ∀ (e : ℕ → M) (x : Fin k → M), S.RelMap P x ↔ ψ.Holds S e x := by
  obtain ⟨l, hl, hval⟩ := exists_conj hT h
  have : ∀ n, IsEmpty ((Ext L k).Functions (n + 1)) := hL
  -- Step 2: the interpolant contains neither `P` nor `P'`
  obtain ⟨I, h₁, h₂, hs⟩ := interpolation_par hval
  have hP : (Sym.rel (L := Ext L k) (k := k) (.inl P)) ∉ I.sym := by
    intro hI
    rcases (hs hI).2 with h' | h' | h'
    · rw [Fm.sym_neg, sym_map] at h'
      obtain ⟨r, _, h'⟩ := h'
      cases r with
      | @rel n R =>
        by_cases hR : Sym.rel R = Sym.rel P
        · cases hR
          rw [mapSym, snd_self] at h'
          exact absurd (congrArg old h') (by simp [old, P'])
        · rw [mapSym, snd_ne hR] at h'
          exact hR (Option.some.inj (congrArg old h'))
      | fn f => simp [mapSym] at h'
      | par c => simp [mapSym] at h'
    · exact absurd (congrArg old h') (by simp [old, P'])
    · simp [symT] at h'
  have hP' : Sym.rel (P' L k) ∉ I.sym := by
    intro hI
    rcases (hs hI).1 with h' | h' | h'
    · rw [sym_map] at h'
      obtain ⟨r, _, h'⟩ := h'
      cases r with
      | @rel n R =>
        exact absurd (congrArg old h') (by simp [old, P', mapSym, fst])
      | fn f => simp [mapSym] at h'
      | par c => simp [mapSym] at h'
    · exact absurd (congrArg old h') (by simp [old, P'])
    · simp [symT] at h'
  have hpar : ∀ c, Sym.par c ∈ I.sym → ∃ i : Fin k, c = i := by
    intro c hI
    rcases (hs hI).1 with h' | h' | h'
    · rw [sym_map] at h'
      obtain ⟨r, hr, h'⟩ := h'
      cases r with
      | par c' => exact absurd hr (noPar_conj (fun F hF => hT F (hl F hF)) c')
      | fn f => simp [mapSym] at h'
      | rel f => simp [mapSym] at h'
    · simp at h'
    · simpa [symT, eq_comm] using h'
  -- write `P` for `P'` and variables for the new constants
  obtain ⟨ψ, hψs, hψ⟩ := exists_vars.{u, v, max u v} (I.map (back P)) fun i : Fin k => (i : ℕ)
  refine ⟨ψ, fun c hc => ?_, fun hc => ?_, fun M _ S hS e x => ?_⟩
  · obtain ⟨h1, h2⟩ := hψs _ hc
    rw [sym_map] at h1
    obtain ⟨r, hr, h1⟩ := h1
    cases r with
    | par c' =>
      obtain ⟨i, rfl⟩ := hpar c' hr
      exact h2 i h1.symm
    | fn f => simp [mapSym] at h1
    | rel f => simp [mapSym] at h1
  · have h1 := (hψs _ hc).1
    rw [sym_map] at h1
    obtain ⟨r, hr, h1⟩ := h1
    cases r with
    | par c' => simp [mapSym] at h1
    | fn f => simp [mapSym] at h1
    | @rel n R =>
      rcases R with R | R'
      · simp only [mapSym, back, Sum.elim_inl, Sym.rel.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        cases h1
        exact hP hr
      · exact hP' (new_eq (L := L) R' ▸ hr)
  · classical
    let e' : ℕ → M := fun j => if h : j < k then x ⟨j, h⟩ else e j
    have hx : (fun i : Fin k => e' i) = x := funext fun i => dite_eq_left i.2
    have hψ' := hψ S e e' x (fun i => congrFun hx i) fun j hj =>
      dite_eq_right fun h => hj ⟨j, h⟩ rfl
    rw [hψ', Fm.True, holds_map]
    have hτ : (conj l).True S e' := (true_conj S e' l).2 fun F hF => hS F (hl F hF) e'
    constructor
    · intro hPx
      refine h₁ M (red (back P) S) e' ⟨?_, ?_⟩
      · rw [holds_map, red_fst_back]
        exact hτ
      · change S.RelMap P fun i : Fin k => e' i
        rwa [hx]
    · intro hI
      rcases h₂ M (red (back P) S) e' hI with h' | h'
      · rw [Fm.holds_neg, holds_map, red_snd_back] at h'
        exact absurd hτ h'
      · change S.RelMap P fun i : Fin k => e' i at h'
        rwa [hx] at h'

end Arche.Lessons.ProofTheory.Beth
