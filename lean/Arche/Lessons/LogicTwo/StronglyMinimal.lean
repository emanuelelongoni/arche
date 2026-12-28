import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Encoding
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn
import Mathlib.Basic.Finite.Sum

/-!
# Strongly minimal theories (logic.types.strongly-minimal.proof)

A formula `φ : L.Formula (Option β)` is read as `φ(x, ȳ)`: the variable `none` is `x` and
`some i` is the parameter `y_i`. The set `sol φ c` is `φ(M, c̄)`.
-/

namespace Arche.Lessons.LogicTwo.StronglyMinimal

open FirstOrder FirstOrder.Language Cardinal Set

universe u v w

variable {L : Language.{u, v}}

section Defs

variable {M : Type*} [L.Structure M]

/-- The valuation sending `x` to `a` and `y_i` to `c i`. -/
def pt {β : Type} (c : β → M) (a : M) : Option β → M := fun o => o.elim a c

@[simp] lemma pt_none {β : Type} (c : β → M) (a : M) : pt c a none = a := rfl
@[simp] lemma pt_some {β : Type} (c : β → M) (a : M) (i : β) : pt c a (some i) = c i := rfl

/-- `φ(M, c̄) = {a ∈ M | M ⊨ φ(a, c̄)}`. -/
def sol {β : Type} (φ : L.Formula (Option β)) (c : β → M) : Set M :=
  {a | φ.Realize (pt c a)}

/-- The algebraic closure: the elements lying in a finite set `φ(M, c̄)` with `c̄` from `A`. -/
def acl (A : Set M) : Set M :=
  {a | ∃ (n : ℕ) (φ : L.Formula (Option (Fin n))) (c : Fin n → M),
    (∀ i, c i ∈ A) ∧ (sol φ c).Finite ∧ a ∈ sol φ c}

/-- No element of `B` lies in the algebraic closure of the others. -/
def Indep (B : Set M) : Prop := ∀ a ∈ B, a ∉ acl (L := L) (B \ {a})

end Defs

/-- `T` is strongly minimal: in every model every set `φ(M, b̄)` is finite or cofinite. -/
def StrMin (T : L.Theory) : Prop :=
  ∀ (M : Theory.ModelType.{u, v, w} T) (n : ℕ) (φ : L.Formula (Option (Fin n))) (c : Fin n → M),
    (sol φ c).Finite ∨ (sol φ c)ᶜ.Finite

section Syntax

variable {M : Type*} [L.Structure M]

lemma sol_relabel {β γ : Type} (φ : L.Formula (Option β)) (g : β → γ) (c : γ → M) :
    sol (φ.relabel (Option.map g)) c = sol φ (c ∘ g) := by
  ext a
  simp only [sol, mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq; congr 1; funext o; cases o <;> rfl

lemma sol_not {β : Type} (φ : L.Formula (Option β)) (c : β → M) :
    sol φ.not c = (sol φ c)ᶜ := by
  ext a; simp [sol]

/-- Membership in the closure through any finite type of parameters. -/
lemma mem_acl_of {A : Set M} {a : M} {β : Type} [Finite β] (φ : L.Formula (Option β)) (c : β → M)
    (hc : ∀ i, c i ∈ A) (hf : (sol φ c).Finite) (ha : a ∈ sol φ c) : a ∈ acl (L := L) A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  refine ⟨n, φ.relabel (Option.map e), c ∘ e.symm, fun i => hc _, ?_, ?_⟩
  · rw [sol_relabel]; convert hf; funext i; simp
  · rw [sol_relabel]; convert ha; funext i; simp

lemma acl_mono {A B : Set M} (h : A ⊆ B) : acl (L := L) A ⊆ acl (L := L) B := by
  rintro a ⟨n, φ, c, hc, hf, ha⟩
  exact ⟨n, φ, c, fun i => h (hc i), hf, ha⟩

/-- `∃^{>k} x φ(x, ȳ)`: there are `k+1` different solutions. -/
noncomputable def gt {β : Type} (φ : L.Formula (Option β)) (k : ℕ) : L.Formula β :=
  Formula.iExs (Fin (k + 1))
    (Formula.iInf (fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} =>
        ((Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2))).not) ⊓
      Formula.iInf (fun i : Fin (k + 1) =>
        φ.relabel (fun o => o.elim (Sum.inr i) Sum.inl)))

lemma realize_gt {β : Type} (φ : L.Formula (Option β)) (k : ℕ) (c : β → M) :
    (gt φ k).Realize c ↔ ∃ f : Fin (k + 1) → M, Function.Injective f ∧ ∀ i, f i ∈ sol φ c := by
  rw [gt, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_relabel]
  have hv : ∀ (f : Fin (k + 1) → M) (i : Fin (k + 1)),
      (Sum.elim c f ∘ fun o : Option β => o.elim (Sum.inr i) Sum.inl) = pt c (f i) := by
    intro f i; funext o; cases o <;> rfl
  simp only [hv, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine exists_congr fun f => and_congr ?_ Iff.rfl
  constructor
  · intro h i j hij
    by_contra hne
    exact h ⟨(i, j), hne⟩ hij
  · rintro h ⟨⟨i, j⟩, hne⟩ hij
    exact hne (h hij)

lemma inj_iff_encard (S : Set M) (k : ℕ) :
    (∃ f : Fin (k + 1) → M, Function.Injective f ∧ ∀ i, f i ∈ S) ↔ ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
  constructor
  · rintro ⟨f, hf, hS⟩
    calc ((k + 1 : ℕ) : ℕ∞) = (range f).encard := by
          rw [hf.encard_range]; simp
      _ ≤ S.encard := encard_le_encard (range_subset_iff.2 hS)
  · intro h
    obtain ⟨t, htS, htk⟩ := exists_subset_encard_eq h
    have ht : t.Finite := finite_of_encard_eq_coe htk
    have hc : ht.toFinset.card = k + 1 := by
      rw [ht.encard_eq_coe_toFinset_card] at htk; exact_mod_cast htk
    let e := (Finset.equivFinOfCardEq hc).symm
    refine ⟨fun i => (e i : M), fun i j hij => e.injective (Subtype.ext hij), fun i => ?_⟩
    exact htS ((Finite.mem_toFinset ht).1 (e i).2)

lemma gt_iff {β : Type} (φ : L.Formula (Option β)) (k : ℕ) (c : β → M) :
    (gt φ k).Realize c ↔ ((k + 1 : ℕ) : ℕ∞) ≤ (sol φ c).encard := by
  rw [realize_gt, inj_iff_encard]

lemma gt_of_infinite {β : Type} (φ : L.Formula (Option β)) (k : ℕ) (c : β → M)
    (h : (sol φ c).Infinite) : (gt φ k).Realize c := by
  rw [gt_iff, encard_eq_top_iff.2 h]; exact le_top

lemma infinite_of_gt {β : Type} (φ : L.Formula (Option β)) (c : β → M)
    (h : ∀ k, (gt φ k).Realize c) : (sol φ c).Infinite := by
  rw [← encard_eq_top_iff]
  refine top_le_iff.1 (ENat.forall_natCast_le_iff_le.1 fun k _ => ?_)
  exact le_trans (by exact_mod_cast Nat.le_succ k) ((gt_iff φ k c).1 (h k))

/-- `∀ x φ(x, ȳ)`. -/
noncomputable def allX {β : Type} (φ : L.Formula (Option β)) : L.Formula β :=
  Formula.iAlls Unit (φ.relabel (fun o => o.elim (Sum.inr ()) Sum.inl))

lemma realize_allX {β : Type} (φ : L.Formula (Option β)) (c : β → M) :
    (allX φ).Realize c ↔ ∀ a, φ.Realize (pt c a) := by
  rw [allX, Formula.realize_iAlls]
  simp only [Formula.realize_relabel]
  constructor
  · intro h a
    convert h (fun _ => a) using 2; funext o; cases o <;> rfl
  · intro h i
    convert h (i ()) using 2; funext o; cases o <;> rfl

end Syntax

section Models

variable {T : L.Theory}

/-- All models of a complete theory with an infinite model are infinite. -/
lemma all_infinite (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M] : Infinite M := by
  obtain ⟨M0, hM0⟩ := hinf
  have key : ∀ n : ℕ, (n : Cardinal) ≤ #M := fun n => by
    have h0 := (Sentence.realize_cardGe (L := L) (M := M0) n).2
      (natCast_le_aleph0.trans (Cardinal.infinite_iff.1 hM0))
    rw [hT.realize_sentence_iff _ M0, ← hT.realize_sentence_iff _ M] at h0
    exact (Sentence.realize_cardGe (L := L) (M := M) n).1 h0
  rw [Cardinal.infinite_iff]
  by_contra h
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (not_le.1 h)
  have := key (m + 1)
  rw [hm] at this
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self m)

/-- Strong minimality for any finite type of parameters. -/
lemma StrMin.gen (hsm : StrMin.{u, v, w} T) (M : Theory.ModelType.{u, v, w} T) {β : Type}
    [Finite β] (φ : L.Formula (Option β)) (c : β → M) : (sol φ c).Finite ∨ (sol φ c)ᶜ.Finite := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have h := hsm M n (φ.relabel (Option.map e)) (c ∘ e.symm)
  rw [sol_relabel] at h
  have hc : (c ∘ e.symm) ∘ e = c := by funext i; simp
  rwa [hc] at h

/-- The constants of `L[[β]]` interpreted in a model of the theory built in the first step. -/
lemma facts {β : Type} (φ : L.Formula (Option β)) (S : ℕ → L[[β]].Theory)
    (h0 : (L.lhomWithConstants β).onTheory T ⊆ S 0)
    (h1 : ∀ k, Formula.equivSentence (gt φ k) ∈ S k)
    (h2 : ∀ k, Formula.equivSentence (gt φ.not k) ∈ S k)
    (N : Type*) [L.Structure N] [L[[β]].Structure N] [(L.lhomWithConstants β).IsExpansionOn N]
    (hN : N ⊨ ⋃ K, S K) :
    N ⊨ T ∧ (sol φ (fun i => (L.con i : N))).Infinite ∧
      (sol φ (fun i => (L.con i : N)))ᶜ.Infinite := by
  refine ⟨(LHom.onTheory_model _ _).1 (hN.mono (h0.trans (subset_iUnion S 0))), ?_, ?_⟩
  · refine infinite_of_gt _ _ fun k => ?_
    rw [← Formula.realize_equivSentence (M := N)]
    exact Theory.realize_sentence_of_mem _ (mem_iUnion.2 ⟨k, h1 k⟩)
  · rw [← sol_not]
    refine infinite_of_gt _ _ fun k => ?_
    rw [← Formula.realize_equivSentence (M := N)]
    exact Theory.realize_sentence_of_mem _ (mem_iUnion.2 ⟨k, h2 k⟩)

variable [Countable L.Symbols]

/-- logic.types.strongly-minimal.proof, step 1: a uniform bound for the finite sets `φ(M, c̄)`,
by compactness. -/
theorem uniform (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) {β : Type} [Finite β] (φ : L.Formula (Option β)) :
    ∃ n : ℕ, ∀ (M : Theory.ModelType.{u, v, w} T) (c : β → M),
      (sol φ c).Finite → (sol φ c).encard ≤ n := by
  classical
  by_contra hno
  push Not at hno
  let S : ℕ → L[[β]].Theory := fun K => (L.lhomWithConstants β).onTheory T ∪
    {ψ | ∃ k ≤ K, ψ = Formula.equivSentence (gt φ k) ∨ ψ = Formula.equivSentence (gt φ.not k)}
  have hS : ∀ K, (S K).IsSatisfiable := by
    intro K
    obtain ⟨M, c, hfin, hlt⟩ := hno K
    have := all_infinite hT hinf M
    let : (constantsOn β).Structure M := constantsOn.structure c
    have hcon : (fun i => (L.con i : M)) = c := rfl
    have hM : (M : Type w) ⊨ S K := by
      refine ((LHom.onTheory_model _ _).2 inferInstance).union ?_
      rw [Theory.model_iff]
      rintro ψ ⟨k, hk, rfl | rfl⟩
      · rw [Formula.realize_equivSentence, hcon, gt_iff]
        exact le_trans (by exact_mod_cast Nat.succ_le_succ hk) (Order.add_one_le_of_lt hlt)
      · rw [Formula.realize_equivSentence, hcon]
        exact gt_of_infinite _ _ _ (by rw [sol_not]; exact hfin.infinite_compl)
    exact Theory.Model.isSatisfiable M
  have hmono : Monotone S := by
    intro K K' hK
    refine union_subset_union_right _ ?_
    rintro ψ ⟨k, hk, h⟩
    exact ⟨k, hk.trans hK, h⟩
  have hU : Theory.IsSatisfiable (⋃ K, S K) :=
    (Theory.isSatisfiable_directed_union_iff hmono.directed_le).2 hS
  have h0 : (L.lhomWithConstants β).onTheory T ⊆ S 0 := subset_union_left
  have h1 : ∀ k, Formula.equivSentence (gt φ k) ∈ S k := fun k => Or.inr ⟨k, le_rfl, Or.inl rfl⟩
  have h2 : ∀ k, Formula.equivSentence (gt φ.not k) ∈ S k := fun k => Or.inr ⟨k, le_rfl, Or.inr rfl⟩
  have hN0 : Infinite hU.some := by
    let := (L.lhomWithConstants β).reduct hU.some
    exact Set.infinite_univ_iff.1
      ((facts φ S h0 h1 h2 hU.some hU.some.is_model).2.1.mono (subset_univ _))
  obtain ⟨N, -⟩ := Theory.exists_model_card_eq ⟨hU.some, hN0⟩ (ℵ₀ : Cardinal.{w}) le_rfl
    (by simp only [lift_aleph0]; exact lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := L[[β]].Symbols)))
  let := (L.lhomWithConstants β).reduct N
  obtain ⟨hT', hinf1, hinf2⟩ := facts φ S h0 h1 h2 N N.is_model
  have := hT'
  rcases hsm.gen (Theory.ModelType.of T N) φ (fun i => (L.con i : N)) with h | h
  · exact hinf1 h
  · exact hinf2 h

/-- The first step read as a criterion: `φ(M, c̄)` is infinite exactly if `∃^{>n} x φ(x, c̄)`. -/
theorem uniform_iff (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) {β : Type} [Finite β] (φ : L.Formula (Option β)) :
    ∃ n : ℕ, ∀ (M : Theory.ModelType.{u, v, w} T) (c : β → M),
      (sol φ c).Infinite ↔ (gt φ n).Realize c := by
  obtain ⟨n, hn⟩ := uniform hT hinf hsm φ
  refine ⟨n, fun M c => ⟨gt_of_infinite φ n c, fun h hfin => ?_⟩⟩
  have := (gt_iff φ n c).1 h
  have h2 := hn M c hfin
  exact absurd (this.trans h2) (by exact_mod_cast Nat.not_succ_le_self n)

end Models

section Closure

variable {M : Type*} [L.Structure M]

/-- logic.types.strongly-minimal.proof, step 2, first half: `A ⊆ acl A`. -/
theorem subset_acl (A : Set M) : A ⊆ acl (L := L) A := by
  intro a ha
  let φ : L.Formula (Option (Fin 1)) := (Term.var none).equal (Term.var (some 0))
  have hs : sol φ (fun _ => a) = {a} := by
    ext x; simp [sol, φ, Formula.realize_equal]
  refine ⟨1, φ, fun _ => a, fun _ => ha, ?_, ?_⟩ <;> rw [hs]
  · exact finite_singleton a
  · rfl

/-- logic.types.strongly-minimal.proof, step 2, second half: if `C ⊆ acl A` then
`acl C ⊆ acl A`. -/
theorem acl_acl {A C : Set M} (hC : C ⊆ acl (L := L) A) : acl (L := L) C ⊆ acl (L := L) A := by
  classical
  rintro b ⟨n, ψ, d, hd, hfin, hb⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (sol ψ d).encard = k :=
    ⟨hfin.toFinset.card, hfin.encard_eq_coe_toFinset_card⟩
  have hw := fun i => hC (hd i)
  choose m φ e he hef hde using hw
  let γ := Σ i : Fin n, Fin (m i)
  let par : γ → M := fun p => e p.1 p.2
  let θ : L.Formula (Option γ ⊕ Fin n) :=
    Formula.iInf (fun i => (φ i).relabel (fun o => o.elim (Sum.inr i) (fun j => Sum.inl (some ⟨i, j⟩))))
      ⊓ ψ.relabel (fun o => o.elim (Sum.inl none) Sum.inr) ⊓ (gt ψ k).not.relabel Sum.inr
  let χ : L.Formula (Option γ) := Formula.iExs (Fin n) θ
  have hχ : ∀ x, x ∈ sol χ par ↔ ∃ y : Fin n → M, (∀ i, y i ∈ sol (φ i) (e i)) ∧
      x ∈ sol ψ y ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (sol ψ y).encard := by
    intro x
    simp only [sol, mem_ofPred_eq, χ, θ, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_iInf, Formula.realize_relabel, Formula.realize_not]
    refine exists_congr fun y => ?_
    have e1 : ∀ i, (Sum.elim (pt par x) y ∘ fun o : Option (Fin (m i)) =>
        o.elim (Sum.inr i) (fun j => Sum.inl (some ⟨i, j⟩))) = pt (e i) (y i) := by
      intro i; funext o; cases o <;> rfl
    have e2 : (Sum.elim (pt par x) y ∘ fun o : Option (Fin n) => o.elim (Sum.inl none) Sum.inr)
        = pt y x := by funext o; cases o <;> rfl
    have e3 : (Sum.elim (pt par x) y ∘ Sum.inr) = y := rfl
    rw [e2, e3, gt_iff]
    simp only [e1]
    exact and_assoc
  refine mem_acl_of χ par (fun p => he p.1 p.2) ?_ ?_
  · let U : (Fin n → M) → Set M := fun y => {x | x ∈ sol ψ y ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (sol ψ y).encard}
    have hU : ∀ y, (U y).Finite := by
      intro y
      by_cases h : ((k + 1 : ℕ) : ℕ∞) ≤ (sol ψ y).encard
      · convert finite_empty (α := M); ext x
        simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun _ => h
      · refine Set.Finite.subset (s := sol ψ y) ?_ (fun x hx => hx.1)
        rw [← encard_ne_top_iff]
        intro htop; rw [htop] at h; exact h le_top
    refine ((Set.Finite.pi (t := fun i => sol (φ i) (e i)) hef).biUnion fun y _ => hU y).subset ?_
    intro x hx
    obtain ⟨y, hy, hx1, hx2⟩ := (hχ x).1 hx
    exact mem_biUnion (x := y) (fun i _ => hy i) ⟨hx1, hx2⟩
  · refine (hχ b).2 ⟨d, hde, hb, ?_⟩
    rw [hk]; exact_mod_cast Nat.not_succ_le_self k

end Closure

section Exchange

variable {T : L.Theory} [Countable L.Symbols]

/-- logic.types.strongly-minimal.proof, step 3: exchange, part (a). -/
theorem exchange (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) (M : Theory.ModelType.{u, v, w} T) {A : Set M} {a b : M}
    (hab : a ∈ acl (L := L) (A ∪ {b})) (ha : a ∉ acl (L := L) A) :
    b ∈ acl (L := L) (A ∪ {a}) := by
  classical
  have hMinf := all_infinite hT hinf M
  obtain ⟨n, φ0, c, hc, hfin, ha0⟩ := hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (sol φ0 c).encard = k :=
    ⟨hfin.toFinset.card, hfin.encard_eq_coe_toFinset_card⟩
  -- `φ(x, y, z̄)`: `none` is `x`, `some none` is `y`, `some (some i)` is `z_i`.
  let β := {i : Fin n // c i ∈ A}
  let z : β → M := fun i => c i
  let r : Option (Fin n) → Option (Option β) := fun o =>
    o.elim none (fun i => if h : c i ∈ A then some (some ⟨i, h⟩) else some none)
  let φ : L.Formula (Option (Option β)) := φ0.relabel r
  have hφ : sol φ (pt z b) = sol φ0 c := by
    ext x
    simp only [sol, mem_ofPred_eq, φ, Formula.realize_relabel]
    apply iff_of_eq; congr 1; funext o
    cases o with
    | none => rfl
    | some i =>
      by_cases h : c i ∈ A
      · simp [r, h, z]
      · have : c i = b := by simpa [h] using hc i
        show pt (pt z b) x (dite _ _ _) = c i
        rw [dite_eq_right_of_eq_false (eq_false h)]; exact this.symm
  -- `ψ(y; x, z̄) = φ(x, y, z̄) ∧ ¬∃^{>k} x' φ(x', y, z̄)`: `none` is `y`, `some none` is `x`.
  let sw : Option (Option β) → Option (Option β) := fun o =>
    o.elim (some none) (fun o' => o'.elim none (fun i => some (some i)))
  let ψ : L.Formula (Option (Option β)) :=
    φ.relabel sw ⊓ (gt φ k).not.relabel (Option.map some)
  have hψ : ∀ x y, y ∈ sol ψ (pt z x) ↔
      x ∈ sol φ (pt z y) ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (sol φ (pt z y)).encard := by
    intro x y
    rw [← gt_iff]
    simp only [sol, ψ, mem_ofPred_eq, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_not]
    apply and_congr <;> [skip; apply not_congr] <;> apply iff_of_eq <;> congr 1 <;> funext o
    · rcases o with _ | _ | i <;> rfl
    · rcases o with _ | i <;> rfl
  have hb : b ∈ sol ψ (pt z a) := by
    rw [hψ, hφ, hk]
    exact ⟨ha0, by exact_mod_cast Nat.not_succ_le_self k⟩
  have hpar : ∀ o, pt z a o ∈ A ∪ {a} := by
    rintro (_ | i)
    · exact Or.inr rfl
    · exact Or.inl i.2
  by_contra hbn
  have hψinf : (sol ψ (pt z a)).Infinite := fun hf => hbn (mem_acl_of ψ _ hpar hf hb)
  obtain ⟨N, hN⟩ := uniform_iff hT hinf hsm ψ
  -- `θ(x, z̄) = ∃^{>N} y ψ(y; x, z̄)`.
  let θ : L.Formula (Option β) := gt ψ N
  have hθ : ∀ x, x ∈ sol θ z ↔ (sol ψ (pt z x)).Infinite := by
    intro x; rw [hN M]; rfl
  have hθinf : (sol θ z).Infinite := fun hf =>
    ha (mem_acl_of θ z (fun i => i.2) hf ((hθ a).2 hψinf))
  obtain ⟨f, hf, hfθ⟩ := (inj_iff_encard (sol θ z) k).2
    (by rw [encard_eq_top_iff.2 hθinf]; exact le_top)
  have hco : ∀ i, (sol ψ (pt z (f i)))ᶜ.Finite := fun i =>
    (hsm.gen M ψ (pt z (f i))).resolve_left ((hθ (f i)).1 (hfθ i))
  obtain ⟨b', hb'⟩ := (finite_iUnion hco).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_iUnion, not_exists, not_not] at hb'
  have h1 : ∀ i, f i ∈ sol φ (pt z b') := fun i => ((hψ (f i) b').1 (hb' i)).1
  have h2 := ((hψ (f 0) b').1 (hb' 0)).2
  exact h2 ((inj_iff_encard _ k).1 ⟨f, hf, h1⟩)

/-- logic.types.strongly-minimal.proof, step 4: a maximal independent set (Zorn) has closure `M`. -/
theorem exists_basis (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) (M : Theory.ModelType.{u, v, w} T) :
    ∃ B : Set M, Indep (L := L) B ∧ acl (L := L) B = Set.univ := by
  classical
  obtain ⟨B, hB⟩ := zorn_subset {B : Set M | Indep (L := L) B} (by
    intro C hCS hC
    refine ⟨⋃₀ C, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    rintro x hx ⟨n, φ, c, hc, hf, hxs⟩
    have hne : C.Nonempty := let ⟨t, ht, _⟩ := hx; ⟨t, ht⟩
    obtain ⟨t, htC, hst⟩ := hC.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      ((finite_range c).insert x) (by
        rintro y (rfl | ⟨i, rfl⟩)
        · exact hx
        · exact (hc i).1)
    refine hCS htC x (hst (mem_insert x _)) ⟨n, φ, c, fun i => ⟨hst (Or.inr ⟨i, rfl⟩), (hc i).2⟩,
      hf, hxs⟩)
  refine ⟨B, hB.prop, eq_univ_of_forall fun b => ?_⟩
  by_contra hb
  have hbB : b ∉ B := fun h => hb (subset_acl B h)
  have hind : Indep (L := L) (insert b B) := by
    intro x hx
    rcases hx with rfl | hx
    · refine fun h => hb (acl_mono (fun y hy => ?_) h)
      rcases hy with ⟨rfl | hy, hne⟩
      · exact absurd rfl hne
      · exact hy
    · intro h
      have h' : x ∈ acl (L := L) ((B \ {x}) ∪ {b}) := acl_mono (fun y hy => by
        rcases hy with ⟨rfl | hy, hne⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨hy, hne⟩) h
      have := exchange hT hinf hsm M h' (hB.prop x hx)
      exact hb (acl_mono (fun y hy => by
        rcases hy with ⟨hy, -⟩ | rfl
        · exact hy
        · exact hx) this)
  exact hbB (hB.2 hind (subset_insert b B) (mem_insert b B))

end Exchange

section Size

lemma sol_congr {M : Type*} [L.Structure M] {B : Set M} {k k' : ℕ}
    {φ : L.Formula (Option (Fin k))} {φ' : L.Formula (Option (Fin k'))}
    {c : Fin k → B} {c' : Fin k' → B}
    (h1 : (⟨k, φ⟩ : Σ n, L.Formula (Option (Fin n))) = ⟨k', φ'⟩)
    (h2 : (⟨k, c⟩ : Σ n, Fin n → B) = ⟨k', c'⟩) :
    sol φ (fun i => (c i : M)) = sol φ' (fun i => (c' i : M)) := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h1
  cases eq_of_heq h
  obtain ⟨-, h'⟩ := Sigma.mk.inj_iff.1 h2
  cases eq_of_heq h'
  rfl

/-- logic.types.strongly-minimal.proof, step 5: in an uncountable model, a set whose closure is
everything has the size of the model (countable language). -/
theorem basis_card [Countable L.Symbols] {M : Type w} [L.Structure M] (hM : ℵ₀ < #M)
    (B : Set M) (hB : acl (L := L) B = Set.univ) : #B = #M := by
  classical
  have hall : ∀ a : M, a ∈ acl (L := L) B := fun a => hB ▸ mem_univ a
  choose k φ c hc hf ha using hall
  let cB : (a : M) → Fin (k a) → B := fun a i => ⟨c a i, hc a i⟩
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Σ n, L.Formula (Option (Fin n)))
  let G : Set M → M → ℕ := fun S =>
    if h : S.Countable then Classical.choose (countable_iff_exists_injOn.1 h) else fun _ => 0
  have hG : ∀ S : Set M, S.Finite → InjOn (G S) S := by
    intro S hS
    simp only [G, hS.countable, ↓reduceDIte]
    exact Classical.choose_spec (countable_iff_exists_injOn.1 hS.countable)
  let F : M → ULift.{w} ℕ × List B × ULift.{w} ℕ := fun a =>
    (⟨enc ⟨k a, φ a⟩⟩, List.ofFn (cB a), ⟨G (sol (φ a) (c a)) a⟩)
  have hF : Function.Injective F := by
    intro a a' h
    simp only [F, Prod.mk.injEq, ULift.up.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hS : sol (φ a) (c a) = sol (φ a') (c a') :=
      sol_congr (c := cB a) (c' := cB a') (henc h1) (List.ofFn_inj'.1 h2)
    rw [← hS] at h3
    exact hG _ (hf a) (ha a) (hS ▸ ha a') h3
  have h1 : #M ≤ ℵ₀ * (#(List B) * ℵ₀) := by
    have := mk_le_of_injective hF
    simpa [mk_prod, mk_uLift] using this
  set μ := max ℵ₀ #B
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  have h2 : #M ≤ μ := by
    refine h1.trans ?_
    calc ℵ₀ * (#(List B) * ℵ₀) ≤ μ * (μ * μ) :=
          mul_le_mul' hμ (mul_le_mul' (mk_list_le_max B) hμ)
      _ = μ := by rw [mul_eq_self hμ, mul_eq_self hμ]
  have h3 : μ = #B := by
    rcases le_total ℵ₀ #B with h | h
    · exact max_eq_right h
    · exact absurd (h2.trans (max_eq_left h).le) (not_le.2 hM)
  exact le_antisymm (mk_set_le B) (h3 ▸ h2)

end Size

section Maps

variable {M N : Type*} [L.Structure M] [L.Structure N]

/-- A relation `R ⊆ M × N` keeps all formulas: for pairs `(a_i, b_i) ∈ R`,
`M ⊨ φ(ā) ↔ N ⊨ φ(b̄)`. A map `g : C → N` keeps all formulas with parameters exactly when its
graph does. -/
def Elem (R : Set (M × N)) : Prop :=
  ∀ (k : ℕ) (φ : L.Formula (Fin k)) (p : Fin k → M × N), (∀ i, p i ∈ R) →
    (φ.Realize (fun i => (p i).1) ↔ φ.Realize (fun i => (p i).2))

lemma Elem.gen {R : Set (M × N)} (h : Elem (L := L) R) {β : Type} [Finite β] (φ : L.Formula β)
    (p : β → M × N) (hp : ∀ i, p i ∈ R) :
    φ.Realize (fun i => (p i).1) ↔ φ.Realize (fun i => (p i).2) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have := h n (φ.relabel e) (p ∘ e.symm) (fun i => hp _)
  simp only [Formula.realize_relabel] at this
  convert this using 2 <;> (funext i; simp)

lemma enc_eq (e : ℕ∞) (m : ℕ) : e = m ↔ (m : ℕ∞) ≤ e ∧ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ e := by
  induction e using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

/-- A relation keeping all formulas keeps the statement "`φ(x, c̄)` has exactly `m` solutions". -/
lemma Elem.encard {R : Set (M × N)} (h : Elem (L := L) R) {β : Type} [Finite β]
    (φ : L.Formula (Option β)) (q : β → M × N) (hq : ∀ i, q i ∈ R) (m : ℕ) :
    (sol φ (fun i => (q i).1)).encard = m ↔ (sol φ (fun i => (q i).2)).encard = m := by
  rw [enc_eq, enc_eq, ← gt_iff, ← gt_iff, h.gen _ q hq]
  cases m with
  | zero => simp
  | succ j => rw [← gt_iff, ← gt_iff, h.gen _ q hq]

lemma realize_split {X : Type*} [L.Structure X] {k : ℕ} (φ : L.Formula (Fin (k + 1)))
    (v : Fin (k + 1) → X) :
    φ.Realize v ↔ v (Fin.last k) ∈
      sol (φ.relabel (Fin.snoc (α := fun _ => Option (Fin k)) (fun i => some i) none))
        (fun i => v i.castSucc) := by
  simp only [sol, mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq; congr 1; funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

end Maps

section Bases

variable {T : L.Theory}

/-- An element outside `acl C` lies in a set `φ(M, c̄)` with parameters from `C` exactly when the
set is infinite. -/
lemma mem_iff_infinite (hsm : StrMin.{u, v, w} T) (M : Theory.ModelType.{u, v, w} T) {C : Set M}
    {a : M} (ha : a ∉ acl (L := L) C) {β : Type} [Finite β] (φ : L.Formula (Option β))
    (c : β → M) (hc : ∀ i, c i ∈ C) : a ∈ sol φ c ↔ (sol φ c).Infinite := by
  constructor
  · exact fun h hf => ha (mem_acl_of φ c hc hf h)
  · intro hinf
    by_contra hn
    have hco := (hsm.gen M φ c).resolve_left hinf
    rw [← sol_not] at hco
    exact ha (mem_acl_of φ.not c hc hco (by rw [sol_not]; exact hn))

variable [Countable L.Symbols]

/-- logic.types.strongly-minimal.proof, step 6: a bijection of independent sets keeps all
formulas, by induction on the length of the tuple. -/
theorem basis_elem (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) (M N : Theory.ModelType.{u, v, w} T) {B : Set M} {B' : Set N}
    (hB : Indep (L := L) B) (hB' : Indep (L := L) B') (f : B ≃ B') :
    ∀ (k : ℕ) (φ : L.Formula (Fin k)) (b : Fin k → B),
      φ.Realize (fun i => (b i : M)) ↔ φ.Realize (fun i => (f (b i) : N)) := by
  intro k
  induction k with
  | zero =>
    intro φ b
    have hM : φ.Realize (fun i => (b i : M)) ↔ M ⊨ φ.relabel (Fin.elim0 : Fin 0 → Empty) := by
      rw [Sentence.Realize, Formula.realize_relabel]
      apply iff_of_eq; congr 1; funext i; exact i.elim0
    have hN : φ.Realize (fun i => (f (b i) : N)) ↔ N ⊨ φ.relabel (Fin.elim0 : Fin 0 → Empty) := by
      rw [Sentence.Realize, Formula.realize_relabel]
      apply iff_of_eq; congr 1; funext i; exact i.elim0
    rw [hM, hN, hT.realize_sentence_iff _ M, hT.realize_sentence_iff _ N]
  | succ k ih =>
    intro φ b
    by_cases hrep : ∃ j : Fin k, b j.castSucc = b (Fin.last k)
    · obtain ⟨j, hj⟩ := hrep
      let ψ : L.Formula (Fin k) := φ.relabel (Fin.snoc (α := fun _ => Fin k) (fun i => i) j)
      have hM : φ.Realize (fun i => (b i : M)) ↔ ψ.Realize (fun i => (b i.castSucc : M)) := by
        rw [Formula.realize_relabel]
        apply iff_of_eq; congr 1; funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hj]
      have hN : φ.Realize (fun i => (f (b i) : N)) ↔
          ψ.Realize (fun i => (f (b i.castSucc) : N)) := by
        rw [Formula.realize_relabel]
        apply iff_of_eq; congr 1; funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hj]
      rw [hM, hN]
      exact ih ψ (fun i => b i.castSucc)
    · push Not at hrep
      rw [realize_split, realize_split]
      set φ' := φ.relabel (Fin.snoc (α := fun _ => Option (Fin k)) (fun i => some i) none)
      obtain ⟨n, hn⟩ := uniform_iff hT hinf hsm φ'
      have haM : ((b (Fin.last k)) : M) ∉ acl (L := L) (B \ {(b (Fin.last k) : M)}) :=
        hB _ (b (Fin.last k)).2
      have haN : ((f (b (Fin.last k))) : N) ∉ acl (L := L) (B' \ {(f (b (Fin.last k)) : N)}) :=
        hB' _ (f (b (Fin.last k))).2
      rw [mem_iff_infinite hsm M haM φ' _ (fun i => ⟨(b i.castSucc).2, fun h =>
            hrep i (Subtype.ext h)⟩),
        mem_iff_infinite hsm N haN φ' _ (fun i => ⟨(f (b i.castSucc)).2, fun h =>
            hrep i (f.injective (Subtype.ext h))⟩),
        hn M, hn N]
      exact ih (gt φ' n) (fun i => b i.castSucc)

end Bases

section Extend

variable {M N : Type*} [L.Structure M] [L.Structure N]

/-- logic.types.strongly-minimal.proof, step 7: a relation keeping all formulas extends to an
element `c` of the closure of its domain, by sending `c` to a solution of a formula over the domain
with the least number of solutions. -/
theorem extend {R : Set (M × N)} (hR : Elem (L := L) R) {c : M}
    (hc : c ∈ acl (L := L) (Prod.fst '' R)) : ∃ d : N, Elem (L := L) (insert (c, d) R) := by
  classical
  let P : ℕ → Prop := fun m => ∃ (γ : Type) (_ : Finite γ) (φ : L.Formula (Option γ))
    (q : γ → M × N), (∀ i, q i ∈ R) ∧ c ∈ sol φ (fun i => (q i).1) ∧
      (sol φ (fun i => (q i).1)).encard = m
  have hP : ∃ m, P m := by
    obtain ⟨n, φ, c', hc', hf, hcm⟩ := hc
    choose q hq hq1 using hc'
    have hqc : (fun i => (q i).1) = c' := funext hq1
    exact ⟨hf.toFinset.card, Fin n, inferInstance, φ, q, hq, hqc ▸ hcm,
      hqc ▸ hf.encard_eq_coe_toFinset_card⟩
  obtain ⟨γ, hγ, φ, q, hq, hcφ, hk⟩ := Nat.find_spec hP
  have := hγ
  set k := Nat.find hP
  -- In `N` the formula `φ(x, g c̄)` also has exactly `k` solutions; choose one.
  have hkN := (hR.encard φ q hq k).1 hk
  have hne : (sol φ (fun i => (q i).2)).Nonempty := by
    rw [← encard_ne_zero, hkN]
    have : (sol φ (fun i => (q i).1)).Nonempty := ⟨c, hcφ⟩
    rw [← encard_ne_zero, hk] at this
    exact this
  obtain ⟨d, hd⟩ := hne
  -- Every formula true of `c` over the domain is true of `d`.
  have key : ∀ (δ : Type) [Finite δ] (ψ : L.Formula (Option δ)) (r : δ → M × N),
      (∀ i, r i ∈ R) → c ∈ sol ψ (fun i => (r i).1) → d ∈ sol ψ (fun i => (r i).2) := by
    intro δ _ ψ r hr hcψ
    let p : γ ⊕ δ → M × N := Sum.elim q r
    have hp : ∀ i, p i ∈ R := by rintro (i | i); exacts [hq i, hr i]
    let χ : L.Formula (Option (γ ⊕ δ)) :=
      φ.relabel (Option.map Sum.inl) ⊓ ψ.relabel (Option.map Sum.inr)
    have hχ : ∀ (X : Type _) [L.Structure X] (v : γ ⊕ δ → X),
        sol χ v = sol φ (v ∘ Sum.inl) ∩ sol ψ (v ∘ Sum.inr) := by
      intro X _ v
      ext x
      simp only [χ, sol, mem_ofPred_eq, mem_inter_iff, Formula.realize_inf, Formula.realize_relabel]
      apply and_congr <;> apply iff_of_eq <;> congr 1 <;> funext o <;> cases o <;> rfl
    have hsub : sol χ (fun i => (p i).1) ⊆ sol φ (fun i => (q i).1) := by
      rw [hχ]; exact inter_subset_left
    have hfin : (sol φ (fun i => (q i).1)).Finite := finite_of_encard_eq_coe hk
    have hχfin := hfin.subset hsub
    have hmin : k ≤ hχfin.toFinset.card :=
      Nat.find_min' hP ⟨γ ⊕ δ, inferInstance, χ, p, hp,
        by rw [hχ]; exact ⟨hcφ, hcψ⟩, hχfin.encard_eq_coe_toFinset_card⟩
    have heq : sol χ (fun i => (p i).1) = sol φ (fun i => (q i).1) :=
      hχfin.eq_of_subset_of_encard_le hsub (by
        rw [hk, hχfin.encard_eq_coe_toFinset_card]; exact_mod_cast hmin)
    -- `M ⊨ ∀ x (φ(x, c̄) → ψ(x, c̄'))`, and so does `N`.
    let θ : L.Formula (γ ⊕ δ) :=
      allX ((φ.relabel (Option.map Sum.inl)).imp (ψ.relabel (Option.map Sum.inr)))
    have hθ : ∀ (v : γ ⊕ δ → M),
        θ.Realize v ↔ sol φ (v ∘ Sum.inl) ⊆ sol ψ (v ∘ Sum.inr) := by
      intro v
      simp only [θ, realize_allX, Formula.realize_imp, Formula.realize_relabel]
      refine forall_congr' fun x => ?_
      apply imp_congr <;> apply iff_of_eq <;> congr 1 <;> funext o <;> cases o <;> rfl
    have hθ' : ∀ (v : γ ⊕ δ → N),
        θ.Realize v ↔ sol φ (v ∘ Sum.inl) ⊆ sol ψ (v ∘ Sum.inr) := by
      intro v
      simp only [θ, realize_allX, Formula.realize_imp, Formula.realize_relabel]
      refine forall_congr' fun x => ?_
      apply imp_congr <;> apply iff_of_eq <;> congr 1 <;> funext o <;> cases o <;> rfl
    have hθM : θ.Realize (fun i => (p i).1) := by
      rw [hθ]
      intro x hx
      have : x ∈ sol χ (fun i => (p i).1) := heq ▸ hx
      rw [hχ] at this
      exact this.2
    have hθN := (hR.gen θ p hp).1 hθM
    rw [hθ'] at hθN
    exact hθN hd
  refine ⟨d, fun j ψ0 p hp => ?_⟩
  let δ := {i : Fin j // p i ∈ R}
  let r : δ → M × N := fun i => p i
  let g : Fin j → Option δ := fun i => if h : p i ∈ R then some ⟨i, h⟩ else none
  let ψ : L.Formula (Option δ) := ψ0.relabel g
  have hpcd : ∀ i, p i ∉ R → p i = (c, d) := fun i h => (hp i).resolve_right h
  have hM : ψ0.Realize (fun i => (p i).1) ↔ c ∈ sol ψ (fun i => (r i).1) := by
    simp only [sol, mem_ofPred_eq, ψ, Formula.realize_relabel]
    apply iff_of_eq; congr 1; funext i
    by_cases h : p i ∈ R
    · simp [g, h, r]
    · show _ = pt _ _ (dite _ _ _)
      rw [dite_eq_right_of_eq_false (eq_false h), hpcd i h]; rfl
  have hN : ψ0.Realize (fun i => (p i).2) ↔ d ∈ sol ψ (fun i => (r i).2) := by
    simp only [sol, mem_ofPred_eq, ψ, Formula.realize_relabel]
    apply iff_of_eq; congr 1; funext i
    by_cases h : p i ∈ R
    · simp [g, h, r]
    · show _ = pt _ _ (dite _ _ _)
      rw [dite_eq_right_of_eq_false (eq_false h), hpcd i h]; rfl
  have hr : ∀ i, r i ∈ R := fun i => i.2
  rw [hM, hN]
  constructor
  · exact key δ ψ r hr
  · intro hdψ
    by_contra hcψ
    have := key δ ψ.not r hr (by rw [sol_not]; exact hcψ)
    rw [sol_not] at this
    exact this hdψ

end Extend

section Categoricity

variable {T : L.Theory} [Countable L.Symbols]

/-- logic.types.strongly-minimal.proof, step 8, part (c): two models of the same uncountable size
are isomorphic. A bijection of bases keeps all formulas (step 6); a maximal extension keeping all
formulas (Zorn) has closed domain (step 7), so it is defined everywhere, and its image is closed. -/
theorem categorical (hT : T.IsComplete) (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M)
    (hsm : StrMin.{u, v, w} T) (κ : Cardinal.{w}) (hκ : ℵ₀ < κ) : κ.Categorical T := by
  classical
  intro M N hM hN
  obtain ⟨B, hBi, hBc⟩ := exists_basis hT hinf hsm M
  obtain ⟨B', hB'i, hB'c⟩ := exists_basis hT hinf hsm N
  have hcard : #B = #B' := by
    rw [basis_card (hM ▸ hκ) B hBc, basis_card (hN ▸ hκ) B' hB'c, hM, hN]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  let R0 : Set (M × N) := range (fun b : B => ((b : M), (e b : N)))
  have hR0 : Elem (L := L) R0 := by
    intro k φ p hp
    choose b hb using hp
    have := basis_elem hT hinf hsm M N hBi hB'i e k φ b
    convert this using 2 <;> (funext i; rw [← hb i])
  obtain ⟨R, hR0R, hRmax⟩ := zorn_subset_nonempty {R : Set (M × N) | Elem (L := L) R} (by
    intro C hCS hC hCne
    refine ⟨⋃₀ C, fun k φ p hp => ?_, fun s hs => subset_sUnion_of_mem hs⟩
    obtain ⟨t, htC, hpt⟩ := hC.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hCne
      (finite_range p) (range_subset_iff.2 hp)
    exact hCS htC k φ p (fun i => hpt ⟨i, rfl⟩)) R0 hR0
  have hR : Elem (L := L) R := hRmax.prop
  -- The domain is closed, so it is all of `M`.
  have hdom : ∀ x : M, ∃ y : N, (x, y) ∈ R := by
    have hcl : acl (L := L) (Prod.fst '' R) ⊆ Prod.fst '' R := by
      intro c hc
      obtain ⟨d, hd⟩ := extend hR hc
      exact ⟨(c, d), hRmax.2 hd (subset_insert _ R) (mem_insert _ R), rfl⟩
    have hBR : B ⊆ Prod.fst '' R := fun b hb => ⟨_, hR0R ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    intro x
    have : x ∈ acl (L := L) B := hBc ▸ mem_univ x
    obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hcl (acl_mono hBR this)
    exact ⟨y, hxy⟩
  choose g hg using hdom
  have hfun : ∀ x x' y y', (x, y) ∈ R → (x', y') ∈ R → (x = x' ↔ y = y') := by
    intro x x' y y' h h'
    have := hR 2 ((Term.var 0).equal (Term.var 1)) ![(x, y), (x', y')]
      (Fin.forall_fin_two.2 ⟨h, h'⟩)
    simpa [Formula.realize_equal] using this
  have hginj : Function.Injective g := fun x x' h =>
    (hfun x x' (g x) (g x') (hg x) (hg x')).2 h
  -- The image is closed, so it is all of `N`.
  have himg : ∀ y : N, ∃ x, g x = y := by
    have hcl : acl (L := L) (range g) ⊆ range g := by
      rintro d ⟨n, φ, c', hc', hf, hd⟩
      choose x hx using hc'
      let q : Fin n → M × N := fun i => (x i, g (x i))
      have hq : ∀ i, q i ∈ R := fun i => hg _
      have hqc : (fun i => (q i).2) = c' := funext hx
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (sol φ c').encard = m :=
        ⟨hf.toFinset.card, hf.encard_eq_coe_toFinset_card⟩
      have hmM := (hR.encard φ q hq m).2 (hqc ▸ hm)
      have hsub : g '' sol φ (fun i => (q i).1) ⊆ sol φ c' := by
        rintro _ ⟨y, hy, rfl⟩
        let p : Option (Fin n) → M × N := fun o => o.elim (y, g y) q
        have v1 : (fun o => (p o).1) = pt (fun i => (q i).1) y := by funext o; cases o <;> rfl
        have v2 : (fun o => (p o).2) = pt (fun i => (q i).2) (g y) := by
          funext o; cases o <;> rfl
        have := hR.gen φ p (by rintro (_ | i); exacts [hg y, hq i])
        rw [v1, v2] at this
        rw [← hqc]
        exact this.1 hy
      have heq : g '' sol φ (fun i => (q i).1) = sol φ c' :=
        (finite_of_encard_eq_coe (hmM ▸ (hginj.encard_image _))).eq_of_subset_of_encard_le hsub
          (by rw [hginj.encard_image, hmM, hm])
      obtain ⟨y, -, rfl⟩ := heq ▸ hd
      exact ⟨y, rfl⟩
    have hB'R : B' ⊆ range g := by
      intro b' hb'
      let b := e.symm ⟨b', hb'⟩
      have h1 : ((b : M), (e b : N)) ∈ R := hR0R ⟨b, rfl⟩
      refine ⟨b, ((hfun _ _ _ _ (hg b) h1).1 rfl).trans ?_⟩
      simp [b]
    intro y
    have : y ∈ acl (L := L) B' := hB'c ▸ mem_univ y
    exact hcl (acl_mono hB'R this)
  let E : M ↪ₑ[L] N := ⟨g, fun n φ x => (hR n φ (fun i => (x i, g (x i))) (fun i => hg _)).symm⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g ⟨hginj, himg⟩
           map_fun' := fun f x => E.map_fun f x
           map_rel' := fun r x => E.map_rel r x }⟩

end Categoricity

/-- **logic.types.strongly-minimal.proof.** Let `L` be a countable language and `T` a complete
`L`-theory with an infinite model, strongly minimal (every `φ(M, b̄)` in every model is finite or
cofinite). Then
(a) exchange holds for `acl` in every model,
(b) every model has an independent `B` with `acl B = M`, and in an uncountable model every such
`B` has `|B| = |M|`,
(c) `T` is `κ`-categorical for every uncountable `κ`.
Models are taken in one universe `w`. -/
theorem stronglyMinimal [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∃ M : Theory.ModelType.{u, v, w} T, Infinite M) (hsm : StrMin.{u, v, w} T) :
    (∀ (M : Theory.ModelType.{u, v, w} T) (A : Set M) (a b : M),
        a ∈ acl (L := L) (A ∪ {b}) → a ∉ acl (L := L) A → b ∈ acl (L := L) (A ∪ {a})) ∧
    (∀ M : Theory.ModelType.{u, v, w} T,
        (∃ B : Set M, Indep (L := L) B ∧ acl (L := L) B = Set.univ) ∧
        (ℵ₀ < #M → ∀ B : Set M, Indep (L := L) B → acl (L := L) B = Set.univ → #B = #M)) ∧
    (∀ κ : Cardinal.{w}, ℵ₀ < κ → κ.Categorical T) :=
  ⟨fun M _ _ _ hab ha => exchange hT hinf hsm M hab ha,
    fun M => ⟨exists_basis hT hinf hsm M, fun hM B _ hB => basis_card hM B hB⟩,
    fun κ hκ => categorical hT hinf hsm κ hκ⟩

end Arche.Lessons.LogicTwo.StronglyMinimal
