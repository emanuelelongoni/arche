import Arche.Lessons.First.W1Sentences.Symmetry

namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Diagram
open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

universe u v w
variable {L : Language.{u,v}} {M : Type w} (S : Str L M)

def Says (V : Set ℕ) (P : (ℕ → M) → Prop) : Prop :=
  ∃ φ : Formula L, φ.free ⊆ V ∧ ∀ a, φ.Holds S a ↔ P a

variable {S} {V : Set ℕ} {P Q : (ℕ → M) → Prop}

lemma Says.congr (p : Says S V P) (h : ∀ a, P a ↔ Q a) : Says S V Q := by
  obtain ⟨φ,hφ,e⟩ := p
  exact ⟨φ,hφ, fun a => (e a).trans (h a)⟩

lemma Says.neg (p : Says S V P) : Says S V (fun a => ¬ P a) := by
  obtain ⟨φ,hφ,e⟩ := p
  exact ⟨φ.not, Set.union_subset hφ (Set.empty_subset _), fun a => not_congr (e a)⟩

lemma Says.both (p : Says S V P) (q : Says S V Q) : Says S V (fun a => P a ∧ Q a) := by
  obtain ⟨φ,hφ,e⟩ := p
  obtain ⟨ψ,hψ,d⟩ := q
  exact ⟨φ.and ψ, Set.union_subset hφ hψ, fun a => and_congr (e a) (d a)⟩

lemma every {ι : Type*} [Finite ι] {R : ι → (ℕ → M) → Prop}
    (h : ∀ i, Says S V (R i)) : Says S V (fun a => ∀ i, R i a) := by
  classical
  have aux (s : Finset ι) : Says S V (fun a => ∀ i ∈ s, R i a) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.not .bot, by simp [Formula.not, Formula.free], by simp [Formula.not, Formula.Holds]⟩
    | @insert i s hi ih => exact ((h i).both ih).congr fun a => by simp
  let := Fintype.ofFinite ι
  exact (aux Finset.univ).congr fun a => by simp

lemma hide (s : Finset ℕ) (h : Says S V P) :
    Says S (V \ (s : Set ℕ)) (fun a => ∃ b, (∀ i ∉ s, b i = a i) ∧ P b) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.sdiff_empty]
    refine h.congr fun a => ⟨fun ha => ⟨a, fun _ _ => rfl, ha⟩, ?_⟩
    rintro ⟨b,hb,hp⟩
    rwa [← show b = a from funext fun i => hb i (by simp)]
  | @insert i s hi ih =>
    obtain ⟨φ,hs,e⟩ := ih
    refine ⟨.ex i φ, ?_, fun a => ?_⟩
    · intro j hj
      obtain ⟨hj,hn⟩ := hj
      exact ⟨(hs hj).1, by simp [show j ≠ i from hn, show j ∉ s from (hs hj).2]⟩
    · simp only [Formula.Holds, e]
      constructor
      · rintro ⟨x,b,hb,hp⟩
        refine ⟨b, fun j hj => ?_, hp⟩
        simp only [Finset.mem_insert, not_or] at hj
        rw [hb j hj.2, update_of_ne hj.1]
      · rintro ⟨b,hb,hp⟩
        refine ⟨b i,b, fun j hj => ?_,hp⟩
        by_cases he : j = i
        · simp [he]
        rw [update_of_ne he, hb j (by simp [he,hj])]

variable [Finite M] (S)

/-- For each incorrect table, exhibit one violated atomic test. -/
lemma diagram (e : M → ℕ) (he : ∀ x, e x ∈ V) :
    Says S V (fun a => IsIso S S (a ∘ e)) := by
  classical
  let Bad := {f : M → M // ¬ IsIso S S f}
  have test (b : Bad) : ∃ T : (M → M) → Prop,
      Says S V (fun a => T (a ∘ e)) ∧ (∀ f, IsIso S S f → T f) ∧ ¬ T b.val := by
    by_contra! h
    apply b.property
    constructor
    · apply Finite.injective_iff_bijective.mp
      intro x y heq
      by_contra hn
      have neg : Says S V (fun a => a (e x) ≠ a (e y)) :=
        Says.neg ⟨.eq (.var (e x)) (.var (e y)), Set.union_subset
          (Set.singleton_subset_iff.mpr (he x)) (Set.singleton_subset_iff.mpr (he y)), fun _ => Iff.rfl⟩
      exact h (fun f => f x ≠ f y) neg (fun f hf => hf.bij.1.ne hn) heq
    · intro k F t
      apply h (fun f => f (S.fn F t) = S.fn F (f ∘ t)) _ (fun f hf => hf.map_fn F t)
      refine ⟨.eq (.var (e (S.fn F t))) (.app F (fun i => .var (e (t i)))), ?_, fun _ => Iff.rfl⟩
      exact Set.union_subset (Set.singleton_subset_iff.mpr (he _)) (by
        rintro _ ⟨i,rfl⟩
        exact he _)
    · intro k R t
      apply h (fun f => t ∈ S.rel R ↔ f ∘ t ∈ S.rel R) _ (fun f hf => hf.map_rel R t)
      have p : Says S V (fun a => (a ∘ e) ∘ t ∈ S.rel R) := by
        refine ⟨.rel R (fun i => .var (e (t i))), ?_, fun _ => Iff.rfl⟩
        rintro _ ⟨i,rfl⟩
        exact he _
      by_cases ht : t ∈ S.rel R
      · exact p.congr fun _ => by simp [ht]
      · exact p.neg.congr fun _ => by simp [ht]
  choose T hT yes no using test
  refine (every (R := fun b a => T b (a ∘ e)) hT).congr fun a => ⟨fun hall => ?_, fun h b => yes b _ h⟩
  by_contra hn
  exact no ⟨_,hn⟩ (hall ⟨_,hn⟩)

omit [Finite M] in
lemma identityIso : IsIso S S id :=
  ⟨bijective_id, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- Name all elements by distinct positive variables. Quantifying those variables leaves
only variable zero, tested for membership in the image of D under the named symmetry. -/
theorem certificate (D : Set M) :
    DefinableSet S D ↔ ∀ f, IsIso S S f → ∀ x, x ∈ D ↔ f x ∈ D := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h =>
    refine ⟨fun _ _ _ x => isEmptyElim x, fun _ => ?_⟩
    exact ⟨.bot, fun _ => 0, injective_of_subsingleton _, Set.empty_subset _,
      fun m => isEmptyElim (m 0)⟩
  | inr h =>
    refine ⟨fun hd _ hf => invariant_set hd hf, fun inv => ?_⟩
    let := Fintype.ofFinite M
    let e := fun x : M => ((Fintype.equivFin M x).val + 1)
    have inj : Injective e := fun _ _ h => (Fintype.equivFin M).injective
      (Fin.ext (Nat.succ.inj h))
    let s := Finset.univ.image e
    have hs (x : M) : e x ∈ s := Finset.mem_image_of_mem e (Finset.mem_univ _)
    have hz : 0 ∉ s := by simp [s,e]
    let V : Set ℕ := insert 0 (s : Set ℕ)
    have he (x : M) : e x ∈ V := Or.inr (hs x)
    have eq (x : D) : Says S V (fun a => a (e x) = a 0) :=
      ⟨.eq (.var (e x)) (.var 0), Set.union_subset (Set.singleton_subset_iff.mpr (he _))
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)), fun _ => Iff.rfl⟩
    have mem : Says S V (fun a => ∃ x : D, a (e x) = a 0) :=
      (every (R := fun x : D => fun a => a (e x) ≠ a 0) (fun x => (eq x).neg)).neg.congr
        fun a => by simp
    obtain ⟨φ,hφ,hp⟩ := hide s ((diagram S e he).both mem)
    refine (definableSet_iff S D).mpr ⟨φ,0,?_,fun a => ((hp a).trans ?_).symm⟩
    · intro i hi
      exact (hφ hi).1.resolve_right (hφ hi).2
    constructor
    · rintro ⟨b,hb,hiso,x,hx⟩
      rw [← hb 0 hz, ← hx]
      exact (inv _ hiso x).mp x.property
    · intro ha
      let b := extend e id a
      have be : b ∘ e = id := funext fun x => inj.extend_apply id a x
      refine ⟨b, ?_, by rw [be]; exact identityIso S, ⟨a 0,ha⟩, ?_⟩
      · intro i hi
        have hn : ¬ ∃ x, e x = i := by rintro ⟨x,rfl⟩; exact hi (hs x)
        simp [b,hn]
      · have hb : b 0 = a 0 := by simp [b,e]
        exact (congrFun be (a 0)).trans hb.symm

end Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Diagram
