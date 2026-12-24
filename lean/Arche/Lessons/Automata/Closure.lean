import Mathlib

namespace Arche.Lessons.Automata.Closure

open scoped Computability
open Language
variable {A P Q : Type} (D : DFA A P) (E : DFA A Q)

lemma complement {L : Language A} (h : L.IsRegular) : Lᶜ.IsRegular := by
  obtain ⟨S,i,M,rfl⟩ := h
  exact ⟨S,i,Mᶜ,rfl⟩

lemma intersection {K L : Language A} (h : K.IsRegular) (g : L.IsRegular) :
    (K ⊓ L).IsRegular := by
  obtain ⟨S,i,M,rfl⟩ := h
  obtain ⟨T,j,N,rfl⟩ := g
  have pair (w : List A) : (M.inter N).eval w = (M.eval w,N.eval w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih => rw [DFA.eval_append_singleton,ih,DFA.eval_append_singleton,DFA.eval_append_singleton]; rfl
  refine ⟨_,inferInstance,M.inter N,Language.ext fun w => ?_⟩
  rw [DFA.mem_accepts,pair]
  rfl

lemma unionReg {K L : Language A} (h : K.IsRegular) (g : L.IsRegular) :
    (K + L).IsRegular := by
  have e : K + L = (Kᶜ ⊓ Lᶜ)ᶜ := by
    apply Language.ext
    intro w
    change (_ ∨ _) ↔ ¬ (w ∉ K ∧ w ∉ L)
    tauto
  rw [e]
  exact complement (intersection (complement h) (complement g))

-- Languages attached to individual states determine those of all subsets.
lemma realize [Fintype Q] (N : NFA A Q) (F : Q → Language A) (L : Language A)
    (final : ∀ q, q ∈ N.accept ↔ [] ∈ F q)
    (step : ∀ q a w, (∃ r ∈ N.step q a, w ∈ F r) ↔ a :: w ∈ F q)
    (start : ∀ w, (∃ q ∈ N.start, w ∈ F q) ↔ w ∈ L) : L.IsRegular := by
  classical
  have path (w : List A) (S : Set Q) :
      N.toDFA.evalFrom S w ∈ N.toDFA.accept ↔ ∃ q ∈ S, w ∈ F q := by
    induction w generalizing S with
    | nil =>
      change (∃ q ∈ S, q ∈ N.accept) ↔ _
      simp only [final]
    | cons a w ih =>
      rw [DFA.evalFrom_cons,ih]
      change (∃ r ∈ N.stepSet S a, w ∈ F r) ↔ _
      simp only [NFA.mem_stepSet,← step]
      exact ⟨fun ⟨r,⟨q,h,e⟩,g⟩ => ⟨q,h,r,e,g⟩,fun ⟨q,h,r,e,g⟩ => ⟨r,⟨q,h,e⟩,g⟩⟩
  exact ⟨_,inferInstance,N.toDFA,Language.ext fun w => (path w N.start).trans (start w)⟩

lemma emptyProduct (K L : Language A) : [] ∈ K * L ↔ [] ∈ K ∧ [] ∈ L := by
  simp [mem_mul]

lemma split (p : P) (L : Language A) (a : A) (w : List A) :
    a :: w ∈ D.acceptsFrom p * L ↔
    w ∈ D.acceptsFrom (D.step p a) * L ∨ (p ∈ D.accept ∧ a :: w ∈ L) := by
  rw [mem_mul,mem_mul]
  constructor
  · rintro ⟨(_|⟨b,u⟩),h,v,g,e⟩
    · exact .inr ⟨h,e ▸ g⟩
    · simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inl ⟨u,h,v,g,rfl⟩
  · rintro (⟨u,h,v,g,rfl⟩|⟨h,g⟩)
    · exact ⟨a::u,h,v,g,rfl⟩
    · exact ⟨[],h,_,g,rfl⟩

def concatN : NFA A (P ⊕ Q) where
  start := {r | r = .inl D.start ∨ ([] ∈ D.accepts ∧ r = .inr E.start)}
  accept := {r | Sum.elim (fun p => p ∈ D.accept ∧ [] ∈ E.accepts)
    (fun q => q ∈ E.accept) r}
  step s a := match s with
    | .inl p => {r | r = .inl (D.step p a) ∨ (p ∈ D.accept ∧ r = .inr (E.step E.start a))}
    | .inr q => {.inr (E.step q a)}

lemma branch {S : Type} (x y : S) (H : Prop) (F : S → Language A) (w : List A) :
    (∃ r ∈ {r | r = x ∨ (H ∧ r = y)}, w ∈ F r) ↔ w ∈ F x ∨ (H ∧ w ∈ F y) := by
  simp only [Set.mem_ofPred_eq]
  aesop

lemma productReg [Fintype P] [Fintype Q] : (D.accepts * E.accepts).IsRegular := by
  apply realize (concatN D E)
    (Sum.elim (fun p => D.acceptsFrom p * E.accepts) E.acceptsFrom)
  · rintro (p|q)
    · exact (emptyProduct (D.acceptsFrom p) E.accepts).symm
    · rfl
  · rintro (p|q) a w
    · simp only [concatN,branch,Sum.elim_inl,Sum.elim_inr,split]
      rfl
    · simp only [concatN,Set.mem_singleton_iff,exists_eq_left]
      rfl
  · intro w
    simp only [concatN,branch,Sum.elim_inl,Sum.elim_inr]
    exact or_iff_left_of_imp (fun ⟨h,g⟩ => append_mem_mul (a := []) h g)

lemma first (a : A) (w : List A) :
    a :: w ∈ D.accepts∗ ↔ w ∈ D.acceptsFrom (D.step D.start a) * D.accepts∗ := by
  constructor
  · intro h
    obtain ⟨(_|⟨v,vs⟩),e,g⟩ := mem_kstar_iff_exists_nonempty.mp h
    · simp at e
    obtain ⟨hv,ne⟩ := g v (by simp)
    cases v with
    | nil => contradiction
    | cons b u =>
      simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact append_mem_mul hv (join_mem_kstar fun z hz => (g z (by simp [hz])).1)
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨vs,rfl,g⟩ := mem_kstar.mp hv
    apply mem_kstar.mpr
    refine ⟨(a::u)::vs,rfl,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|t
    · exact hu
    · exact g z t

def repeatN : NFA A (Option P) where
  start := {r | r = some D.start ∨ (True ∧ r = none)}
  accept := {r | Option.elim r True (fun p => p ∈ D.accept)}
  step s a := match s with
    | none => ∅
    | some p => {r | r = some (D.step p a) ∨ (p ∈ D.accept ∧ r = some (D.step D.start a))}

lemma starReg [Fintype P] : D.accepts∗.IsRegular := by
  apply realize (repeatN D) (fun s => Option.elim s 1 (fun p => D.acceptsFrom p * D.accepts∗))
  · rintro (_|p)
    · exact iff_of_true trivial nil_mem_one
    · change p ∈ D.accept ↔ [] ∈ D.acceptsFrom p * D.accepts∗
      rw [emptyProduct,and_iff_left (nil_mem_kstar _)]
      rfl
  · rintro (_|p) a w
    · simp [repeatN,Option.elim,mem_one]
    · simp only [repeatN,branch,Option.elim,split,first]
  · intro w
    simp only [repeatN,branch,Option.elim]
    rw [true_and]
    change w ∈ D.accepts * D.accepts∗ ∨ w ∈ (1 : Language A) ↔ _
    rw [or_comm,← mem_add,one_add_self_mul_kstar_eq_kstar]

lemma reversed [Fintype P] : D.accepts.reverse.IsRegular := by
  classical
  let N := D.toNFA.reverse
  have back (w : List A) (q : P) : q ∈ N.eval w ↔ D.evalFrom q w.reverse ∈ D.accept := by
    induction w using List.reverseRecOn generalizing q with
    | nil => rfl
    | append_singleton w a ih =>
      rw [NFA.eval_append_singleton,NFA.mem_stepSet,List.reverse_append,
        List.reverse_singleton,List.singleton_append,DFA.evalFrom_cons]
      change (∃ p ∈ N.eval w, p = D.step q a) ↔ _
      rw [exists_eq_right,ih]
  refine ⟨_,inferInstance,N.toDFA,Language.ext fun w => ?_⟩
  change (∃ p ∈ N.eval w, p = D.start) ↔ _
  rw [exists_eq_right,back]
  rfl

/-- logic.automata.closure.proof. Boolean operations, concatenation,
arbitrary finite iteration and reversal. -/
theorem cert {K L : Language A} (h : K.IsRegular) (g : L.IsRegular) :
    Lᶜ.IsRegular ∧ (K ⊓ L).IsRegular ∧ (K + L).IsRegular ∧
    (K * L).IsRegular ∧ L∗.IsRegular ∧ L.reverse.IsRegular := by
  refine ⟨complement g,intersection h g,unionReg h g,?_⟩
  obtain ⟨S,i,M,rfl⟩ := h
  obtain ⟨T,j,N,rfl⟩ := g
  exact ⟨productReg M N,starReg N,reversed N⟩

end Arche.Lessons.Automata.Closure
