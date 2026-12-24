import Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction
import Arche.Lessons.OrdinalsAndArithmetic.ProvablyTotal

/-!
# Goodstein's theorem cannot be proved in Peano arithmetic
-/

noncomputable section
namespace Arche.Lessons.OrdinalsAndArithmetic.GoodsteinUnprovable
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.OrdinalsAndArithmetic.GoodsteinLength (E goodsteinLength)
open Arche.Lessons.OrdinalSets.Goodstein (seq goodstein)
open Arche.Lessons.Undecidable.Ackermann (loop)

/-- `g(x, y) = 0` says that the sequence that starts with `x` has reached `0` at or before the
member with the index `y`. -/
def Describes (g : Sym 2) : Prop :=
  ∀ x y : ℕ, g.ev ![x, y] = 0 ↔ ∃ j ≤ y, seq x j = 0

/-- Step 1. -/
lemma not_provable {g : Sym 2} (hg : Describes g) :
    ¬ PA (.all (.ex (.eq (.app g x_) .zero))) := by
  intro h
  obtain ⟨β, n₀, b⟩ := ProvablyTotal.provablyTotal g h
  obtain ⟨n, hn, l⟩ := (goodsteinLength.2.2.2.2.2 β).exists_gt n₀
  obtain ⟨y, hy, e⟩ := b n l.le
  obtain ⟨j, hj, z⟩ := (hg n y).1 e
  have := hn (seq n) (goodstein n).1.1 (goodstein n).1.2.1 j z
  omega

/-! ### Step 2: true equations without variables -/

/-- Finitely many axioms suffice to prove every sequent that contains `Γ`. -/
def Pr (Γ : Set (Fm ℕ 0)) : Prop :=
  ∃ L : Set (Fm Empty 0), L.Finite ∧ (∀ E ∈ L, IsAxiom E) ∧
    ∀ Δ, Γ ⊆ Δ → (fun E => (emb E).neg) '' L ⊆ Δ → LK Δ

variable {Γ Δ : Set (Fm ℕ 0)}

lemma Pr.mono (h : Pr Γ) (s : Γ ⊆ Δ) : Pr Δ := by
  obtain ⟨L, f, a, h⟩ := h
  exact ⟨L, f, a, fun Θ h1 h2 => h Θ (s.trans h1) h2⟩

lemma Pr.lit {s t : Tm (ℕ ⊕ Fin 0)} (h1 : Fm.eq s t ∈ Γ) (h2 : Fm.ne s t ∈ Γ) : Pr Γ :=
  ⟨∅, Set.finite_empty, by simp, fun _ s _ => .ax (s h1) (s h2)⟩

lemma Pr.and {A B : Fm ℕ 0} (h1 : Pr (insert A Γ)) (h2 : Pr (insert B Γ)) :
    Pr (insert (.and A B) Γ) := by
  obtain ⟨L, f, a, h⟩ := h1
  obtain ⟨M, f', a', h'⟩ := h2
  refine ⟨L ∪ M, f.union f', fun E => ?_, fun Θ s1 s2 => ?_⟩
  · rintro (h | h); exacts [a E h, a' E h]
  · rw [Set.image_union, Set.union_subset_iff] at s2
    rw [Set.insert_subset_iff] at s1
    rw [← Set.insert_eq_of_mem s1.1]
    exact .and (h _ (Set.insert_subset_insert s1.2) (s2.1.trans (Set.subset_insert _ _)))
      (h' _ (Set.insert_subset_insert s1.2) (s2.2.trans (Set.subset_insert _ _)))

lemma Pr.ex {A : Fm ℕ 1} (t : Tm (ℕ ⊕ Fin 0)) (h : Pr (insert (A.at_ t) Γ)) :
    Pr (insert (.ex A) Γ) := by
  obtain ⟨L, f, a, h⟩ := h
  refine ⟨L, f, a, fun Θ s1 s2 => ?_⟩
  rw [Set.insert_subset_iff] at s1
  rw [← Set.insert_eq_of_mem s1.1]
  exact .ex t (h _ (Set.insert_subset_insert s1.2) (s2.trans (Set.subset_insert _ _)))

/-- Closed terms in place of the free variables of an axiom. -/
def put {n : ℕ} (τ : Fin n → Tm (ℕ ⊕ Fin 0)) : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin 0) :=
  Sum.elim Empty.elim τ

lemma lift_emb {n : ℕ} : lift (Sum.elim Empty.elim x_ : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin n)) =
    Sum.elim Empty.elim x_ := by
  funext x
  refine snoc_cases ?_ ?_ ?_ x
  · exact fun p => p.elim
  · simp [lift, x_]
  · intro i; simp [lift, x_, Tm.bind, wk]

/-- An axiom may be used with closed terms in place of its variables. -/
lemma instances : ∀ (n : ℕ) (B : Fm Empty n) (τ : Fin n → Tm (ℕ ⊕ Fin 0)),
    LK (insert (B.sub (put τ)).neg Γ) → LK (insert (emb B.close).neg Γ)
  | 0, B, τ, h => by
    have : put τ = Sum.elim Empty.elim x_ := by
      funext x; rcases x with p | i
      · exact p.elim
      · exact i.elim0
    rw [this] at h; exact h
  | n + 1, B, τ, h => by
    refine instances n (.all B) (fun i => τ i.castSucc) ?_
    refine .ex (τ (Fin.last n)) ?_
    rw [Fm.neg_sub, Fm.lift_at, ← Fm.neg_sub]
    convert h using 4
    funext x
    refine snoc_cases ?_ ?_ ?_ x
    · exact fun p => p.elim
    · simp [put]
    · intro i; simp [put]

lemma Pr.axiom_ {n : ℕ} {B : Fm Empty n} (hB : Ax n B) (τ : Fin n → Tm (ℕ ⊕ Fin 0))
    (h : Pr (insert (B.sub (put τ)).neg Γ)) : Pr Γ := by
  obtain ⟨L, f, a, h⟩ := h
  refine ⟨insert B.close L, f.insert _, ?_, fun Θ s1 s2 => ?_⟩
  · rintro E (rfl | h)
    · exact ⟨n, B, hB, rfl⟩
    · exact a E h
  · rw [Set.image_insert_eq, Set.insert_subset_iff] at s2
    rw [← Set.insert_eq_of_mem s2.1]
    exact instances n B τ (h _ (Set.insert_subset_insert s1) (s2.2.trans (Set.subset_insert _ _)))

/-- `PA` proves `s = t`: the equation may be used in every proof. -/
def Eqn (s t : Tm (ℕ ⊕ Fin 0)) : Prop := ∀ Γ, Pr (insert (.ne s t) Γ) → Pr Γ

lemma eqn_refl (s : Tm (ℕ ⊕ Fin 0)) : Eqn s s := fun _ h => .axiom_ .refl (fun _ => s) h

/-- If `s = t` and `p = u(s)`, then `p = u(t)`. -/
lemma eqn_replace {j : ℕ} (u : Tm (Empty ⊕ Fin (j + 1 + 1))) (τ : Fin j → Tm (ℕ ⊕ Fin 0))
    {p s t : Tm (ℕ ⊕ Fin 0)} (h : Eqn s t)
    (h' : Eqn p (u.bind (put (Fin.snoc (Fin.snoc τ p) s)))) :
    Eqn p (u.bind (put (Fin.snoc (Fin.snoc τ p) t))) := by
  intro Γ d
  refine h _ (h' _ ?_)
  let A : Fm Empty (j + 1 + 1) := .eq (x_ (Fin.last j).castSucc) u
  let σ : Fin (j + 1 + 2) → Tm (ℕ ⊕ Fin 0) := Fin.snoc (Fin.snoc (Fin.snoc τ p) s) t
  have key : ∀ w : Fin (j + 1 + 2), ∀ T : Tm (Empty ⊕ Fin (j + 1 + 1)),
      (T.bind (plug (fun i : Fin (j + 1) => i.castSucc.castSucc) (x_ w))).bind (put σ) =
        T.bind (put (Fin.snoc (Fin.snoc τ p) (σ w))) := by
    intro w T
    rw [Tm.bind_bind]; congr 1; funext x
    refine snoc_cases ?_ ?_ ?_ x
    · exact fun q => q.elim
    · simp [plug, x_, Tm.bind, put]
    · intro i
      simp only [plug, x_, Fin.lastCases_castSucc, Tm.bind, put, Sum.elim_inr, σ,
        Fin.snoc_castSucc]
  refine .axiom_ (.subst A trivial) σ ?_
  simp only [A, Fm.imp, Fm.neg, Fm.sub, key]
  have e1 : σ (Fin.last (j + 1)).castSucc = s := by
    simp only [σ, Fin.snoc_castSucc, Fin.snoc_last]
  have e2 : σ (Fin.last (j + 1 + 1)) = t := by simp only [σ, Fin.snoc_last]
  have e3 : ∀ q, (x_ (P := Empty) (Fin.last j).castSucc).bind
      (put (Fin.snoc (Fin.snoc τ p) q)) = p := by
    intro q; simp only [x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  rw [e1, e2, e3, e3]
  refine .and (.and ?_ ?_) ?_
  · refine .lit (.inl rfl) (.inr (.inr (.inl ?_)))
    exact congrArg₂ Fm.ne e1 e2
  · exact .lit (.inl rfl) (.inr (.inl rfl))
  · exact d.mono (Set.insert_subset_insert fun x h => .inr (.inr h))

lemma eqn_trans {p s t : Tm (ℕ ⊕ Fin 0)} (h' : Eqn p s) (h : Eqn s t) : Eqn p t := by
  have := eqn_replace (j := 0) (x_ (Fin.last 1)) Fin.elim0 (p := p) h
  simp only [x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_last] at this
  exact this h'

/-- Equal arguments, replaced one after the other. -/
lemma eqn_app {k : ℕ} (f : Sym k) {p : Tm (ℕ ⊕ Fin 0)} {a b : Fin k → Tm (ℕ ⊕ Fin 0)}
    (h : ∀ i, Eqn (a i) (b i)) (h' : Eqn p (.app f a)) : Eqn p (.app f b) := by
  classical
  have : ∀ S : Finset (Fin k), Eqn p (.app f fun i => if i ∈ S then b i else a i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h'
    | @insert c S hc ih =>
      let m : Fin k → Tm (ℕ ⊕ Fin 0) := fun i => if i ∈ S then b i else a i
      let u : Tm (Empty ⊕ Fin (k + 1 + 1)) := .app f fun i =>
        if i = c then x_ (Fin.last (k + 1)) else x_ i.castSucc.castSucc
      have hu : ∀ q, u.bind (put (Fin.snoc (Fin.snoc m p) q)) =
          .app f fun i => if i = c then q else m i := by
        intro q
        simp only [u, Tm.bind]
        congr 1; funext i
        by_cases e : i = c
        · simp only [e, ite_true, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_last]
        · simp only [e, ite_false, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_castSucc]
      have r := eqn_replace u m (p := p) (h c)
      rw [hu, hu] at r
      have e1 : (fun i => if i = c then a c else m i) = m := by
        funext i
        by_cases e : i = c
        · subst e; simp [m, hc]
        · simp [e]
      have e2 : (fun i => if i = c then b c else m i) =
          fun i => if i ∈ insert c S then b i else a i := by
        funext i
        by_cases e : i = c
        · subst e; simp
        · simp [e, m]
      rw [e1, e2] at r
      exact r ih
  simpa using this Finset.univ

/-- `PA` computes the values of its function symbols. -/
lemma compute {k : ℕ} (f : Sym k) :
    ∀ v : Fin k → ℕ, Eqn (.app f fun i => .num (v i)) (.num (f.ev v)) := by
  induction f with
  | zero =>
    intro v
    rw [show (fun i => Tm.num (v i) : Fin 0 → Tm (ℕ ⊕ Fin 0)) = Fin.elim0 from
      funext fun i => i.elim0]
    exact eqn_refl _
  | succ =>
    intro v
    rw [show (fun i => Tm.num (v i) : Fin 1 → Tm (ℕ ⊕ Fin 0)) = fun _ => .num (v 0) from
      funext fun i => by rw [Subsingleton.elim i 0]]
    exact eqn_refl _
  | proj i => exact fun v Γ h => .axiom_ (.proj i) (fun j => .num (v j)) h
  | comp f u ihf ihu =>
    intro v
    have s : Eqn (.app (.comp f u) fun i => .num (v i))
        (.app f fun j => .app (u j) fun i => .num (v i)) :=
      fun Γ h => .axiom_ (.comp f u) (fun j => .num (v j)) h
    exact eqn_trans (eqn_app f (fun j => ihu j v) s) (ihf _)
  | @prec k g h ihg ihh =>
    intro v
    let w : Fin k → Tm (ℕ ⊕ Fin 0) := fun i => .num (v i.succ)
    -- induction on the value of the first argument
    have main : ∀ n, Eqn (.app (.prec g h) (Fin.cons (.num n) w))
        (.num (loop g.ev h.ev (Fin.tail v) n)) := by
      intro n
      induction n with
      | zero =>
        have s : Eqn (.app (.prec g h) (Fin.cons (.num 0) w)) (.app g w) := fun Γ d => by
          refine .axiom_ (.prec_zero g h) w ?_
          convert d using 2
          simp only [Fm.sub, Fm.neg, Tm.bind, put, x_, Sum.elim_inr]
          congr 2; funext i
          refine Fin.cases ?_ (fun i => rfl) i
          simp only [Fin.cons_zero, Tm.zero, Tm.bind, Tm.num]
          congr 1; funext i; exact i.elim0
        exact eqn_trans s (ihg _)
      | succ n ih =>
        have s : Eqn (.app (.prec g h) (Fin.cons (.num (n + 1)) w))
            (.app h (Fin.cons (.app (.prec g h) (Fin.cons (.num n) w))
              (Fin.cons (.num n) w))) := fun Γ d => by
          refine .axiom_ (.prec_succ g h) (Fin.snoc w (.num n)) ?_
          have e : ∀ q : Fin (k + 1) → Tm (Empty ⊕ Fin (k + 1)),
              q = Fin.cons (x_ (Fin.last k)) (fun j => x_ j.castSucc) →
              (fun i => (q i).bind (put (Fin.snoc w (.num n)))) = Fin.cons (.num n) w := by
            rintro q rfl
            funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Fin.cons_zero, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_last]
            · simp only [Fin.cons_succ, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_castSucc]
          convert d using 2
          simp only [Fm.sub, Fm.neg, Tm.bind]
          congr 2
          · funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Fin.cons_zero, Tm.succ, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_last,
                Tm.num]
            · simp only [Fin.cons_succ, x_, Tm.bind, put, Sum.elim_inr, Fin.snoc_castSucc]
          · funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Fin.cons_zero, Tm.bind]; rw [e _ rfl]
            · simp only [Fin.cons_succ]; exact congrFun (e _ rfl) i
        have t := eqn_app h (b := Fin.cons (.num (loop g.ev h.ev (Fin.tail v) n))
          (Fin.cons (.num n) w)) (fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · exact ih
            · exact eqn_refl _) s
        have c := ihh (Fin.cons (loop g.ev h.ev (Fin.tail v) n) (Fin.cons n (Fin.tail v)))
        refine eqn_trans t ?_
        convert c using 2
        · funext i
          refine Fin.cases rfl (fun i => ?_) i
          exact Fin.cases rfl (fun i => rfl) i
        · rw [loop]
    have := main (v 0)
    convert this using 2
    · funext i
      exact Fin.cases rfl (fun i => rfl) i
    · rw [Sym.ev]

lemma bind_num {X Y : Type} (σ : X → Tm Y) : ∀ n, (Tm.num n).bind σ = .num n
  | 0 => by simp only [Tm.num, Tm.zero, Tm.bind]; congr 1; funext i; exact i.elim0
  | n + 1 => by simp only [Tm.num, Tm.succ, Tm.bind, bind_num σ n]

/-- Step 2. A true instance of `∃ y g(n, y) = 0` can be proved. -/
lemma provable_instance (g : Sym 2) {n m : ℕ} (h : g.ev ![n, m] = 0) :
    PA (.ex (.eq (.app g ![.num n, x_ 0]) .zero)) := by
  have c := compute g ![n, m]
  rw [h] at c
  have d : Pr {emb (.ex (.eq (.app g ![.num n, x_ 0]) .zero))} := by
    rw [← insert_empty_eq]
    refine .ex (.num m) (c _ (.lit (.inr (.inl rfl)) (.inl ?_)))
    simp only [Tm.bind, Tm.num, Tm.zero]
    congr 2
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Matrix.cons_val_zero, bind_num]
      · refine Fin.cases ?_ (fun i => i.elim0) i
        rfl
    · funext i; exact i.elim0
  obtain ⟨L, f, a, d⟩ := d
  exact ⟨L, f, a, d _ (by rintro x rfl; exact .inl rfl) (Set.subset_insert _ _)⟩

/-- `logic.proof-theory.goodstein-unprovable.proof`. There is a symbol as in the statement. For
each such symbol the sentence is true, it cannot be proved in `PA`, and each of its instances
can be proved. -/
theorem goodsteinUnprovable : (∃ g : Sym 2, Describes g) ∧ ∀ g : Sym 2, Describes g →
    (∀ x, ∃ y, g.ev ![x, y] = 0) ∧
    ¬ PA (.all (.ex (.eq (.app g x_) .zero))) ∧
    ∀ n, PA (.ex (.eq (.app g ![.num n, x_ 0]) .zero)) := by
  refine ⟨GoodsteinFunction.exists_symbol, fun g hg => ?_⟩
  have t : ∀ x, ∃ y, g.ev ![x, y] = 0 := fun x => by
    obtain ⟨k, hk⟩ := (goodstein x).1.2.2
    exact ⟨k, (hg x k).2 ⟨k, le_rfl, hk⟩⟩
  exact ⟨t, not_provable hg, fun n => provable_instance g (t n).choose_spec⟩

end Arche.Lessons.OrdinalsAndArithmetic.GoodsteinUnprovable
