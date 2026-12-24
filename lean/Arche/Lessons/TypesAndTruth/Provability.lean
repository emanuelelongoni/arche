import Mathlib.Tactic
import Arche.Lessons.OrdinalsAndArithmetic.Shared

/-!
# Provability from a theory that contains Peano arithmetic

Formulas, the axioms of `PA` and the finite calculus are those of
`OrdinalsAndArithmetic/Shared.lean`. This file adds the form of logic in which all proofs consist
of sentences and the only rule is modus ponens, and shows that a sentence is provable in either
way exactly if it holds in all models.
-/

namespace Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.OrdinalsAndArithmetic.Shared

variable {P Q X Y : Type} {n m : ℕ}

/-! ### Interpretations -/

/-- A set with a function for each symbol. The sign `=` is read as equality. -/
structure Interp where
  M : Type
  fn : ∀ {k : ℕ}, Sym k → (Fin k → M) → M

namespace Interp
variable (I : Interp)

def tm (e : X → I.M) : Tm X → I.M
  | .var x => e x
  | .app f a => I.fn f fun i => tm e (a i)

def Sat : {n : ℕ} → (P ⊕ Fin n → I.M) → Fm P n → Prop
  | _, e, .eq s t => tm I e s = tm I e t
  | _, e, .ne s t => tm I e s ≠ tm I e t
  | _, e, .and A B => Sat e A ∧ Sat e B
  | _, e, .or A B => Sat e A ∨ Sat e B
  | _, e, .all A => ∀ a, Sat (snoc e a) A
  | _, e, .ex A => ∃ a, Sat (snoc e a) A

/-- The only assignment for a sentence. -/
def none : Empty ⊕ Fin 0 → I.M := Sum.elim Empty.elim Fin.elim0

/-- The sentence holds. -/
def Holds (A : Fm Empty 0) : Prop := I.Sat I.none A

lemma tm_bind (σ : X → Tm Y) (e : Y → I.M) (t : Tm X) :
    I.tm e (t.bind σ) = I.tm (fun x => I.tm e (σ x)) t := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [Tm.bind, tm, ih]

lemma tm_lift (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) (e : Q ⊕ Fin m → I.M) (a : I.M) :
    (fun x => I.tm (snoc e a) (lift σ x)) = snoc (fun x => I.tm e (σ x)) a := by
  funext x
  have h : ∀ t : Tm (Q ⊕ Fin m), I.tm (snoc e a) (t.bind wk) = I.tm e t := by
    intro t; rw [tm_bind]; congr 1; funext x; rcases x with p | i <;> simp [wk, tm]
  refine snoc_cases ?_ ?_ ?_ x <;> simp [lift, tm, h]

lemma sat_sub (A : Fm P n) : ∀ {m} (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) (e : Q ⊕ Fin m → I.M),
    I.Sat e (A.sub σ) ↔ I.Sat (fun x => I.tm e (σ x)) A := by
  induction A with
  | eq s t => intros; simp only [Fm.sub, Sat, tm_bind]
  | ne s t => intros; simp only [Fm.sub, Sat, tm_bind]
  | and A B ia ib => intros; simp only [Fm.sub, Sat, ia, ib]
  | or A B ia ib => intros; simp only [Fm.sub, Sat, ia, ib]
  | all A ih => intros; simp only [Fm.sub, Sat, ih, tm_lift]
  | ex A ih => intros; simp only [Fm.sub, Sat, ih, tm_lift]

lemma sat_neg (A : Fm P n) : ∀ e, I.Sat e A.neg ↔ ¬ I.Sat e A := by
  induction A <;> intro e <;> simp_all [Fm.neg, Sat]
  tauto

lemma sat_imp (A B : Fm P n) (e : P ⊕ Fin n → I.M) : I.Sat e (.imp A B) ↔ (I.Sat e A → I.Sat e B) := by
  simp only [Fm.imp, Sat, sat_neg]; tauto

lemma sat_at (A : Fm P (n + 1)) (t : Tm (P ⊕ Fin n)) (e : P ⊕ Fin n → I.M) :
    I.Sat e (A.at_ t) ↔ I.Sat (snoc e (I.tm e t)) A := by
  rw [Fm.at_, sat_sub]
  have : (fun x => I.tm e (snoc Tm.var t x)) = snoc e (I.tm e t) := by
    funext x; refine snoc_cases ?_ ?_ ?_ x <;> simp [tm]
  rw [this]

/-- An assignment of the free variables only. -/
def env (e : Fin n → I.M) : Empty ⊕ Fin n → I.M := Sum.elim Empty.elim e

lemma snoc_env (e : Fin n → I.M) (a : I.M) : snoc (I.env e) a = I.env (Fin.snoc e a) := by
  funext x; refine snoc_cases (fun p => p.elim) ?_ ?_ x <;> simp [env]

lemma env_none (e : Empty ⊕ Fin 0 → I.M) : e = I.none := by
  funext x; rcases x with x | x
  · exact x.elim
  · exact x.elim0

lemma holds_close : ∀ (n : ℕ) (A : Fm Empty n),
    I.Holds (A.close) ↔ ∀ e : Fin n → I.M, I.Sat (I.env e) A
  | 0, A => by
    refine ⟨fun h e => ?_, fun h => ?_⟩
    · rw [I.env_none (I.env e)]; exact h
    · have := h Fin.elim0; rwa [I.env_none (I.env _)] at this
  | n + 1, A => by
    rw [Fm.close, holds_close n]
    refine ⟨fun h e => ?_, fun h e a => ?_⟩
    · have := h (Fin.init e) (e (Fin.last n))
      rwa [snoc_env, Fin.snoc_init_self] at this
    · rw [snoc_env]; exact h _

lemma sat_emb (A : Fm Empty n) (e : ℕ ⊕ Fin n → I.M) :
    I.Sat e (emb A) ↔ I.Sat (I.env fun i => e (.inr i)) A := by
  rw [emb, sat_sub]
  have : (fun x => I.tm e ((Sum.elim Empty.elim x_ : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin n)) x)) =
      I.env fun i => e (.inr i) := by
    funext x; rcases x with x | x
    · exact x.elim
    · rfl
  rw [this]

lemma tm_congr {e e' : X → I.M} (t : Tm X) (h : ∀ x, t.has x → e x = e' x) :
    I.tm e t = I.tm e' t := by
  induction t with
  | var x => exact h x rfl
  | app f a ih => simp only [tm]; congr 1; funext i; exact ih i fun x hx => h x ⟨i, hx⟩

lemma sat_congr (A : Fm P n) : ∀ {e e' : P ⊕ Fin n → I.M},
    (∀ p, A.has p → e (.inl p) = e' (.inl p)) → (∀ i, e (.inr i) = e' (.inr i)) →
    (I.Sat e A ↔ I.Sat e' A) := by
  have T : ∀ {n} {e e' : P ⊕ Fin n → I.M} (t : Tm (P ⊕ Fin n)),
      (∀ p, t.has (.inl p) → e (.inl p) = e' (.inl p)) → (∀ i, e (.inr i) = e' (.inr i)) →
      I.tm e t = I.tm e' t := fun t h1 h2 => I.tm_congr t fun x hx => by
    rcases x with p | i
    · exact h1 p hx
    · exact h2 i
  have S : ∀ {n} {e e' : P ⊕ Fin n → I.M} (a : I.M), (∀ i, e (.inr i) = e' (.inr i)) →
      ∀ i, snoc e a (.inr i) = snoc e' a (.inr i) := fun a h i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h]
  induction A with
  | eq s t =>
    intro _ _ h1 h2
    simp only [Sat]; rw [T s (fun p h => h1 p (.inl h)) h2, T t (fun p h => h1 p (.inr h)) h2]
  | ne s t =>
    intro _ _ h1 h2
    simp only [Sat]; rw [T s (fun p h => h1 p (.inl h)) h2, T t (fun p h => h1 p (.inr h)) h2]
  | and A B ia ib =>
    intro _ _ h1 h2
    simp only [Sat]; rw [ia (fun p h => h1 p (.inl h)) h2, ib (fun p h => h1 p (.inr h)) h2]
  | or A B ia ib =>
    intro _ _ h1 h2
    simp only [Sat]; rw [ia (fun p h => h1 p (.inl h)) h2, ib (fun p h => h1 p (.inr h)) h2]
  | all A ih =>
    intro _ _ h1 h2
    exact forall_congr' fun a => ih (fun p h => by simp [h1 p h]) (S a h2)
  | ex A ih =>
    intro _ _ h1 h2
    exact exists_congr fun a => ih (fun p h => by simp [h1 p h]) (S a h2)
end Interp

/-! ### The finite calculus -/

/-- `T ⊢ A` in the finite calculus. For the axioms of `PA` this is `Shared.PA`. -/
def Proves (T : Fm Empty 0 → Prop) (A : Fm Empty 0) : Prop :=
  ∃ L : Set (Fm Empty 0), L.Finite ∧ (∀ E ∈ L, T E) ∧
    LK (insert (emb A) ((fun E => (emb E).neg) '' L))

lemma LK.sound (I : Interp) {Γ : Set (Fm ℕ 0)} (h : LK Γ) :
    ∀ e : ℕ ⊕ Fin 0 → I.M, ∃ A ∈ Γ, I.Sat e A := by
  induction h with
  | @ax Γ s t h1 h2 =>
    intro e; by_cases h : I.tm e s = I.tm e t
    · exact ⟨_, h1, h⟩
    · exact ⟨_, h2, h⟩
  | and _ _ ia ib =>
    intro e
    obtain ⟨A, rfl | hA, sA⟩ := ia e
    · obtain ⟨B, rfl | hB, sB⟩ := ib e
      · exact ⟨_, .inl rfl, sA, sB⟩
      · exact ⟨B, .inr hB, sB⟩
    · exact ⟨A, .inr hA, sA⟩
  | or _ ih =>
    intro e
    obtain ⟨A, rfl | rfl | hA, sA⟩ := ih e
    · exact ⟨_, .inl rfl, .inl sA⟩
    · exact ⟨_, .inl rfl, .inr sA⟩
    · exact ⟨A, .inr hA, sA⟩
  | @all Γ A c h1 h2 _ ih =>
    intro e
    by_contra! H
    apply H _ (.inl rfl)
    intro a
    let e' : ℕ ⊕ Fin 0 → I.M := Function.update e (.inl c) a
    have ee : ∀ p, p ≠ c → e' (.inl p) = e (.inl p) := fun p hp => by simp [e', hp]
    obtain ⟨B, rfl | hB, sB⟩ := ih e'
    · rw [I.sat_at] at sB
      refine (I.sat_congr A (fun p hp => ?_) fun i => ?_).1 sB
      · simp [ee p (fun h => h2 (h ▸ hp))]
      · refine Fin.lastCases ?_ (fun j => j.elim0) i
        rw [snoc_last, snoc_last]; simp [par, Interp.tm, e']
    · refine absurd ((I.sat_congr B (fun p hp => ?_) fun i => i.elim0).1 sB) (H B (.inr hB))
      exact ee p fun h => h1 B hB (h ▸ hp)
  | ex t _ ih =>
    intro e
    obtain ⟨A, rfl | hA, sA⟩ := ih e
    · exact ⟨_, .inl rfl, _, (I.sat_at _ _ _).1 sA⟩
    · exact ⟨A, .inr hA, sA⟩
  | cut C _ _ i1 i2 =>
    intro e
    obtain ⟨A, rfl | hA, sA⟩ := i1 e
    · obtain ⟨B, rfl | hB, sB⟩ := i2 e
      · exact absurd sA ((I.sat_neg _ _).1 sB)
      · exact ⟨B, hB, sB⟩
    · exact ⟨A, hA, sA⟩

lemma Interp.holds_emb (I : Interp) (A : Fm Empty 0) (e : ℕ ⊕ Fin 0 → I.M) :
    I.Sat e (emb A) ↔ I.Holds A := by
  rw [I.sat_emb, I.env_none (I.env _)]; rfl

/-- What is provable holds in all models. -/
lemma Proves.sound {T : Fm Empty 0 → Prop} {A : Fm Empty 0} (h : Proves T A) (I : Interp)
    (hI : ∀ B, T B → I.Holds B) : I.Holds A := by
  obtain ⟨L, _, hL, d⟩ := h
  obtain ⟨B, rfl | ⟨E, hE, rfl⟩, sB⟩ := LK.sound I d fun _ => I.fn .zero Fin.elim0
  · exact (I.holds_emb _ _).1 sB
  · exact absurd ((I.holds_emb _ _).2 (hI E (hL E hE))) ((I.sat_neg _ _).1 sB)

/-! ### Proofs that consist of sentences -/

/-- The schemes of logic. In `inst` the harmless premise `t = t → t = t` shows the term `t`. -/
inductive Sch : {l : ℕ} → Fm P l → Prop
  | k {l : ℕ} (A B : Fm P l) : Sch (.imp A (.imp B A))
  | s {l : ℕ} (A B C : Fm P l) : Sch (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | cp {l : ℕ} (A B : Fm P l) : Sch (.imp (.imp A.neg B.neg) (.imp B A))
  | dist {l : ℕ} (A B : Fm P (l + 1)) : Sch (.imp (.all (.imp A B)) (.imp (.all A) (.all B)))
  | vac {l : ℕ} (A : Fm P l) : Sch (.imp A (.all (A.sub wk)))
  | inst {l : ℕ} (A : Fm P (l + 1)) (t : Tm (P ⊕ Fin l)) :
      Sch (.imp (.all A) (.imp (.imp (.eq t t) (.eq t t)) (A.at_ t)))

/-- `∀x₁⋯∀xₖ A`, where `A` is an instance of a scheme. -/
inductive Lg : {l : ℕ} → Fm P l → Prop
  | sch {l : ℕ} {A : Fm P l} : Sch A → Lg A
  | all {l : ℕ} {A : Fm P (l + 1)} : Lg A → Lg (.all A)

/-- Proofs from `T` with the rule: from `A → B` and `A` follows `B`. -/
inductive Hil (T : Set (Fm P 0)) : Fm P 0 → Prop
  | log {A} : Lg A → Hil T A
  | mem {A} : A ∈ T → Hil T A
  | mp {A B} : Hil T (.imp A B) → Hil T A → Hil T B

lemma imp_sub (A B : Fm P n) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) :
    (Fm.imp A B).sub σ = .imp (A.sub σ) (B.sub σ) := by simp only [Fm.imp, Fm.sub, Fm.neg_sub]

lemma wk_sub (A : Fm P n) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) :
    (A.sub wk).sub (lift σ) = (A.sub σ).sub wk := by
  rw [Fm.sub_sub, Fm.sub_sub]; congr 1; funext x; rcases x with p | i <;> simp [wk, lift, Tm.bind]

lemma at_sub (A : Fm P (n + 1)) (t) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) :
    (A.at_ t).sub σ = (A.sub (lift σ)).at_ (t.bind σ) := by
  rw [Fm.lift_at, Fm.at_, Fm.sub_sub]; congr 1; funext x
  refine snoc_cases ?_ ?_ ?_ x <;> simp [Tm.bind]

lemma Sch.sub {A : Fm P n} (h : Sch A) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) : Sch (A.sub σ) := by
  cases h with
  | k A B => simp only [imp_sub]; exact .k _ _
  | s A B C => simp only [imp_sub]; exact .s _ _ _
  | cp A B => simp only [imp_sub, ← Fm.neg_sub]; exact .cp _ _
  | dist A B => simp only [imp_sub, Fm.sub]; exact .dist _ _
  | vac A => simp only [imp_sub, Fm.sub, wk_sub]; exact .vac _
  | inst A t => simp only [imp_sub, Fm.sub, at_sub]; exact .inst _ _

lemma Lg.sub {A : Fm P n} (h : Lg A) : ∀ {m} (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)), Lg (A.sub σ) := by
  induction h with
  | sch h => exact fun σ => .sch (h.sub σ)
  | all _ ih => exact fun σ => .all (ih _)

lemma Hil.sub {T : Set (Fm P 0)} {A} (h : Hil T A) (σ : P ⊕ Fin 0 → Tm (Q ⊕ Fin 0)) :
    Hil ((fun A => A.sub σ) '' T) (A.sub σ) := by
  induction h with
  | log h => exact .log (h.sub σ)
  | mem h => exact .mem ⟨_, h, rfl⟩
  | mp _ _ i1 i2 => rw [imp_sub] at i1; exact .mp i1 i2

namespace Hil
variable {T S : Set (Fm P 0)} {A B C : Fm P 0}

lemma mono (h : Hil T A) (s : T ⊆ S) : Hil S A := by
  induction h with
  | log h => exact .log h
  | mem h => exact .mem (s h)
  | mp _ _ i1 i2 => exact .mp i1 i2

lemma const (B : Fm P 0) (h : Hil T A) : Hil T (.imp B A) := .mp (.log (.sch (.k A B))) h

lemma self (A : Fm P 0) : Hil T (.imp A A) :=
  .mp (.mp (.log (.sch (.s A (.imp A A) A))) (.log (.sch (.k _ _)))) (.log (.sch (.k _ _)))

lemma ded (h : Hil (insert A T) B) : Hil T (.imp A B) := by
  induction h with
  | log h => exact const _ (.log h)
  | mem h =>
    rcases h with rfl | h
    · exact self _
    · exact const _ (.mem h)
  | mp _ _ i1 i2 => exact .mp (.mp (.log (.sch (.s _ _ _))) i1) i2

lemma explode (h : Hil T A) (h' : Hil T A.neg) (B) : Hil T B :=
  .mp (.mp (.log (.sch (.cp B A))) (const _ h')) h

/-- Proof by contradiction. -/
lemma contra (h : Hil (insert A.neg T) B) (h' : Hil (insert A.neg T) B.neg) : Hil T A :=
  .mp (.mp (.log (.sch (.cp A (.imp B B)))) (ded (explode h h' _))) (self B)

lemma chain {c : Set (Set (Fm P 0))} (hc : IsChain (· ⊆ ·) c) (ne : c.Nonempty)
    (h : Hil (⋃₀ c) A) : ∃ s ∈ c, Hil s A := by
  induction h with
  | log h => obtain ⟨s, hs⟩ := ne; exact ⟨s, hs, .log h⟩
  | mem h => obtain ⟨s, hs, h⟩ := h; exact ⟨s, hs, .mem h⟩
  | mp _ _ i1 i2 =>
    obtain ⟨s, hs, h1⟩ := i1; obtain ⟨t, ht, h2⟩ := i2
    rcases hc.total hs ht with l | l
    · exact ⟨t, ht, .mp (h1.mono l) h2⟩
    · exact ⟨s, hs, .mp h1 (h2.mono l)⟩

/-- A constant that does not occur in the assumptions can be replaced by a variable. -/
lemma gen {T : Set (Fm ℕ 0)} {A : Fm ℕ 1} {c : ℕ} (hT : ∀ B ∈ T, ¬ B.has c) (hA : ¬ A.has c)
    (h : Hil T (A.at_ (par c))) : Hil T (.all A) := by
  let α : ℕ ⊕ Fin 0 → Tm (ℕ ⊕ Fin 1) :=
    Sum.elim (fun p => if p = c then x_ 0 else par p) Fin.elim0
  have key : ∀ B, Hil T B → Hil T (.all (B.sub α)) := by
    intro B h
    induction h with
    | log h => exact .log (.all (h.sub α))
    | @mem B h =>
      have : B.sub α = B.sub wk := B.sub_congr (fun p hp => by
        have : p ≠ c := fun e => hT B h (e ▸ hp)
        simp [α, this, wk, par]) fun i => i.elim0
      rw [this]; exact .mp (.log (.sch (.vac B))) (.mem h)
    | mp _ _ i1 i2 =>
      rw [imp_sub] at i1
      exact .mp (.mp (.log (.sch (.dist _ _))) i1) i2
  have := key _ h
  rwa [Fm.at_, Fm.sub_sub, Fm.sub_congr (τ := .var), Fm.sub_var] at this
  · intro p hp
    have : p ≠ c := fun e => hA (e ▸ hp)
    simp [α, this, Tm.bind, par]
  · intro i
    refine Fin.lastCases ?_ (fun j => j.elim0) i
    change ((snoc Tm.var (par c) (.inr (Fin.last 0)) : Tm (ℕ ⊕ Fin 0)).bind α) = _
    rw [snoc_last]; simp [α, Tm.bind, par, x_]
end Hil

/-! ### From sentences to the finite calculus -/

lemma tm_fresh {X : Type} (g : X → ℕ) (t : Tm X) : ∃ b, ∀ x, t.has x → g x < b := by
  induction t with
  | var x => exact ⟨g x + 1, fun y h => by obtain rfl : x = y := h; omega⟩
  | app f a ih =>
    choose b hb using ih
    exact ⟨∑ i, b i, fun x ⟨i, h⟩ =>
      (hb i x h).trans_le (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (by simp))⟩

lemma fm_fresh (A : Fm ℕ n) : ∃ b, ∀ p, A.has p → p < b := by
  have T : ∀ {n} (t : Tm (ℕ ⊕ Fin n)), ∃ b, ∀ p, t.has (.inl p) → p < b := fun t => by
    obtain ⟨b, h⟩ := tm_fresh (Sum.elim id fun _ => 0) t
    exact ⟨b, fun p hp => h _ hp⟩
  have J : ∀ {p q : ℕ → Prop}, (∃ b, ∀ x, p x → x < b) → (∃ b, ∀ x, q x → x < b) →
      ∃ b, ∀ x, p x ∨ q x → x < b := by
    rintro p q ⟨b, h⟩ ⟨c, k⟩
    exact ⟨max b c, fun x hx => hx.elim (fun hx => (h x hx).trans_le (le_max_left _ _))
      fun hx => (k x hx).trans_le (le_max_right _ _)⟩
  induction A with
  | eq s t => exact J (T s) (T t)
  | ne s t => exact J (T s) (T t)
  | and A B ia ib => exact J ia ib
  | or A B ia ib => exact J ia ib
  | all A ih => exact ih
  | ex A ih => exact ih

lemma set_fresh {Γ : Set (Fm ℕ 0)} (h : Γ.Finite) : ∃ b, ∀ A ∈ Γ, ∀ p, A.has p → p < b := by
  induction Γ, h using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rename_i A s _ _
    obtain ⟨b, hb⟩ := ih; obtain ⟨c, hc⟩ := fm_fresh A
    refine ⟨max b c, ?_⟩
    rintro B (rfl | hB) p hp
    · exact (hc p hp).trans_le (le_max_right _ _)
    · exact (hb B hB p hp).trans_le (le_max_left _ _)

section calculus
variable {Γ : Set (Fm ℕ 0)} {A B : Fm ℕ 0}

lemma or_mem (h : .or A B ∈ Γ) (d : LK (insert A (insert B Γ))) : LK Γ := by
  have := LK.or d; rwa [Set.insert_eq_of_mem h] at this
lemma and_mem (h : .and A B ∈ Γ) (d : LK (insert A Γ)) (d' : LK (insert B Γ)) : LK Γ := by
  have := LK.and d d'; rwa [Set.insert_eq_of_mem h] at this
lemma ex_mem {A : Fm ℕ 1} (h : .ex A ∈ Γ) (t) (d : LK (insert (A.at_ t) Γ)) : LK Γ := by
  have := LK.ex t d; rwa [Set.insert_eq_of_mem h] at this
lemma all_mem {A : Fm ℕ 1} (h : .all A ∈ Γ) (f : Γ.Finite)
    (d : ∀ c, LK (insert (A.at_ (par c)) Γ)) : LK Γ := by
  obtain ⟨b, hb⟩ := set_fresh f
  have := LK.all b (fun B hB hp => (hb B hB b hp).false) (fun hp => (hb _ h b hp).false) (d b)
  rwa [Set.insert_eq_of_mem h] at this

lemma ident : ∀ (r : ℕ) (A : Fm ℕ 0), A.rank = r → ∀ {Γ : Set (Fm ℕ 0)}, Γ.Finite → A ∈ Γ →
    A.neg ∈ Γ → LK Γ := by
  intro r
  induction r using Nat.strong_induction_on with | _ r ih =>
  intro A hr Γ f h h'
  cases A with
  | eq s t => exact .ax h h'
  | ne s t => exact .ax h' h
  | and A B =>
    simp only [Fm.rank] at hr
    refine or_mem h' (and_mem (A := A) (B := B) (by simp [h]) ?_ ?_)
    · exact ih _ (by omega) A rfl (by simp [f]) (by simp) (by simp)
    · exact ih _ (by omega) B rfl (by simp [f]) (by simp) (by simp)
  | or A B =>
    simp only [Fm.rank] at hr
    refine or_mem h (and_mem (A := A.neg) (B := B.neg) (by simp only [Fm.neg] at h'; simp [h']) ?_ ?_)
    · exact ih _ (by omega) A rfl (by simp [f]) (by simp) (by simp)
    · exact ih _ (by omega) B rfl (by simp [f]) (by simp) (by simp)
  | all A =>
    simp only [Fm.rank] at hr
    refine all_mem h f fun c => ex_mem (A := A.neg) (.inr h') (par c) ?_
    exact ih _ (by omega) (A.at_ (par c)) (A.rank_sub _) (by simp [f]) (by simp)
      (by simp [Fm.at_, Fm.neg_sub])
  | ex A =>
    simp only [Fm.rank] at hr
    refine all_mem (A := A.neg) h' f fun c => ex_mem (A := A) (.inr h) (par c) ?_
    exact ih _ (by omega) (A.at_ (par c)) (A.rank_sub _) (by simp [f]) (by simp)
      (by simp [Fm.at_, Fm.neg_sub])

lemma ident' (f : Γ.Finite) (h : A ∈ Γ) (h' : A.neg ∈ Γ) : LK Γ := ident _ A rfl f h h'

lemma imp_mem (h : .imp A B ∈ Γ) (d : LK (insert A.neg (insert B Γ))) : LK Γ := or_mem h d
lemma nimp_mem (h : (Fm.imp A B).neg ∈ Γ) (d : LK (insert A Γ)) (d' : LK (insert B.neg Γ)) :
    LK Γ := by
  rw [Fm.imp, Fm.neg, Fm.neg_neg] at h; exact and_mem h d d'

lemma Lg.calc {A : Fm ℕ n} (h : Lg A) : ∀ {Γ : Set (Fm ℕ 0)} (σ : ℕ ⊕ Fin n → Tm (ℕ ⊕ Fin 0)),
    Γ.Finite → A.sub σ ∈ Γ → LK Γ := by
  induction h with
  | all _ ih =>
    intro Γ σ f h
    refine all_mem h f fun c => ih (snoc σ (par c)) (by simp [f]) ?_
    rw [Fm.lift_at]; exact .inl rfl
  | sch h =>
    intro Γ σ f h'
    have h := h.sub σ
    generalize Fm.sub σ _ = A at h h'
    cases h with
    | k A B => exact imp_mem h' (imp_mem (A := B) (B := A) (by simp)
        (ident' (A := A) (by simp [f]) (by simp) (by simp)))
    | s A B C =>
      refine imp_mem h' (imp_mem (A := .imp A B) (B := .imp A C) (by simp)
        (imp_mem (A := A) (B := C) (by simp) ?_))
      refine nimp_mem (A := A) (B := .imp B C) (by simp) (ident' (A := A) (by simp [f]) (by simp)
        (by simp)) (nimp_mem (A := B) (B := C) (by simp) ?_
        (ident' (A := C) (by simp [f]) (by simp) (by simp)))
      exact nimp_mem (A := A) (B := B) (by simp) (ident' (A := A) (by simp [f]) (by simp)
        (by simp)) (ident' (A := B) (by simp [f]) (by simp) (by simp))
    | cp A B =>
      refine imp_mem h' (imp_mem (A := B) (B := A) (by simp) ?_)
      exact nimp_mem (A := A.neg) (B := B.neg) (by simp) (ident' (A := A) (by simp [f]) (by simp)
        (by simp)) (ident' (A := B) (by simp [f]) (by simp [Fm.neg_neg]) (by simp))
    | dist A B =>
      refine imp_mem h' (imp_mem (A := .all A) (B := .all B) (by simp)
        (all_mem (A := B) (by simp) (by simp [f]) fun c => ?_))
      refine ex_mem (A := A.neg) (by simp [Fm.neg]) (par c) (ex_mem (A := (Fm.imp A B).neg)
        (by simp [Fm.neg]) (par c) ?_)
      refine nimp_mem (A := A.at_ (par c)) (B := B.at_ (par c))
        (by simp [Fm.at_, ← Fm.neg_sub, imp_sub]) ?_ ?_
      · exact ident' (A := A.at_ (par c)) (by simp [f]) (by simp) (by simp [Fm.at_, Fm.neg_sub])
      · exact ident' (A := B.at_ (par c)) (by simp [f]) (by simp) (by simp [Fm.at_, Fm.neg_sub])
    | vac A =>
      refine imp_mem h' (all_mem (A := A.sub wk) (by simp) (by simp [f]) fun c => ?_)
      refine ident' (A := A) (by simp [f]) (.inl ?_) (by simp)
      rw [Fm.at_, Fm.sub_sub]
      conv_lhs => rw [← A.sub_var]
      congr 1; funext x; rcases x with p | i
      · simp [wk, Tm.bind]
      · exact i.elim0
    | inst A t =>
      refine imp_mem h' (imp_mem (A := .imp (.eq t t) (.eq t t)) (B := A.at_ t) (by simp) ?_)
      refine ex_mem (A := A.neg) (by simp [Fm.neg]) t ?_
      exact ident' (A := A.at_ t) (by simp [f]) (by simp) (by simp [Fm.at_, Fm.neg_sub])
end calculus

/-- Proofs that consist of sentences can be carried out in the finite calculus. -/
lemma Hil.proves {T : Fm Empty 0 → Prop} {A : Fm Empty 0} (h : Hil {B | T B} A) :
    Proves T A := by
  have : ∃ L : Set (Fm Empty 0), L.Finite ∧ (∀ E ∈ L, T E) ∧ ∀ Γ : Set (Fm ℕ 0), Γ.Finite →
      emb A ∈ Γ → (fun E => (emb E).neg) '' L ⊆ Γ → LK Γ := by
    induction h with
    | log h =>
      exact ⟨∅, Set.finite_empty, by simp, fun Γ f h' _ =>
        (h.sub (Sum.elim Empty.elim x_)).calc .var f (by rw [Fm.sub_var]; exact h')⟩
    | @mem A h =>
      refine ⟨{A}, by simp, by simpa using h, fun Γ f h1 h2 => ?_⟩
      exact ident' f h1 (h2 ⟨A, rfl, rfl⟩)
    | @mp A B _ _ i1 i2 =>
      obtain ⟨L, f1, t1, d1⟩ := i1; obtain ⟨L', f2, t2, d2⟩ := i2
      refine ⟨L ∪ L', f1.union f2, fun E hE => hE.elim (t1 E) (t2 E), fun Γ f h1 h2 => ?_⟩
      rw [Set.image_union, Set.union_subset_iff] at h2
      refine .cut (emb (.imp A B)) (d1 _ (by simp [f]) (by simp)
        (h2.1.trans (Set.subset_insert _ _))) ?_
      refine nimp_mem (A := emb A) (B := emb B) (by simp [emb, imp_sub]) ?_ ?_
      · exact d2 _ (by simp [f]) (by simp)
          ((h2.2.trans (Set.subset_insert _ _)).trans (Set.subset_insert _ _))
      · exact ident' (A := emb B) (by simp [f]) (by simp [h1]) (by simp)
  obtain ⟨L, f, t, d⟩ := this
  exact ⟨L, f, t, d _ (by simp [f.image]) (by simp) (Set.subset_insert _ _)⟩

end Arche.Lessons.TypesAndTruth.Provability
