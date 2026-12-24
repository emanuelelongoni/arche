import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Exponential
import Arche.Lessons.OrdinalsAndArithmetic.Shared

/-!
# Infinite derivations

The calculus of `logic.proof-theory.gentzen` and the one with a bound of
`logic.proof-theory.provably-total` have the same rules. They differ in an account `k` that is
kept, and in conditions on the heights and on the numbers that are named. Here the steps that
are the same for both are proved once.
-/

open Ordinal
namespace Arche.Lessons.OrdinalsAndArithmetic.Derivations
open Arche.Lessons.OrdinalsAndArithmetic.Shared

/-- What the account `k` can be. `up k n` is the account after the rule for `∀` brought in `n`. -/
class Account (I : Type) extends Preorder I where
  up : I → ℕ → I
  up_mono {k l : I} (n : ℕ) : k ≤ l → up k n ≤ up l n
  le_up (k : I) (n : ℕ) : k ≤ up k n
  up_comm (k : I) (m n : ℕ) : up (up k m) n = up (up k n) m
  up_idem (k : I) (n : ℕ) : up (up k n) n = up k n
open Account

/-- The conditions on heights and on named numbers. -/
structure Ctl (I : Type) [Account I] where
  hgt : I → Ordinal.{0} → Prop
  num : I → ℕ → Prop
  hgt_mono {k l α} : k ≤ l → hgt k α → hgt l α
  num_mono {k l n} : k ≤ l → num k n → num l n

variable {I : Type} [Account I]

/-- `Der K r k α Γ`: a derivation of `Γ` of the height `α` with cuts of ranks below `r`. -/
inductive Der (K : Ctl I) (r : ℕ) : I → Ordinal.{0} → Set F → Prop
  | ax {k α Γ X p} : K.hgt k α → X ∈ Γ → X.view = .lit p → p → Der K r k α Γ
  | and {k α β γ Γ X A B} : K.hgt k α → X ∈ Γ → X.view = .and A B → β < α → γ < α →
      Der K r k β (insert A Γ) → Der K r k γ (insert B Γ) → Der K r k α Γ
  | or₁ {k α β Γ X A B} : K.hgt k α → X ∈ Γ → X.view = .or A B → β < α →
      Der K r k β (insert A Γ) → Der K r k α Γ
  | or₂ {k α β Γ X A B} : K.hgt k α → X ∈ Γ → X.view = .or A B → β < α →
      Der K r k β (insert B Γ) → Der K r k α Γ
  | all {k α Γ X A} (β : ℕ → Ordinal) : K.hgt k α → X ∈ Γ → X.view = .all A →
      (∀ n, β n < α) → (∀ n, Der K r (up k n) (β n) (insert (A n) Γ)) → Der K r k α Γ
  | ex {k α β Γ X A} (n : ℕ) : K.hgt k α → X ∈ Γ → X.view = .ex A → K.num k n → β < α →
      Der K r k β (insert (A n) Γ) → Der K r k α Γ
  | cut {k α β γ Γ} (C : F) : K.hgt k α → C.rank < r → β < α → γ < α →
      Der K r k β (insert C Γ) → Der K r k γ (insert C.neg Γ) → Der K r k α Γ

variable {K L M : Ctl I} {r s t : ℕ} {k l : I} {α β : Ordinal.{0}} {Γ Δ : Set F}

lemma Der.hgt (h : Der K r k α Γ) : K.hgt k α := by cases h <;> assumption

/-- The relation `R` allows to pass from the account `k` for `K` to the account `l` for `L`. -/
structure Weaker (K L : Ctl I) (R : I → I → Prop) : Prop where
  up {k l : I} (n : ℕ) : R k l → R (up k n) (up l n)
  hgt {k l : I} {α : Ordinal.{0}} : R k l → K.hgt k α → L.hgt l α
  num {k l : I} {n : ℕ} : R k l → K.num k n → L.num l n

/-- Step 1: weakening. -/
lemma Der.weaken {R : I → I → Prop} (W : Weaker K L R) (h : Der K r k α Γ) :
    ∀ {l β Δ}, R k l → Γ ⊆ Δ → α ≤ β → r ≤ s → L.hgt l β → Der L s l β Δ := by
  induction h with
  | ax _ hX v p => intro l β Δ _ s _ _ H; exact .ax H (s hX) v p
  | and _ hX v h1 h2 d1 d2 i1 i2 =>
    intro l β Δ R s ab rs H
    exact .and H (s hX) v (h1.trans_le ab) (h2.trans_le ab)
      (i1 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d1.hgt))
      (i2 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d2.hgt))
  | or₁ _ hX v h1 d1 i1 =>
    intro l β Δ R s ab rs H
    exact .or₁ H (s hX) v (h1.trans_le ab)
      (i1 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d1.hgt))
  | or₂ _ hX v h1 d1 i1 =>
    intro l β Δ R s ab rs H
    exact .or₂ H (s hX) v (h1.trans_le ab)
      (i1 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d1.hgt))
  | all b _ hX v h1 d1 i1 =>
    intro l β Δ R s ab rs H
    exact .all b H (s hX) v (fun n => (h1 n).trans_le ab) fun n =>
      i1 n (W.up n R) (Set.insert_subset_insert s) le_rfl rs (W.hgt (W.up n R) (d1 n).hgt)
  | ex n _ hX v hn h1 d1 i1 =>
    intro l β Δ R s ab rs H
    exact .ex n H (s hX) v (W.num R hn) (h1.trans_le ab)
      (i1 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d1.hgt))
  | cut C _ hC h1 h2 d1 d2 i1 i2 =>
    intro l β Δ R s ab rs H
    exact .cut C H (hC.trans_le rs) (h1.trans_le ab) (h2.trans_le ab)
      (i1 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d1.hgt))
      (i2 R (Set.insert_subset_insert s) le_rfl rs (W.hgt R d2.hgt))

lemma weaker_le (K : Ctl I) : Weaker K K (· ≤ ·) :=
  ⟨fun n h => up_mono n h, K.hgt_mono, K.num_mono⟩

/-- Weakening without a change of the conditions. -/
lemma Der.mono (h : Der K r k α Γ) (kl : k ≤ l) (s : Γ ⊆ Δ) (ab : α ≤ β) (rs : r ≤ t)
    (H : K.hgt l β) : Der K t l β Δ := h.weaken (weaker_le K) kl s ab rs H

lemma mem_swap {X Y : F} {Γ Γ' : Set F} (s : Γ' ⊆ insert X Γ) :
    insert Y Γ' ⊆ insert X (insert Y Γ) := by
  rw [Set.insert_comm]; exact Set.insert_subset_insert s

/-- Step 1: false equations and false negated equations can be left out. -/
lemma Der.drop {X : F} {p : Prop} (v : X.view = .lit p) (np : ¬p) (h : Der K r k α Γ) :
    ∀ {Δ}, Γ ⊆ insert X Δ → Der K r k α Δ := by
  induction h with
  | ax H hX w q =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w; exact absurd q np
    · exact .ax H m w q
  | and H hX w h1 h2 _ _ i1 i2 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .and H m w h1 h2 (i1 (mem_swap s)) (i2 (mem_swap s))
  | or₁ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .or₁ H m w h1 (i1 (mem_swap s))
  | or₂ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .or₂ H m w h1 (i1 (mem_swap s))
  | all b H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .all b H m w h1 fun n => i1 n (mem_swap s)
  | ex n H hX w hn h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .ex n H m w hn h1 (i1 (mem_swap s))
  | cut C H hC h1 h2 _ _ i1 i2 =>
    intro Δ s
    exact .cut C H hC h1 h2 (i1 (mem_swap s)) (i2 (mem_swap s))

/-- Step 2: a formula or its negation. -/
lemma excluded (hn : ∀ (k : I) n, K.num (up k n) n) : ∀ (h : ℕ) (X : F) (k : I) (Γ : Set F),
    2 * X.rank ≤ h → (∀ m ≤ h, K.hgt k (m : Ordinal)) → X ∈ Γ → X.neg ∈ Γ →
    Der K r k (h : Ordinal) Γ := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro X k Γ hr H m m'
  have lt : ∀ {a b : ℕ}, a < b → (a : Ordinal) < b := fun h => by exact_mod_cast h
  have hup : ∀ n, ∀ m ≤ h, K.hgt (up k n) (m : Ordinal) :=
    fun n m hm => K.hgt_mono (le_up k n) (H m hm)
  cases v : X.view with
  | lit p =>
    by_cases hp : p
    · exact .ax (H h le_rfl) m v hp
    · exact .ax (H h le_rfl) m' (F.view_neg_lit v) hp
  | and A B =>
    have e := F.rank_and v
    have w := F.view_neg_and v
    refine .and (H h le_rfl) m v (lt (show h - 1 < h by omega)) (lt (show h - 1 < h by omega)) ?_ ?_
    · refine .or₁ (H _ (by omega)) (.inr m') w (lt (show h - 2 < h - 1 by omega)) ?_
      exact ih _ (by omega) A k _ (by omega) (fun m hm => H m (by omega)) (by simp) (by simp)
    · refine .or₂ (H _ (by omega)) (.inr m') w (lt (show h - 2 < h - 1 by omega)) ?_
      exact ih _ (by omega) B k _ (by omega) (fun m hm => H m (by omega)) (by simp) (by simp)
  | or A B =>
    have e := F.rank_or v
    have w := F.view_neg_or v
    refine .and (H h le_rfl) m' w (lt (show h - 1 < h by omega)) (lt (show h - 1 < h by omega)) ?_ ?_
    · refine .or₁ (H _ (by omega)) (.inr m) v (lt (show h - 2 < h - 1 by omega)) ?_
      exact ih _ (by omega) A k _ (by omega) (fun m hm => H m (by omega)) (by simp) (by simp)
    · refine .or₂ (H _ (by omega)) (.inr m) v (lt (show h - 2 < h - 1 by omega)) ?_
      exact ih _ (by omega) B k _ (by omega) (fun m hm => H m (by omega)) (by simp) (by simp)
  | all A =>
    have e := F.rank_all v
    have w := F.view_neg_all v
    have e0 := e 0
    refine .all (fun _ => ((h - 1 : ℕ) : Ordinal)) (H h le_rfl) m v
      (fun _ => lt (by omega)) fun n => ?_
    refine .ex n (hup n _ (by omega)) (.inr m') w (hn k n) (lt (show h - 2 < h - 1 by omega)) ?_
    have := e n
    exact ih _ (by omega) (A n) _ _ (by omega) (fun m hm => hup n m (by omega)) (by simp) (by simp)
  | ex A =>
    have e := F.rank_ex v
    have w := F.view_neg_ex v
    have e0 := e 0
    refine .all (fun _ => ((h - 1 : ℕ) : Ordinal)) (H h le_rfl) m' w
      (fun _ => lt (by omega)) fun n => ?_
    refine .ex n (hup n _ (by omega)) (.inr m) v (hn k n) (lt (show h - 2 < h - 1 by omega)) ?_
    have := e n
    exact ih _ (by omega) (A n) _ _ (by omega) (fun m hm => hup n m (by omega)) (by simp) (by simp)

/-- Reading the rule for `∀` backwards. -/
lemma Der.inv_all {X : F} {A : ℕ → F} (v : X.view = .all A) (n : ℕ) (h : Der K r k α Γ) :
    ∀ {Δ}, Γ ⊆ insert X Δ → Der K r (up k n) α (insert (A n) Δ) := by
  induction h with
  | ax H hX w q =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact .ax (K.hgt_mono (le_up _ _) H) (.inr m) w q
  | and H hX w h1 h2 _ _ i1 i2 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · refine .and (K.hgt_mono (le_up _ _) H) (.inr m) w h1 h2 ?_ ?_ <;> rw [Set.insert_comm]
      · exact i1 (mem_swap s)
      · exact i2 (mem_swap s)
  | or₁ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · refine .or₁ (K.hgt_mono (le_up _ _) H) (.inr m) w h1 ?_
      rw [Set.insert_comm]; exact i1 (mem_swap s)
  | or₂ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · refine .or₂ (K.hgt_mono (le_up _ _) H) (.inr m) w h1 ?_
      rw [Set.insert_comm]; exact i1 (mem_swap s)
  | all b H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · -- the rule for the formula itself: take the premise for `n`
      rw [v] at w; cases w
      have := i1 n (Δ := insert (A n) Δ) (mem_swap s)
      rw [up_idem, Set.insert_idem] at this
      exact this.mono le_rfl subset_rfl (h1 n).le le_rfl (K.hgt_mono (le_up _ _) H)
    · refine .all b (K.hgt_mono (le_up _ _) H) (.inr m) w h1 fun j => ?_
      rw [up_comm, Set.insert_comm]; exact i1 j (mem_swap s)
  | ex j H hX w hn h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · refine .ex j (K.hgt_mono (le_up _ _) H) (.inr m) w (K.num_mono (le_up _ _) hn) h1 ?_
      rw [Set.insert_comm]; exact i1 (mem_swap s)
  | cut C H hC h1 h2 _ _ i1 i2 =>
    intro Δ s
    refine .cut C (K.hgt_mono (le_up _ _) H) hC h1 h2 ?_ ?_ <;> rw [Set.insert_comm]
    · exact i1 (mem_swap s)
    · exact i2 (mem_swap s)

/-- Reading the rule for `∧` backwards. -/
lemma Der.inv_and {X A B : F} (v : X.view = .and A B) (h : Der K r k α Γ) :
    ∀ {Δ}, Γ ⊆ insert X Δ → Der K r k α (insert A Δ) ∧ Der K r k α (insert B Δ) := by
  induction h with
  | ax H hX w q =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · exact ⟨.ax H (.inr m) w q, .ax H (.inr m) w q⟩
  | and H hX w h1 h2 _ _ i1 i2 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
      have a := (i1 (Δ := insert A Δ) (mem_swap s)).1
      have b := (i2 (Δ := insert B Δ) (mem_swap s)).2
      rw [Set.insert_idem] at a b
      exact ⟨a.mono le_rfl subset_rfl h1.le le_rfl H, b.mono le_rfl subset_rfl h2.le le_rfl H⟩
    · constructor <;> refine .and H (.inr m) w h1 h2 ?_ ?_ <;> rw [Set.insert_comm]
      exacts [(i1 (mem_swap s)).1, (i2 (mem_swap s)).1, (i1 (mem_swap s)).2, (i2 (mem_swap s)).2]
  | or₁ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · constructor <;> refine .or₁ H (.inr m) w h1 ?_ <;> rw [Set.insert_comm]
      exacts [(i1 (mem_swap s)).1, (i1 (mem_swap s)).2]
  | or₂ H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · constructor <;> refine .or₂ H (.inr m) w h1 ?_ <;> rw [Set.insert_comm]
      exacts [(i1 (mem_swap s)).1, (i1 (mem_swap s)).2]
  | all b H hX w h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · constructor <;> refine .all b H (.inr m) w h1 fun j => ?_ <;> rw [Set.insert_comm]
      exacts [(i1 j (mem_swap s)).1, (i1 j (mem_swap s)).2]
  | ex j H hX w hn h1 _ i1 =>
    intro Δ s
    rcases s hX with rfl | m
    · rw [v] at w; cases w
    · constructor <;> refine .ex j H (.inr m) w hn h1 ?_ <;> rw [Set.insert_comm]
      exacts [(i1 (mem_swap s)).1, (i1 (mem_swap s)).2]
  | cut C H hC h1 h2 _ _ i1 i2 =>
    intro Δ s
    constructor <;> refine .cut C H hC h1 h2 ?_ ?_ <;> rw [Set.insert_comm]
    exacts [(i1 (mem_swap s)).1, (i2 (mem_swap s)).1, (i1 (mem_swap s)).2, (i2 (mem_swap s)).2]

/-- What is needed to remove a cut between a derivation for `K` and one for `L`, with the
conditions `M` for the result. For derivations without a bound this is trivial. -/
structure Joins (K L M : Ctl I) (R S : I → I → Prop) : Prop where
  add {k : I} {α β : Ordinal.{0}} : K.hgt k α → L.hgt k β → M.hgt k (β + α)
  num {k : I} {n : ℕ} : K.num k n → M.num k n
  left : Weaker K M R
  left_refl (k : I) : R k k
  right : Weaker L M S
  right_refl (k : I) : S k k
  back {k : I} {n : ℕ} : K.num k n → S (up k n) k

/-- The formulas `A ∨ B`, `∃ x A(x)`, equations and negated equations. -/
def Positive (C : F) : Prop :=
  (∃ p, C.view = .lit p) ∨ (∃ A B, C.view = .or A B) ∨ ∃ A, C.view = .ex A

lemma positive_or (C : F) : Positive C ∨ Positive C.neg := by
  cases v : C.view with
  | lit p => exact .inl (.inl ⟨p, v⟩)
  | or A B => exact .inl (.inr (.inl ⟨A, B, v⟩))
  | ex A => exact .inl (.inr (.inr ⟨A, v⟩))
  | and A B => exact .inr (.inr (.inl ⟨_, _, F.view_neg_and v⟩))
  | all A => exact .inr (.inr (.inr ⟨_, F.view_neg_all v⟩))

/-- Removing one cut, for `A ∨ B` and `∃ x A(x)`, by induction on the first derivation. -/
lemma reduce_aux {R S : I → I → Prop} (J : Joins K L M R S) {C : F} (hr : C.rank ≤ r)
    (pos : (∃ A B, C.view = .or A B) ∨ ∃ A, C.view = .ex A) (h : Der K r k α Γ) :
    ∀ {Δ}, Γ ⊆ insert C Δ → Der L r k β (insert C.neg Δ) → Der M r k (β + α) Δ := by
  have grow : ∀ {k : I} {Y : F} {Δ : Set F}, Der L r k β (insert C.neg Δ) →
      Der L r k β (insert C.neg (insert Y Δ)) := fun d =>
    d.mono le_rfl (Set.insert_subset_insert (Set.subset_insert _ _)) le_rfl le_rfl d.hgt
  have lt : ∀ {a b : Ordinal}, a < b → β + a < β + b := fun h => (add_lt_add_iff_left β).2 h
  have pos' : ∀ {a b : Ordinal}, a < b → β < β + b := fun {a b} h =>
    le_self_add.trans_lt (lt h)
  induction h with
  | ax H hX w q =>
    intro Δ s d
    rcases s hX with rfl | m
    · rcases pos with ⟨_, _, v⟩ | ⟨_, v⟩ <;> · rw [v] at w; cases w
    · exact .ax (J.add H d.hgt) m w q
  | and H hX w h1 h2 _ _ i1 i2 =>
    intro Δ s d
    rcases s hX with rfl | m
    · rcases pos with ⟨_, _, v⟩ | ⟨_, v⟩ <;> · rw [v] at w; cases w
    · exact .and (J.add H d.hgt) m w (lt h1) (lt h2)
        (i1 (mem_swap s) (grow d)) (i2 (mem_swap s) (grow d))
  | @or₁ k α α' Γ X A B H hX w h1 _ i1 =>
    intro Δ s d
    have e := i1 (mem_swap s) (grow d)
    rcases s hX with rfl | m
    · -- the last rule concerns `C = A ∨ B`
      have q := (d.inv_and (F.view_neg_or w) (Δ := Δ) subset_rfl).1
      have rk := F.rank_or w
      exact .cut A (J.add H d.hgt) (by omega) (lt h1) (pos' h1) e
        (q.weaken J.right (J.right_refl k) subset_rfl le_rfl le_rfl
          (J.right.hgt (J.right_refl k) q.hgt))
    · exact .or₁ (J.add H d.hgt) m w (lt h1) e
  | @or₂ k α α' Γ X A B H hX w h1 _ i1 =>
    intro Δ s d
    have e := i1 (mem_swap s) (grow d)
    rcases s hX with rfl | m
    · have q := (d.inv_and (F.view_neg_or w) (Δ := Δ) subset_rfl).2
      have rk := F.rank_or w
      exact .cut B (J.add H d.hgt) (by omega) (lt h1) (pos' h1) e
        (q.weaken J.right (J.right_refl k) subset_rfl le_rfl le_rfl
          (J.right.hgt (J.right_refl k) q.hgt))
    · exact .or₂ (J.add H d.hgt) m w (lt h1) e
  | all b H hX w h1 _ i1 =>
    intro Δ s d
    rcases s hX with rfl | m
    · rcases pos with ⟨_, _, v⟩ | ⟨_, v⟩ <;> · rw [v] at w; cases w
    · exact .all _ (J.add H d.hgt) m w (fun n => lt (h1 n)) fun n =>
        i1 n (mem_swap s) (grow (d.mono (le_up _ n) subset_rfl le_rfl le_rfl
          (L.hgt_mono (le_up _ n) d.hgt)))
  | @ex k α α' Γ X A n H hX w hn h1 _ i1 =>
    intro Δ s d
    have e := i1 (mem_swap s) (grow d)
    rcases s hX with rfl | m
    · -- the last rule concerns `C = ∃ x A(x)` and names `n`
      have q := d.inv_all (F.view_neg_ex w) n (Δ := Δ) subset_rfl
      have rk := F.rank_ex w n
      exact .cut (A n) (J.add H d.hgt) (by omega) (lt h1) (pos' h1) e
        (q.weaken J.right (J.back hn) subset_rfl le_rfl le_rfl (J.right.hgt (J.back hn) q.hgt))
    · exact .ex n (J.add H d.hgt) m w (J.num hn) (lt h1) e
  | cut D H hD h1 h2 _ _ i1 i2 =>
    intro Δ s d
    exact .cut D (J.add H d.hgt) hD (lt h1) (lt h2)
      (i1 (mem_swap s) (grow d)) (i2 (mem_swap s) (grow d))

/-- Removing one cut with a formula of rank `r`. -/
lemma reduce {R S : I → I → Prop} (J : Joins K L M R S) {C : F} (hr : C.rank ≤ r)
    (pos : Positive C) (h : Der K r k α (insert C Γ)) (d : Der L r k β (insert C.neg Γ)) :
    Der M r k (β + α) Γ := by
  have H := J.add h.hgt d.hgt
  rcases pos with ⟨p, v⟩ | pos
  · -- one of `C` and `¬C` is false
    by_cases hp : p
    · exact (d.drop (F.view_neg_lit v) (not_not.2 hp) subset_rfl).weaken J.right (J.right_refl k)
        subset_rfl le_self_add le_rfl H
    · exact (h.drop v hp subset_rfl).weaken J.left (J.left_refl k)
        subset_rfl le_add_self le_rfl H
  · exact reduce_aux J hr pos h subset_rfl d

/-- The ordinal of a removed cut stays below the next power of `ω`. -/
lemma sum_lt {α β γ : Ordinal} (hβ : β < α) (hγ : γ < α) : ω ^ β + ω ^ γ < ω ^ α :=
  isPrincipal_add_omega0_opow α ((opow_lt_opow_iff_right one_lt_omega0).2 hβ)
    ((opow_lt_opow_iff_right one_lt_omega0).2 hγ)

end Arche.Lessons.OrdinalsAndArithmetic.Derivations
