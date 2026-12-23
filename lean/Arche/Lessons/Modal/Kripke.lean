import Arche.Lessons.Modal.Basic

/-!
# What is true in all frames

The certificate of `logic.modal.kripke.proof`: the model of all full sets of formulas.
-/

namespace Arche.Lessons.Modal.Kripke

open Basic Basic.Fm
open scoped Classical

universe u v
variable {α : Type u} {Γ Δ Θ : Set (Fm α)} {A B C : Fm α}

/-- `Γ ⊢ A` in `K`: there are `B₁, …, Bₘ ∈ Γ` with `B₁ ∧ ⋯ ∧ Bₘ → A` in `K`. -/
def Derives (Γ : Set (Fm α)) (A : Fm α) : Prop :=
  ∃ l : List (Fm α), (∀ B ∈ l, B ∈ Γ) ∧ imp (conj l) A ∈ (K : Set (Fm α))

/-! ### Step 1 -/

/-- Step 1: every theorem of `K` is true in every model, so valid in all frames. -/
lemma K_sound {W : Type v} (R : W → W → Prop) (V : α → Set W) (h : A ∈ (K : Set (Fm α))) :
    TrueIn R V A := K_subset (trueIn_normal R V) h

lemma sound {W : Type v} (d : Derives Γ A) (R : W → W → Prop) (V : α → Set W) (w : W)
    (g : ∀ B ∈ Γ, Truth R V w B) : Truth R V w A := by
  obtain ⟨l, m, k⟩ := d
  exact K_sound R V k w ((truth_conj R V w l).mpr fun B b => g B (m B b))

/-! ### Rules for the deduction -/

lemma Derives.hyp (m : A ∈ Γ) : Derives Γ A :=
  ⟨[A], by simpa using m, K_normal.taut fun e b x => by simpa [conj] using x⟩

lemma derives_of_K (h : A ∈ (K : Set (Fm α))) : Derives Γ A :=
  ⟨[], by simp, K_normal.cons1 h fun _ _ x _ => x⟩

lemma Derives.mp (x : Derives Γ (imp A B)) (y : Derives Γ A) : Derives Γ B := by
  obtain ⟨l, a, b⟩ := x
  obtain ⟨m, c, d⟩ := y
  refine ⟨l ++ m, fun X k => (List.mem_append.mp k).elim (a X) (c X),
    K_normal.cons2 b d fun e t p q r => ?_⟩
  rw [eval_conj] at r
  exact p ((eval_conj e t l).mpr fun X k => r X (List.mem_append_left m k))
    (q ((eval_conj e t m).mpr fun X k => r X (List.mem_append_right l k)))

lemma Derives.taut (x : Derives Γ A) (t : ∀ e b, eval e b A → eval e b B) : Derives Γ B :=
  (derives_of_K (K_normal.taut (A := imp A B) t)).mp x

/-- From `Γ, A ⊢ B` follows `Γ ⊢ A → B`. -/
lemma Derives.intro (x : Derives (insert A Γ) B) : Derives Γ (imp A B) := by
  obtain ⟨l, a, b⟩ := x
  refine ⟨l.filter (· ∈ Γ), fun X k => by simpa using (List.mem_filter.mp k).2,
    K_normal.cons1 b fun e t p q r => p ((eval_conj e t l).mpr fun X k => ?_)⟩
  rcases a X k with rfl | m
  · exact r
  · exact (eval_conj e t _).mp q X (List.mem_filter.mpr ⟨k, by simpa using m⟩)

/-! ### Step 2 -/

/-- `Γ` is consistent if it does not derive the false. -/
def Consistent (Γ : Set (Fm α)) : Prop := ¬ Derives Γ bot

/-- A full set is consistent and contains `B` or `¬ B` for each `B`. -/
def Full (Δ : Set (Fm α)) : Prop := Consistent Δ ∧ ∀ B, B ∈ Δ ∨ neg B ∈ Δ

/-- One of `Γ ∪ {B}` and `Γ ∪ {¬ B}` is consistent. -/
lemma one_consistent (c : Consistent Γ) (B : Fm α) :
    Consistent (insert B Γ) ∨ Consistent (insert (neg B) Γ) := by
  by_contra! n
  obtain ⟨x, y⟩ := n
  exact c ((not_not.mp y).intro.mp (not_not.mp x).intro)

/-- The sets `Δ₀ = Γ, Δ₁, Δ₂, …` for an enumeration `f` of the formulas. -/
noncomputable def chain (f : ℕ → Fm α) (Γ : Set (Fm α)) : ℕ → Set (Fm α)
  | 0 => Γ
  | n + 1 => if Consistent (insert (f n) (chain f Γ n)) then insert (f n) (chain f Γ n)
      else insert (neg (f n)) (chain f Γ n)

lemma chain_consistent (f : ℕ → Fm α) (c : Consistent Γ) (n : ℕ) :
    Consistent (chain f Γ n) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [chain]
    split_ifs with h
    exacts [h, (one_consistent ih (f n)).resolve_left h]

lemma chain_mono (f : ℕ → Fm α) (Γ : Set (Fm α)) : Monotone (chain f Γ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [chain]
  split_ifs <;> exact Set.subset_insert _ _

/-- Only finitely many formulas are used at a time. -/
lemma finitely_many (f : ℕ → Fm α) (Γ : Set (Fm α)) (l : List (Fm α))
    (h : ∀ B ∈ l, B ∈ ⋃ n, chain f Γ n) : ∃ n, ∀ B ∈ l, B ∈ chain f Γ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons A l ih =>
    obtain ⟨n, hn⟩ := ih fun B m => h B (List.mem_cons_of_mem _ m)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (h A List.mem_cons_self)
    refine ⟨max n k, fun B m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact chain_mono f Γ (le_max_right n k) hk
    · exact chain_mono f Γ (le_max_left n k) (hn B m)

/-- Step 2: every consistent set is contained in a full set. -/
lemma exists_full [Countable α] (c : Consistent Γ) : ∃ Δ, Γ ⊆ Δ ∧ Full Δ := by
  have : Nonempty (Fm α) := ⟨bot⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Fm α)
  refine ⟨⋃ n, chain f Γ n, Set.subset_iUnion (chain f Γ) 0, ?_, fun B => ?_⟩
  · rintro ⟨l, m, k⟩
    obtain ⟨n, hn⟩ := finitely_many f Γ l m
    exact chain_consistent f c n ⟨l, hn, k⟩
  · obtain ⟨n, rfl⟩ := hf B
    by_cases h : Consistent (insert (f n) (chain f Γ n))
    · exact .inl (Set.mem_iUnion.mpr ⟨n + 1, by rw [chain, ite_eq_left h]; exact Set.mem_insert _ _⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨n + 1, by rw [chain, ite_eq_right h]; exact Set.mem_insert _ _⟩)

lemma Full.mem (F : Full Δ) (d : Derives Δ B) : B ∈ Δ :=
  (F.2 B).resolve_right fun n => F.1 ((Derives.hyp n).mp d)

lemma Full.bot_notMem (F : Full Δ) : bot ∉ Δ := fun m => F.1 (.hyp m)

lemma Full.imp_mem_iff (F : Full Δ) : imp B C ∈ Δ ↔ B ∉ Δ ∨ C ∈ Δ := by
  constructor
  · intro m
    by_cases b : B ∈ Δ
    · exact .inr (F.mem ((Derives.hyp m).mp (.hyp b)))
    · exact .inl b
  · rintro (n | c)
    · have nb : Derives Δ (neg B) := .hyp ((F.2 B).resolve_left n)
      exact F.mem (nb.taut fun e b x y => (x y).elim)
    · exact F.mem ((Derives.hyp c).taut fun e b x _ => x)

/-! ### Step 3 -/

/-- Step 3: a full set without `box A` sees a full set without `A`. -/
lemma exists_seen [Countable α] (F : Full Δ) (n : box A ∉ Δ) :
    ∃ Θ, Full Θ ∧ A ∉ Θ ∧ ∀ B, box B ∈ Δ → B ∈ Θ := by
  have c : Consistent (insert (neg A) {B | box B ∈ Δ}) := by
    intro d
    obtain ⟨l, m, k⟩ := d.intro
    have k' : imp (conj l) A ∈ (K : Set (Fm α)) := K_normal.cons1 k fun e b x y => by
      simp only [eval_imp, eval_neg, eval_bot] at *; tauto
    refine n (F.mem ⟨l.map box, ?_, K_normal.trans (K_normal.box_conj l) (K_normal.box_mono k')⟩)
    simpa using m
  obtain ⟨Θ, s, G⟩ := exists_full c
  exact ⟨Θ, G, fun a => G.1 ((Derives.hyp (s (Set.mem_insert _ _))).mp (.hyp a)),
    fun B b => s (Set.mem_insert_of_mem _ b)⟩

/-! ### Step 4 -/

/-- The states are the full sets. -/
def States (α : Type u) : Type u := {Δ : Set (Fm α) // Full Δ}
def Sees (Δ Θ : States α) : Prop := ∀ B, box B ∈ Δ.1 → B ∈ Θ.1
def val (p : α) : Set (States α) := {Δ | var p ∈ Δ.1}

/-- Step 4: truth is membership. -/
lemma truth_iff_mem [Countable α] (A : Fm α) (Δ : States α) :
    Truth Sees val Δ A ↔ A ∈ Δ.1 := by
  induction A generalizing Δ with
  | var p => rfl
  | bot => exact iff_of_false id Δ.2.bot_notMem
  | imp B C i j => rw [truth_imp, i, j, Δ.2.imp_mem_iff, imp_iff_not_or]
  | box B i =>
    constructor
    · intro t
      by_contra n
      obtain ⟨Θ, G, a, s⟩ := exists_seen Δ.2 n
      exact a ((i ⟨Θ, G⟩).mp (t ⟨Θ, G⟩ s))
    · exact fun m Θ r => (i Θ).mpr (r B m)

/-! ### Step 5 -/

lemma complete [Countable α] (h : ¬ Derives Γ A) :
    ∃ Δ : States α, (∀ B ∈ Γ, Truth Sees val Δ B) ∧ ¬ Truth Sees val Δ A := by
  have c : Consistent (insert (neg A) Γ) := fun d =>
    h (d.intro.taut fun e b x => by simp only [eval_imp, eval_neg, eval_bot] at *; tauto)
  obtain ⟨Δ, s, F⟩ := exists_full c
  refine ⟨⟨Δ, F⟩, fun B b => (truth_iff_mem B _).mpr (s (Set.mem_insert_of_mem _ b)), fun t => ?_⟩
  exact F.1 ((Derives.hyp (s (Set.mem_insert _ _))).mp (.hyp ((truth_iff_mem A ⟨Δ, F⟩).mp t)))

lemma derives_empty : Derives ∅ A ↔ A ∈ (K : Set (Fm α)) := by
  refine ⟨?_, derives_of_K⟩
  rintro ⟨l, m, k⟩
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr m
  exact K_normal.cons1 k fun e b x => x (eval_top e b)

/-- `logic.modal.kripke.proof`: Kripke's theorem for every set `Γ` of formulas over countably many
variables, and the case of theorems. -/
theorem kripke [Countable α] :
    (∀ (Γ : Set (Fm α)) (A : Fm α), Derives Γ A ↔
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop) (V : α → Set W) (w : W),
        (∀ B ∈ Γ, Truth R V w B) → Truth R V w A) ∧
    ∀ A : Fm α, A ∈ (K : Set (Fm α)) ↔
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), Valid R A := by
  have main : ∀ (Γ : Set (Fm α)) (A : Fm α), Derives Γ A ↔
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop) (V : α → Set W) (w : W),
        (∀ B ∈ Γ, Truth R V w B) → Truth R V w A := by
    refine fun Γ A => ⟨fun d W _ R V w g => sound d R V w g, fun t => ?_⟩
    by_contra n
    obtain ⟨Δ, g, a⟩ := complete n
    have : Nonempty (States α) := ⟨Δ⟩
    exact a (t _ Sees val Δ g)
  refine ⟨main, fun A => ?_⟩
  rw [← derives_empty, main]
  exact ⟨fun t W _ R V w => t W R V w (by simp), fun t W _ R V w _ => t W R V w⟩

end Arche.Lessons.Modal.Kripke
