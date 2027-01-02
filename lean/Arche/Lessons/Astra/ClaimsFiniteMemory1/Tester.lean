import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Sum

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Tester

variable {α σ τ : Type*}

private def profile (M : DFA α σ) (k : ℕ) (x : σ) : List α → Prop :=
  fun w => w.length ≤ k ∧ M.evalFrom x w ∈ M.accept

private theorem agrees (M : DFA α σ) (k : ℕ) (x y : σ) :
    profile M k x = profile M k y ↔
    ∀ w : List α, w.length ≤ k → (M.evalFrom x w ∈ M.accept ↔ M.evalFrom y w ∈ M.accept) := by
  constructor
  · intro h w hw
    have := congrFun h w
    simpa [profile, hw] using this
  · intro h
    funext w
    apply propext
    exact and_congr_right (h w)

private theorem separate [Fintype σ] (M : DFA α σ) (x y : σ) (l : ℕ)
    (h : profile M l x = profile M l y)
    (bad : ∃ w, ¬ (M.evalFrom x w ∈ M.accept ↔ M.evalFrom y w ∈ M.accept)) :
    l + 3 ≤ Fintype.card σ := by
  classical
  -- One unchanged round makes the partition stable under every letter.
  have split (k : ℕ) (hk : k ≤ l) :
      ∃ p q, profile M k p = profile M k q ∧ profile M (k+1) p ≠ profile M (k+1) q := by
    by_contra! fixed
    have stable (w : List α) (p q : σ) (e : profile M k p = profile M k q) :
        M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept := by
      induction w generalizing p q with
      | nil => exact (agrees M k p q).mp e [] (Nat.zero_le _)
      | cons a w ih =>
        apply ih (M.step p a) (M.step q a)
        apply (agrees _ _ _ _).mpr
        intro u hu
        exact (agrees _ _ _ _).mp (fixed p q e) (a :: u) (by simpa using hu)
    obtain ⟨w, hw⟩ := bad
    exact hw (stable w x y ((agrees _ _ _ _).mpr fun u hu =>
      (agrees _ _ _ _).mp h u (hu.trans hk)))
  let groups (k : ℕ) := Finset.univ.image (profile M k)
  have mem (k : ℕ) (p : σ) : profile M k p ∈ groups k :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have grow (k : ℕ) (hk : k ≤ l) : (groups k).card < (groups (k+1)).card := by
    let cut (f : List α → Prop) (w : List α) := w.length ≤ k ∧ f w
    have strip (p : σ) : cut (profile M (k+1) p) = profile M k p := by
      funext w
      exact propext ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Nat.le_succ_of_le h.1, h.2⟩⟩
    have image : (groups (k+1)).image cut = groups k := by
      unfold groups
      rw [Finset.image_image, show cut ∘ profile M (k+1) = profile M k from funext strip]
    rw [← image]
    apply lt_of_le_of_ne Finset.card_image_le
    obtain ⟨p, q, he, hn⟩ := split k hk
    exact fun eq => hn (Finset.card_image_iff.mp eq (mem _ p) (mem _ q)
      ((strip p).trans (he.trans (strip q).symm)))
  have count (k : ℕ) (hk : k ≤ l+1) : k + 2 ≤ (groups k).card := by
    induction k with
    | zero =>
      obtain ⟨w, hw⟩ := bad
      exact Finset.one_lt_card.mpr ⟨_, mem 0 (M.evalFrom x w), _, mem 0 (M.evalFrom y w),
        fun e => hw ((agrees _ _ _ _).mp e [] (by simp))⟩
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (grow k (by omega)))
  have bound : (groups (l+1)).card ≤ Fintype.card σ :=
    Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have := count (l+1) le_rfl
  omega

theorem certificate [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ)
    (h : ∀ w : List α, w.length ≤ Fintype.card σ + Fintype.card τ - 2 →
      (w ∈ M.accepts ↔ w ∈ N.accepts)) : M.accepts = N.accepts := by
  let B : DFA α (σ ⊕ τ) := {
    step := fun s a => Sum.map (fun x => M.step x a) (fun y => N.step y a) s
    start := Sum.inl M.start
    accept := {s | Sum.elim (fun x => x ∈ M.accept) (fun y => y ∈ N.accept) s} }
  have left (x : σ) (w : List α) : B.evalFrom (.inl x) w = .inl (M.evalFrom x w) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact ih (M.step x a)
  have right (y : τ) (w : List α) : B.evalFrom (.inr y) w = .inr (N.evalFrom y w) := by
    induction w generalizing y with
    | nil => rfl
    | cons a w ih => exact ih (N.step y a)
  have he := (agrees B (Fintype.card σ + Fintype.card τ - 2)
      (.inl M.start) (.inr N.start)).mpr (by
        intro w hw
        rw [left, right]
        exact h w hw)
  ext w
  by_contra hw
  have b := separate B _ _ _ he ⟨w, by rw [left, right]; exact hw⟩
  rw [Fintype.card_sum] at b
  omega

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Tester
