import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Shared
import Arche.Developments.HundredBoxes.Claim1

noncomputable section
open Finset Equiv
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Plans
open Shared
set_option autoImplicit false

abbrev Plan (X : Type*) := X → List X → Option X

variable {X : Type*} [LinearOrder X]

/-- A private search. The history contains the slips, most recent first.
Even a repeated request spends an opening. Stop as soon as the target appears. -/
def boxes (P : Plan X) (s : Perm X) (p : X) : ℕ → List X → List X
  | 0, _ => []
  | m+1, h =>
    match P p h with
    | none => []
    | some a => a :: (if s a = p then [] else boxes P s p m (s a :: h))

def Wins (m : ℕ) (P : Plan X) (s : Perm X) : Prop :=
  ∀ p, s.symm p ∈ boxes P s p m []

def loops : Plan X := fun p h => some (h.headD p)

private lemma limit (P : Plan X) (s : Perm X) (p : X) (m : ℕ) (h : List X) :
    (boxes P s p m h).length ≤ m := by
  induction m generalizing h with
  | zero => simp [boxes]
  | succ m ih =>
    rw [boxes]
    split
    · simp
    · split <;> simp [ih]

/-- Replay the private search through visible slips only. Return the first
closed box requested, falling back to the least closed box at exhaustion. -/
def scan (P : Plan X) (s : Perm X) (B : Finset X) (p : X) : ℕ → List X → X
  | 0, _ => first B p
  | m+1, h =>
    match P p h with
    | none => first B p
    | some a => if a ∈ B then a else scan P s B p m (s a :: h)

private lemma fresh (P : Plan X) (s : Perm X) (B : Finset X) (p : X)
    (m : ℕ) (h : List X) (ne : B.Nonempty) : scan P s B p m h ∈ B := by
  induction m generalizing h with
  | zero => exact first_mem ne p
  | succ m ih =>
    rw [scan]
    split
    · exact first_mem ne p
    · split
      · assumption
      · apply ih

private lemma known (P : Plan X) (s r : Perm X) (B : Finset X) (p : X)
    (m : ℕ) (h : List X) (eq : ∀ a, a ∉ B → s a = r a) :
    scan P s B p m h = scan P r B p m h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [scan, scan]
    cases P p h with
    | none => rfl
    | some a =>
      by_cases ha : a ∈ B
      · simp [ha]
      · simp [ha,eq a ha,ih]

def play (m : ℕ) (P : Plan X) : Pick X where
  next s B p _ _ := scan P s B p m []
  fresh s B p _ _ := fresh P s B p m []
  known s r B p _ _ := known P s r B p m []

private lemma follows (P : Plan X) (s : Perm X) (B : Finset X) (p : X)
    (m : ℕ) (h : List X) (hidden : s.symm p ∈ B)
    (found : s.symm p ∈ boxes P s p m h) :
    scan P s B p m h ∈ boxes P s p m h := by
  induction m generalizing h with
  | zero => simp [boxes] at found
  | succ m ih =>
    cases req : P p h with
    | none => simp [boxes,req] at found
    | some a =>
      by_cases ha : a ∈ B
      · simp [scan,boxes,req,ha]
      have diff : s.symm p ≠ a := fun e => ha (e ▸ hidden)
      have ne : s a ≠ p := fun e => diff (by rw [← e,s.symm_apply_apply])
      simp only [boxes,req,ne,↓reduceIte,List.mem_cons,diff,false_or] at found
      simp only [boxes,scan,req,ha,ne,↓reduceIte,List.mem_cons]
      exact Or.inr (ih _ found)

def remaining (P : Plan X) (s : Perm X) (m : ℕ) (p : X) (B : Finset X) :=
  B ∩ (boxes P s p m []).toFinset

private lemma budget (P : Plan X) (s : Perm X) (m : ℕ) (p : X) (B : Finset X) :
    (remaining P s m p B).card ≤ m :=
  (card_le_card inter_subset_right).trans ((List.toFinset_card_le _).trans (limit P s p m []))


/-- The budget is the sum of boxes newly opened this turn and distinct
boxes still closed in the current person's winning private search. -/
private theorem safe (P : Plan X) (s : Perm X) (m : ℕ) (win : Wins m P s)
    (n : ℕ) (B : Finset X) (p b : X) (k : ℕ)
    (size : B.card = n) (hidden : B.Nonempty → p ∈ B.image s)
    (bound : k + (remaining P s m p B).card ≤ m) :
    Good m (B.image s) p k (trace (play m P) s n B p b k) := by
  induction n generalizing B p b k with
  | zero => trivial
  | succ n ih =>
    have ne := card_pos.mp (show 0 < B.card by omega)
    have hp : s.symm p ∈ B := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hidden ne)
      simpa using hz
    let a := (play m P).next s B p b k
    have ha : a ∈ B := (play m P).fresh s B p b k ne
    have mem : a ∈ remaining P s m p B :=
      mem_inter.mpr ⟨ha,List.mem_toFinset.mpr (follows P s B p m [] hp (win p))⟩
    have positive := card_pos.mpr (show (remaining P s m p B).Nonempty from ⟨a,mem⟩)
    have sz : (B.erase a).card = n := by rw [card_erase_of_mem ha,size]; omega
    rw [trace,Good]
    refine ⟨by omega,?_⟩
    by_cases hit : s a = p
    · simp only [show s ((play m P).next s B p b k) = p from hit,↓reduceIte]
      rw [show (B.image s).erase p = (B.erase a).image s by rw [Shared.image_erase,hit]]
      apply ih _ _ _ _ sz
      · intro hd
        exact first_mem (hd.image s) _
      · simp only [zero_add]
        apply budget
    · simp only [show s ((play m P).next s B p b k) ≠ p from hit,↓reduceIte]
      rw [← Shared.image_erase]
      apply ih _ _ _ _ sz
      · intro _
        refine mem_image.mpr ⟨s.symm p,mem_erase.mpr ⟨?_,hp⟩,s.apply_symm_apply _⟩
        intro e
        exact hit (by rw [← e,s.apply_symm_apply])
      · have diff : remaining P s m p (B.erase a) = (remaining P s m p B).erase a := by
          ext x
          simp [remaining]
        rw [diff,card_erase_of_mem mem]
        omega

variable [Fintype X]

theorem transfer (m : ℕ) (P : Plan X) (u : X) (s : Perm X) :
    Wins m P s → Short m u (order (play m P) u s) := by
  intro win
  have t := safe P s m win (Fintype.card X) univ (first univ u) (first univ u) 0
    card_univ (fun _ => by rw [image_all]; exact mem_univ _)
    (by simpa using budget P s m (first univ u) univ)
  rw [image_all] at t
  exact t

open Arche.Developments.HundredBoxes.Claim1

omit [Fintype X] in
lemma loop_boxes (m : ℕ) (s : Perm X) (p : X) (h : List X) :
    s.symm p ∈ boxes loops s p m h ↔ ∃ i < m, s (opened s (h.headD p) i) = p := by
  induction m generalizing h with
  | zero => simp [boxes]
  | succ m ih =>
    let a := h.headD p
    have step (i : ℕ) : opened s a (i+1) = opened s (s a) i := by
      rw [opened_eq,opened_eq,Function.iterate_succ_apply]
    have eq : s.symm p = a ↔ s a = p := by rw [s.symm_apply_eq,eq_comm]
    rw [boxes]
    change s.symm p ∈ a :: (if s a = p then [] else boxes loops s p m (s a :: h)) ↔
      ∃ i < m+1, s (opened s a i) = p
    by_cases hit : s a = p
    · exact iff_of_true (List.mem_cons.mpr (Or.inl (eq.mpr hit))) ⟨0,by omega,hit⟩
    rw [ite_eq_right hit,List.mem_cons,eq,or_iff_right hit,ih]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i+1,by omega,by rw [step]; exact e⟩
    · rintro ⟨_|i,hi,e⟩
      · exact (hit e).elim
      · rw [step] at e
        exact ⟨i,by omega,e⟩

theorem loop_win (m : ℕ) (s : Perm X) :
    Wins m loops s ↔ ∀ C ∈ cycles s, C.card ≤ m := by
  refine (forall_congr' (fun p => loop_boxes m s p [])).trans ?_
  change (∀ p, FindsWithin s m p) ↔ _
  simp only [finds_iff, cycles, mem_image, mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Plans
