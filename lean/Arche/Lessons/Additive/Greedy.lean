import Mathlib
open Finset
namespace Arche.Lessons.Additive.Greedy

def Sid (B : Finset ℕ) := ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
  a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def good (B : Finset ℕ) (x : ℕ) :=
  0 < x ∧ x ∉ B ∧ Sid (insert x B)

def pairs (B : Finset ℕ) := (B ×ˢ B).filter fun p => p.1 ≤ p.2
def strict (B : Finset ℕ) := (B ×ˢ B).filter fun p => p.1 < p.2

-- Preimages outside the naturals or nonintegral averages contribute at most one candidate.
def bad (B : Finset ℕ) :=
  ((pairs B ×ˢ B).image fun p => p.1.1 + p.1.2 - p.2) ∪
  ((strict B).image fun p => (p.1+p.2)/2)

lemma extend {B : Finset ℕ} (h : Sid B) {x : ℕ} (hx : 0 < x) (e : x ∉ bad B) :
    good B x := by
  have t : ∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B, x+d ≠ a+b := by
    intro a ha b hb d hd eq
    apply e
    apply mem_union_left
    rcases le_total a b with l|l
    · exact mem_image.mpr ⟨((a,b),d), by simp [pairs,ha,hb,hd,l], by dsimp; omega⟩
    · exact mem_image.mpr ⟨((b,a),d), by simp [pairs,ha,hb,hd,l], by dsimp; omega⟩
  have out : x ∉ B := fun m => t x m x m x m rfl
  have s : ∀ a ∈ B, ∀ b ∈ B, x+x ≠ a+b := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with l|l|l
    · exact e (mem_union_right _ (mem_image.mpr ⟨(a,b), by simp [strict,ha,hb,l], by dsimp; omega⟩))
    · exact out (by rwa [show x = a by omega])
    · exact e (mem_union_right _ (mem_image.mpr ⟨(b,a), by simp [strict,ha,hb,l], by dsimp; omega⟩))
  refine ⟨hx,out,?_⟩
  intro a ha b hb c hc d hd eq
  simp only [mem_insert] at ha hb hc hd
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    rcases hd with hd|hd <;> try omega
  · exact (s c hc d hd (by omega)).elim
  · exact (t c hc d hd b hb (by omega)).elim
  · exact (t c hc d hd a ha (by omega)).elim
  · exact (s a ha b hb (by omega)).elim
  · exact (t a ha b hb d hd (by omega)).elim
  · exact (t a ha b hb c hc (by omega)).elim
  · exact h a ha b hb c hc d hd eq

lemma counts (B : Finset ℕ) :
    #(bad B) < (#B+1)^3 := by
  have swap : #(strict B) = #((B ×ˢ B).filter fun p => ¬ p.1 ≤ p.2) := by
    apply card_bij (fun p _ => p.swap)
    · simp [strict,and_comm]
    · exact fun _ _ _ _ e => Prod.swap_injective e
    · rintro ⟨a,b⟩ h
      exact ⟨(b,a), by simpa [strict,and_comm,and_left_comm] using h, rfl⟩
  have split : #(pairs B) + #(strict B) = #B * #B := by
    rw [swap, pairs, card_filter_add_card_filter_not, card_product]
  have diag : #(pairs B) = #(strict B) + #B := by
    have eq : pairs B = strict B ∪ B.image (fun a => (a,a)) := by
      ext ⟨a,b⟩
      simp [pairs,strict]
      grind
    rw [eq,card_union_of_disjoint,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp [Finset.disjoint_left,strict]
    grind
  unfold bad
  refine lt_of_le_of_lt (card_union_le _ _) ?_
  refine lt_of_le_of_lt (Nat.add_le_add card_image_le card_image_le) ?_
  rw [card_product]
  nlinarith [congrArg (fun z : ℕ => z * #B) split, congrArg (fun z : ℕ => z * #B) diag,
    Nat.zero_le (#B ^ 3)]

open Classical in
lemma available (B : Finset ℕ) (h : Sid B) :
    ∃ x, good B x ∧ x ≤ (#B+1)^3 := by
  have ne : ¬ Icc 1 ((#B+1)^3) ⊆ bad B := by
    intro e
    have := card_le_card e
    simp at this
    exact (counts B).not_ge this
  obtain ⟨x,hx,he⟩ := not_subset.mp ne
  exact ⟨x,extend h (mem_Icc.mp hx).1 he,(mem_Icc.mp hx).2⟩

abbrev Stage := {B : Finset ℕ // Sid B}
open Classical in
noncomputable def pick (B : Stage) := Nat.find (show ∃ x, good B.val x from
  (available _ B.property).imp fun _ h => h.1)

open Classical in
lemma spec (B : Stage) : good B.val (pick B) ∧ ∀ x, good B.val x → pick B ≤ x :=
  ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

noncomputable def stage : ℕ → Stage
  | 0 => ⟨∅, by simp [Sid]⟩
  | n+1 => ⟨insert (pick (stage n)) (stage n).val,(spec _).1.2.2⟩

/-- x.nt.additive.greedy.solution. Index zero denotes the first choice. -/
theorem greedy : ∃ a : ℕ → ℕ, a 0 = 1 ∧ StrictMono a ∧ (∀ n, a n ≤ (n+1)^3) ∧
    ∀ i j k l, a i + a j = a k + a l → (a i = a k ∧ a j = a l) ∨
      (a i = a l ∧ a j = a k) := by
  let a := fun n => pick (stage n)
  have size : ∀ n, #(stage n).val = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (card_insert_of_notMem (spec (stage n)).1.2.1).trans (by rw [ih])
  have bound : ∀ n, a n ≤ (n+1)^3 := by
    intro n
    obtain ⟨x,hx,le⟩ := available _ (stage n).property
    rw [size] at le
    exact ((spec (stage n)).2 x hx).trans le
  have mono : Monotone (fun n => (stage n).val) :=
    monotone_nat_of_le_succ fun _ => subset_insert _ _
  have mem : ∀ i n, i < n → a i ∈ (stage n).val :=
    fun i n h => (show (stage (i+1)).val ⊆ (stage n).val from mono h) (mem_insert_self _ _)
  refine ⟨a,le_antisymm (by simpa using bound 0) (spec _).1.1,?_,bound,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨pos,out,sid⟩ := (spec (stage (n+1))).1
    have sub : (stage n).val ⊆ (stage (n+1)).val := mono (Nat.le_succ n)
    have sub' := insert_subset_insert (a (n+1)) sub
    apply lt_of_le_of_ne ((spec (stage n)).2 (a (n+1)) ⟨pos,fun e => out (sub e),
      fun _ h _ g _ f _ j => sid _ (sub' h) _ (sub' g) _ (sub' f) _ (sub' j)⟩)
    exact fun e => out (by change a (n+1) ∈ _; rw [← e]; exact mem n (n+1) (by omega))
  · intro i j k l
    let n := i+j+k+l+1
    exact (stage n).property _ (mem i n (by unfold n; omega)) _ (mem j n (by unfold n; omega))
      _ (mem k n (by unfold n; omega)) _ (mem l n (by unfold n; omega))
end Arche.Lessons.Additive.Greedy

