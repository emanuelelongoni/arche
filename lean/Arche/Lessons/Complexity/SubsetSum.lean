import Mathlib

namespace Arche.Lessons.Complexity.SubsetSum

open Finset
variable {A I : Type}
def pack (d : A → ℕ) : List A → ℕ
  | [] => 0
  | a::xs => d a + 10 * pack d xs

lemma limit (d : A → ℕ) (h : ∀ a, d a < 10) (xs : List A) :
    pack d xs < 10 ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih => rw [pack,List.length_cons,pow_succ]; specialize h a; omega

lemma uniqueDigits (d e : A → ℕ) (hd : ∀ a, d a < 10) (he : ∀ a, e a < 10)
    (xs : List A) (eq : pack d xs = pack e xs) : ∀ a ∈ xs, d a = e a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [pack,pack] at eq
    specialize hd a
    specialize he a
    simp only [List.forall_mem_cons]
    exact ⟨by omega, ih (by omega)⟩

variable [DecidableEq I]
def digit (r : A → Finset I) (i : I) (a : A) : ℕ := if i ∈ r a then 1 else 0
def total (r : A → Finset I) (s : Finset I) (a : A) := (r a ∩ s).card
lemma addRows (r : A → Finset I) (s : Finset I) (xs : List A) :
    ∑ i ∈ s, pack (digit r i) xs = pack (total r s) xs := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    simp only [pack,sum_add_distrib,← mul_sum,ih]
    congr 1
    simp [digit,total,inter_comm]

variable {n m : ℕ}
abbrev Col (n m : ℕ) := Fin n ⊕ Fin m
abbrev Row (n m : ℕ) := Col n m × Bool
abbrev Lit (n : ℕ) := Fin n × Bool
def tag (m : ℕ) : Lit n ↪ Row n m :=
  ⟨fun l => (.inl l.1,l.2), by rintro ⟨x,b⟩ ⟨y,c⟩; simp⟩
@[simp] lemma tag_apply (l : Lit n) (m : ℕ) : tag m l = (.inl l.1,l.2) := rfl
variable (f : Fin m → Finset (Lit n))
def rows : Col n m → Finset (Row n m)
  | .inl x => {(.inl x,true),(.inl x,false)}
  | .inr j => insert (.inr j,true) (insert (.inr j,false) ((f j).map (tag m)))
def goal : Col n m → ℕ
  | .inl _ => 1
  | .inr _ => 3
lemma disj (j : Fin m) (b : Bool) : (Sum.inr j,b) ∉ (f j).map (tag m) := by
  simp

lemma clause (s : Finset (Row n m)) (j : Fin m) :
    total (rows f) s (.inr j) =
    (if (.inr j,true) ∈ s then 1 else 0) + (if (.inr j,false) ∈ s then 1 else 0) +
      (((f j).map (tag m)) ∩ s).card := by
  have aux (a : Row n m) (t : Finset (Row n m)) (ha : a ∉ t) :
      (insert a t ∩ s).card = (if a ∈ s then 1 else 0) + (t ∩ s).card := by
    by_cases h : a ∈ s
    · rw [show insert a t ∩ s = insert a (t ∩ s) by ext; simp; grind,
        card_insert_of_notMem (by simp [ha])]
      simp [h,add_comm]
    · rw [show insert a t ∩ s = t ∩ s by ext; simp; grind]
      simp [h]
  unfold total
  rw [rows,aux _ _ (by simp),aux _ _ (disj f j false),add_assoc]

lemma variableDigit (s : Finset (Row n m)) (x : Fin n) :
    total (rows f) s (.inl x) = 1 ↔ ((.inl x,true) ∈ s ↔ (.inl x,false) ∉ s) := by
  by_cases a : (Sum.inl x,true) ∈ s <;> by_cases b : (Sum.inl x,false) ∈ s <;>
    simp [total,rows,← filter_mem_eq_inter,a,b,filter_insert,filter_singleton]

noncomputable def cols (n m : ℕ) := (univ : Finset (Col n m)).toList
/-- logic.complexity.subset-sum.proof. Decimal column construction and equivalence. -/
theorem reduction (small : ∀ j, (f j).card ≤ 3) :
    (∃ s : Finset (Row n m), ∑ i ∈ s, pack (digit (rows f) i) (cols n m) =
      pack goal (cols n m)) ↔ ∃ v : Fin n → Bool, ∀ j, ∃ l ∈ f j, v l.1 = l.2 := by
  classical
  have bound (s : Finset (Row n m)) (j : Fin m) :
      (((f j).map (tag m)) ∩ s).card ≤ 3 :=
    (card_le_card inter_subset_left).trans (by simpa using small j)
  have carry (s : Finset (Row n m)) (a) : total (rows f) s a < 10 := by
    cases a with
    | inl x => exact lt_of_le_of_lt (card_le_card inter_subset_left) (by simp [rows])
    | inr j => rw [clause]; specialize bound s j; split_ifs <;> omega
  simp_rw [addRows]
  constructor
  · rintro ⟨s,h⟩
    have eq (a) := uniqueDigits _ _ (carry s) (by intro a; cases a <;> simp [goal])
      _ h a (by simp [cols])
    refine ⟨fun x => decide ((Sum.inl x,true) ∈ s), fun j => ?_⟩
    have e := eq (.inr j)
    rw [clause,goal] at e
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (((f j).map (tag m)) ∩ s).card by
      split_ifs at e <;> omega)
    obtain ⟨hm,hs⟩ := mem_inter.mp hr
    obtain ⟨⟨x,b⟩,hl,rfl⟩ := mem_map.mp hm
    refine ⟨(x,b),hl,?_⟩
    have one := (variableDigit f s x).mp (eq (.inl x))
    cases b <;> simp at hs ⊢ <;> tauto
  · rintro ⟨v,hv⟩
    let t : Finset (Row n m) := univ.filter fun r => ∃ x, r = (.inl x,v x)
    let k := fun j => (((f j).map (tag m)) ∩ t).card
    have pos (j) : 0 < k j := by
      obtain ⟨⟨x,b⟩,hl,e⟩ := hv j
      exact card_pos.mpr ⟨tag m (x,b),mem_inter.mpr ⟨mem_map.mpr ⟨_,hl,rfl⟩,
        by simp at e; simp [t,e]⟩⟩
    let s := t ∪ univ.filter (fun r : Row n m =>
      ∃ j, r.1 = .inr j ∧ k j ≤ (if r.2 then 2 else 1))
    refine ⟨s,?_⟩
    congr 1
    funext a
    cases a with
    | inl x =>
      apply (variableDigit f s x).mpr
      simp [s,t]
    | inr j =>
      have same : (f j).map (tag m) ∩ s = (f j).map (tag m) ∩ t := by
        ext r
        simp only [mem_inter]
        apply and_congr_right
        intro hr
        obtain ⟨l,_,rfl⟩ := mem_map.mp hr
        simp [s]
      rw [clause,same,goal]
      have ht (b) : (Sum.inr j,b) ∈ s ↔ k j ≤ (if b then 2 else 1) := by simp [s,t]
      simp only [ht,↓reduceIte,Bool.false_eq_true]
      have lo := pos j
      have hi : k j ≤ 3 := bound t j
      unfold k at *
      split_ifs <;> omega

/-- logic.complexity.subset-sum.proof. Number of rows and decimal places. -/
theorem sizes (n m : ℕ) : Fintype.card (Row n m) = (n+m)*2 ∧
    (cols n m).length = n+m := by simp [Row,Col,cols]


-- The head is the next item after processing the tail.
def table (s : ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | a::xs => table s xs ∪ ((table s xs).image (· + a)).filter (· ≤ s)

/-- logic.complexity.subset-sum.proof. Truncate the reachable sums after each item. -/
theorem reachable (s : ℕ) (xs : List ℕ) (y : ℕ) :
    y ∈ table s xs ↔ y ≤ s ∧ ∃ zs : List ℕ, zs.Sublist xs ∧ zs.sum = y := by
  induction xs generalizing y with
  | nil => simp [table]; omega
  | cons a xs ih =>
    rw [table,mem_union,mem_filter,mem_image,ih]
    constructor
    · rintro (⟨le,z,h,e⟩ | ⟨⟨x,h,rfl⟩,le⟩)
      · exact ⟨le,z,h.cons a,e⟩
      obtain ⟨_,z,hz,rfl⟩ := (ih x).mp h
      exact ⟨le,a::z,hz.cons_cons a,by simp [add_comm]⟩
    · rintro ⟨le,z,h,rfl⟩
      cases h with
      | cons _ hz => exact .inl ⟨le,_,hz,rfl⟩
      | cons_cons _ hz =>
        simp only [List.sum_cons] at le ⊢
        exact .inr ⟨⟨_,(ih _).mpr ⟨(Nat.le_add_left _ _).trans le,_,hz,rfl⟩,by omega⟩,le⟩


lemma positivePack (d : A → ℕ) (xs : List A) (a : A) (mem : a ∈ xs) (pos : 0 < d a) :
    0 < pack d xs := by
  induction xs with
  | nil => simp at mem
  | cons b xs ih =>
    rw [pack]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · specialize ih h; omega

/-- logic.complexity.subset-sum.proof. Positive rows, target exception and binary size. -/
theorem binary :
    (∀ i, 0 < pack (digit (rows f) i) (cols n m) ∧
      pack (digit (rows f) i) (cols n m) < 2^(4*(n+m))) ∧
    (0 < pack goal (cols n m) ↔ 0 < n+m) ∧ pack goal (cols n m) < 2^(4*(n+m)) := by
  have bound (d : Col n m → ℕ) (h : ∀ a, d a < 10) :
      pack d (cols n m) < 2^(4*(n+m)) := by
    have e := limit d h (cols n m)
    rw [(sizes n m).2] at e
    rw [pow_mul]
    exact e.trans_le (Nat.pow_le_pow_left (by decide) _)
  refine ⟨fun i => ⟨?_,bound _ (by intro a; unfold digit; split <;> decide)⟩,
    ⟨?_,?_⟩,bound _ (by intro a; cases a <;> simp [goal])⟩
  · apply positivePack _ _ i.1 (by simp [cols])
    rcases i with ⟨x,b⟩
    cases x <;> cases b <;> simp [digit,rows]
  · intro h
    by_contra! e
    have z : cols n m = [] := List.length_eq_zero_iff.mp (by rw [(sizes n m).2]; omega)
    simp [z,pack] at h
  · intro h
    have ne : cols n m ≠ [] := by
      intro e
      have l := (sizes n m).2
      rw [e,List.length_nil] at l
      omega
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    exact positivePack _ _ a ha (by cases a <;> simp [goal])

end Arche.Lessons.Complexity.SubsetSum
