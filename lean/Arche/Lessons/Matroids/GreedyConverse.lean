import Mathlib

namespace Arche.Lessons.Matroids.GreedyConverse
open Finset
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

open scoped Classical
noncomputable def scan (I : Finset E → Prop) (l : List E) (S : Finset E) :=
  l.foldl (fun A x => if I (insert x A) then insert x A else A) S

lemma takeAll (down : ∀ {A B}, A ⊆ B → I B → I A) (l : List E) (S : Finset E)
    (ok : I (S ∪ l.toFinset)) : scan I l S = S ∪ l.toFinset := by
  induction l generalizing S with
  | nil => simp [scan]
  | cons x l ih =>
    rw [List.toFinset_cons, union_insert, ← insert_union] at ok ⊢
    have i := down (subset_union_left) ok
    simpa [scan,i] using ih (insert x S) ok

lemma skipAll (l : List E) (S : Finset E) (no : ∀ x ∈ l, ¬I (insert x S)) :
    scan I l S = S := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at no
    simpa [scan,no.1] using ih no.2

lemma zeroTail (w : E → ℝ) (l : List E) (S : Finset E) (z : ∀ x ∈ l, w x = 0) :
    ∑ x ∈ scan I l S, w x = ∑ x ∈ S, w x := by
  induction l generalizing S with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at z
    change ∑ y ∈ scan I l (if I (insert x S) then insert x S else S), w y = _
    rw [ih _ z.2]
    split
    · by_cases hx : x ∈ S
      · rw [insert_eq_of_mem hx]
      rw [sum_insert hx,z.1,zero_add]
    · rfl

omit [DecidableEq E] in
lemma constantBlock (w : E → ℝ) (l : List E) (c : ℝ) (h : ∀ x ∈ l, w x = c) :
    l.Pairwise (fun x y => w y ≤ w x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    exact List.pairwise_cons.mpr ⟨fun y hy => by rw [h.1,h.2 y hy],ih h.2⟩

variable [Fintype E]

/-- comb.matroids.greedy-converse.proof -/
theorem converse (ne : ∃ S, I S) (down : ∀ {A B}, A ⊆ B → I B → I A)
    (best : ∀ w : E → ℝ, (∀ x, 0 ≤ w x) → ∀ l : List E, l.Nodup →
      l.toFinset = univ → l.Pairwise (fun x y => w y ≤ w x) →
      I (scan I l ∅) ∧ ∀ B, I B → ∑ x ∈ B, w x ≤ ∑ x ∈ scan I l ∅, w x) : Rules I := by
  obtain ⟨S,s⟩ := ne
  refine ⟨down (empty_subset _) s,down,?_⟩
  intro A B a b lt
  by_contra! no
  let D := B \ A
  let Z := (A ∪ B)ᶜ
  have diff : ((A \ B).card : ℝ) < D.card := by
    exact_mod_cast card_sdiff_lt_card_sdiff_iff.mpr lt
  have pos : 0 < (D.card : ℝ) := lt_of_le_of_lt (by positivity) diff
  obtain ⟨t,tlo,thi⟩ := exists_between ((div_lt_one pos).mpr diff)
  have tp : 0 < t := lt_of_le_of_lt (by positivity) tlo
  have gain := (div_lt_iff₀ pos).mp tlo
  let w : E → ℝ := fun x => if x ∈ A then 1 else if x ∈ D then t else 0
  have wa : ∀ x ∈ A.toList, w x = 1 := by simp [w]; grind
  have wd : ∀ x ∈ D.toList, w x = t := by simp [w,D]; grind
  have wz : ∀ x ∈ Z.toList, w x = 0 := by simp [w,Z,D]; grind
  let L := A.toList ++ D.toList ++ Z.toList
  have nd : L.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨A.nodup_toList,D.nodup_toList,?_⟩,Z.nodup_toList,?_⟩
    all_goals intro x hx y hy eq; subst y; simp [D,Z] at hx hy; tauto
  have all : L.toFinset = univ := by ext; simp [L,D,Z]; tauto
  have ord : L.Pairwise (fun x y => w y ≤ w x) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨constantBlock w _ _ wa,constantBlock w _ _ wd,?_⟩,constantBlock w _ _ wz,?_⟩
    · intro x hx y hy
      rw [wa x hx,wd y hy]; exact thi.le
    · intro x hx y hy
      rw [wz y hy]
      rcases List.mem_append.mp hx with hx|hx
      · rw [wa x hx]; norm_num
      rw [wd x hx]; exact tp.le
  have opt := (best w (by intro x; unfold w; split_ifs <;> positivity) L nd all ord).2 B b
  have first : scan I A.toList ∅ = A := by
    simpa using takeAll down A.toList ∅ (by simpa)
  have second : scan I D.toList A = A := skipAll _ _ (by simpa [D] using no)
  have run : scan I L ∅ = scan I Z.toList A := by
    unfold L scan
    rw [List.foldl_append,List.foldl_append]
    unfold scan at first second
    rw [first,second]
  rw [run,zeroTail w _ _ wz] at opt
  have one (T : Finset E) (sub : T ⊆ A) : ∑ x ∈ T, w x = T.card := by
    calc
      _ = ∑ _x ∈ T, (1 : ℝ) := sum_congr rfl fun x hx => wa x (by simp [sub hx])
      _ = _ := by simp
  have val : ∑ x ∈ D, w x = t * D.card := by
    calc
      _ = ∑ _x ∈ D, t := sum_congr rfl fun x hx => wd x (by simp [hx])
      _ = _ := by simp [mul_comm]
  have splitB := sum_sdiff (f := w) (show A ∩ B ⊆ B from inter_subset_right)
  rw [show B \ (A ∩ B) = D by ext; simp [D],val,one _ inter_subset_left] at splitB
  rw [one A Subset.rfl,← splitB] at opt
  have k : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A B
  linarith

end Arche.Lessons.Matroids.GreedyConverse
