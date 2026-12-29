import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Enumerate
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite

/-- Enumerate all subsets by retaining or discarding each entry.
When started on an increasing list this gives increasing lists. -/
def sets (xs : List ℕ) := xs.foldr (fun x acc => acc ++ acc.map (x :: ·)) ([[]] : List (List ℕ))

lemma mem_sets (xs ys : List ℕ) : ys ∈ sets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [sets]
  | cons x xs ih =>
    change ys ∈ sets xs ++ (sets xs).map (x :: ·) ↔ _
    rw [List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    simp only [ih]
    grind

def base (N : ℕ) := (List.range N).map Nat.succ

lemma base_mem (N x : ℕ) : x ∈ base N ↔ x ∈ Finset.Icc 1 N := by
  simp only [base,List.mem_map,List.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  intro h
  exact ⟨x-1,by omega,by omega⟩

lemma sorted {N : ℕ} {l : List ℕ} (h : l.Sublist (base N)) : l.SortedLT := by
  apply List.sortedLT_iff_pairwise.mpr
  apply List.Pairwise.sublist h
  unfold base
  rw [List.pairwise_map]
  simpa only [Nat.succ_lt_succ_iff] using (List.pairwise_lt_range (n := N))

lemma repr {l : List ℕ} {S : Finset ℕ} (a : ∀ x ∈ S, x ∈ l) :
    ∃ t ∈ sets l, t.toFinset = S := by
  refine ⟨l.filter (fun x => x ∈ S),(mem_sets _ _).mpr List.filter_sublist,?_⟩
  ext x
  simp
  exact fun h => a x h

/-- All words of the given length over the c colours, one digit for
each enumerated subset. -/
def words (c L : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun _ W => (List.range c).flatMap (fun x => W.map (x :: ·))) L

lemma word {c L : ℕ} {u : List ℕ} :
    u ∈ words c L ↔ u.length = L ∧ ∀ x ∈ u, x < c := by
  induction L generalizing u with
  | zero =>
    change u ∈ ([[]] : List (List ℕ)) ↔ _
    cases u <;> simp
  | succ L ih =>
    change u ∈ (List.range c).flatMap (fun x => (words c L).map (x :: ·)) ↔ _
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,ih]
    constructor
    · rintro ⟨x,hx,t,⟨a,b⟩,rfl⟩
      simp [a,hx]
      exact b
    intro h
    cases u with
    | nil => simp at h
    | cons x t =>
      simp only [List.length_cons,Nat.succ.injEq,List.forall_mem_cons] at h
      exact ⟨x,h.2.1,t,⟨h.1,h.2.2⟩,rfl⟩

def digit (N : ℕ) (u S : List ℕ) := u.getD ((sets (base N)).idxOf S) 0

def check (r c m N : ℕ) :=
  ∀ u ∈ words c (sets (base N)).length,
    ∃ Y ∈ sets (base N), m ≤ Y.length ∧ (∃ i ∈ Y, i ≤ Y.length) ∧
      ∃ d ∈ List.range c, ∀ S ∈ sets Y, S.length ≠ r ∨ digit N u S = d

lemma digit_lt {N c : ℕ} {u S : List ℕ} (hu : u ∈ words c (sets (base N)).length)
    (hs : S ∈ sets (base N)) : digit N u S < c := by
  obtain ⟨len,bd⟩ := word.mp hu
  have a : (sets (base N)).idxOf S < u.length := len.symm ▸ List.idxOf_lt_length_iff.mpr hs
  rw [digit,List.getD_eq_getElem _ _ a]
  exact bd _ (List.getElem_mem _)

lemma digit_map {N : ℕ} {S : List ℕ} (f : List ℕ → ℕ) (hs : S ∈ sets (base N)) :
    digit N ((sets (base N)).map f) S = f S := by
  have h := List.idxOf_lt_length_iff.mpr hs
  rw [digit,List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h),List.getElem_map,
    List.getElem_idxOf h]
/-- A word and a colouring give the same answer when read at the
sorted sublists. The length and the minimum conditions are kept
separate. -/
theorem correct (r c m N : ℕ) : check r c m N ↔ Forces r c m N := by
  constructor
  · intro test f
    let color := fun S : List ℕ => (f S.toFinset).val
    let u := (sets (base N)).map color
    have hu : u ∈ words c (sets (base N)).length := by
      refine word.mpr ⟨List.length_map _,?_⟩
      intro x hx
      obtain ⟨S,_,rfl⟩ := List.mem_map.mp hx
      exact (f S.toFinset).isLt
    obtain ⟨Y,hY,large,⟨i,hi,low⟩,d,hd,all⟩ := test u hu
    have ys := (mem_sets _ _).mp hY
    have card := List.toFinset_card_of_nodup (sorted ys).nodup
    have mem := List.mem_toFinset.mpr hi
    have ne : Y.toFinset.Nonempty := ⟨i,mem⟩
    refine ⟨Y.toFinset,?_,by rwa [card],⟨ne,?_⟩,⟨d,List.mem_range.mp hd⟩,?_⟩
    · intro a ha
      exact (base_mem _ _).mp (ys.subset (List.mem_toFinset.mp ha))
    · rw [card]
      exact (Finset.min'_le _ _ mem).trans low
    intro S ss cs
    obtain ⟨t,ht,et⟩ := repr (l := Y) (S := S)
      (fun x hx => List.mem_toFinset.mp (ss hx))
    have st := ((mem_sets _ _).mp ht).trans ys
    have lt : t.length = r := by
      rw [← List.toFinset_card_of_nodup (sorted st).nodup,et,cs]
    have e := (all t ht).resolve_left (not_not.mpr lt)
    unfold u at e
    rw [digit_map color ((mem_sets _ _).mpr st)] at e
    apply Fin.ext
    unfold color at e
    rwa [et] at e
  intro force u hu
  let rep (S : Finset ℕ) := (base N).filter (fun x => x ∈ S)
  let f (S : Finset ℕ) : Fin c :=
    ⟨digit N u (rep S),digit_lt hu ((mem_sets _ _).mpr List.filter_sublist)⟩
  obtain ⟨Y,sub,long,⟨ne,low⟩,d,mono⟩ := force f
  obtain ⟨l,hl,el⟩ := repr (l := base N) (S := Y) (fun x hx => (base_mem _ _).mpr (sub hx))
  have sl := (mem_sets _ _).mp hl
  have card : l.length = Y.card := by
    rw [← List.toFinset_card_of_nodup (sorted sl).nodup,el]
  refine ⟨l,hl,by rwa [card],⟨Y.min' ne,?_,by rwa [card]⟩,d.val,List.mem_range.mpr d.isLt,?_⟩
  · rw [← List.mem_toFinset,el]
    exact Finset.min'_mem _ _
  intro t ht
  by_cases a : t.length = r
  · right
    have tl := (mem_sets _ _).mp ht
    have st := tl.trans sl
    have ss : t.toFinset ⊆ Y := by
      rw [← el]
      intro x hx
      exact List.mem_toFinset.mpr (tl.subset (List.mem_toFinset.mp hx))
    have ct : t.toFinset.card = r := (List.toFinset_card_of_nodup (sorted st).nodup).trans a
    have e : rep t.toFinset = t := by
      apply (sorted (N := N) (l := rep t.toFinset) List.filter_sublist).eq_of_mem_iff (sorted st)
      intro x
      simp only [rep,List.mem_filter,decide_eq_true_eq,List.mem_toFinset]
      exact and_iff_right_of_imp (fun h => st.subset h)
    have z := congrArg Fin.val (mono _ (Finset.coe_subset.mpr ss) ct)
    change digit N u (rep t.toFinset) = d.val at z
    rwa [e] at z
  exact Or.inl a

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Enumerate
