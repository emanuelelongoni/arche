import Mathlib

namespace Arche.Lessons.Voting.Shapley

open Finset
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N]

@[ext] structure Game (N : Type) where
  v : Finset N → ℝ
  empty : v ∅ = 0

def plus (g h : Game N) : Game N :=
  ⟨fun S => g.v S + h.v S, by simp [g.empty,h.empty]⟩

abbrev Value (N : Type) := Game N → N → ℝ

def alike (g : Game N) (i j : N) :=
  ∀ S : Finset N, i ∉ S → j ∉ S → g.v (insert i S) = g.v (insert j S)

structure Fair (f : Value N) : Prop where
  total : ∀ g, ∑ i, f g i = g.v univ
  symm : ∀ g i j, alike g i j → f g i = f g j
  null : ∀ g i, (∀ S, g.v (insert i S) = g.v S) → f g i = 0
  add : ∀ g h i, f (plus g h) i = f g i + f h i

abbrev Rank (N : Type) [Fintype N] := N ≃ Fin (Fintype.card N)

def first (r : Rank N) (k : ℕ) := univ.filter fun i => (r i).val < k

def gain (g : Game N) (i : N) (r : Rank N) :=
  g.v (insert i (first r (r i).val)) - g.v (first r (r i).val)

def mean (g : Game N) (i : N) : ℝ :=
  (∑ r : Rank N, gain g i r) / Fintype.card (Rank N)

lemma telescope (g : Game N) (r : Rank N) : ∑ i, gain g i r = g.v univ := by
  have next (i : N) : insert i (first r (r i).val) = first r ((r i).val+1) := by
    ext x
    simp [first, le_iff_eq_or_lt, ← Fin.ext_iff]
  let F := fun k => g.v (first r k)
  have step (i : N) : gain g i r = F ((r i).val+1) - F (r i).val := by
    unfold gain
    rw [next]
  have finish : first r (Fintype.card N) = univ := by
    ext x
    simp [first]
  simp_rw [step]
  rw [r.sum_comp (fun k => F (k.val+1) - F k.val),
    Fin.sum_univ_eq_sum_range (fun k => F (k+1) - F k), sum_range_sub]
  simp [F, finish, show first r 0 = ∅ by simp [first], g.empty]

def exchange (i j : N) : Rank N ≃ Rank N where
  toFun r := (Equiv.swap i j).trans r
  invFun r := (Equiv.swap i j).trans r
  left_inv r := by ext; simp
  right_inv r := by ext; simp

-- A cut before or after the arriving player either contains both players,
-- neither, or just one. In the last case use the symmetry hypothesis.
lemma cut (g : Game N) (i j : N) (h : alike g i j) (r : Rank N) (k : ℕ) :
    g.v (first r k) = g.v (first (exchange i j r) k) := by
  let S := (first r k).erase i |>.erase j
  have hi : i ∉ S := by simp [S]
  have hj : j ∉ S := by simp [S]
  have mem (x : N) : x ∈ first (exchange i j r) k ↔ Equiv.swap i j x ∈ first r k := by
    simp only [first, mem_filter, mem_univ, true_and]; rfl
  have fixed (x : N) (a : x ≠ i) (b : x ≠ j) :
      x ∈ first (exchange i j r) k ↔ x ∈ first r k := by
    rw [mem, Equiv.swap_apply_of_ne_of_ne a b]
  have mi := mem i
  have mj := mem j
  rw [Equiv.swap_apply_left] at mi
  rw [Equiv.swap_apply_right] at mj
  by_cases a : i ∈ first r k
  · by_cases b : j ∈ first r k
    · congr 1; ext x; grind
    · have l : first r k = insert i S := by ext; simp only [S,mem_insert,mem_erase]; grind
      have t : first (exchange i j r) k = insert j S := by
        ext; simp only [S,mem_insert,mem_erase]; grind
      rw [l,t,h S hi hj]
  · by_cases b : j ∈ first r k
    · have l : first r k = insert j S := by ext; simp only [S,mem_insert,mem_erase]; grind
      have t : first (exchange i j r) k = insert i S := by
        ext; simp only [S,mem_insert,mem_erase]; grind
      rw [l,t,h S hi hj]
    · congr 1; ext x; grind

lemma randomFair : Fair (mean (N := N)) := by
  constructor
  · intro g
    have : Nonempty (Rank N) := ⟨Fintype.equivFin N⟩
    rw [show (∑ i, mean g i) = _ from
      (sum_div univ (fun i => ∑ r, gain g i r) (Fintype.card (Rank N) : ℝ)).symm]
    rw [sum_comm]
    simp only [telescope, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  · intro g i j h
    have next (r : Rank N) (x : N) :
        insert x (first r (r x).val) = first r ((r x).val+1) := by
      ext y
      simp [first, le_iff_eq_or_lt, ← Fin.ext_iff]
    unfold mean
    rw [← (exchange i j).sum_comp (gain g j)]
    congr 1
    apply sum_congr rfl
    intro r _
    have pos : exchange i j r j = r i := by simp [exchange]
    unfold gain
    rw [next,next,pos,cut g i j h r,cut g i j h r (r i).val]
  · intro g i h
    simp [mean,gain,h]
  · intro g w i
    have linear (r : Rank N) : gain (plus g w) i r = gain g i r + gain w i r := by
      simp only [gain,plus]
      ring
    simp only [mean,linear,sum_add_distrib,add_div]

def simple (T : Finset N) (ne : T.Nonempty) (c : ℝ) : Game N :=
  ⟨fun S => if T ⊆ S then c else 0, by simp [ne.ne_empty]⟩

lemma share {f : Value N} (hf : Fair f) (T : Finset N) (ne : T.Nonempty)
    (c : ℝ) (i : N) :
    f (simple T ne c) i = if i ∈ T then c / T.card else 0 := by
  let u := simple T ne c
  have outside (j : N) (hj : j ∉ T) : f u j = 0 := by
    apply hf.null
    intro S
    have e : T ⊆ insert j S ↔ T ⊆ S := by
      simp only [subset_iff,mem_insert]
      grind
    simp [u,simple,e]
  by_cases hi : i ∈ T
  · have equal (j : N) (hj : j ∈ T) : f u j = f u i := by
      apply hf.symm
      intro S a b
      by_cases ji : j = i
      · rw [ji]
      have left : ¬ T ⊆ insert j S := fun h =>
        b ((mem_insert.mp (h hi)).resolve_left (Ne.symm ji))
      have right : ¬ T ⊆ insert i S := fun h =>
        a ((mem_insert.mp (h hj)).resolve_left ji)
      simp [u,simple,left,right]
    have total : (T.card : ℝ) * f u i = c := by
      calc
        _ = ∑ _j ∈ T, f u i := by simp
        _ = ∑ j ∈ T, f u j := sum_congr rfl fun j hj => (equal j hj).symm
        _ = ∑ j, f u j := sum_subset (subset_univ T) fun j _ => outside j
        _ = c := by rw [hf.total]; simp [u,simple]
    rw [ite_eq_left hi, eq_div_iff (by exact_mod_cast ne.card_pos.ne'), mul_comm]
    exact total
  · rw [ite_eq_right hi]
    exact outside i hi

lemma unique {f : Value N} (hf : Fair f) (i : N) (todo : Finset (Finset N))
    (g : Game N) (done : ∀ S ∉ todo, g.v S = 0)
    (ordered : ∀ S ∉ todo, ∀ T ∈ todo, S.card ≤ T.card) :
    f g i = mean g i := by
  classical
  induction todo using Finset.strongInductionOn generalizing g with
  | _ todo ih =>
    by_cases existsSet : todo.Nonempty
    · obtain ⟨T,ht,least⟩ := exists_min_image todo Finset.card existsSet
      have smaller : todo.erase T ⊂ todo := erase_ssubset ht
      have order' : ∀ S ∉ todo.erase T, ∀ U ∈ todo.erase T, S.card ≤ U.card := by
        intro S hs U hu
        have hu' := (mem_erase.mp hu).2
        by_cases e : S = T
        · exact e ▸ least U hu'
        exact ordered S (fun h => hs (mem_erase.mpr ⟨e,h⟩)) U hu'
      by_cases ne : T.Nonempty
      · let u := simple T ne (g.v T)
        let w : Game N := ⟨fun S => g.v S - u.v S, by rw [g.empty,u.empty,sub_zero]⟩
        have killed : w.v T = 0 := by simp [w,u,simple]
        have preserved : ∀ S ∉ todo.erase T, w.v S = 0 := by
          intro S hs
          by_cases e : S = T
          · exact e.symm ▸ killed
          have out : S ∉ todo := fun h => hs (mem_erase.mpr ⟨e,h⟩)
          have small := ordered S out T ht
          have no : ¬ T ⊆ S := fun sub => e (eq_of_subset_of_card_le sub small).symm
          simp [w,u,simple,no,done S out]
        have rest := ih _ smaller w preserved order'
        have same : f u i = mean u i :=
          (share hf T ne (g.v T) i).trans (share randomFair T ne (g.v T) i).symm
        have restore : plus w u = g := by
          ext S
          simp [plus,w]
        rw [← restore, hf.add, randomFair.add, rest, same]
      · apply ih _ smaller g _ order'
        intro S hs
        by_cases e : S = T
        · rw [e,not_nonempty_iff_eq_empty.mp ne,g.empty]
        exact done S (fun h => hs (mem_erase.mpr ⟨e,h⟩))
    · have zero (S : Finset N) := done S (fun h => existsSet ⟨S,h⟩)
      have null : ∀ S, g.v (insert i S) = g.v S := fun S => by rw [zero,zero]
      rw [hf.null g i null,randomFair.null g i null]

/-- comb.choices.shapley.proof: the uniform arrival mean satisfies all four
conditions and any value satisfying them equals that mean. -/
theorem shapley : Fair (mean (N := N)) ∧ ∀ f : Value N, Fair f → f = mean := by
  refine ⟨randomFair, fun f hf => ?_⟩
  funext g i
  exact unique hf i univ g (by simp) (by simp)

end
end Arche.Lessons.Voting.Shapley
