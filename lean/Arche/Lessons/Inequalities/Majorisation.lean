import Mathlib
noncomputable section
namespace Arche.Lessons.Inequalities.Majorisation
open Finset Matrix
variable {n : ℕ}
abbrev V (m : ℕ) := Fin m → ℝ
variable {x y : V n}
def down (x : V n) := x ∘ Tuple.sortDesc x
def Maj (x y : V n) := (∀ k, ∑ i ∈ Iic k, down x i ≤ ∑ i ∈ Iic k, down y i) ∧
  ∑ i, x i = ∑ i, y i
def mix (y : V n) (j l : Fin n) (t : ℝ) : V n :=
  fun i => t * y i + (1-t) * y (Equiv.swap j l i)
inductive Path : ℕ → V n → V n → Prop
  | done {m y} (p : Equiv.Perm (Fin n)) : Path m y (y ∘ p)
  | step {m y x j l t} (hne : j ≠ l) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (rest : Path m (mix y j l t) x) : Path (m+1) y x

lemma prefixes (h : ∀ k, ∑ i ∈ Iic k, x i ≤ ∑ i ∈ Iic k, y i) (j : Fin n) :
    ∑ i ∈ Iio j, x i ≤ ∑ i ∈ Iio j, y i := by
  by_cases e : (Iio j).Nonempty
  · have eq : Iio j = Iic ((Iio j).max' e) := by
      ext i
      rw [mem_Iic]
      exact (by
        constructor
        · exact fun hi => le_max' _ i hi
        · exact fun hi => mem_Iio.mpr (hi.trans_lt (mem_Iio.mp (max'_mem _ e))))
    rw [eq]
    exact h _
  simp [not_nonempty_iff_eq_empty.mp e]

def bad (x y : V n) := univ.filter (fun i => x i ≠ y i)

set_option maxHeartbeats 800000 in
lemma reach (m : ℕ) (x y : V n) (hx : Antitone x) (hy : Antitone y)
    (h : ∀ k, ∑ i ∈ Iic k, x i ≤ ∑ i ∈ Iic k, y i)
    (eq : ∑ i, x i = ∑ i, y i) (count : (bad x y).card ≤ m+1)
    (p r : Equiv.Perm (Fin n)) : Path m (y ∘ p) (x ∘ r) := by
  induction m using Nat.strong_induction_on generalizing y with
  | ind m ih =>
  let S := univ.filter (fun i => x i < y i)
  by_cases hs : S.Nonempty
  case neg =>
    have he : x = y := by
      have le (i) (_ : i ∈ univ) : y i ≤ x i :=
        le_of_not_gt fun hi => hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      funext i
      exact ((sum_eq_sum_iff_of_le le).mp eq.symm i (mem_univ _)).symm
    subst y
    simpa [Function.comp_def] using
      (Path.done (m := m) (y := x ∘ p) (r.trans p.symm))
  let j := S.max' hs
  have hj : x j < y j := (mem_filter.mp (max'_mem S hs)).2
  have after (i) (hi : j < i) : y i ≤ x i :=
    le_of_not_gt fun e => hi.not_ge (le_max' S i (mem_filter.mpr ⟨mem_univ _,e⟩))
  let T := univ.filter (fun i => j < i ∧ y i < x i)
  have ht : T.Nonempty := by
    by_contra ht
    have le (i) (hi : i ∈ univ \ Iio j) : x i ≤ y i := by
      have a : j ≤ i := le_of_not_gt (mt mem_Iio.mpr (mem_sdiff.mp hi).2)
      rcases a.eq_or_lt with rfl | lt
      · exact hj.le
      exact le_of_not_gt fun e => ht ⟨i,mem_filter.mpr ⟨mem_univ _,lt,e⟩⟩
    have d := sum_lt_sum le ⟨j,by simp,hj⟩
    rw [sum_sdiff_eq_sub (subset_univ _),sum_sdiff_eq_sub (subset_univ _)] at d
    linarith [prefixes h j]
  let l := T.min' ht
  obtain ⟨jl,hl⟩ := (mem_filter.mp (min'_mem T ht)).2
  change j < l at jl
  have mid (i) (a : j < i) (b : i < l) : x i = y i :=
    le_antisymm (le_of_not_gt fun e => b.not_ge
      (min'_le T i (mem_filter.mpr ⟨mem_univ _,a,e⟩))) (after i a)
  let d := min (y j - x j) (x l - y l)
  have dp : 0 < d := lt_min (by linarith) (by linarith)
  have dj : d ≤ y j - x j := min_le_left _ _
  have dl : d ≤ x l - y l := min_le_right _ _
  have gap := hx jl.le
  let z : V n := fun i => y i - (if i = j then d else 0) + (if i = l then d else 0)
  have zj : z j = y j - d := by simp [z,jl.ne]
  have zl : z l = y l + d := by simp [z,jl.ne']
  have off (i) (a : i ≠ j) (b : i ≠ l) : z i = y i := by simp [z,a,b]
  have hz : Antitone z := by
    intro a b ab
    rcases ab.eq_or_lt with rfl | ab
    · exact le_rfl
    have ya := hy ab.le
    by_cases aj : a = j
    · subst a
      rw [zj]
      rcases lt_trichotomy b l with bl|bl|bl
      · rw [off _ ab.ne' bl.ne,← mid _ ab bl]; linarith [hx ab.le]
      · rw [bl,zl]; linarith
      · rw [off _ ab.ne' bl.ne']; linarith [hy bl.le]
    by_cases bl : b = l
    · subst b
      rw [zl,off _ aj ab.ne]
      rcases lt_or_gt_of_ne aj with e|e
      · linarith [hy e.le]
      · rw [← mid _ e ab]; linarith [hx ab.le]
    have za : y a ≤ z a := by
      by_cases e : a = l
      · rw [e,zl]; linarith
      rw [off _ aj e]
    have zb : z b ≤ y b := by
      by_cases e : b = j
      · rw [e,zj]; linarith
      rw [off _ e bl]
    exact zb.trans (ya.trans za)
  have sums (s : Finset (Fin n)) : ∑ i ∈ s, z i =
      ∑ i ∈ s, y i - (if j ∈ s then d else 0) + (if l ∈ s then d else 0) := by
    simp [z,sum_add_distrib,sum_sub_distrib]
  have hzsum : ∑ i, x i = ∑ i, z i := by simp [sums,eq]
  have hzpre (k) : ∑ i ∈ Iic k, x i ≤ ∑ i ∈ Iic k, z i := by
    by_cases a : j ≤ k
    · by_cases b : l ≤ k
      · simpa [sums,a,b] using (show ∑ i ∈ Iic k, x i ≤ ∑ i ∈ Iic k, z i by
          rw [sums]; simpa [a,b] using h k)
      have le (i) (hi : i ∈ Iic k \ Iio j) : x i ≤ z i := by
        simp at hi
        rcases hi.2.eq_or_lt with rfl|e
        · rw [zj]; linarith
        have il := hi.1.trans_lt (lt_of_not_ge b)
        rw [off _ e.ne' il.ne,mid _ e il]
      have prev : ∑ i ∈ Iio j, z i = ∑ i ∈ Iio j, y i := by simp [sums,jl.not_gt]
      have u := sum_le_sum le
      have sub : Iio j ⊆ Iic k := fun i hi => mem_Iic.mpr ((mem_Iio.mp hi).le.trans a)
      rw [sum_sdiff_eq_sub sub,sum_sdiff_eq_sub sub] at u
      linarith [prefixes h j]
    rw [sums]; simpa [a,show ¬ l ≤ k from fun e => a (jl.le.trans e)] using h k
  have shrink : (bad x z).card < (bad x y).card := by
    apply card_lt_card
    simp only [ssubset_def,bad,subset_iff,mem_filter,mem_univ,true_and]
    constructor
    · intro i hi he
      exact hi (he.trans (off i (by rintro rfl; exact hj.ne he)
        (by rintro rfl; exact hl.ne he.symm)).symm)
    · intro hbad
      rcases le_total (y j - x j) (x l - y l) with e|e
      · exact hbad hj.ne (by rw [zj,show d = _ from min_eq_left e]; ring)
      · exact hbad hl.ne' (by rw [zl,show d = _ from min_eq_right e]; ring)
  have two : 1 < (bad x y).card :=
    one_lt_card.mpr ⟨j,by simp [bad,hj.ne],l,by simp [bad]; exact hl.ne',jl.ne⟩
  cases m with
  | zero => omega
  | succ m =>
    have den : 0 < y j - y l := by linarith
    let t := 1 - d / (y j - y l)
    have ht' : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one den).mpr (by linarith)),sub_le_self _ (by positivity)⟩
    refine Path.step (j := p.symm j) (l := p.symm l) (p.symm.injective.ne jl.ne) ht' ?_
    have move : mix (y ∘ p) (p.symm j) (p.symm l) t = z ∘ p := by
      funext i
      by_cases a : i = p.symm j
      · subst i
        simp [mix,zj,t]
        field_simp
        ring
      by_cases b : i = p.symm l
      · subst i
        simp [mix,zl,t]
        field_simp
        ring
      simp only [mix,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne a b,
        off _ (mt p.eq_symm_apply.mpr a) (mt p.eq_symm_apply.mpr b)]
      ring
    rw [move]
    exact ih m (by omega) z hz hzpre hzsum (by omega)

def DS (x y : V n) := ∃ D ∈ doublyStochastic ℝ (Fin n), D *ᵥ y = x
def Tests (x y : V n) := ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, f (x i) ≤ ∑ i, f (y i)

lemma transfers (h : Maj x y) : Path (n-1) y x := by
  have eq : ∑ i, down x i = ∑ i, down y i :=
    (Equiv.sum_comp (Tuple.sortDesc x) x).trans (h.2.trans (Equiv.sum_comp (Tuple.sortDesc y) y).symm)
  have a := reach (n-1) _ _ (Tuple.antitone_sortDesc x) (Tuple.antitone_sortDesc y) h.1 eq
    (by have u := card_le_univ (bad (down x) (down y)); rw [Fintype.card_fin] at u; unfold down at u; omega)
    (Tuple.sortDesc y).symm (Tuple.sortDesc x).symm
  simpa [Function.comp_def] using a

lemma stochastic {m} (h : Path m y x) : DS x y := by
  induction h with
  | done p => exact ⟨_,permMatrix_mem_doublyStochastic,permMatrix_mulVec p⟩
  | @step m y x j l t _ ht _ ih =>
    obtain ⟨D,hD,eq⟩ := ih
    have mem : t • (1 : Matrix (Fin n) (Fin n) ℝ) + (1-t) • (Equiv.swap j l).permMatrix ℝ ∈
        doublyStochastic ℝ (Fin n) :=
      convex_doublyStochastic (one_mem _) permMatrix_mem_doublyStochastic ht.1
        (sub_nonneg.mpr ht.2) (by ring)
    refine ⟨_,mul_mem hD mem,?_⟩
    rw [← mulVec_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,permMatrix_mulVec]
    exact eq

lemma jensen (h : DS x y) : Tests x y := by
  obtain ⟨D,hD,rfl⟩ := h
  obtain ⟨nn,row,col⟩ := mem_doublyStochastic_iff_sum.mp hD
  intro f hf
  calc
    _ ≤ ∑ i, ∑ j, D i j * f (y j) := by
      apply sum_le_sum
      intro i _
      exact hf.map_sum_le (fun j _ => nn i j) (row i) (fun j _ => Set.mem_univ (y j))
    _ = _ := by rw [sum_comm]; simp [← sum_mul,col]

lemma partialSums (h : Tests x y) : Maj x y := by
  have eq : ∑ i, x i = ∑ i, y i := by
    refine le_antisymm (h id (convexOn_id convex_univ)) ?_
    simpa using h (-id) (concaveOn_id convex_univ).neg
  refine ⟨fun k => ?_,eq⟩
  let c := down y k
  let f := fun t : ℝ => max (t-c) 0
  have cf : ConvexOn ℝ Set.univ f :=
    by simpa [f,sub_eq_add_neg,Pi.sup_def] using
      ((convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).add_const (-c)).sup (convexOn_const 0 convex_univ)
  have cut : ∑ i ∈ Iic k, (down x i - c) ≤ ∑ i ∈ Iic k, (down y i - c) := by
    calc
      _ ≤ ∑ i, f (down x i) := by
        refine (sum_le_sum (g := fun i => f (down x i)) (fun _ _ => le_max_left _ _)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
      _ = ∑ i, f (x i) := Equiv.sum_comp (Tuple.sortDesc x) (f ∘ x)
      _ ≤ ∑ i, f (y i) := h f cf
      _ = ∑ i, f (down y i) := (Equiv.sum_comp (Tuple.sortDesc y) (f ∘ y)).symm
      _ = _ := by
        rw [← univ_inter (Iic k),← sum_ite_mem]
        apply sum_congr rfl
        intro i _
        split
        · next hi => exact max_eq_left (sub_nonneg.mpr (Tuple.antitone_sortDesc y (mem_Iic.mp hi)))
        · next hi => exact max_eq_right (sub_nonpos.mpr (Tuple.antitone_sortDesc y
            (le_of_not_ge (mt mem_Iic.mpr hi))))
  rw [sum_sub_distrib,sum_sub_distrib] at cut
  linarith

/-- lin.inequalities.majorisation.proof. Four implications in cyclic order. -/
theorem hlp (x y : V n) : List.TFAE [Maj x y, Path (n-1) y x, DS x y, Tests x y] := by
  tfae_have 1 → 2 := transfers
  tfae_have 2 → 3 := stochastic
  tfae_have 3 → 4 := jensen
  tfae_have 4 → 1 := partialSums
  tfae_finish
end Arche.Lessons.Inequalities.Majorisation
