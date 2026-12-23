import Arche.Lessons.TableauxAndPaths.Shared
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The hook length formula by the walk of Greene, Nijenhuis and Wilf. -/

namespace Arche.Lessons.TableauxAndPaths.HookWalk
open Finset Shared

variable {lam : YoungDiagram} {x p e : ℕ × ℕ}

/-! ### The walk -/

/-- The other boxes of the hook of `x`. -/
def next (lam : YoungDiagram) (x : ℕ × ℕ) : Finset (ℕ × ℕ) := (hook lam x).erase x

lemma mem_next : p ∈ next lam x ↔
    p ∈ lam ∧ ((p.1 = x.1 ∧ x.2 < p.2) ∨ (p.2 = x.2 ∧ x.1 < p.1)) := by
  simp only [next, hook, mem_erase, mem_filter, YoungDiagram.mem_cells, ne_eq, Prod.ext_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> try exact h.2.1
  · omega
  · omega
  · exact ⟨h.1, by omega⟩

lemma card_next (hx : x ∈ lam) : (#(next lam x) : ℝ) = h lam x - 1 := by
  have m : x ∈ hook lam x :=
    mem_filter.mpr ⟨(lam.mem_cells _).mpr hx, Or.inl ⟨rfl, le_rfl⟩⟩
  rw [next, card_erase_of_mem m, Nat.cast_pred (card_pos.mpr ⟨x, m⟩)]
  rfl

/-- The corners are the boxes without another box in the hook. -/
lemma next_nonempty (hx : x ∈ lam) : (next lam x).Nonempty ↔ x ∉ corners lam := by
  constructor
  · rintro ⟨p, hp⟩ hc
    obtain ⟨m, q⟩ := mem_next.mp hp
    have := corner_max hc m ⟨by omega, by omega⟩
    subst this
    omega
  · intro hc
    rw [mem_corners] at hc
    by_cases r : (x.1, x.2+1) ∈ lam
    · exact ⟨_, mem_next.mpr ⟨r, Or.inl ⟨rfl, Nat.lt_succ_self _⟩⟩⟩
    · have d : (x.1+1, x.2) ∈ lam := by
        by_contra d
        exact hc ⟨hx, r, d⟩
      exact ⟨_, mem_next.mpr ⟨d, Or.inr ⟨rfl, Nat.lt_succ_self _⟩⟩⟩

/-- A corner is a box whose hook has size `1`. -/
lemma corner_iff (hx : x ∈ lam) : x ∈ corners lam ↔ h lam x = 1 := by
  have a := next_nonempty hx
  have b := card_next hx
  have c := h_pos hx
  rw [← card_pos] at a
  constructor
  · intro hc
    have : #(next lam x) = 0 := by
      by_contra q
      exact a.mp (Nat.pos_of_ne_zero q) hc
    rw [this, Nat.cast_zero] at b
    have : (h lam x : ℝ) = 1 := by linarith
    exact_mod_cast this
  · intro hc
    by_contra q
    have := a.mpr q
    rw [hc, Nat.cast_one, sub_self] at b
    have : #(next lam x) = 0 := by exact_mod_cast b
    omega

lemma next_measure (hp : p ∈ next lam x) :
    lam.colLen 0 + lam.rowLen 0 - (p.1 + p.2) < lam.colLen 0 + lam.rowLen 0 - (x.1 + x.2) := by
  obtain ⟨m, q⟩ := mem_next.mp hp
  have a := YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le p.2) m)
  have b := YoungDiagram.mem_iff_lt_rowLen.mp (lam.up_left_mem (Nat.zero_le p.1) le_rfl m)
  omega

/-- All boxes of `s` with the same probability `1/|s|`. -/
noncomputable def uniform (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) : PMF (ℕ × ℕ) :=
  PMF.ofFinset (fun a => if a ∈ s then (#s : ENNReal)⁻¹ else 0) s
    (by
      rw [sum_congr rfl fun a ha => ite_eq_left ha, sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
        (ENNReal.natCast_ne_top _))
    (fun _ ha => ite_eq_right ha)

lemma uniform_mem {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) (hp : p ∈ s) :
    uniform s hs p = (#s : ENNReal)⁻¹ := ite_eq_left hp

lemma uniform_notMem {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) (hp : p ∉ s) :
    uniform s hs p = 0 := ite_eq_right hp

lemma uniform_support {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) (hp : p ∈ (uniform s hs).support) :
    p ∈ s := by
  by_contra q
  exact ((PMF.mem_support_iff _ _).mp hp) (uniform_notMem hs q)

open scoped Classical in
/-- The distribution of the path of the walk that starts in `x`: as long as the box is not a corner,
choose one of the other boxes of its hook with equal probabilities and go there. -/
noncomputable def walk (lam : YoungDiagram) (x : ℕ × ℕ) : PMF (List (ℕ × ℕ)) :=
  if hne : (next lam x).Nonempty then
    (uniform (next lam x) hne).bindOnSupport
      fun p _ => (walk lam p).map (x :: ·)
  else PMF.pure [x]
termination_by lam.colLen 0 + lam.rowLen 0 - (x.1 + x.2)
decreasing_by exact next_measure (uniform_support hne (by assumption))

lemma walk_step (hne : (next lam x).Nonempty) : walk lam x =
    (uniform (next lam x) hne).bind fun p => (walk lam p).map (x :: ·) := by
  rw [walk, dite_eq_left hne, PMF.bindOnSupport_eq_bind]

lemma walk_stop (hx : x ∈ corners lam) : walk lam x = PMF.pure [x] := by
  rw [walk, dite_eq_right fun q => (next_nonempty (mem_corners.mp hx).1).mp q hx]

/-- The probability of a set of paths. -/
noncomputable def pr (W : PMF (List (ℕ × ℕ))) (S : Set (List (ℕ × ℕ))) : ℝ :=
  (W.toOuterMeasure S).toReal

lemma pr_finite (W : PMF (List (ℕ × ℕ))) (S : Set (List (ℕ × ℕ))) : W.toOuterMeasure S ≠ ⊤ := by
  have a : W.toOuterMeasure S ≤ W.toOuterMeasure Set.univ := MeasureTheory.measure_mono
    (Set.subset_univ S)
  have b : W.toOuterMeasure Set.univ = 1 :=
    (W.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  exact ne_top_of_le_ne_top (b ▸ ENNReal.one_ne_top) a

lemma pr_congr {W : PMF (List (ℕ × ℕ))} {S T : Set (List (ℕ × ℕ))}
    (st : ∀ w ∈ W.support, w ∈ S ↔ w ∈ T) : pr W S = pr W T := by
  unfold pr
  congr 1
  apply W.toOuterMeasure_apply_eq_of_inter_support_eq
  ext w
  exact and_congr_left (st w)

lemma pr_zero {W : PMF (List (ℕ × ℕ))} {S : Set (List (ℕ × ℕ))}
    (st : ∀ w ∈ W.support, w ∉ S) : pr W S = 0 := by
  rw [pr_congr (T := ∅) fun w hw => iff_of_false (st w hw) (Set.notMem_empty w)]
  simp [pr]

/-- The probabilities of finitely many cases add up. -/
lemma pr_cases {ι : Type*} [DecidableEq ι] (W : PMF (List (ℕ × ℕ))) (S : Set (List (ℕ × ℕ)))
    (T : Finset ι) (φ : List (ℕ × ℕ) → ι) (st : ∀ w ∈ W.support, w ∈ S → φ w ∈ T) :
    pr W S = ∑ i ∈ T, pr W {w | w ∈ S ∧ φ w = i} := by
  classical
  unfold pr
  rw [← ENNReal.toReal_sum fun i _ => pr_finite W _]
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
  apply tsum_congr
  intro w
  by_cases hs : w ∈ S ∧ w ∈ W.support
  · rw [Set.indicator_of_mem hs.1, sum_eq_single (φ w)]
    · rw [Set.indicator_of_mem]; exact ⟨hs.1, rfl⟩
    · intro i _ ne
      exact Set.indicator_of_notMem (fun q : w ∈ S ∧ φ w = i => ne q.2.symm) _
    · intro q
      exact absurd (st w hs.2 hs.1) q
  · have z : ∀ A : Set (List (ℕ × ℕ)), (w ∈ A → w ∈ S) → A.indicator W w = 0 := by
      intro A ha
      by_cases q : w ∈ A
      · rw [Set.indicator_of_mem q]
        by_contra n
        exact hs ⟨ha q, (W.mem_support_iff w).mpr n⟩
      · exact Set.indicator_of_notMem q _
    rw [z S id]
    exact (sum_eq_zero fun i _ => z _ fun q : w ∈ S ∧ φ w = _ => q.1).symm

/-- The first box is chosen from `s` with equal probabilities. -/
lemma pr_uniform (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) (g : ℕ × ℕ → PMF (List (ℕ × ℕ)))
    (S : Set (List (ℕ × ℕ))) :
    pr ((uniform s hs).bind g) S = (∑ q ∈ s, pr (g q) S) / #s := by
  unfold pr
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_sum (s := s), ENNReal.toReal_sum, sum_div]
  · apply sum_congr rfl
    intro q hq
    rw [uniform_mem hs hq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul]
  · intro q hq
    rw [uniform_mem hs hq]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')) (pr_finite _ _)
  · intro q hq
    rw [uniform_notMem hs hq, zero_mul]

/-- The first jump. -/
lemma first_jump (hx : x ∈ lam) (hc : x ∉ corners lam) (S : Set (List (ℕ × ℕ))) :
    pr (walk lam x) S =
      (∑ p ∈ next lam x, pr (walk lam p) {w | x :: w ∈ S}) / (h lam x - 1) := by
  rw [walk_step ((next_nonempty hx).mpr hc), pr_uniform, card_next hx]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold pr
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- What every path from `x` satisfies: it goes to the right and down, and it ends in a corner. -/
def Good (lam : YoungDiagram) (x : ℕ × ℕ) (w : List (ℕ × ℕ)) :=
  x ∈ w ∧ (∀ q ∈ w, x ≤ q) ∧
    ∃ e ∈ corners lam, w.getLast? = some e ∧ e ∈ w ∧ ∀ q ∈ w, q ≤ e

lemma next_le (hp : p ∈ next lam x) : x ≤ p := by
  have := (mem_next.mp hp).2
  exact ⟨by omega, by omega⟩

lemma path_good (x : ℕ × ℕ) (hx : x ∈ lam) : ∀ w ∈ (walk lam x).support, Good lam x w := by
  intro w hw
  by_cases hc : x ∈ corners lam
  · rw [walk_stop hc, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨by simp, by simp, x, hc, by simp, by simp, by simp⟩
  · have hne := (next_nonempty hx).mpr hc
    rw [walk_step hne, PMF.mem_support_bind_iff] at hw
    obtain ⟨p, hp, hw⟩ := hw
    have hp := uniform_support hne hp
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    have := next_measure hp
    obtain ⟨a, b, e, he, l, m, u⟩ := path_good p (mem_next.mp hp).1 v hv
    have le := next_le hp
    refine ⟨by simp, ?_, e, he, by simp [List.getLast?_cons, l], by simp [m], ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact le.trans (b q hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le.trans (u p a)
      · exact u q hq
termination_by lam.colLen 0 + lam.rowLen 0 - (x.1 + x.2)

/-! ### Step 2. The probability of a walk -/

/-- The rows and the columns that a path visits. -/
def rows (w : List (ℕ × ℕ)) : Finset ℕ := (w.map Prod.fst).toFinset
def cols (w : List (ℕ × ℕ)) : Finset ℕ := (w.map Prod.snd).toFinset

/-- The path visits exactly the rows in `I` and the columns in `J` and ends in `e`. -/
def Visits (e : ℕ × ℕ) (I J : Finset ℕ) : Set (List (ℕ × ℕ)) :=
  {w | w.getLast? = some e ∧ rows w = I ∧ cols w = J}

lemma Good.rows_min {w : List (ℕ × ℕ)} (g : Good lam x w) :
    x.1 ∈ rows w ∧ ∀ i ∈ rows w, x.1 ≤ i := by
  simp only [rows, List.mem_toFinset, List.mem_map]
  refine ⟨⟨x, g.1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (g.2.1 q hq).1

lemma Good.cols_min {w : List (ℕ × ℕ)} (g : Good lam x w) :
    x.2 ∈ cols w ∧ ∀ i ∈ cols w, x.2 ≤ i := by
  simp only [cols, List.mem_toFinset, List.mem_map]
  refine ⟨⟨x, g.1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (g.2.1 q hq).2

lemma getLast_cons {w : List (ℕ × ℕ)} (g : Good lam p w) :
    (x :: w).getLast? = w.getLast? := by
  obtain ⟨-, -, e, -, l, -⟩ := g
  simp [List.getLast?_cons, l]

variable {I J : Finset ℕ} {a b : ℕ}

/-- After a jump to the right the walk must visit the rows `I` and the columns `J` without `b`. -/
lemma jump_right (hp : p ∈ lam) (h1 : p.1 = a) (h2 : b < p.2) (hb : b ∈ J) :
    pr (walk lam p) {w | (a, b) :: w ∈ Visits e I J} =
      pr (walk lam p) (Visits e I (J.erase b)) := by
  apply pr_congr
  intro w hw
  have g := path_good p hp w hw
  have r := g.rows_min
  have c := g.cols_min
  have nb : b ∉ cols w := fun q => absurd (c.2 b q) (by omega)
  have x : rows ((a, b) :: w) = rows w := by
    simp only [rows, List.map_cons, List.toFinset_cons]
    exact insert_eq_of_mem (h1 ▸ r.1)
  have y : cols ((a, b) :: w) = insert b (cols w) := by
    simp only [cols, List.map_cons, List.toFinset_cons]
  change ((a, b) :: w).getLast? = some e ∧ _ ∧ _ ↔ w.getLast? = some e ∧ _ ∧ _
  rw [getLast_cons g, x, y]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro rfl; rw [erase_insert nb]
  · intro q; rw [q, insert_erase hb]

lemma jump_down (hp : p ∈ lam) (h1 : p.2 = b) (h2 : a < p.1) (ha : a ∈ I) :
    pr (walk lam p) {w | (a, b) :: w ∈ Visits e I J} =
      pr (walk lam p) (Visits e (I.erase a) J) := by
  apply pr_congr
  intro w hw
  have g := path_good p hp w hw
  have r := g.rows_min
  have c := g.cols_min
  have nb : a ∉ rows w := fun q => absurd (r.2 a q) (by omega)
  have x : cols ((a, b) :: w) = cols w := by
    simp only [cols, List.map_cons, List.toFinset_cons]
    exact insert_eq_of_mem (h1 ▸ c.1)
  have y : rows ((a, b) :: w) = insert a (rows w) := by
    simp only [rows, List.map_cons, List.toFinset_cons]
  change ((a, b) :: w).getLast? = some e ∧ _ ∧ _ ↔ w.getLast? = some e ∧ _ ∧ _
  rw [getLast_cons g, x, y]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro rfl; rw [erase_insert nb]
  · intro q; rw [q, insert_erase ha]

/-- A walk visits exactly `I` and `J` only if it starts in the smallest row and column. -/
lemma wrong_start (hp : p ∈ lam)
    (ne : ¬ ((p.1 ∈ I ∧ ∀ i ∈ I, p.1 ≤ i) ∧ (p.2 ∈ J ∧ ∀ j ∈ J, p.2 ≤ j))) :
    pr (walk lam p) (Visits e I J) = 0 := by
  apply pr_zero
  rintro w hw ⟨-, rfl, rfl⟩
  have g := path_good p hp w hw
  exact ne ⟨g.rows_min, g.cols_min⟩

lemma smallest {S : Finset ℕ} (hS : S.Nonempty) : ∃ d ∈ S, ∀ j ∈ S, d ≤ j :=
  ⟨S.min' hS, S.min'_mem hS, fun j hj => S.min'_le j hj⟩

/-- The value claimed in step 2. -/
noncomputable def value (lam : YoungDiagram) (e : ℕ × ℕ) (I J : Finset ℕ) : ℝ :=
  (∏ i ∈ I.erase e.1, 1 / ((h lam (i, e.2) : ℝ) - 1)) *
    ∏ j ∈ J.erase e.2, 1 / ((h lam (e.1, j) : ℝ) - 1)

lemma mem_col (he : e ∈ corners lam) {i : ℕ} (hi : i ≤ e.1) : (i, e.2) ∈ lam :=
  lam.up_left_mem hi le_rfl (mem_corners.mp he).1

lemma mem_row (he : e ∈ corners lam) {j : ℕ} (hj : j ≤ e.2) : (e.1, j) ∈ lam :=
  lam.up_left_mem le_rfl hj (mem_corners.mp he).1

/-- Row `α` ends in column `β`, and column `β` ends in row `α`. -/
lemma corner_ends (he : e ∈ corners lam) :
    lam.rowLen e.1 = e.2+1 ∧ lam.colLen e.2 = e.1+1 := by
  obtain ⟨m, r, d⟩ := mem_corners.mp he
  have m1 := YoungDiagram.mem_iff_lt_rowLen.mp m
  have m2 := YoungDiagram.mem_iff_lt_colLen.mp m
  rw [YoungDiagram.mem_iff_lt_rowLen] at r
  rw [YoungDiagram.mem_iff_lt_colLen] at d
  omega

/-- `h_{aβ} + h_{αb} = h_{ab} + 1`. -/
lemma hook_sum (he : e ∈ corners lam) (ha : a ≤ e.1) (hb : b ≤ e.2) :
    h lam (a, e.2) + h lam (e.1, b) = h lam (a, b) + 1 := by
  have := h_eq (mem_col he ha)
  have := h_eq (mem_row he hb)
  have := h_eq (lam.up_left_mem ha hb (mem_corners.mp he).1)
  have := corner_ends he
  omega

lemma col_pos (he : e ∈ corners lam) (ha : a < e.1) : (0 : ℝ) < h lam (a, e.2) - 1 := by
  have := h_eq (mem_col he ha.le)
  have := YoungDiagram.mem_iff_lt_rowLen.mp (mem_col he ha.le)
  have := corner_ends he
  have : 1 < h lam (a, e.2) := by omega
  exact sub_pos.mpr (by exact_mod_cast this)

lemma row_pos (he : e ∈ corners lam) (hb : b < e.2) : (0 : ℝ) < h lam (e.1, b) - 1 := by
  have := h_eq (mem_row he hb.le)
  have := YoungDiagram.mem_iff_lt_colLen.mp (mem_row he hb.le)
  have := corner_ends he
  have : 1 < h lam (e.1, b) := by omega
  exact sub_pos.mpr (by exact_mod_cast this)

lemma value_row (he : e ∈ corners lam) (ha : a ∈ I) (lt : a < e.1) :
    value lam e (I.erase a) J = (h lam (a, e.2) - 1) * value lam e I J := by
  have := col_pos he lt
  unfold value
  rw [erase_right_comm, ← mul_prod_erase (I.erase e.1) _ (mem_erase.mpr ⟨lt.ne, ha⟩)]
  field_simp

lemma value_col (he : e ∈ corners lam) (hb : b ∈ J) (lt : b < e.2) :
    value lam e I (J.erase b) = (h lam (e.1, b) - 1) * value lam e I J := by
  have := row_pos he lt
  unfold value
  rw [erase_right_comm, ← mul_prod_erase (J.erase e.2) _ (mem_erase.mpr ⟨lt.ne, hb⟩)]
  field_simp

/-- The jumps to the right: only the one to the next column in `J` contributes. -/
lemma right_sum (he : e ∈ corners lam) (ha : a ∈ I ∧ ∀ i ∈ I, a ≤ i)
    (hb : b ∈ J ∧ ∀ j ∈ J, b ≤ j) (hi : ∀ i ∈ I, i ≤ e.1) (hj : ∀ j ∈ J, j ≤ e.2)
    (heJ : e.2 ∈ J) (v : ℝ)
    (ih : ∀ d, d ∈ J.erase b → (∀ j ∈ J.erase b, d ≤ j) →
      pr (walk lam (a, d)) (Visits e I (J.erase b)) = v) (z : b = e.2 → v = 0) :
    ∑ p ∈ next lam (a, b) with p.1 = a ∧ b < p.2,
      pr (walk lam p) {w | (a, b) :: w ∈ Visits e I J} = v := by
  have simple : ∀ p ∈ (next lam (a, b)).filter (fun p => p.1 = a ∧ b < p.2),
      pr (walk lam p) {w | (a, b) :: w ∈ Visits e I J} =
        pr (walk lam p) (Visits e I (J.erase b)) := by
    intro p hp
    obtain ⟨m, q⟩ := mem_filter.mp hp
    exact jump_right (mem_next.mp m).1 q.1 q.2 hb.1
  rw [sum_congr rfl simple]
  by_cases last : b = e.2
  · rw [z last]
    apply sum_eq_zero
    intro p hp
    obtain ⟨m, q⟩ := mem_filter.mp hp
    apply wrong_start (mem_next.mp m).1
    rintro ⟨-, c, -⟩
    have := hj _ (mem_erase.mp c).2
    omega
  · have hne : (J.erase b).Nonempty := ⟨e.2, mem_erase.mpr ⟨fun q => last q.symm, heJ⟩⟩
    obtain ⟨d, dm, dl⟩ := smallest hne
    have dJ := mem_erase.mp dm
    have bd : b < d := lt_of_le_of_ne (hb.2 d dJ.2) dJ.1.symm
    have hd : (a, d) ∈ lam := lam.up_left_mem (hi a ha.1) (hj d dJ.2) (mem_corners.mp he).1
    rw [sum_eq_single (a, d)]
    · exact ih d dm dl
    · intro p hp ne
      obtain ⟨m, q⟩ := mem_filter.mp hp
      apply wrong_start (mem_next.mp m).1
      rintro ⟨-, c, u⟩
      exact ne (Prod.ext q.1 (le_antisymm (u d dm) (dl _ c)))
    · intro no
      have m : (a, d) ∈ next lam (a, b) := mem_next.mpr ⟨hd, Or.inl ⟨rfl, bd⟩⟩
      exact absurd (mem_filter.mpr ⟨m, rfl, bd⟩) no

/-- The jumps down: only the one to the next row in `I` contributes. -/
lemma down_sum (he : e ∈ corners lam) (ha : a ∈ I ∧ ∀ i ∈ I, a ≤ i)
    (hb : b ∈ J ∧ ∀ j ∈ J, b ≤ j) (hi : ∀ i ∈ I, i ≤ e.1) (hj : ∀ j ∈ J, j ≤ e.2)
    (heI : e.1 ∈ I) (v : ℝ)
    (ih : ∀ d, d ∈ I.erase a → (∀ j ∈ I.erase a, d ≤ j) →
      pr (walk lam (d, b)) (Visits e (I.erase a) J) = v) (z : a = e.1 → v = 0) :
    ∑ p ∈ next lam (a, b) with ¬ (p.1 = a ∧ b < p.2),
      pr (walk lam p) {w | (a, b) :: w ∈ Visits e I J} = v := by
  have down : ∀ p ∈ (next lam (a, b)).filter (fun p => ¬ (p.1 = a ∧ b < p.2)),
      p ∈ lam ∧ p.2 = b ∧ a < p.1 := by
    intro p hp
    obtain ⟨m, q⟩ := mem_filter.mp hp
    obtain ⟨m, r⟩ := mem_next.mp m
    exact ⟨m, r.resolve_left q⟩
  rw [sum_congr rfl fun p hp => jump_down (down p hp).1 (down p hp).2.1 (down p hp).2.2 ha.1]
  by_cases last : a = e.1
  · rw [z last]
    apply sum_eq_zero
    intro p hp
    obtain ⟨m, q⟩ := down p hp
    apply wrong_start m
    rintro ⟨⟨c, -⟩, -⟩
    have := hi _ (mem_erase.mp c).2
    omega
  · have hne : (I.erase a).Nonempty := ⟨e.1, mem_erase.mpr ⟨fun q => last q.symm, heI⟩⟩
    obtain ⟨d, dm, dl⟩ := smallest hne
    have dI := mem_erase.mp dm
    have ad : a < d := lt_of_le_of_ne (ha.2 d dI.2) dI.1.symm
    have hd : (d, b) ∈ lam := lam.up_left_mem (hi d dI.2) (hj b hb.1) (mem_corners.mp he).1
    rw [sum_eq_single (d, b)]
    · exact ih d dm dl
    · intro p hp ne
      obtain ⟨m, q⟩ := down p hp
      apply wrong_start m
      rintro ⟨⟨c, u⟩, -⟩
      exact ne (Prod.ext (le_antisymm (u d dm) (dl _ c)) q.1)
    · intro no
      have m : (d, b) ∈ next lam (a, b) := mem_next.mpr ⟨hd, Or.inr ⟨rfl, ad⟩⟩
      exact absurd (mem_filter.mpr ⟨m, fun q => lt_irrefl _ q.2⟩) no

/-- Step 2. A walk that starts in `(a, b)` visits exactly the rows in `I` and the columns in `J`
and ends in the corner `e = (α, β)` with the probability `p(I, J)`. -/
theorem visits (he : e ∈ corners lam) : ∀ (n : ℕ) (I J : Finset ℕ) (a b : ℕ), #I + #J = n →
    e.1 ∈ I → e.2 ∈ J → (∀ i ∈ I, i ≤ e.1) → (∀ j ∈ J, j ≤ e.2) →
    (a ∈ I ∧ ∀ i ∈ I, a ≤ i) → (b ∈ J ∧ ∀ j ∈ J, b ≤ j) →
    pr (walk lam (a, b)) (Visits e I J) = value lam e I J := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I J a b hn heI heJ hi hj ha hb
  have hx : (a, b) ∈ lam := lam.up_left_mem (hi a ha.1) (hj b hb.1) (mem_corners.mp he).1
  by_cases stop : a = e.1 ∧ b = e.2
  · -- `I = {α}` and `J = {β}`
    obtain ⟨rfl, rfl⟩ := stop
    have hI : I = {e.1} := eq_singleton_iff_unique_mem.mpr
      ⟨heI, fun i m => le_antisymm (hi i m) (ha.2 i m)⟩
    have hJ : J = {e.2} := eq_singleton_iff_unique_mem.mpr
      ⟨heJ, fun j m => le_antisymm (hj j m) (hb.2 j m)⟩
    have m : [e] ∈ Visits e {e.1} {e.2} := ⟨by simp, by simp [rows], by simp [cols]⟩
    rw [walk_stop he, hI, hJ, pr, PMF.toOuterMeasure_pure_apply, ite_eq_left m]
    simp [value]
  have nc : (a, b) ∉ corners lam := fun hc =>
    stop (Prod.mk.inj (corner_max hc (mem_corners.mp he).1 ⟨hi a ha.1, hj b hb.1⟩).symm)
  rw [first_jump hx nc, ← sum_filter_add_sum_filter_not _ (fun p => p.1 = a ∧ b < p.2)]
  have cI := card_erase_lt_of_mem ha.1
  have cJ := card_erase_lt_of_mem hb.1
  have right := right_sum he ha hb hi hj heJ ((h lam (e.1, b) - 1) * value lam e I J)
    (by
      intro d dm dl
      have := mem_erase.mp dm
      have lt : b < e.2 := lt_of_lt_of_le
        (lt_of_le_of_ne (hb.2 d this.2) this.1.symm) (hj d this.2)
      rw [← value_col he hb.1 lt]
      exact ih _ (by omega) I (J.erase b) a d rfl heI (mem_erase.mpr ⟨lt.ne', heJ⟩) hi
        (fun j m => hj j (mem_erase.mp m).2) ha ⟨dm, dl⟩)
    (by rintro rfl; rw [(corner_iff (mem_corners.mp he).1).mp he]; simp)
  have down := down_sum he ha hb hi hj heI ((h lam (a, e.2) - 1) * value lam e I J)
    (by
      intro d dm dl
      have := mem_erase.mp dm
      have lt : a < e.1 := lt_of_lt_of_le
        (lt_of_le_of_ne (ha.2 d this.2) this.1.symm) (hi d this.2)
      rw [← value_row he ha.1 lt]
      exact ih _ (by omega) (I.erase a) J d b rfl (mem_erase.mpr ⟨lt.ne', heI⟩) heJ
        (fun j m => hi j (mem_erase.mp m).2) hj ⟨dm, dl⟩ hb)
    (by rintro rfl; rw [(corner_iff (mem_corners.mp he).1).mp he]; simp)
  rw [right, down]
  -- The fraction `((h_{aβ} - 1) + (h_{αb} - 1)) / (h_{ab} - 1)` is `1`.
  have s : (h lam (a, e.2) : ℝ) + h lam (e.1, b) = h lam (a, b) + 1 := by
    exact_mod_cast hook_sum he (hi a ha.1) (hj b hb.1)
  have pos : (h lam (a, b) : ℝ) - 1 ≠ 0 := by
    intro q
    exact nc ((corner_iff hx).mpr (by exact_mod_cast sub_eq_zero.mp q))
  rw [div_eq_iff pos]
  linear_combination value lam e I J * s

/-! ### Step 3. Add the probabilities -/

/-- The whole walk: first a box of the diagram, all with the same probability. -/
noncomputable def start (lam : YoungDiagram) (hn : lam.cells.Nonempty) : PMF (List (ℕ × ℕ)) :=
  (uniform lam.cells hn).bind (walk lam)

/-- The paths that end in `e`. -/
def Ends (e : ℕ × ℕ) : Set (List (ℕ × ℕ)) := {w | w.getLast? = some e}

/-- Step 3. The probability that the walk ends in `(α, β)`. -/
theorem ends_probability (hn : lam.cells.Nonempty) (he : e ∈ corners lam) :
    pr (start lam hn) (Ends e) = 1 / lam.card *
      ((∏ i ∈ range e.1, (1 + 1 / ((h lam (i, e.2) : ℝ) - 1))) *
        ∏ j ∈ range e.2, (1 + 1 / ((h lam (e.1, j) : ℝ) - 1))) := by
  let T := (range e.1).powerset ×ˢ (range e.2).powerset
  have me := (mem_corners.mp he).1
  -- Each path to `e` belongs to exactly one pair of sets.
  have split : ∀ x ∈ lam.cells, pr (walk lam x) (Ends e) =
      ∑ t ∈ T, pr (walk lam x) (Visits e (insert e.1 t.1) (insert e.2 t.2)) := by
    intro x hx
    rw [pr_cases (walk lam x) (Ends e) T (fun w => ((rows w).erase e.1, (cols w).erase e.2))]
    · apply sum_congr rfl
      rintro ⟨I, J⟩ ht
      obtain ⟨tI, tJ⟩ := mem_product.mp ht
      have nI : e.1 ∉ I := fun q => by simpa using mem_powerset.mp tI q
      have nJ : e.2 ∉ J := fun q => by simpa using mem_powerset.mp tJ q
      apply pr_congr
      intro w hw
      obtain ⟨-, -, e', -, l, m, u⟩ := path_good x ((lam.mem_cells _).mp hx) w hw
      change w.getLast? = some e ∧ ((rows w).erase e.1, (cols w).erase e.2) = (I, J) ↔
        w.getLast? = some e ∧ rows w = insert e.1 I ∧ cols w = insert e.2 J
      refine and_congr_right fun le => ?_
      obtain rfl : e' = e := Option.some.inj (l.symm.trans le)
      have r : e'.1 ∈ rows w := by
        simp only [rows, List.mem_toFinset, List.mem_map]; exact ⟨e', m, rfl⟩
      have c : e'.2 ∈ cols w := by
        simp only [cols, List.mem_toFinset, List.mem_map]; exact ⟨e', m, rfl⟩
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨(insert_erase r).symm, (insert_erase c).symm⟩
      · rintro ⟨p, q⟩; rw [p, q]; exact ⟨erase_insert nI, erase_insert nJ⟩
    · intro w hw le
      obtain ⟨-, -, e', -, l, m, u⟩ := path_good x ((lam.mem_cells _).mp hx) w hw
      obtain rfl : e' = e := Option.some.inj (l.symm.trans le)
      refine mem_product.mpr ⟨mem_powerset.mpr fun i hi => ?_, mem_powerset.mpr fun i hi => ?_⟩
      · obtain ⟨ne, hi⟩ := mem_erase.mp hi
        simp only [rows, List.mem_toFinset, List.mem_map] at hi
        obtain ⟨q, hq, rfl⟩ := hi
        exact mem_range.mpr (lt_of_le_of_ne (u q hq).1 ne)
      · obtain ⟨ne, hi⟩ := mem_erase.mp hi
        simp only [cols, List.mem_toFinset, List.mem_map] at hi
        obtain ⟨q, hq, rfl⟩ := hi
        exact mem_range.mpr (lt_of_le_of_ne (u q hq).2 ne)
  -- For each pair only the start in the smallest row and column contributes.
  have one : ∀ t ∈ T,
      ∑ x ∈ lam.cells, pr (walk lam x) (Visits e (insert e.1 t.1) (insert e.2 t.2)) =
      (∏ i ∈ t.1, 1 / ((h lam (i, e.2) : ℝ) - 1)) *
        ∏ j ∈ t.2, 1 / ((h lam (e.1, j) : ℝ) - 1) := by
    rintro ⟨I, J⟩ ht
    obtain ⟨tI, tJ⟩ := mem_product.mp ht
    have nI : e.1 ∉ I := fun q => by simpa using mem_powerset.mp tI q
    have nJ : e.2 ∉ J := fun q => by simpa using mem_powerset.mp tJ q
    have bI : ∀ i ∈ insert e.1 I, i ≤ e.1 := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (mem_range.mp (mem_powerset.mp tI hi)).le
    have bJ : ∀ i ∈ insert e.2 J, i ≤ e.2 := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (mem_range.mp (mem_powerset.mp tJ hi)).le
    dsimp only
    obtain ⟨a, am, al⟩ := smallest (insert_nonempty e.1 I)
    obtain ⟨b, bm, bl⟩ := smallest (insert_nonempty e.2 J)
    have hx : (a, b) ∈ lam := lam.up_left_mem (bI a am) (bJ b bm) me
    rw [sum_eq_single (a, b)]
    · rw [visits he _ _ _ a b rfl (mem_insert_self _ _) (mem_insert_self _ _) bI bJ ⟨am, al⟩
        ⟨bm, bl⟩, value, erase_insert nI, erase_insert nJ]
    · intro p hp ne
      apply wrong_start ((lam.mem_cells _).mp hp)
      rintro ⟨⟨m, u⟩, m', u'⟩
      exact ne (Prod.ext (le_antisymm (u a am) (al _ m)) (le_antisymm (u' b bm) (bl _ m')))
    · intro q
      exact absurd ((lam.mem_cells _).mpr hx) q
  rw [start, pr_uniform, sum_congr rfl split, sum_comm, sum_congr rfl one, sum_product,
    prod_one_add, prod_one_add, sum_mul_sum, div_eq_inv_mul, one_div]

/-! ### Step 1. What has to be shown -/

noncomputable def F (lam : YoungDiagram) : ℚ :=
  lam.card.factorial / ∏ b ∈ lam.cells, (h lam b : ℚ)

lemma hook_remove (q : ℕ × ℕ) (he : e ∈ corners lam) :
    hook (remove lam e) q = (hook lam q).erase e := by
  rw [hook, cells_remove he, filter_erase]; rfl

/-- If one removes the corner, only the hooks of the boxes in its row and its column change. They
become smaller by `1`. -/
lemma h_remove (he : e ∈ corners lam) (q : ℕ × ℕ) :
    h lam q = h (remove lam e) q +
      if (e.1 = q.1 ∧ q.2 ≤ e.2) ∨ (e.2 = q.2 ∧ q.1 ≤ e.1) then 1 else 0 := by
  have m : e ∈ hook lam q ↔ (e.1 = q.1 ∧ q.2 ≤ e.2) ∨ (e.2 = q.2 ∧ q.1 ≤ e.1) := by
    simp only [hook, mem_filter, YoungDiagram.mem_cells, (mem_corners.mp he).1, true_and]
  rw [h, h, hook_remove q he]
  split
  · next c => exact (card_erase_add_one (m.mpr c)).symm
  · next c => rw [erase_eq_of_notMem (mt m.mp c), add_zero]

/-- Step 1. `F(μ)/F(λ) = 1/n ∏ h_{iβ}/(h_{iβ}-1) ∏ h_{αj}/(h_{αj}-1)`. -/
theorem ratio (he : e ∈ corners lam) : ((F (remove lam e) / F lam : ℚ) : ℝ) = 1 / lam.card *
    ((∏ i ∈ range e.1, (h lam (i, e.2) : ℝ) / (h lam (i, e.2) - 1)) *
      ∏ j ∈ range e.2, (h lam (e.1, j) : ℝ) / (h lam (e.1, j) - 1)) := by
  have me := (mem_corners.mp he).1
  have hc := card_remove he
  let g : ℕ × ℕ → ℝ := fun q => h lam q / h (remove lam e) q
  let U := (range e.1).image fun i => (i, e.2)
  let V := (range e.2).image fun j => (e.1, j)
  have change : ∏ q ∈ lam.cells.erase e, g q = (∏ q ∈ U, g q) * ∏ q ∈ V, g q := by
    have dis : Disjoint U V := by
      rw [disjoint_left]
      simp only [U, V, mem_image, mem_range]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, q⟩
      have := congrArg Prod.snd q
      dsimp only at this
      omega
    rw [← prod_union dis]
    symm
    apply prod_subset
    · intro q hq
      simp only [U, V, mem_union, mem_image, mem_range] at hq
      rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact mem_erase.mpr ⟨fun q => hi.ne (congrArg Prod.fst q),
          (lam.mem_cells _).mpr (mem_col he hi.le)⟩
      · exact mem_erase.mpr ⟨fun q => hj.ne (congrArg Prod.snd q),
          (lam.mem_cells _).mpr (mem_row he hj.le)⟩
    · intro q hq no
      obtain ⟨ne, m⟩ := mem_erase.mp hq
      have m' := (lam.mem_cells _).mp m
      have same : h lam q = h (remove lam e) q := by
        rw [h_remove he q, ite_eq_right, add_zero]
        intro c
        apply no
        simp only [U, V, mem_union, mem_image, mem_range]
        rcases c with ⟨c, d⟩ | ⟨c, d⟩
        · exact Or.inr ⟨q.2, lt_of_le_of_ne d fun u => ne (Prod.ext c.symm u), Prod.ext c rfl⟩
        · exact Or.inl ⟨q.1, lt_of_le_of_ne d fun u => ne (Prod.ext u c.symm), Prod.ext rfl c⟩
      have : (h lam q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h_pos m').ne'
      simp only [g, ← same, div_self this]
  have colU : ∏ q ∈ U, g q = ∏ i ∈ range e.1, (h lam (i, e.2) : ℝ) / (h lam (i, e.2) - 1) := by
    rw [prod_image fun i _ j _ q => congrArg Prod.fst q]
    apply prod_congr rfl
    intro i hi
    have := h_remove he (i, e.2)
    rw [ite_eq_left (Or.inr ⟨rfl, (mem_range.mp hi).le⟩)] at this
    simp only [g, this, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have rowV : ∏ q ∈ V, g q = ∏ j ∈ range e.2, (h lam (e.1, j) : ℝ) / (h lam (e.1, j) - 1) := by
    rw [prod_image fun i _ j _ q => congrArg Prod.snd q]
    apply prod_congr rfl
    intro j hj
    have := h_remove he (e.1, j)
    rw [ite_eq_left (Or.inl ⟨rfl, (mem_range.mp hj).le⟩)] at this
    simp only [g, this, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [← colU, ← rowV, ← change, prod_div_distrib]
  have all : ∏ b ∈ lam.cells, (h lam b : ℝ) = ∏ b ∈ lam.cells.erase e, (h lam b : ℝ) := by
    rw [← mul_prod_erase _ _ ((lam.mem_cells _).mpr me), (corner_iff me).mp he, Nat.cast_one,
      one_mul]
  have p : ∏ b ∈ lam.cells.erase e, (h lam b : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun b hb =>
    Nat.cast_ne_zero.mpr (h_pos ((lam.mem_cells b).mp (mem_erase.mp hb).2)).ne'
  have q : ∏ b ∈ lam.cells.erase e, (h (remove lam e) b : ℝ) ≠ 0 := prod_ne_zero_iff.mpr
    fun b hb => Nat.cast_ne_zero.mpr (h_pos (((remove lam e).mem_cells b).mp
      (by rwa [cells_remove he]))).ne'
  have n : (lam.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have fac : (lam.card.factorial : ℝ) = lam.card * (remove lam e).card.factorial := by
    rw [← hc, Nat.factorial_succ, Nat.cast_mul]
  have fne : ((remove lam e).card.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [F, cells_remove he]
  push_cast
  rw [all, fac]
  field_simp

/-- The walk ends in the corner `(α, β)` with the probability `F(μ)/F(λ)`. -/
theorem walk_probability (hn : lam.cells.Nonempty) (he : e ∈ corners lam) :
    pr (start lam hn) (Ends e) = ((F (remove lam e) / F lam : ℚ) : ℝ) := by
  rw [ends_probability hn he, ratio he]
  congr 2
  · apply prod_congr rfl
    intro i hi
    have := col_pos he (mem_range.mp hi)
    field_simp
    ring
  · apply prod_congr rfl
    intro j hj
    have := row_pos he (mem_range.mp hj)
    field_simp
    ring

/-- The walk ends in some corner: the probabilities have the sum `1`. -/
theorem total (hn : lam.cells.Nonempty) :
    ∑ e ∈ corners lam, pr (start lam hn) (Ends e) = 1 := by
  have one : pr (start lam hn) Set.univ = 1 := by
    rw [pr, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one]
  rw [← one, pr_cases (start lam hn) Set.univ (corners lam) (fun w => w.getLast?.getD (0, 0))]
  · apply sum_congr rfl
    intro e he
    apply pr_congr
    intro w hw
    obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨-, -, e', -, l, -⟩ :=
      path_good x ((lam.mem_cells _).mp (uniform_support hn hx)) w hw
    change w.getLast? = some e ↔ w ∈ Set.univ ∧ w.getLast?.getD (0, 0) = e
    rw [l]
    simp
  · intro w hw _
    obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨-, -, e', he', l, -⟩ :=
      path_good x ((lam.mem_cells _).mp (uniform_support hn hx)) w hw
    rw [l]
    exact he'

/-- Step 1. So `F(λ) = ∑ F(μ)` over all `μ ⋖ λ`, for `n ≥ 1`. -/
theorem F_recursion (hn : 1 ≤ lam.card) : F lam = ∑ b ∈ corners lam, F (remove lam b) := by
  have ne : lam.cells.Nonempty := card_pos.mp hn
  have t := total ne
  rw [sum_congr rfl fun e he => walk_probability ne he, ← Rat.cast_sum, ← sum_div] at t
  have t' : (∑ b ∈ corners lam, F (remove lam b)) / F lam = 1 := by exact_mod_cast t
  have z : F lam ≠ 0 := by
    intro z
    rw [z, div_zero] at t'
    exact zero_ne_one t'
  exact ((div_eq_one_iff_eq z).mp t').symm

/-- comb.tableaux.hook.proof-by-a-random-walk. `f^λ = n! / ∏ h(b)`, because the walk along hooks
ends in the corner `λ ∖ μ` with the probability `F(μ)/F(λ)`. -/
theorem certificate (lam : YoungDiagram) :
    (f lam : ℚ) = lam.card.factorial / ∏ b ∈ lam.cells, (h lam b : ℚ) :=
  (f_unique F (by simp [F, YoungDiagram.card]) (fun _ hn => F_recursion hn) lam).symm
end Arche.Lessons.TableauxAndPaths.HookWalk
