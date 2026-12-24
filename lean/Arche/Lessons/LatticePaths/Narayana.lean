import Arche.Lessons.Counting.Dividers
import Arche.Lessons.LatticePaths.Cycle
import Mathlib.Combinatorics.Enumerative.DyckWord

namespace Arche.Lessons.LatticePaths.Narayana
open Finset DyckStep
open LatticePaths.Cycle (Positive pairs sumOne)

/-- The number of the steps up that are followed at once by a step down. -/
def peaks (l : List DyckStep) : ℕ := (l.zip l.tail).count (U, D)

/-- The path that goes up `a_1` steps, down `b_1` steps, up `a_2` steps, and so on. -/
def flat : List (ℕ × ℕ) → List DyckStep
  | [] => []
  | (a, b) :: L => List.replicate a U ++ (List.replicate b D ++ flat L)

/-- All climbs and descents have length at least one. -/
def Real (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2

/-- The change of height by a climb and the next descent. -/
def x (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

lemma Real.cons_cases {p : ℕ × ℕ} {L : List (ℕ × ℕ)} (h : Real (p :: L)) :
    ∃ a b, p = (a+1, b+1) ∧ Real L := by
  obtain ⟨a, b⟩ := p
  have := h (a, b) (by simp)
  exact ⟨a-1, b-1, by simp at this ⊢; omega, fun q hq => h q (by simp [hq])⟩

/-! ### Every path is such a list in exactly one way -/

/-- Read off an initial descent and then the climbs and descents. -/
def parse : List DyckStep → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | D :: l => ((parse l).1+1, (parse l).2)
  | U :: l => match parse l with
    | (0, []) => (0, [])
    | (0, (a, b) :: L) => (0, (a+1, b) :: L)
    | (b+1, L) => (0, (1, b+1) :: L)

lemma parse_down (b : ℕ) (l : List DyckStep) :
    parse (List.replicate b D ++ l) = ((parse l).1+b, (parse l).2) := by
  induction b with
  | zero => simp
  | succ b ih => simp [List.replicate_succ, parse, ih, add_assoc]

lemma parse_up (a b : ℕ) (l : List DyckStep) (h : (parse l).1 = 0) :
    parse (List.replicate (a+1) U ++ (List.replicate (b+1) D ++ l)) =
      (0, (a+1, b+1) :: (parse l).2) := by
  induction a with
  | zero => simp [parse, parse_down, h]
  | succ a ih => rw [List.replicate_succ, List.cons_append, parse, ih]

lemma parse_flat {L : List (ℕ × ℕ)} (h : Real L) : parse (flat L) = (0, L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, b, rfl, h'⟩ := h.cons_cases
    rw [flat, parse_up _ _ _ (by rw [ih h']), ih h']

lemma exists_flat (l : List DyckStep) (h : ∀ ne : l ≠ [], l.getLast ne ≠ U) :
    ∃ b L, Real L ∧ l = List.replicate b D ++ flat L := by
  induction l with
  | nil => exact ⟨0, [], by simp [Real], rfl⟩
  | cons s l ih =>
    have e : ∀ ne : l ≠ [], l.getLast ne ≠ U := fun ne => by
      have := h (by simp); rwa [List.getLast_cons ne] at this
    obtain ⟨b, L, hL, rfl⟩ := ih e
    cases s with
    | D => exact ⟨b+1, L, hL, by simp [List.replicate_succ]⟩
    | U =>
      rcases b with _ | b
      · rcases L with _ | ⟨p, L⟩
        · simp [flat] at h
        · obtain ⟨a, b, rfl, h'⟩ := hL.cons_cases
          refine ⟨0, (a+2, b+1) :: L, ?_, by simp [flat, List.replicate_succ]⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simp
          · exact h' q hq
      · refine ⟨0, (1, b+1) :: L, ?_, by simp [flat]⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact hL q hq

/-! ### Peaks -/

lemma peaks_down (b : ℕ) (l : List DyckStep) : peaks (List.replicate b D ++ l) = peaks l := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← ih, List.replicate_succ, List.cons_append]
    rcases (List.replicate b D ++ l) with _ | ⟨y, t⟩ <;> simp [peaks]

lemma peaks_up (a b : ℕ) (l : List DyckStep) :
    peaks (List.replicate (a+1) U ++ (List.replicate (b+1) D ++ l)) = peaks l + 1 := by
  induction a with
  | zero =>
    rw [← peaks_down (b+1) l]
    simp [peaks, List.replicate_succ]
  | succ a ih =>
    rw [← ih, List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    simp [peaks]

lemma peaks_flat {L : List (ℕ × ℕ)} (h : Real L) : peaks (flat L) = L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, b, rfl, h'⟩ := h.cons_cases
    rw [flat, peaks_up, ih h', List.length_cons]

/-! ### The lowest points are at the ends of the descents -/

/-- The path that starts at the height `h` stays above the height `0`. -/
def Stay (h : ℤ) (l : List DyckStep) : Prop := ∀ i, 0 < h + (l.take i).count U - (l.take i).count D

lemma stay_nil (h : ℤ) : Stay h [] ↔ 0 < h := by simp [Stay]

lemma stay_cons (h : ℤ) (s : DyckStep) (l : List DyckStep) :
    Stay h (s :: l) ↔ 0 < h ∧ Stay (h + if s = U then 1 else -1) l := by
  constructor
  · intro w
    refine ⟨by simpa using w 0, fun i => ?_⟩
    have := w (i+1)
    cases s <;> simp at this ⊢ <;> omega
  · rintro ⟨w, v⟩ (_|i)
    · simpa using w
    · have := v i
      cases s <;> simp at this ⊢ <;> omega

lemma Stay.pos {h : ℤ} {l : List DyckStep} (w : Stay h l) : 0 < h := by simpa using w 0

lemma stay_up (a : ℕ) (h : ℤ) (l : List DyckStep) :
    Stay h (List.replicate a U ++ l) ↔ 0 < h ∧ Stay (h+a) l := by
  induction a generalizing h with
  | zero => simpa using fun w : Stay h l => w.pos
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, stay_cons, ih, ite_eq_left rfl]
    push_cast
    rw [show h+1+a = h+(a+1) by ring]
    constructor
    · exact fun w => ⟨w.1, w.2.2⟩
    · exact fun w => ⟨w.1, by omega, w.2⟩

lemma stay_down (b : ℕ) (h : ℤ) (l : List DyckStep) :
    Stay h (List.replicate b D ++ l) ↔ Stay (h-b) l := by
  induction b generalizing h with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, stay_cons, ih, ite_eq_right (by decide)]
    push_cast
    rw [show h+-1-b = h-(b+1) by ring]
    exact ⟨fun w => w.2, fun w => ⟨by have := w.pos; omega, w⟩⟩

lemma stay_flat (h : ℤ) (L : List (ℕ × ℕ)) :
    Stay h (flat L) ↔ ∀ k ≤ L.length, 0 < h + ((L.map x).take k).sum := by
  induction L generalizing h with
  | nil => simp [flat, stay_nil]
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    rw [flat, stay_up, stay_down, ih]
    constructor
    · rintro ⟨w, v⟩ (_|k) hk
      · simpa using w
      · have := v k (by simpa using hk)
        simp [x] at this ⊢; omega
    · intro w
      refine ⟨by simpa using w 0 (by simp), fun k hk => ?_⟩
      have := w (k+1) (by simpa using hk)
      simp [x] at this ⊢; omega

/-- Without the first step up, the path stays above the height `0` from the height `1` if and
only if the partial sums are positive. -/
lemma positive_iff (a b : ℕ) (L : List (ℕ × ℕ)) :
    Positive (((a+1, b) :: L).map x) ↔
      Stay 1 (List.replicate a U ++ (List.replicate b D ++ flat L)) := by
  rw [stay_up, stay_down, stay_flat]
  constructor
  · intro w
    refine ⟨one_pos, fun k hk => ?_⟩
    have := w (k+1) k.succ_pos (by simpa using hk)
    simp [x] at this ⊢; omega
  · rintro ⟨-, w⟩ (_|k) h hk
    · omega
    · have := w k (by simpa using hk)
      simp [x] at this ⊢; omega

lemma count_flat (L : List (ℕ × ℕ)) :
    (flat L).count U = (L.map Prod.fst).sum ∧ (flat L).count D = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [flat]
  | cons p L ih => simp [flat, ih, List.count_replicate]

/-! ### The lists of climbs and of descents -/

/-- The lists `(a_1,b_1,…,a_k,b_k)` with `∑ a_i = n+1` and `∑ b_i = n`. -/
def lists (n k : ℕ) : Finset (List (ℕ × ℕ)) :=
  (univ : Finset ({c : Composition (n+1) // c.length = k} × {c : Composition n // c.length = k})).image
    fun p => p.1.val.blocks.zip p.2.val.blocks

lemma mem_lists {n k : ℕ} (L : List (ℕ × ℕ)) :
    L ∈ lists n k ↔ L.length = k ∧ Real L ∧ (L.map Prod.fst).sum = n+1 ∧
      (L.map Prod.snd).sum = n := by
  simp only [lists, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩
    change c.blocks.length = k at hc
    change d.blocks.length = k at hd
    change (c.blocks.zip d.blocks).length = k ∧ Real (c.blocks.zip d.blocks) ∧
      ((c.blocks.zip d.blocks).map Prod.fst).sum = n+1 ∧
      ((c.blocks.zip d.blocks).map Prod.snd).sum = n
    refine ⟨by simp [hc, hd], fun p hp => ?_, ?_, ?_⟩
    · have := List.of_mem_zip hp
      exact ⟨c.blocks_pos this.1, d.blocks_pos this.2⟩
    · rw [List.map_fst_zip (by omega), c.blocks_sum]
    · rw [List.map_snd_zip (by omega), d.blocks_sum]
  · rintro ⟨h, r, s, t⟩
    refine ⟨⟨⟨⟨L.map Prod.fst, ?_, s⟩, by simpa [Composition.length] using h⟩,
      ⟨⟨L.map Prod.snd, ?_, t⟩, by simpa [Composition.length] using h⟩⟩, ?_⟩
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact (r p hp).1
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact (r p hp).2
    · simpa [List.unzip_eq_map] using List.zip_unzip L

lemma card_lists {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    #(lists n k) = n.choose (k-1) * (n-1).choose (k-1) := by
  have a := (Counting.Dividers.dividers (n+1) k hk).1 n.succ_pos
  have b := (Counting.Dividers.dividers n k hk).1 hn
  rw [Nat.card_eq_fintype_card] at a b
  rw [lists, card_image_of_injective, card_univ, Fintype.card_prod, a, b, Nat.add_sub_cancel]
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ e
  change c.blocks.length = k at hc
  change d.blocks.length = k at hd
  change c'.blocks.length = k at hc'
  change d'.blocks.length = k at hd'
  have f := congrArg (List.map Prod.fst) e
  have g := congrArg (List.map Prod.snd) e
  simp only at f g
  rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at f
  rw [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at g
  simp only [Prod.mk.injEq, Subtype.mk.injEq]
  exact ⟨Composition.ext f, Composition.ext g⟩

/-! ### Step 1 -/

/-- The Dyck paths of length `2n` with `k` peaks. -/
abbrev Paths (n k : ℕ) := {w : DyckWord // w.semilength = n ∧ peaks w.toList = k}

/-- A list with positive partial sums begins with a climb of at least two steps. Without the first
step up it gives a Dyck path with `k` peaks. -/
lemma toPath {n k : ℕ} (hk : 0 < k) {L : List (ℕ × ℕ)} (hL : L ∈ lists n k)
    (pos : Positive (L.map x)) : ∃ w : Paths n k, U :: w.val.toList = flat L := by
  obtain ⟨len, real, s, t⟩ := (mem_lists L).mp hL
  rcases L with _ | ⟨p, L⟩
  · simp at len; omega
  obtain ⟨a, b, rfl, r⟩ := real.cons_cases
  obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := by
    have := pos 1 one_pos (by simp)
    simp [x] at this
    exact ⟨a-1, by omega⟩
  have st := (positive_iff _ _ _).mp pos
  have c := count_flat ((a+1+1, b+1) :: L)
  rw [s, t] at c
  let l := List.replicate (a+1) U ++ (List.replicate (b+1) D ++ flat L)
  have hl : U :: l = flat ((a+1+1, b+1) :: L) := by simp [flat, l, List.replicate_succ]
  rw [← hl] at c
  have cU : l.count U = n := by simpa using c.1
  have cD : l.count D = n := by simpa using c.2
  refine ⟨⟨⟨l, by rw [cU, cD], fun i => by
    have : 0 < 1 + ((l.take i).count U : ℤ) - (l.take i).count D := st i
    omega⟩, cU, ?_⟩, hl⟩
  change peaks l = k
  rw [peaks_up, peaks_flat r, ← len, List.length_cons]

/-- Conversely add a step. -/
lemma ofPath {n k : ℕ} (hn : 0 < n) (w : Paths n k) :
    ∃ L ∈ lists n k, Positive (L.map x) ∧ U :: w.val.toList = flat L := by
  obtain ⟨w, sl, pk⟩ := w
  have ne : w ≠ 0 := by rintro rfl; simp at sl; omega
  have ne' : w.toList ≠ [] := DyckWord.toList_ne_nil.mpr ne
  obtain ⟨b, L, hL, e⟩ := exists_flat (U :: w.toList) fun _ => by
    rw [List.getLast_cons ne', w.getLast_eq_D ne']; decide
  obtain rfl : b = 0 := by
    rcases b with _ | b
    · rfl
    · simp [List.replicate_succ] at e
  rw [List.replicate_zero, List.nil_append] at e
  have st : Stay 1 w.toList := fun i => by have := w.count_D_le_count_U i; omega
  have c := count_flat L
  rw [← e] at c
  have cU : w.toList.count U = n := sl
  have cD : w.toList.count D = n := by rw [← w.count_U_eq_count_D]; exact sl
  rcases L with _ | ⟨p, L⟩
  · simp [flat] at e
  obtain ⟨a, b, rfl, r⟩ := hL.cons_cases
  have e' : w.toList = List.replicate a U ++ (List.replicate (b+1) D ++ flat L) := by
    simpa [flat, List.replicate_succ] using e
  have pos : Positive (((a+1, b+1) :: L).map x) := by rw [positive_iff, ← e']; exact st
  obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := by
    have := pos 1 one_pos (by simp)
    simp [x] at this
    exact ⟨a-1, by omega⟩
  refine ⟨_, (mem_lists _).mpr ⟨?_, hL, ?_, ?_⟩, pos, e⟩
  · change peaks w.toList = k at pk
    rw [← pk, e', peaks_up, peaks_flat r, List.length_cons]
  · rw [← c.1]; simpa using cU
  · rw [← c.2]; simpa using cD

open scoped Classical in
/-- The number in question is the number of the lists with positive partial sums. -/
theorem oneMoreStep {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    Nat.card (Paths n k) = #{L ∈ lists n k | Positive (L.map x)} := by
  let A := {L ∈ lists n k | Positive (L.map x)}
  choose g hg using fun L : A =>
    toPath hk (mem_filter.mp L.2).1 (mem_filter.mp L.2).2
  have bij : Function.Bijective g := by
    constructor
    · intro L L' e
      have f : flat L.val = flat L'.val := by rw [← hg L, ← hg L', e]
      have a := parse_flat ((mem_lists _).mp (mem_filter.mp L.2).1).2.1
      have b := parse_flat ((mem_lists _).mp (mem_filter.mp L'.2).1).2.1
      rw [f, b] at a
      exact Subtype.ext (congrArg Prod.snd a).symm
    · intro w
      obtain ⟨L, hL, pos, e⟩ := ofPath hn w
      refine ⟨⟨L, mem_filter.mpr ⟨hL, pos⟩⟩, Subtype.ext (DyckWord.ext ?_)⟩
      have := hg ⟨L, mem_filter.mpr ⟨hL, pos⟩⟩
      rw [← e] at this
      exact List.tail_eq_of_cons_eq this
  rw [← Nat.card_eq_of_bijective g bij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Step 2 -/

/-- comb.paths.narayana.proof. The number of the Dyck paths of length `2n` with exactly `k`
peaks. -/
theorem narayana {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.card (Paths n k) : ℚ) = 1/n * n.choose k * n.choose (k-1) := by
  classical
  have double := pairs (lists n k) x k 1 (fun L hL => ((mem_lists L).mp hL).1)
    (fun L hL j => by
      obtain ⟨len, r, s, t⟩ := (mem_lists L).mp hL
      have p := List.rotate_perm L j
      exact (mem_lists _).mpr ⟨by rw [List.length_rotate, len],
        fun q hq => r q (p.mem_iff.mp hq), by rw [(p.map _).sum_eq, s], by rw [(p.map _).sum_eq, t]⟩)
    (fun L hL => by
      obtain ⟨len, -, s, t⟩ := (mem_lists L).mp hL
      have sum : (L.map x).sum = 1 := by
        have (M : List (ℕ × ℕ)) :
            (M.map x).sum = ((M.map Prod.fst).sum : ℤ) - (M.map Prod.snd).sum := by
          induction M with
          | nil => simp
          | cons p M ih => simp [ih, x]; ring
        rw [this, s, t]; push_cast; ring
      obtain ⟨j, hj, u⟩ := sumOne sum
      rw [List.length_map, len] at hj
      rw [card_eq_one]
      refine ⟨j, ?_⟩
      ext i
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · exact fun h => u i (by rwa [List.length_map, len])
      · rintro rfl; exact hj)
  rw [← oneMoreStep (by omega) hk, card_lists (by omega) hk, one_mul] at double
  have ratio : k * n.choose k = n * (n-1).choose (k-1) := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]
  have double' : (k:ℚ) * Nat.card (Paths n k) = n.choose (k-1) * (n-1).choose (k-1) := by
    exact_mod_cast double
  have ratio' : (k:ℚ) * n.choose k = n * (n-1).choose (k-1) := by exact_mod_cast ratio
  have hk' : (k:ℚ) ≠ 0 := by positivity
  have hn' : (n:ℚ) ≠ 0 := by have : 0 < n := by omega
                             positivity
  apply mul_left_cancel₀ hk'
  rw [double']
  field_simp
  linear_combination -(n.choose (k-1) : ℚ) * ratio'

end Arche.Lessons.LatticePaths.Narayana
