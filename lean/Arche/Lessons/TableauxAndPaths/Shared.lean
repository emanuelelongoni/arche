import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Standard tableaux, hooks, corners, and the recursion of `f^λ`. Both proofs of the hook length
formula use this file. Rows and columns are numbered from `0`, entries from `1`. -/

namespace Arche.Lessons.TableauxAndPaths.Shared
open Finset

variable {lam : YoungDiagram} {b p : ℕ × ℕ} {i j c d n : ℕ}

/-- `T` contains each of the numbers `1, …, n` in one box, and the numbers increase along each row
and down each column. Outside the diagram `T` is `0`, so that a tableau is one function. -/
structure IsStandard (lam : YoungDiagram) (T : ℕ × ℕ → ℕ) : Prop where
  once : Set.BijOn T lam.cells (Set.Icc 1 lam.card)
  row : ∀ {i c d}, c < d → (i, d) ∈ lam → T (i, c) < T (i, d)
  col : ∀ {i j c}, i < j → (j, c) ∈ lam → T (i, c) < T (j, c)
  zero : ∀ {p}, p ∉ lam → T p = 0

def Standard (lam : YoungDiagram) := {T : ℕ × ℕ → ℕ // IsStandard lam T}

/-- The number `f^λ` of standard tableaux of the shape `λ`. -/
noncomputable def f (lam : YoungDiagram) : ℕ := Nat.card (Standard lam)

/-- The hook of a box: the box, the boxes to the right of it and the boxes below it. -/
def hook (lam : YoungDiagram) (b : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ lam.cells | (p.1 = b.1 ∧ b.2 ≤ p.2) ∨ (p.2 = b.2 ∧ b.1 ≤ p.1)}

/-- The number `h(b)` of boxes in the hook of `b`. -/
def h (lam : YoungDiagram) (b : ℕ × ℕ) : ℕ := #(hook lam b)

/-- Count the boxes to the right, the boxes below and the box itself. -/
lemma h_eq (hb : (i, c) ∈ lam) : h lam (i, c) + i + c + 1 = lam.rowLen i + lam.colLen c := by
  have r := YoungDiagram.mem_iff_lt_rowLen.mp hb
  have l := YoungDiagram.mem_iff_lt_colLen.mp hb
  have e : hook lam (i, c) = (Ico c (lam.rowLen i)).image (fun d => (i, d)) ∪
      (Ioo i (lam.colLen c)).image (fun j => (j, c)) := by
    ext ⟨j, d⟩
    simp only [hook, mem_filter, YoungDiagram.mem_cells, mem_union, mem_image, mem_Ico, mem_Ioo,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hm, ⟨rfl, le⟩ | ⟨rfl, le⟩⟩
      · exact Or.inl ⟨d, ⟨le, YoungDiagram.mem_iff_lt_rowLen.mp hm⟩, rfl, rfl⟩
      · rcases le.eq_or_lt with rfl | lt
        · exact Or.inl ⟨d, ⟨le_rfl, r⟩, rfl, rfl⟩
        · exact Or.inr ⟨j, ⟨lt, YoungDiagram.mem_iff_lt_colLen.mp hm⟩, rfl, rfl⟩
    · rintro (⟨x, ⟨a, q⟩, rfl, rfl⟩ | ⟨x, ⟨a, q⟩, rfl, rfl⟩)
      · exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr q, Or.inl ⟨rfl, a⟩⟩
      · exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr q, Or.inr ⟨rfl, a.le⟩⟩
  have dis : Disjoint ((Ico c (lam.rowLen i)).image (fun d => (i, d)))
      ((Ioo i (lam.colLen c)).image (fun j => (j, c))) := by
    rw [disjoint_left]
    simp only [mem_image, mem_Ico, mem_Ioo]
    rintro _ ⟨x, _, rfl⟩ ⟨y, hy, e⟩
    have := congrArg Prod.fst e
    simp at this
    omega
  rw [h, e, card_union_of_disjoint dis,
    card_image_of_injective _ (fun x y e => congrArg Prod.snd e),
    card_image_of_injective _ (fun x y e => congrArg Prod.fst e), Nat.card_Ico, Nat.card_Ioo]
  omega

lemma h_pos (hb : b ∈ lam) : 0 < h lam b :=
  card_pos.mpr ⟨b, mem_filter.mpr ⟨(lam.mem_cells _).mpr hb, Or.inl ⟨rfl, le_rfl⟩⟩⟩

/-- The boxes that can be removed: nothing stands to the right and nothing below. -/
def corners (lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  {b ∈ lam.cells | (b.1, b.2+1) ∉ lam ∧ (b.1+1, b.2) ∉ lam}

lemma mem_corners : b ∈ corners lam ↔ b ∈ lam ∧ (b.1, b.2+1) ∉ lam ∧ (b.1+1, b.2) ∉ lam := by
  simp [corners]

lemma corner_max (hb : b ∈ corners lam) (hp : p ∈ lam) (le : b ≤ p) : p = b := by
  obtain ⟨_, r, l⟩ := mem_corners.mp hb
  obtain ⟨x, y⟩ := le
  by_contra ne
  have : b.1 < p.1 ∨ b.2 < p.2 := by
    by_contra q
    exact ne (Prod.ext (by omega) (by omega))
  rcases this with q | q
  · exact l (lam.up_left_mem q y hp)
  · exact r (lam.up_left_mem x q hp)

/-- `λ` without the box `b` (and without all boxes to the right of it and below, if there are any).
For a corner `b` these are the `μ` with `μ ⋖ λ`. -/
def remove (lam : YoungDiagram) (b : ℕ × ℕ) : YoungDiagram where
  cells := {p ∈ lam.cells | ¬ b ≤ p}
  isLowerSet := by
    intro p q le hp
    simp only [coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells] at hp ⊢
    exact ⟨lam.up_left_mem le.1 le.2 hp.1, fun x => hp.2 (x.trans le)⟩

lemma mem_remove (hb : b ∈ corners lam) : p ∈ remove lam b ↔ p ∈ lam ∧ p ≠ b := by
  rw [← YoungDiagram.mem_cells]
  simp only [remove, mem_filter, YoungDiagram.mem_cells]
  exact and_congr_right fun hp =>
    ⟨fun x e => x (e ▸ le_rfl), fun x le => x (corner_max hb hp le)⟩

lemma cells_remove (hb : b ∈ corners lam) : (remove lam b).cells = lam.cells.erase b := by
  ext p
  rw [YoungDiagram.mem_cells, mem_remove hb, mem_erase, YoungDiagram.mem_cells, and_comm]

lemma card_remove (hb : b ∈ corners lam) : (remove lam b).card + 1 = lam.card := by
  rw [YoungDiagram.card, cells_remove hb]
  exact card_erase_add_one ((lam.mem_cells _).mpr (mem_corners.mp hb).1)

lemma IsStandard.pos {T} (t : IsStandard lam T) (hp : p ∈ lam) : 1 ≤ T p ∧ T p ≤ lam.card :=
  t.once.mapsTo ((lam.mem_cells _).mpr hp)

instance : Finite (Standard lam) := by
  apply Finite.of_injective (fun (T : Standard lam) (b : lam.cells) =>
    (⟨T.val b, Nat.lt_succ_of_le (T.property.pos ((lam.mem_cells _).mp b.property)).2⟩ :
      Fin (lam.card+1)))
  intro T S e
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ lam
  · exact congrArg Fin.val (congrFun e ⟨p, (lam.mem_cells _).mpr hp⟩)
  · rw [T.property.zero hp, S.property.zero hp]

/-- The box with `n` is a corner. -/
lemma largest {T} (t : IsStandard lam T) (hb : b ∈ lam) (e : T b = lam.card) :
    b ∈ corners lam := by
  have e' : T (b.1, b.2) = lam.card := e
  refine mem_corners.mpr ⟨hb, fun hp => ?_, fun hp => ?_⟩
  · have := t.row (show b.2 < b.2+1 by omega) hp
    have := (t.pos hp).2
    omega
  · have := t.col (show b.1 < b.1+1 by omega) hp
    have := (t.pos hp).2
    omega

/-- Write `n` into the corner `b`. -/
lemma extend {S} (hb : b ∈ corners lam) (s : IsStandard (remove lam b) S) :
    IsStandard lam (fun p => if p = b then lam.card else S p) := by
  have cr := card_remove hb
  have mr := fun p => mem_remove (p := p) hb
  have small : ∀ p, S p ≤ (remove lam b).card := fun p => by
    by_cases hp : p ∈ remove lam b
    · exact (s.pos hp).2
    · rw [s.zero hp]; exact Nat.zero_le _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := (lam.mem_cells _).mp hp
    dsimp only
    split
    · exact ⟨by omega, le_rfl⟩
    · next ne =>
      have := s.pos ((mr p).mpr ⟨hp', ne⟩)
      exact ⟨this.1, by omega⟩
  · intro p hp q hq e
    have hp' := (lam.mem_cells _).mp hp
    have hq' := (lam.mem_cells _).mp hq
    have := small p
    have := small q
    dsimp only at e
    split at e <;> split at e
    · next x y => rw [x, y]
    · omega
    · omega
    · next x y =>
      exact s.once.injOn (((remove lam b).mem_cells _).mpr ((mr p).mpr ⟨hp', x⟩))
        (((remove lam b).mem_cells _).mpr ((mr q).mpr ⟨hq', y⟩)) e
  · rintro k ⟨x, y⟩
    by_cases e : k = lam.card
    · exact ⟨b, (lam.mem_cells _).mpr (mem_corners.mp hb).1, by simp [e]⟩
    · obtain ⟨p, hp, g⟩ := s.once.surjOn (show k ∈ Set.Icc 1 (remove lam b).card from
        ⟨x, by omega⟩)
      have hp' := (mr p).mp (((remove lam b).mem_cells _).mp hp)
      exact ⟨p, (lam.mem_cells _).mpr hp'.1, by simp [hp'.2, g]⟩
  · intro i c d lt hd
    have := small (i, c)
    have ne : (i, c) ≠ b := by
      rintro rfl
      exact (mem_corners.mp hb).2.1 (lam.up_left_mem le_rfl lt hd)
    rw [ite_eq_right ne]
    split
    · omega
    · next x => exact s.row lt ((mr _).mpr ⟨hd, x⟩)
  · intro i j c lt hd
    have := small (i, c)
    have ne : (i, c) ≠ b := by
      rintro rfl
      exact (mem_corners.mp hb).2.2 (lam.up_left_mem lt le_rfl hd)
    rw [ite_eq_right ne]
    split
    · omega
    · next x => exact s.col lt ((mr _).mpr ⟨hd, x⟩)
  · intro p hp
    have ne : p ≠ b := fun e => hp (e ▸ (mem_corners.mp hb).1)
    rw [ite_eq_right ne]
    exact s.zero fun q => hp ((mr p).mp q).1

/-- Remove the box with `n`. -/
lemma restrict {T} (hb : b ∈ corners lam) (t : IsStandard lam T) (e : T b = lam.card) :
    IsStandard (remove lam b) (fun p => if p = b then 0 else T p) := by
  have cr := card_remove hb
  have mr := fun p => mem_remove (p := p) hb
  have hbl := (lam.mem_cells _).mpr (mem_corners.mp hb).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp', ne⟩ := (mr p).mp (((remove lam b).mem_cells _).mp hp)
    have := t.pos hp'
    have : T p ≠ lam.card := fun g =>
      ne (t.once.injOn ((lam.mem_cells _).mpr hp') hbl (g.trans e.symm))
    dsimp only
    rw [ite_eq_right ne]
    exact ⟨by omega, by omega⟩
  · intro p hp q hq g
    obtain ⟨hp', np⟩ := (mr p).mp (((remove lam b).mem_cells _).mp hp)
    obtain ⟨hq', nq⟩ := (mr q).mp (((remove lam b).mem_cells _).mp hq)
    dsimp only at g
    rw [ite_eq_right np, ite_eq_right nq] at g
    exact t.once.injOn ((lam.mem_cells _).mpr hp') ((lam.mem_cells _).mpr hq') g
  · rintro k ⟨x, y⟩
    obtain ⟨p, hp, g⟩ := t.once.surjOn (show k ∈ Set.Icc 1 lam.card from ⟨x, by omega⟩)
    have ne : p ≠ b := by rintro rfl; omega
    exact ⟨p, ((remove lam b).mem_cells _).mpr ((mr p).mpr ⟨(lam.mem_cells _).mp hp, ne⟩),
      by simp [ne, g]⟩
  · intro i c d lt hd
    obtain ⟨hd', ne⟩ := (mr _).mp hd
    have := t.row lt hd'
    rw [ite_eq_right ne]
    split <;> omega
  · intro i j c lt hd
    obtain ⟨hd', ne⟩ := (mr _).mp hd
    have := t.col lt hd'
    rw [ite_eq_right ne]
    split <;> omega
  · intro p hp
    split
    · rfl
    · next ne => exact t.zero fun q => hp ((mr p).mpr ⟨q, ne⟩)

/-- For `n ≥ 1`, `f^λ` is the sum of `f^μ` over all `μ ⋖ λ`: the box with `n` can be any corner. -/
theorem f_recursion (hn : 1 ≤ lam.card) : f lam = ∑ b ∈ corners lam, f (remove lam b) := by
  let put : (Σ b : corners lam, Standard (remove lam b)) → Standard lam :=
    fun s => ⟨_, extend s.1.property s.2.property⟩
  have bij : Function.Bijective put := by
    constructor
    · rintro ⟨⟨a, ha⟩, S, s⟩ ⟨⟨b, hb⟩, R, r⟩ e
      have g := congrArg Subtype.val e
      change (fun p => if p = a then lam.card else S p) =
        (fun p => if p = b then lam.card else R p) at g
      have ab : a = b := by
        apply (extend hb r).once.injOn ((lam.mem_cells _).mpr (mem_corners.mp ha).1)
          ((lam.mem_cells _).mpr (mem_corners.mp hb).1)
        have := congrFun g a
        simpa using this.symm
      subst b
      have : S = R := by
        funext p
        by_cases x : p = a
        · subst p
          have no : a ∉ remove lam a := fun q => ((mem_remove ha).mp q).2 rfl
          rw [s.zero no, r.zero no]
        · simpa [x] using congrFun g p
      subst R
      rfl
    · rintro ⟨T, t⟩
      obtain ⟨b, hb, e⟩ := t.once.surjOn (show lam.card ∈ Set.Icc 1 lam.card from ⟨hn, le_rfl⟩)
      have hc := largest t ((lam.mem_cells _).mp hb) e
      refine ⟨⟨⟨b, hc⟩, _, restrict hc t e⟩, Subtype.ext ?_⟩
      funext p
      change (if p = b then lam.card else if p = b then 0 else T p) = T p
      split
      · next x => rw [x, e]
      · rfl
  rw [f, ← Nat.card_eq_of_bijective put bij, Nat.card_sigma]
  exact sum_coe_sort (corners lam) (fun b => f (remove lam b))

lemma eq_bot (e : lam.card = 0) : lam = ⊥ :=
  YoungDiagram.ext (by rw [card_eq_zero.mp e]; rfl)

/-- `f^∅ = 1`. -/
theorem f_empty : f ⊥ = 1 := by
  have : Unique (Standard ⊥) := {
    default := ⟨fun _ => 0, ⟨by simp [Set.BijOn, Set.MapsTo, Set.SurjOn, YoungDiagram.card],
      fun _ q => absurd q (YoungDiagram.notMem_bot _),
      fun _ q => absurd q (YoungDiagram.notMem_bot _), fun _ => rfl⟩⟩
    uniq := fun T => Subtype.ext (funext fun p => T.property.zero (YoungDiagram.notMem_bot p)) }
  exact Nat.card_unique

/-- A function with the recursion of `f^λ` and the value `1` for `∅` is `f^λ`. -/
theorem f_unique (F : YoungDiagram → ℚ) (start : F ⊥ = 1)
    (step : ∀ lam : YoungDiagram, 1 ≤ lam.card → F lam = ∑ b ∈ corners lam, F (remove lam b)) :
    ∀ lam, F lam = f lam := by
  have main : ∀ n, ∀ lam : YoungDiagram, lam.card = n → F lam = f lam := by
    intro n
    induction n with
    | zero => intro lam e; rw [eq_bot e, start, f_empty, Nat.cast_one]
    | succ n ih =>
      intro lam e
      rw [step lam (by omega), f_recursion (by omega), Nat.cast_sum]
      exact sum_congr rfl fun b hb => ih _ (by have := card_remove hb; omega)
  exact fun lam => main _ lam rfl

end Arche.Lessons.TableauxAndPaths.Shared
