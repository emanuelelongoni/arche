import Arche.Lessons.LatticePaths.Objects

set_option autoImplicit false

namespace Arche.Developments.SameCut.Claim1

/-!
Certificate for the claim `m1` of `dev.comb.paths.objects.same-cut`, stated in the section "The same
cut in a polygon" and in the pause after it.

A convex polygon with `m` corners is given by its corners `0, …, m-1` in their order around the
boundary, numbered so that the fixed side joins `0` and `m-1`. A diagonal is a pair `(a, b)` with
`a < b` that is not a side, and `Cross` says when two of them cross. `IsTriangulation m T` says that
`T` is a set of diagonals of which no two cross and to which no diagonal can be added without a
crossing. For `m = 2` the polygon is a segment, and only the empty set is a cut.
-/

open Finset
open Arche.Lessons.LatticePaths.Shared
open Arche.Lessons.LatticePaths.Objects (NonCrossing C C_formula C_zero C_succ polygons trees
  partitions number cutTree)
open scoped Classical

/-- The same chords, with `a` added to the number of every corner. -/
def shift (a : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := T.image fun c => (c.1 + a, c.2 + a)

/-- Put a cut `L` of a polygon with `i+2` corners and a cut `R` of a polygon with `j+2` corners on the
two sides of the triangle with the corners `0`, `i+1`, `i+j+2`. The two other sides of the triangle
are added where they are diagonals of the polygon with `i+j+3` corners. -/
noncomputable def join (i j : ℕ) (L R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  L ∪ shift (i + 1) R ∪ {c ∈ diagonals (i + j + 3) | c = (0, i + 1) ∨ c = (i + 1, i + j + 2)}

/-- Translate a binary tree into a set of diagonals: cut the tree at its root, translate the two
parts, and put them on the two sides of a triangle. -/
noncomputable def translate : BinaryTree Unit → Finset (ℕ × ℕ)
  | .nil => ∅
  | .node _ u v => join u.numNodes v.numNodes (translate u) (translate v)

lemma mem_shift {a x y : ℕ} {T : Finset (ℕ × ℕ)} :
    (x, y) ∈ shift a T ↔ a ≤ x ∧ a ≤ y ∧ (x - a, y - a) ∈ T := by
  simp only [shift, mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨u, v, h, rfl, rfl⟩
    exact ⟨by omega, by omega, by simpa using h⟩
  · rintro ⟨h, h', m⟩
    exact ⟨_, _, m, by omega, by omega⟩

lemma shift_injective (a : ℕ) : Function.Injective (shift a) := by
  refine image_injective ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ e
  simp only [Prod.mk.injEq] at e ⊢
  omega

lemma full_shift {a k : ℕ} {M : Finset (ℕ × ℕ)} (h : Full 0 k M) : Full a (a + k) (shift a M) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ m
    rw [mem_shift] at m
    have := h.bound m.2.2
    exact mem_chords.mpr (by omega)
  · rintro ⟨x, y⟩ m ⟨x', y'⟩ m'
    rw [mem_shift] at m m'
    have := h.apart _ m.2.2 _ m'.2.2
    simp only [Cross] at this ⊢
    omega
  · rintro ⟨x, y⟩ m w
    rw [mem_chords] at m
    refine mem_shift.mpr ⟨by omega, by omega, h.maximal _ (mem_chords.mpr (by omega)) ?_⟩
    rintro ⟨x', y'⟩ m'
    have := w (x' + a, y' + a) (mem_shift.mpr ⟨by omega, by omega, by simpa using m'⟩)
    simp only [Cross] at this ⊢
    omega

lemma exists_shift {a k : ℕ} {M : Finset (ℕ × ℕ)} (h : Full a (a + k) M) :
    ∃ N, Full 0 k N ∧ shift a N = M := by
  have mem (x y : ℕ) : (x, y) ∈ M.image (fun c => (c.1 - a, c.2 - a)) ↔ (x + a, y + a) ∈ M := by
    simp only [mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨u, v, m, rfl, rfl⟩
      have := h.bound m
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    · exact fun m => ⟨_, _, m, by omega, by omega⟩
  refine ⟨M.image fun c => (c.1 - a, c.2 - a), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ m
    have := h.bound ((mem x y).mp m)
    exact mem_chords.mpr (by omega)
  · rintro ⟨x, y⟩ m ⟨x', y'⟩ m'
    have := h.apart _ ((mem x y).mp m) _ ((mem x' y').mp m')
    simp only [Cross] at this ⊢
    omega
  · rintro ⟨x, y⟩ m w
    rw [mem_chords] at m
    refine (mem x y).mpr (h.maximal _ (mem_chords.mpr (by omega)) ?_)
    rintro ⟨x', y'⟩ m'
    have b := h.bound m'
    have := w (x' - a, y' - a) ((mem _ _).mpr
      (by rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]))
    simp only [Cross] at this ⊢
    omega
  · ext ⟨x, y⟩
    rw [mem_shift, mem]
    constructor
    · rintro ⟨h₁, h₂, m⟩
      rwa [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂] at m
    · intro m
      have := h.bound m
      exact ⟨by omega, by omega,
        by rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]⟩

lemma side_or {m : ℕ} {c : ℕ × ℕ} (h : c ∈ diagonals m) : c ∉ sides m := by
  obtain ⟨a, b⟩ := c
  rw [mem_diagonals] at h
  rw [mem_sides]
  omega

/-- A cut together with the sides. -/
lemma full_of_cut {m : ℕ} {T : Finset (ℕ × ℕ)} (h : IsTriangulation m T) :
    Full 0 (m - 1) (T ∪ sides m) := by
  have mem : T ∈ ({T' ∈ triangulations m | T' ∪ sides m = T ∪ sides m} : Finset _) :=
    mem_filter.mpr ⟨mem_triangulations.mpr h, rfl⟩
  have pos := (card_pos.mpr ⟨T, mem⟩).trans_eq (with_sides m fun M => M = T ∪ sides m)
  obtain ⟨M, hM⟩ := card_pos.mp pos
  rw [mem_filter, mem_fulls] at hM
  exact hM.2 ▸ hM.1

lemma cut_of_full {m : ℕ} {T : Finset (ℕ × ℕ)} (s : T ⊆ diagonals m)
    (h : Full 0 (m - 1) (T ∪ sides m)) : IsTriangulation m T := by
  refine ⟨s, fun c hc d hd => h.apart c (mem_union_left _ hc) d (mem_union_left _ hd),
    fun c hc w => ?_⟩
  have b := mem_diagonals.mp (show (c.1, c.2) ∈ diagonals m from hc)
  have := h.maximal c (mem_chords.mpr (by omega)) fun d hd => by
    rcases mem_union.mp hd with hd | hd
    · exact w d hd
    · exact (side_apart hd (.inr hc)).2
  exact (mem_union.mp this).resolve_right (side_or hc)

/-- Without the sides, a full set is a cut. -/
lemma exists_cut {m : ℕ} {M : Finset (ℕ × ℕ)} (h : Full 0 (m - 1) M) :
    ∃ T, IsTriangulation m T ∧ T ∪ sides m = M := by
  have e : M ∩ diagonals m ∪ sides m = M := by
    ext ⟨a, b⟩
    rw [mem_union, mem_inter]
    constructor
    · rintro (h' | h')
      · exact h'.1
      · rw [mem_sides] at h'
        rcases h'.2.2 with rfl | ⟨rfl, rfl⟩
        · exact h.side (by omega) (by omega)
        · exact h.base (by omega)
    · intro h'
      have := h.bound h'
      rw [mem_diagonals, mem_sides]
      by_cases s : b = a + 1 ∨ (a = 0 ∧ b = m - 1)
      · exact .inr (by omega)
      · exact .inl ⟨h', by omega⟩
  exact ⟨_, cut_of_full inter_subset_right (e.symm ▸ h), e⟩

lemma union_sides_inj {m : ℕ} {T T' : Finset (ℕ × ℕ)} (h : T ⊆ diagonals m) (h' : T' ⊆ diagonals m)
    (e : T ∪ sides m = T' ∪ sides m) : T = T' := by
  ext c
  have := congrArg (c ∈ ·) e
  simp only [mem_union, eq_iff_iff] at this
  constructor
  · exact fun hc => (this.mp (.inl hc)).resolve_right (side_or (h hc))
  · exact fun hc => (this.mpr (.inl hc)).resolve_right (side_or (h' hc))

lemma join_sub {i j : ℕ} {L R : Finset (ℕ × ℕ)} (hL : L ⊆ diagonals (i + 2))
    (hR : R ⊆ diagonals (j + 2)) : join i j L R ⊆ diagonals (i + j + 3) := by
  rintro ⟨a, b⟩ h
  simp only [join, mem_union, mem_filter] at h
  rcases h with (h | h) | h
  · have := mem_diagonals.mp (hL h)
    exact mem_diagonals.mpr (by omega)
  · rw [mem_shift] at h
    have := mem_diagonals.mp (hR h.2.2)
    exact mem_diagonals.mpr (by omega)
  · exact h.1

/-- With all sides, `join` is the gluing at the triangle on the fixed side. -/
lemma join_sides {i j : ℕ} (L R : Finset (ℕ × ℕ)) :
    join i j L R ∪ sides (i + j + 3) =
      glue 0 (i + j + 2) (L ∪ sides (i + 2)) (shift (i + 1) (R ∪ sides (j + 2))) := by
  ext ⟨a, b⟩
  simp only [join, mem_union, mem_filter, mem_glue, mem_shift, mem_sides, mem_diagonals,
    Prod.mk.injEq]
  by_cases x : (a, b) ∈ L
  · simp [x]
  by_cases y : (a - (i + 1), b - (i + 1)) ∈ R
  · simp only [x, y, and_true, false_or, true_or]
    constructor <;> intro h <;> omega
  · simp only [x, y, and_false, false_or, or_false]
    constructor <;> intro h <;> omega

/-- The two parts and the corner `i+1` can be read off from the joined cut, and every cut is joined
from two parts. -/
lemma join_bij (n : ℕ) :
    Set.BijOn (fun x : ℕ × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) => join x.1 (n - x.1) x.2.1 x.2.2)
      {x | x.1 ≤ n ∧ IsTriangulation (x.1 + 2) x.2.1 ∧ IsTriangulation (n - x.1 + 2) x.2.2}
      {T | IsTriangulation (n + 3) T} := by
  have parts {i j : ℕ} {L R : Finset (ℕ × ℕ)} (hL : IsTriangulation (i + 2) L)
      (hR : IsTriangulation (j + 2) R) : Full 0 (i + 1) (L ∪ sides (i + 2)) ∧
      Full (i + 1) (i + j + 2) (shift (i + 1) (R ∪ sides (j + 2))) := by
    refine ⟨full_of_cut hL, ?_⟩
    have := full_shift (a := i + 1) (full_of_cut hR)
    rwa [show i + 1 + (j + 2 - 1) = i + j + 2 by omega] at this
  have joined {i j : ℕ} {L R : Finset (ℕ × ℕ)} (hL : IsTriangulation (i + 2) L)
      (hR : IsTriangulation (j + 2) R) : IsTriangulation (i + j + 3) (join i j L R) := by
    refine cut_of_full (join_sub hL.sub hR.sub) ?_
    rw [join_sides]
    exact glue_full (by omega) (by omega) (parts hL hR).1 (parts hL hR).2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, L, R⟩ ⟨hi, hL, hR⟩
    dsimp only at hi hL hR
    have := joined hL hR
    rwa [show i + (n - i) + 3 = n + 3 by omega] at this
  · rintro ⟨i, L, R⟩ ⟨hi, hL, hR⟩ ⟨i', L', R'⟩ ⟨hi', hL', hR'⟩ e
    dsimp only at hi hL hR hi' hL' hR' e
    have g := join_sides (i := i) (j := n - i) L R
    have g' := join_sides (i := i') (j := n - i') L' R'
    rw [show i + (n - i) = n by omega] at g
    rw [show i' + (n - i') = n by omega] at g'
    have f := parts hL hR
    have f' := parts hL' hR'
    rw [show i + (n - i) = n by omega] at f
    rw [show i' + (n - i') = n by omega] at f'
    have same := g.symm.trans ((congrArg (· ∪ sides (n + 3)) e).trans g')
    have F := glue_full (by omega) (by omega) f.1 f.2
    have r : i + 1 = i' + 1 := by
      refine F.apex_unique ⟨mem_glue.mpr (.inr (.inl (f.1.base (by omega)))),
        mem_glue.mpr (.inr (.inr (f.2.base (by omega))))⟩ ?_
      rw [same]
      exact ⟨mem_glue.mpr (.inr (.inl (f'.1.base (by omega)))),
        mem_glue.mpr (.inr (.inr (f'.2.base (by omega))))⟩
    obtain rfl : i = i' := by omega
    have s := part_glue (by omega) (by omega) f.1 f.2
    have s' := part_glue (by omega) (by omega) f'.1 f'.2
    rw [same] at s
    have a := union_sides_inj hL.sub hL'.sub (s.1.symm.trans s'.1)
    have b := union_sides_inj hR.sub hR'.sub (shift_injective _ (s.2.symm.trans s'.2))
    rw [a, b]
  · intro T hT
    have F : Full 0 (n + 2) (T ∪ sides (n + 3)) := full_of_cut hT
    obtain ⟨r, h₁, h₂, l, l'⟩ := F.exists_apex (by omega)
    obtain ⟨A, B, e⟩ := F.split h₁ h₂ l l'
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    obtain ⟨L, hL, eL⟩ := exists_cut (m := i + 2) A
    rw [show n + 2 = i + 1 + (n - i + 2 - 1) by omega] at B
    obtain ⟨N, hN, eN⟩ := exists_shift B
    obtain ⟨R, hR, eR⟩ := exists_cut (m := n - i + 2) hN
    refine ⟨(i, L, R), ⟨by dsimp only; omega, hL, hR⟩, ?_⟩
    have sub := (joined hL hR).sub
    have g := join_sides (i := i) (j := n - i) L R
    rw [show i + (n - i) = n by omega] at g sub
    refine union_sides_inj sub hT.sub ?_
    rw [g, eL, eR, eN, show i + 1 + (n - i + 2 - 1) = n + 2 by omega, e]

lemma join_inj {n i i' : ℕ} {L R L' R' : Finset (ℕ × ℕ)} (hi : i ≤ n) (hi' : i' ≤ n)
    (hL : IsTriangulation (i + 2) L) (hR : IsTriangulation (n - i + 2) R)
    (hL' : IsTriangulation (i' + 2) L') (hR' : IsTriangulation (n - i' + 2) R')
    (e : join i (n - i) L R = join i' (n - i') L' R') : i = i' ∧ L = L' ∧ R = R' := by
  have key : (i, L, R) = (i', L', R') := by
    refine (join_bij n).injOn ⟨hi, hL, hR⟩ ⟨hi', hL', hR'⟩ ?_
    dsimp only
    exact e
  simpa only [Prod.mk.injEq] using key

/-- A binary tree that is not empty is a node with a left and a right binary tree. -/
lemma node_bij (n : ℕ) :
    Set.BijOn (fun x : ℕ × BinaryTree Unit × BinaryTree Unit => BinaryTree.node () x.2.1 x.2.2)
      {x | x.1 ≤ n ∧ x.2.1.numNodes = x.1 ∧ x.2.2.numNodes = n - x.1}
      {t | t.numNodes = n + 1} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, u, v⟩ ⟨h, hu, hv⟩
    dsimp only at h hu hv
    simp only [Set.mem_ofPred_eq, BinaryTree.numNodes]
    omega
  · rintro ⟨i, u, v⟩ ⟨h, hu, hv⟩ ⟨i', u', v'⟩ ⟨h', hu', hv'⟩ e
    dsimp only at h hu hv h' hu' hv' e
    injection e with _ e₁ e₂
    subst e₁ e₂
    rw [← hu, ← hu']
  · rintro (_ | ⟨_, u, v⟩) h
    · simp [BinaryTree.numNodes] at h
    · simp only [Set.mem_ofPred_eq, BinaryTree.numNodes] at h
      exact ⟨(u.numNodes, u, v), ⟨by dsimp only; omega, rfl, by dsimp only; omega⟩, rfl⟩

lemma segment (T : Finset (ℕ × ℕ)) : IsTriangulation 2 T ↔ T = ∅ := by
  have none : diagonals 2 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h
    rw [mem_diagonals] at h
    omega
  constructor
  · exact fun h => subset_empty.mp (none ▸ h.sub)
  · rintro rfl
    exact ⟨empty_subset _, by simp, by simp [none]⟩

/-- The translation is a bijection, by induction along the cut. -/
lemma translate_bij (n : ℕ) :
    Set.BijOn translate {t | t.numNodes = n} {T | IsTriangulation (n + 2) T} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · refine ⟨?_, ?_, ?_⟩
      · rintro (_ | ⟨_, u, v⟩) h
        · exact (segment _).mpr rfl
        · simp [BinaryTree.numNodes] at h
      · rintro (_ | ⟨_, u, v⟩) h (_ | ⟨_, u', v'⟩) h' _
        · rfl
        all_goals simp [BinaryTree.numNodes] at h h'
      · intro T hT
        exact ⟨.nil, rfl, ((segment T).mp hT).symm⟩
    · have J := join_bij n
      have image {i : ℕ} (hi : i < n + 1) {w : BinaryTree Unit} (hw : w.numNodes = i) :
          IsTriangulation (i + 2) (translate w) := (ih i hi).mapsTo hw
      refine ⟨?_, ?_, ?_⟩
      · rintro (_ | ⟨_, u, v⟩) h
        · simp [BinaryTree.numNodes] at h
        · simp only [Set.mem_ofPred_eq, BinaryTree.numNodes] at h
          have hv : v.numNodes = n - u.numNodes := by omega
          have := J.mapsTo (x := (u.numNodes, translate u, translate v)) ⟨by dsimp only; omega,
            image (by omega) rfl, image (by omega) hv⟩
          rwa [translate, hv]
      · rintro (_ | ⟨_, u, v⟩) h (_ | ⟨_, u', v'⟩) h' e
        · rfl
        · simp [BinaryTree.numNodes] at h
        · simp [BinaryTree.numNodes] at h'
        · simp only [Set.mem_ofPred_eq, BinaryTree.numNodes] at h h'
          have hv : v.numNodes = n - u.numNodes := by omega
          have hv' : v'.numNodes = n - u'.numNodes := by omega
          have e : join u.numNodes (n - u.numNodes) (translate u) (translate v) =
              join u'.numNodes (n - u'.numNodes) (translate u') (translate v') := by
            rw [← hv, ← hv']
            simpa only [translate] using e
          have hu : u.numNodes ≤ n := by omega
          have hu' : u'.numNodes ≤ n := by omega
          have i₁ := image (i := u.numNodes) (by omega) (w := u) rfl
          have i₂ := image (i := n - u.numNodes) (by omega) hv
          have i₃ := image (i := u'.numNodes) (by omega) (w := u') rfl
          have i₄ := image (i := n - u'.numNodes) (by omega) hv'
          obtain ⟨a, b, c⟩ := join_inj hu hu' i₁ i₂ i₃ i₄ e
          have w : v.numNodes = n - u'.numNodes := by rw [hv, a]
          have e₁ : u = u' := (ih u'.numNodes (by omega)).injOn a rfl b
          have e₂ : v = v' := (ih (n - u'.numNodes) (by omega)).injOn w hv' c
          rw [e₁, e₂]
      · intro T hT
        obtain ⟨⟨i, L, R⟩, ⟨hi, hL, hR⟩, e⟩ := J.surjOn hT
        dsimp only at hi hL hR e
        obtain ⟨u, hu, rfl⟩ := (ih i (by omega)).surjOn hL
        obtain ⟨v, hv, rfl⟩ := (ih (n - i) (by omega)).surjOn hR
        rw [Set.mem_ofPred_eq] at hu hv
        refine ⟨.node () u v, ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, BinaryTree.numNodes]; omega
        · rw [translate, hu, hv, e]

/-- `IsTriangulation` can also be read off from the number of the diagonals. -/
lemma cut_iff_card {m : ℕ} (hm : 3 ≤ m) (T : Finset (ℕ × ℕ)) :
    IsTriangulation m T ↔
      T ⊆ diagonals m ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Cross c d) ∧ #T = m - 3 := by
  constructor
  · exact fun h => ⟨h.sub, h.apart, (h.numbers hm).1⟩
  · rintro ⟨s, a, e⟩
    -- Take a largest set without crossings that contains `T`.
    obtain ⟨U, hU, last⟩ := exists_max_image
      ({U ∈ (diagonals m).powerset | T ⊆ U ∧ ∀ c ∈ U, ∀ d ∈ U, ¬ Cross c d} : Finset _) card
      ⟨T, mem_filter.mpr ⟨mem_powerset.mpr s, Subset.rfl, a⟩⟩
    rw [mem_filter, mem_powerset] at hU
    have tri : IsTriangulation m U := by
      refine ⟨hU.1, hU.2.2, fun c hc w => ?_⟩
      by_contra no
      have := last (insert c U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hc hU.1),
        hU.2.1.trans (subset_insert _ _), ?_⟩)
      · rw [card_insert_of_notMem no] at this
        omega
      · intro x hx y hy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · simp only [Cross]; omega
        · exact w y hy'
        · have := w x hx'
          simp only [Cross] at this ⊢
          omega
        · exact hU.2.2 x hx' y hy'
    rwa [eq_of_subset_of_card_le hU.2.1 (by rw [(tri.numbers hm).1, e])]

/-- A partition of `{1, 2, 3, 4}` with crossing blocks has the blocks `{1, 3}` and `{2, 4}`. -/
lemma crossing_iff (P : Finpartition (Icc 1 4)) :
    ¬ NonCrossing P ↔ P.parts = {{1, 3}, {2, 4}} := by
  rw [NonCrossing, not_not]
  constructor
  · rintro ⟨a, b, c, d, h₁, h₂, h₃, B, hB, B', hB', ne, ha, hc, hb, hd⟩
    have := mem_Icc.mp (P.le hB ha)
    have := mem_Icc.mp (P.le hB' hd)
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 3 := by omega
    obtain rfl : d = 4 := by omega
    have apart {x : ℕ} (h : x ∈ B) (h' : x ∈ B') : False := ne (P.eq_of_mem_parts hB hB' h h')
    have range {D : Finset ℕ} (hD : D ∈ P.parts) {x : ℕ} (h : x ∈ D) :
        x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      have := mem_Icc.mp (P.le hD h)
      omega
    have e : B = {1, 3} := by
      ext x
      rw [mem_insert, mem_singleton]
      constructor
      · intro h
        rcases range hB h with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact (apart h hb).elim
        · exact .inr rfl
        · exact (apart h hd).elim
      · rintro (rfl | rfl) <;> assumption
    have e' : B' = {2, 4} := by
      ext x
      rw [mem_insert, mem_singleton]
      constructor
      · intro h
        rcases range hB' h with rfl | rfl | rfl | rfl
        · exact (apart ha h).elim
        · exact .inl rfl
        · exact (apart hc h).elim
        · exact .inr rfl
      · rintro (rfl | rfl) <;> assumption
    rw [← e, ← e']
    ext D
    rw [mem_insert, mem_singleton]
    constructor
    · intro hD
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hD
      rcases range hD hx with rfl | rfl | rfl | rfl
      · exact .inl (P.eq_of_mem_parts hD hB hx ha)
      · exact .inr (P.eq_of_mem_parts hD hB' hx hb)
      · exact .inl (P.eq_of_mem_parts hD hB hx hc)
      · exact .inr (P.eq_of_mem_parts hD hB' hx hd)
    · rintro (rfl | rfl) <;> assumption
  · intro e
    exact ⟨1, 2, 3, 4, by omega, by omega, by omega, {1, 3}, by simp [e], {2, 4}, by simp [e],
      by decide, by simp, by simp, by simp, by simp⟩

/-- The partition with the blocks `{1, 3}` and `{2, 4}`. -/
def crossed : Finpartition (Icc 1 4) where
  parts := {{1, 3}, {2, 4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

lemma fifteen : Nat.card (Finpartition (Icc 1 4)) = 15 := by
  have one : Nat.card {P : Finpartition (Icc 1 4) // ¬ NonCrossing P} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun P Q => Subtype.ext (Finpartition.ext
      (((crossing_iff _).mp P.2).trans ((crossing_iff _).mp Q.2).symm))⟩,
      ⟨⟨crossed, (crossing_iff _).mpr rfl⟩⟩⟩
  have rest : Nat.card {P : Finpartition (Icc 1 4) // NonCrossing P} = 14 := by
    rw [partitions]
    have := C_formula 4
    have seventy : (2 * 4).choose 4 = 70 := by decide
    rw [number, seventy] at this
    norm_num at this
    exact_mod_cast this
  have := Nat.card_congr (Equiv.sumCompl fun P : Finpartition (Icc 1 4) => NonCrossing P)
  have f₁ : Finite {P : Finpartition (Icc 1 4) // NonCrossing P} :=
    Nat.finite_of_card_ne_zero (by omega)
  have f₂ : Finite {P : Finpartition (Icc 1 4) // ¬ NonCrossing P} :=
    Nat.finite_of_card_ne_zero (by omega)
  rw [Nat.card_sum] at this
  omega

/-- The claim `m1`. -/
theorem certificate :
    -- What a cut is. For `m ≥ 3` the sets of diagonals without crossings to which nothing can be
    -- added are those with `m - 3` diagonals, and with the sides they form `m - 2` triangles. For the
    -- segment only the empty set is a cut.
    (∀ m, 3 ≤ m → ∀ T : Finset (ℕ × ℕ),
      (IsTriangulation m T ↔
        T ⊆ diagonals m ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Cross c d) ∧ #T = m - 3) ∧
      (IsTriangulation m T → #(triangles (T ∪ sides m)) = m - 2)) ∧
    (∀ T : Finset (ℕ × ℕ), IsTriangulation 2 T ↔ T = ∅) ∧
    -- The fixed side belongs to exactly one triangle, with a third corner `z` between its ends.
    (∀ n T, IsTriangulation (n + 3) T →
      ∃! z, 0 < z ∧ z < n + 2 ∧ (0, z) ∈ T ∪ sides (n + 3) ∧ (z, n + 2) ∈ T ∪ sides (n + 3)) ∧
    -- For `i ≤ n`, a cut of a polygon with `i + 2` corners and one of a polygon with `n - i + 2`
    -- corners, joined at this triangle, give every cut of the polygon with `n + 3` corners exactly
    -- once.
    (∀ n, Set.BijOn
      (fun x : ℕ × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) => join x.1 (n - x.1) x.2.1 x.2.2)
      {x | x.1 ≤ n ∧ IsTriangulation (x.1 + 2) x.2.1 ∧ IsTriangulation (n - x.1 + 2) x.2.2}
      {T | IsTriangulation (n + 3) T}) ∧
    -- Binary trees are cut in the same way at the root.
    (∀ n, Set.BijOn
      (fun x : ℕ × BinaryTree Unit × BinaryTree Unit => BinaryTree.node () x.2.1 x.2.2)
      {x | x.1 ≤ n ∧ x.2.1.numNodes = x.1 ∧ x.2.2.numNodes = n - x.1}
      {t | t.numNodes = n + 1}) ∧
    -- The numbers of the cuts and of the trees satisfy the same recursion and begin with 1.
    (#(triangulations 2) = 1 ∧ ∀ n, #(triangulations (n + 3)) =
      ∑ i ∈ range (n + 1), #(triangulations (i + 2)) * #(triangulations (n - i + 2))) ∧
    (Nat.card {t : BinaryTree Unit // t.numNodes = 0} = 1 ∧
      ∀ n, Nat.card {t : BinaryTree Unit // t.numNodes = n + 1} =
        ∑ i ∈ range (n + 1), Nat.card {t : BinaryTree Unit // t.numNodes = i} *
          Nat.card {t : BinaryTree Unit // t.numNodes = n - i}) ∧
    -- To cut, to translate the parts and to put them together is a bijection between the binary trees
    -- with `n` nodes and the cuts of a polygon with `n + 2` corners.
    (∀ n, Set.BijOn translate {t | t.numNodes = n} {T | IsTriangulation (n + 2) T}) ∧
    -- There are 15 partitions of `{1, 2, 3, 4}`. Exactly one has crossing blocks, and its blocks are
    -- `{1, 3}` and `{2, 4}`.
    Nat.card (Finpartition (Icc 1 4)) = 15 ∧
    (∃! P : Finpartition (Icc 1 4), ¬ NonCrossing P) ∧
    (∀ P : Finpartition (Icc 1 4), ¬ NonCrossing P ↔ P.parts = {{1, 3}, {2, 4}}) := by
  refine ⟨fun m hm T => ⟨cut_iff_card hm T, fun h => (h.numbers hm).2⟩, segment, ?_, join_bij,
    node_bij, ⟨?_, fun n => ?_⟩, ⟨?_, fun n => ?_⟩, translate_bij, fifteen, ?_, crossing_iff⟩
  · intro n T hT
    have F : Full 0 (n + 2) (T ∪ sides (n + 3)) := full_of_cut hT
    obtain ⟨r, h₁, h₂, l, l'⟩ := F.exists_apex (by omega)
    exact ⟨r, ⟨h₁, h₂, l, l'⟩, fun z h => F.apex_unique h.2.2 ⟨l, l'⟩⟩
  · rw [polygons 0, C_zero]
  · rw [polygons (n + 1), C_succ]
    exact sum_congr rfl fun i _ => by rw [polygons, polygons]
  · rw [trees 0, C_zero]
  · rw [trees (n + 1), C_succ]
    exact sum_congr rfl fun i _ => by rw [trees, trees]
  · exact ⟨crossed, (crossing_iff _).mpr rfl, fun P h =>
      Finpartition.ext ((crossing_iff P).mp h)⟩

end Arche.Developments.SameCut.Claim1
