import Arche.Lessons.TypesAndTruth.Elimination
import Mathlib.Order.Setoid.Partition
import Mathlib.Topology.Order.Basic

/-!
# Semialgebraic sets, cells and cell decompositions

The definitions of `logic.real.cell`, and the decomposition of a cylinder by functions that are
ordered over a cell.
-/

namespace Arche.Lessons.TypesAndTruth.Semialgebraic
open TauCeti Set FirstOrder Function

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n m : ℕ}

set_option linter.dupNamespace false in
/-- A set is semialgebraic if it is defined by a formula in the language of ordered fields with
constants from `R`. -/
def Semialgebraic (A : Set (Fin n → R)) : Prop :=
  letI := Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  (univ : Set R).Definable (Language.ring.sum Language.order) A

/-- `y` for a point `(y, x)`. -/
def base (z : Fin (n + 1) → R) : Fin n → R := fun i => z i.castSucc
/-- `x` for a point `(y, x)`. -/
def top (z : Fin (n + 1) → R) : R := z (Fin.last n)
/-- The point `(y, x)`. -/
def pt (y : Fin n → R) (x : R) : Fin (n + 1) → R := Fin.snoc (α := fun _ => R) y x

omit [Field R] [IsStrictOrderedRing R] [LinearOrder R] in
@[simp] lemma base_pt (y : Fin n → R) (x : R) : base (pt y x) = y := by
  funext i; simp [base, pt]
omit [Field R] [IsStrictOrderedRing R] [LinearOrder R] in
@[simp] lemma top_pt (y : Fin n → R) (x : R) : top (pt y x) = x := by simp [top, pt]
omit [Field R] [IsStrictOrderedRing R] [LinearOrder R] in
@[simp] lemma pt_base_top (z : Fin (n + 1) → R) : pt (base z) (top z) = z :=
  Fin.snoc_init_self (α := fun _ => R) z

/-- The graph of `ξ` over `C`. -/
def graph (C : Set (Fin n → R)) (ξ : (Fin n → R) → R) : Set (Fin (n + 1) → R) :=
  {z | base z ∈ C ∧ top z = ξ (base z)}
/-- The strip over `C` between `lo` and `hi`. Here `none` stands for `-∞` and for `∞`. -/
def strip (C : Set (Fin n → R)) (lo hi : Option ((Fin n → R) → R)) : Set (Fin (n + 1) → R) :=
  {z | base z ∈ C ∧ (∀ ξ ∈ lo, ξ (base z) < top z) ∧ ∀ η ∈ hi, top z < η (base z)}

variable [TopologicalSpace R]

/-- `ξ` is a continuous semialgebraic function on `C`. -/
structure Good (C : Set (Fin n → R)) (ξ : (Fin n → R) → R) : Prop where
  cont : ContinuousOn ξ C
  sa : Semialgebraic (graph C ξ)

/-- Cells, by recursion on the number of the coordinates. -/
inductive Cell : ∀ {n : ℕ}, Set (Fin n → R) → Prop
  | point : Cell (univ : Set (Fin 0 → R))
  | graph {k : ℕ} {C : Set (Fin k → R)} {ξ} : Cell C → Good C ξ → Cell (graph C ξ)
  | strip {k : ℕ} {C : Set (Fin k → R)} {lo hi} : Cell C → (∀ ξ ∈ lo, Good C ξ) →
      (∀ η ∈ hi, Good C η) → (∀ ξ ∈ lo, ∀ η ∈ hi, ∀ y ∈ C, ξ y < η y) → Cell (strip C lo hi)

/-- A partition of `Rⁿ` into finitely many cells. -/
structure Part (𝒞 : Set (Set (Fin n → R))) : Prop where
  finite : 𝒞.Finite
  cell : ∀ E ∈ 𝒞, Cell E
  part : Setoid.IsPartition 𝒞

/-- Cell decompositions of `Rⁿ`: the images of the cells of a decomposition under the map that
forgets the last coordinate form a decomposition too. -/
def IsDecomp : ∀ n : ℕ, Set (Set (Fin n → R)) → Prop
  | 0, 𝒞 => Part 𝒞
  | n + 1, 𝒞 => Part 𝒞 ∧ IsDecomp n ((fun E => base '' E) '' 𝒞)

omit [IsStrictOrderedRing R] in
lemma IsDecomp.toPart : ∀ {n : ℕ} {𝒞 : Set (Set (Fin n → R))}, IsDecomp n 𝒞 → Part 𝒞
  | 0, _, h => h
  | _ + 1, _, h => h.1

omit [IsStrictOrderedRing R] in
lemma part_zero : IsDecomp 0 ({univ} : Set (Set (Fin 0 → R))) where
  finite := finite_singleton _
  cell := by rintro _ rfl; exact .point
  part := ⟨fun h => empty_ne_univ (mem_singleton_iff.1 h), fun a => ⟨univ, by simp, by simp⟩⟩

lemma Cell.nonempty {C : Set (Fin n → R)} (h : Cell C) : C.Nonempty := by
  induction h with
  | point => exact univ_nonempty
  | graph _ _ ih => obtain ⟨y, hy⟩ := ih; exact ⟨pt y _, by simpa using hy, by simp; rfl⟩
  | @strip n C lo hi _ _ _ h ih =>
    obtain ⟨y, hy⟩ := ih
    have : ∃ x, (∀ ξ ∈ lo, ξ y < x) ∧ ∀ η ∈ hi, x < η y := by
      rcases lo with _ | ξ <;> rcases hi with _ | η
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨x, hx⟩ := exists_lt (η y); exact ⟨x, by simp, by simpa using hx⟩
      · obtain ⟨x, hx⟩ := exists_gt (ξ y); exact ⟨x, by simpa using hx, by simp⟩
      · obtain ⟨x, h1, h2⟩ := exists_between (h ξ rfl η rfl y hy)
        exact ⟨x, by simpa using h1, by simpa using h2⟩
    obtain ⟨x, h1, h2⟩ := this
    exact ⟨pt y x, by simpa using hy, by simpa using h1, by simpa using h2⟩

/-! ### The pieces of a cylinder -/

omit [IsStrictOrderedRing R] [TopologicalSpace R] in
section
/-- The functions below and above the strip with the number `j`. -/
def lo (ξ : Fin m → (Fin n → R) → R) (j : Fin (m + 1)) : Option ((Fin n → R) → R) :=
  if h : j.val = 0 then none else some (ξ ⟨j.val - 1, by omega⟩)
def hi (ξ : Fin m → (Fin n → R) → R) (j : Fin (m + 1)) : Option ((Fin n → R) → R) :=
  if h : j.val = m then none else some (ξ ⟨j.val, by omega⟩)
/-- The graphs and the strips that `ξ₁ < ⋯ < ξₘ` determine over `C`. -/
def piece (C : Set (Fin n → R)) (ξ : Fin m → (Fin n → R) → R) :
    Fin m ⊕ Fin (m + 1) → Set (Fin (n + 1) → R)
  | .inl j => graph C (ξ j)
  | .inr j => strip C (lo ξ j) (hi ξ j)
/-- The position of the points of a piece relative to the graph with the number `i`. -/
def pos : Fin m ⊕ Fin (m + 1) → Fin m → SignType
  | .inl j, i => if i < j then 1 else if i = j then 0 else -1
  | .inr j, i => if i.val < j.val then 1 else -1
end

omit [TopologicalSpace R] in
lemma pos_inj : Injective (pos (m := m)) := by
  rintro (j | j) (k | k) h
  · have := congrFun h j
    simp only [pos, lt_irrefl, ite_false, ite_true] at this
    split_ifs at this with h1 h2
    · rw [h2]
  · have := congrFun h j
    simp only [pos, lt_irrefl, ite_false, ite_true] at this
    split_ifs at this
  · have := congrFun h k
    simp only [pos, lt_irrefl, ite_false, ite_true] at this
    split_ifs at this
  · have aux : ∀ {j k : Fin (m + 1)}, pos (m := m) (.inr j) = pos (.inr k) → ¬ j.val < k.val := by
      intro j k h hlt
      have := congrFun h ⟨j.val, by omega⟩
      simp [pos, hlt] at this
    have h1 := aux h; have h2 := aux h.symm
    exact congrArg _ (Fin.ext (by omega))

omit [TopologicalSpace R] in
/-- A piece consists of the points over `C` with a certain position relative to the graphs. -/
lemma mem_piece {C : Set (Fin n → R)} {ξ : Fin m → (Fin n → R) → R}
    (mono : ∀ y ∈ C, StrictMono fun j => ξ j y) (s) (z : Fin (n + 1) → R) :
    z ∈ piece C ξ s ↔ base z ∈ C ∧ ∀ i, SignType.sign (top z - ξ i (base z)) = pos s i := by
  rcases s with j | j
  · refine and_congr_right fun hz => ⟨fun h i => ?_, fun h => ?_⟩
    · rw [h]; simp only [pos]
      split_ifs with h1 h2
      · exact sign_pos (sub_pos.2 (mono _ hz h1))
      · rw [h2]; simp
      · exact sign_neg (sub_neg.2 (mono _ hz (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))))
    · have := h j
      simp only [pos, lt_irrefl, ite_false, ite_true, sign_eq_zero_iff] at this
      exact sub_eq_zero.1 this
  · refine and_congr_right fun hz => ⟨fun ⟨h1, h2⟩ i => ?_, fun h => ⟨?_, ?_⟩⟩
    · simp only [pos]
      split_ifs with h
      · refine sign_pos (sub_pos.2 (lt_of_le_of_lt ?_ (h1 _ (by
          rw [lo, dite_eq_right (by omega)]; rfl))))
        exact (mono _ hz).monotone (Fin.le_def.2 (by simp; omega))
      · refine sign_neg (sub_neg.2 (lt_of_lt_of_le (h2 _ (by
          rw [hi, dite_eq_right (by omega)]; rfl)) ?_))
        exact (mono _ hz).monotone (Fin.le_def.2 (by simp; omega))
    · intro η hη
      unfold lo at hη
      split_ifs at hη with h0
      · simp at hη
      · obtain rfl := Option.some.inj hη
        have := h ⟨j.val - 1, by omega⟩
        rw [pos, ite_eq_left (show j.val - 1 < j.val by omega)] at this
        exact sub_pos.1 (sign_eq_one_iff.1 this)
    · intro η hη
      unfold hi at hη
      split_ifs at hη with h0
      · simp at hη
      · obtain rfl := Option.some.inj hη
        have := h ⟨j.val, by omega⟩
        rw [pos, ite_eq_right (by simp)] at this
        exact sub_neg.1 (sign_eq_neg_one_iff.1 this)

omit [TopologicalSpace R] in
/-- The graphs and the strips cover the cylinder. -/
lemma exists_pos {a : Fin m → R} (ha : StrictMono a) (x : R) :
    ∃ s, ∀ i, SignType.sign (x - a i) = pos s i := by
  classical
  have ex : ∃ k, k ≤ m ∧ ∀ i : Fin m, k ≤ i.val → x ≤ a i := ⟨m, le_rfl, fun i h => by omega⟩
  obtain ⟨hk, h1⟩ := Nat.find_spec ex
  have h2 : ∀ i : Fin m, i.val < Nat.find ex → a i < x := by
    intro i hi
    by_contra h
    exact Nat.find_min ex hi ⟨by omega, fun i' h' =>
      (not_lt.1 h).trans (ha.monotone (Fin.le_def.2 h'))⟩
  generalize Nat.find ex = k at *
  by_cases h : ∃ j : Fin m, j.val = k ∧ x = a j
  · obtain ⟨j, rfl, rfl⟩ := h
    refine ⟨.inl j, fun i => ?_⟩
    simp only [pos]
    split_ifs with h3 h4
    · exact sign_pos (sub_pos.2 (ha h3))
    · rw [h4]; simp
    · exact sign_neg (sub_neg.2 (ha (lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h4))))
  · refine ⟨.inr ⟨k, by omega⟩, fun i => ?_⟩
    simp only [pos]
    split_ifs with h3
    · exact sign_pos (sub_pos.2 (h2 i h3))
    · refine sign_neg (sub_neg.2 (lt_of_lt_of_le (lt_of_le_of_ne (h1 ⟨k, by omega⟩ le_rfl)
        fun e => h ⟨_, rfl, e⟩) (ha.monotone (Fin.le_def.2 (not_lt.1 h3)))))

omit [IsStrictOrderedRing R] in
lemma cell_piece {C : Set (Fin n → R)} (hC : Cell C) {ξ : Fin m → (Fin n → R) → R}
    (good : ∀ j, Good C (ξ j)) (mono : ∀ y ∈ C, StrictMono fun j => ξ j y) (s) :
    Cell (piece C ξ s) := by
  rcases s with j | j
  · exact hC.graph (good j)
  · refine hC.strip ?_ ?_ ?_
    · intro η h; unfold lo at h; split_ifs at h
      · simp at h
      · exact Option.some.inj h ▸ good _
    · intro η h; unfold hi at h; split_ifs at h
      · simp at h
      · exact Option.some.inj h ▸ good _
    · intro η h η' h' y hy
      unfold lo at h; unfold hi at h'
      split_ifs at h h' with h1 h2 <;> simp at h
      · simp at h'
      · rw [← Option.some.inj h', ← h]; exact mono y hy (Fin.lt_def.2 (show j.val - 1 < j.val by omega))

omit [TopologicalSpace R] in
lemma base_piece {C : Set (Fin n → R)}
    {ξ : Fin m → (Fin n → R) → R}
    (mono : ∀ y ∈ C, StrictMono fun j => ξ j y) (s) : base '' piece C ξ s = C := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ((mem_piece mono _ _).1 hz).1
  · intro hy
    suffices ∃ x, ∀ i, SignType.sign (x - ξ i y) = pos s i by
      obtain ⟨x, hx⟩ := this
      exact ⟨pt y x, (mem_piece mono _ _).2 (by simpa using ⟨hy, hx⟩), base_pt _ _⟩
    let a : Fin m → R := fun j => ξ j y
    have ha : StrictMono a := mono y hy
    rcases s with j | j
    · exact ⟨a j, fun i => (((mem_piece (z := pt y (a j)) mono (.inl j)).1
        ⟨by simpa using hy, by simp [a]⟩).2 i).trans rfl |>.symm ▸ by simp [a]⟩
    · have : ∃ x, (∀ i : Fin m, i.val < j.val → a i < x) ∧ ∀ i : Fin m, j.val ≤ i.val → x < a i := by
        by_cases h0 : j.val = 0 <;> by_cases h1 : j.val = m
        · exact ⟨0, fun i hi => by omega, fun i hi => by omega⟩
        · obtain ⟨x, hx⟩ := exists_lt (a ⟨j.val, by omega⟩)
          exact ⟨x, fun i hi => by omega, fun i hi => hx.trans_le (ha.monotone (Fin.le_def.2 hi))⟩
        · obtain ⟨x, hx⟩ := exists_gt (a ⟨j.val - 1, by omega⟩)
          exact ⟨x, fun i hi => (ha.monotone (Fin.le_def.2 (by simp; omega))).trans_lt hx,
            fun i hi => by omega⟩
        · obtain ⟨x, hx, hx'⟩ := exists_between
            (ha (show (⟨j.val - 1, by omega⟩ : Fin m) < ⟨j.val, by omega⟩ from
              Fin.lt_def.2 (show j.val - 1 < j.val by omega)))
          exact ⟨x, fun i hi => (ha.monotone (Fin.le_def.2 (by simp; omega))).trans_lt hx,
            fun i hi => hx'.trans_le (ha.monotone (Fin.le_def.2 hi))⟩
      obtain ⟨x, h1, h2⟩ := this
      refine ⟨x, fun i => ?_⟩
      simp only [pos]
      split_ifs with h
      · exact sign_pos (sub_pos.2 (h1 i h))
      · exact sign_neg (sub_neg.2 (h2 i (not_lt.1 h)))

/-- The pieces over all cells of a decomposition of `Rⁿ`. -/
def total {ι : Type*} (D : ι → Set (Fin n → R)) {m : ι → ℕ}
    (ξ : ∀ i, Fin (m i) → (Fin n → R) → R) (s : Σ i, Fin (m i) ⊕ Fin (m i + 1)) :
    Set (Fin (n + 1) → R) := piece (D s.1) (ξ s.1) s.2

/-- If over each cell of a decomposition of `Rⁿ` ordered continuous semialgebraic functions are
given, their graphs and the strips between them form a decomposition of `Rⁿ⁺¹`. -/
lemma decomp_succ {ι : Type*} [Finite ι] {D : ι → Set (Fin n → R)} (inj : Injective D)
    (hD : IsDecomp n (range D)) {m : ι → ℕ} {ξ : ∀ i, Fin (m i) → (Fin n → R) → R}
    (good : ∀ i j, Good (D i) (ξ i j)) (mono : ∀ i, ∀ y ∈ D i, StrictMono fun j => ξ i j y) :
    IsDecomp (n + 1) (range (total D ξ)) ∧ Injective (total D ξ) := by
  have hc : ∀ i, Cell (D i) := fun i => hD.toPart.cell _ ⟨i, rfl⟩
  have hcell : ∀ s, Cell (total D ξ s) := fun s => cell_piece (hc _) (good _) (mono _) _
  have disj : ∀ s s' z, z ∈ total D ξ s → z ∈ total D ξ s' → s = s' := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ z h h'
    have h := (mem_piece (mono i) _ _).1 h
    have h' := (mem_piece (mono i') _ _).1 h'
    obtain rfl : i = i' := by
      obtain ⟨E, _, hE⟩ := hD.toPart.part.2 (base z)
      exact inj ((hE _ ⟨⟨i, rfl⟩, h.1⟩).trans (hE _ ⟨⟨i', rfl⟩, h'.1⟩).symm)
    obtain rfl := pos_inj (funext fun j => (h.2 j).symm.trans (h'.2 j))
    rfl
  have dinj : Injective (total D ξ) := fun s s' e => by
    obtain ⟨z, hz⟩ := (hcell s).nonempty
    exact disj s s' z hz (e ▸ hz)
  refine ⟨⟨⟨finite_range _, by rintro _ ⟨s, rfl⟩; exact hcell s, ?_, fun z => ?_⟩, ?_⟩, dinj⟩
  · rintro ⟨s, hs⟩; exact (hcell s).nonempty.ne_empty hs
  · obtain ⟨_, ⟨⟨i, rfl⟩, hi⟩, _⟩ := hD.toPart.part.2 (base z)
    obtain ⟨s, hs⟩ := exists_pos (mono i _ hi) (top z)
    have hz : z ∈ total D ξ ⟨i, s⟩ := (mem_piece (mono i) _ _).2 ⟨hi, hs⟩
    refine ⟨_, ⟨⟨_, rfl⟩, hz⟩, ?_⟩
    rintro _ ⟨⟨s', rfl⟩, h'⟩
    rw [disj _ _ _ h' hz]
  · convert hD
    ext E
    simp only [mem_image, mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s.1, (base_piece (mono _) _).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i, .inr 0⟩, base_piece (mono _) _⟩

/-! ### Semialgebraic sets and polynomials -/

variable [IsRealClosed R]

omit [TopologicalSpace R] in
/-- By the elimination of quantifiers the sets defined by formulas are the finite combinations of
sets given by polynomial equations and inequalities. -/
lemma semialgebraic_iff {A : Set (Fin n → R)} : Semialgebraic A ↔ IsSemialgebraic A := by
  let _ := Ring.compatibleRingOfRing R
  let _ := Language.orderStructure R
  have : (Language.ring.sum Language.order).OrderedStructure R := ⟨fun x => Iff.rfl⟩
  exact isSemialgebraic_iff_definable.symm

omit [TopologicalSpace R] in
/-- The normal form in `logic.real.cell`: a semialgebraic set is a finite union of sets of the form
`{x | p(x) = 0, q₁(x) > 0, …, qₖ(x) > 0}`. -/
theorem normal_form {A : Set (Fin n → R)} : Semialgebraic A ↔
    ∃ (N k : ℕ) (p : Fin N → MvPolynomial (Fin n) R) (q : Fin N → Fin k → MvPolynomial (Fin n) R),
      A = ⋃ i, {x | MvPolynomial.eval x (p i) = 0 ∧ ∀ j, 0 < MvPolynomial.eval x (q i j)} := by
  classical
  rw [semialgebraic_iff]
  constructor
  · intro h
    obtain ⟨m, p, Φ, rfl⟩ := h.exists_eq_setOf_sign_eval
    let T := {τ : Fin m → SignType // Φ τ}
    let e := Fintype.equivFin T
    -- a condition on signs is one equation and strict inequalities
    refine ⟨Fintype.card T, m, fun i => ∑ j, if (e.symm i).1 j = 0 then p j ^ 2 else 0,
      fun i j => if (e.symm i).1 j = 0 then 1 else if (e.symm i).1 j = 1 then p j else -p j, ?_⟩
    ext x
    have key : ∀ τ : Fin m → SignType, (∀ j, SignType.sign (MvPolynomial.eval x (p j)) = τ j) ↔
        MvPolynomial.eval x (∑ j, if τ j = 0 then p j ^ 2 else 0) = 0 ∧
          ∀ j, 0 < MvPolynomial.eval x (if τ j = 0 then 1 else if τ j = 1 then p j else -p j) := by
      intro τ
      rw [map_sum, Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => by split_ifs <;> simp [sq_nonneg])]
      simp only [Finset.mem_univ, true_implies, ← forall_and]
      refine forall_congr' fun j => ?_
      generalize τ j = s
      rcases s with _ | _ | _ <;> simp [sign_eq_one_iff, sign_eq_neg_one_iff]
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      refine ⟨e ⟨_, h⟩, ?_⟩
      rw [Equiv.symm_apply_apply]; exact (key _).1 fun j => rfl
    · rintro ⟨i, hi⟩
      have := (key _).2 hi
      rw [funext this]; exact (e.symm i).2
  · rintro ⟨N, k, p, q, rfl⟩
    refine .iUnion fun i => ?_
    convert (isSemialgebraic_eval_eq_zero (p i)).inter
      (IsSemialgebraic.iInter fun j => isSemialgebraic_eval_pos (q i j)) using 1
    ext x; simp

/-- A cell is a semialgebraic set. -/
lemma Cell.semialgebraic {C : Set (Fin n → R)} (h : Cell C) : IsSemialgebraic C := by
  induction h with
  | point => exact isSemialgebraic_univ
  | graph _ h _ => exact semialgebraic_iff.1 h.sa
  | @strip n C lo hi _ h1 h2 _ ih =>
    -- `(y, x)` such that the graph contains `(y, x')` with `x' < x`
    have sw : ∀ ξ, Good C ξ → IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C ∧
        ξ (base z) < top z} ∧ IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C ∧
        top z < ξ (base z)} := by
      intro ξ h
      have g := semialgebraic_iff.1 h.sa
      have aux : ∀ (Q : R → R → Prop), IsSemialgebraic {w : Fin (n + 2) → R |
          Q (w 0) (w (Fin.last _))} → IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C ∧
            Q (ξ (base z)) (top z)} := by
        intro Q hQ
        let swp : Fin (n + 1) → Fin (n + 2) :=
          Fin.snoc (α := fun _ => Fin (n + 2)) (fun i : Fin n => i.castSucc.succ) 0
        have h1 := g.preimage_comp (σ := Fin (n + 2)) swp
        convert HasSemialgebraicProjections.isSemialgebraic_image_tail (h1.inter hQ) using 1
        have cb : ∀ w : Fin (n + 2) → R, base (w ∘ swp) = base (Fin.tail w) := fun w => by
          funext i; simp [base, Fin.tail, swp]
        have ct : ∀ w : Fin (n + 2) → R, top (w ∘ swp) = w 0 := fun w => by simp [top, swp]
        have tt : ∀ w : Fin (n + 2) → R, w (Fin.last _) = top (Fin.tail w) := fun w => by
          rw [top, Fin.tail, Fin.succ_last]
        have gm : ∀ w : Fin (n + 2) → R, w ∘ swp ∈ Semialgebraic.graph C ξ ↔
            base (Fin.tail w) ∈ C ∧ w 0 = ξ (base (Fin.tail w)) := fun w => by
          rw [Semialgebraic.graph, mem_ofPred_eq, cb, ct]
        ext z
        constructor
        · rintro ⟨hz, h⟩
          exact ⟨Fin.cons (ξ (base z)) z, ⟨(gm _).2 (by simpa using hz), by
            simpa [tt] using h⟩, Fin.tail_cons _ _⟩
        · rintro ⟨w, ⟨h1, h3⟩, rfl⟩
          obtain ⟨h1, h2⟩ := (gm _).1 h1
          exact ⟨h1, by rw [← h2, ← tt]; exact h3⟩
      have e1 := isSemialgebraic_eval_lt (R := R)
        (MvPolynomial.X (0 : Fin (n + 2))) (MvPolynomial.X (Fin.last _))
      have e2 := isSemialgebraic_eval_lt (R := R)
        (MvPolynomial.X (Fin.last _)) (MvPolynomial.X (0 : Fin (n + 2)))
      simp only [MvPolynomial.eval_X] at e1 e2
      exact ⟨aux (· < ·) e1, aux (fun a b => b < a) e2⟩
    have hb : IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C} := ih.preimage_comp Fin.castSucc
    have l : IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C ∧ ∀ ξ ∈ lo, ξ (base z) < top z} := by
      rcases lo with _ | ξ
      · simpa using hb
      · simpa using (sw ξ (h1 ξ rfl)).1
    have u : IsSemialgebraic {z : Fin (n + 1) → R | base z ∈ C ∧ ∀ ξ ∈ hi, top z < ξ (base z)} := by
      rcases hi with _ | ξ
      · simpa using hb
      · simpa using (sw ξ (h2 ξ rfl)).2
    convert l.inter u using 1
    ext z; simp only [Semialgebraic.strip, mem_ofPred_eq, mem_inter_iff]; tauto

end Arche.Lessons.TypesAndTruth.Semialgebraic
