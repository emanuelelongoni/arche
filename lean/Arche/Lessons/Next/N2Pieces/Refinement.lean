import Arche.Lessons.Series.OnePlaceInEachRow

/-!
# Subnormal series and Schreier's refinement theorem

Auxiliary to `Arche.Lessons.Next.N2Pieces.Infinite`, whose proof cites the refinement theorem
`grp.series.schreier-refinement`. Part 1 of that theorem is proved here by the grid: the cell `(i, j)`
is `S (i+1) (S i ∩ T j)`.
-/

namespace Arche.Lessons.Next.N2Pieces.Refinement

open Subgroup
open Arche.Lessons.Series.OnePlaceInEachRow (below below_swap image mk_mem_image_iff image_normal
  place_equiv)

/-- A subnormal series `G = S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` with `n` steps, each term normal in the one
before it. For convenience the terms after the last one are also written; they are `1`. -/
structure Series (G : Type*) [Group G] (n : ℕ) where
  term : ℕ → Subgroup G
  first : term 0 = ⊤
  last : ∀ i, n ≤ i → term i = ⊥
  le : ∀ i, term (i + 1) ≤ term i
  normal : ∀ i, ((term (i + 1)).subgroupOf (term i)).Normal

variable {G : Type*} [Group G]

instance {n : ℕ} (S : Series G n) (i : ℕ) :
    ((S.term (i + 1)).subgroupOf (S.term i)).Normal := S.normal i

/-- The quotient `S i / S (i + 1)`. -/
abbrev Series.Quot {n : ℕ} (S : Series G n) (i : ℕ) : Type _ :=
  S.term i ⧸ (S.term (i + 1)).subgroupOf (S.term i)

lemma Series.anti {n : ℕ} (S : Series G n) : Antitone S.term := antitone_nat_of_succ_le S.le

/-- `T` refines `S`: the terms of `S` stand in `T` at strictly increasing positions, the first term
at the beginning and the last one at the end. -/
def Refines {n n' : ℕ} (T : Series G n') (S : Series G n) : Prop :=
  ∃ pos : ℕ → ℕ, StrictMono pos ∧ pos 0 = 0 ∧ pos n = n' ∧ ∀ i ≤ n, T.term (pos i) = S.term i

/-- The quotients of `S` and `T` agree up to order and isomorphism. -/
def Equivalent {n n' : ℕ} (S : Series G n) (T : Series G n') : Prop :=
  ∃ σ : Fin n ≃ Fin n', ∀ p : Fin n, Nonempty (S.Quot p ≃* T.Quot (σ p))

/-- Two maps of `K` onto groups with the same kernel have isomorphic images. -/
lemma equiv_of_ker {K Q R : Type*} [Group K] [Group Q] [Group R] (f : K →* Q) (g : K →* R)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x, f x = 1 ↔ g x = 1) :
    Nonempty (Q ≃* R) := by
  have hk : f.ker = g.ker := by ext x; exact h x
  exact ⟨((QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)).trans
    (QuotientGroup.quotientKerEquivOfSurjective g hg)⟩

lemma quot_congr {X Y Z : Subgroup G} (h : X = Y) (_ : (X.subgroupOf Z).Normal)
    (_ : (Y.subgroupOf Z).Normal) : Nonempty ((Z ⧸ X.subgroupOf Z) ≃* (Z ⧸ Y.subgroupOf Z)) := by
  subst h
  exact ⟨MulEquiv.refl _⟩

section Cell

/-- A cell of the grid. -/
def cell (A A' C : Subgroup G) : Subgroup G := A' ⊔ (A ⊓ C)

variable {A A' C C' : Subgroup G}

lemma cell_le (hA : A' ≤ A) : cell A A' C ≤ A := sup_le hA inf_le_left

variable [(A'.subgroupOf A).Normal]

lemma mem_cell (hA : A' ≤ A) {x : G} (hx : x ∈ A) :
    QuotientGroup.mk' (A'.subgroupOf A) ⟨x, hx⟩ ∈ image A A' C ↔ x ∈ cell A A' C := by
  have := mk_mem_image_iff (C := ⊤) (C' := C) hA le_top hx (mem_top x)
  rwa [below, inf_top_eq] at this

/-- One step of the grid: the next cell of the row is normal in the cell, and the quotient is
isomorphic to `(A ∩ C) / (A' ∩ C)(A ∩ C')`. -/
lemma cell_step (hA : A' ≤ A) (hC : C' ≤ C) (hn : (C'.subgroupOf C).Normal) :
    ∃ (_ : ((cell A A' C').subgroupOf (cell A A' C)).Normal)
      (_ : ((below A A' C C').subgroupOf (A ⊓ C)).Normal),
      Nonempty ((cell A A' C ⧸ (cell A A' C').subgroupOf (cell A A' C)) ≃*
        (↥(A ⊓ C) ⧸ (below A A' C C').subgroupOf (A ⊓ C))) := by
  have := image_normal (A := A) (A' := A') hC hn
  let φ : ↥(cell A A' C) →* ↥(image A A' C) :=
    ((QuotientGroup.mk' (A'.subgroupOf A)).comp (inclusion (cell_le hA))).codRestrict _
      fun x => (mem_cell hA (cell_le hA x.2)).mpr x.2
  let f := (QuotientGroup.mk' ((image A A' C').subgroupOf (image A A' C))).comp φ
  have onto : Function.Surjective f := by
    refine (QuotientGroup.mk'_surjective _).comp ?_
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, Subgroup.mem_sup_right ⟨x.2, hx⟩⟩, rfl⟩
  have ker : f.ker = (cell A A' C').subgroupOf (cell A A' C) := by
    ext x
    exact (QuotientGroup.eq_one_iff (φ x)).trans (mem_cell hA (cell_le hA x.2))
  have hn' : ((cell A A' C').subgroupOf (cell A A' C)).Normal := ker ▸ f.normal_ker
  obtain ⟨hb, ⟨e⟩⟩ := place_equiv (A := A) (A' := A') hA hC
  exact ⟨hn', hb, ⟨((QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)).trans e.symm⟩⟩

end Cell

variable {m n : ℕ}

/-- The term at position `p = i n + j` of the refined series is the cell `(i, j)`. -/
def gridTerm (S : Series G m) (T : Series G n) (p : ℕ) : Subgroup G :=
  cell (S.term (p / n)) (S.term (p / n + 1)) (T.term (p % n))

lemma gridTerm_mul (S : Series G m) (T : Series G n) (hn : 0 < n) (i : ℕ) :
    gridTerm S T (i * n) = S.term i := by
  rw [gridTerm, Nat.mul_div_cancel _ hn, Nat.mul_mod_left, T.first, cell, inf_top_eq]
  exact sup_eq_right.mpr (S.le i)

/-- The next term is the next cell of the same row, also at the end of a row. -/
lemma gridTerm_succ (S : Series G m) (T : Series G n) (hn : 0 < n) (p : ℕ) :
    gridTerm S T (p + 1) =
      cell (S.term (p / n)) (S.term (p / n + 1)) (T.term (p % n + 1)) := by
  have hp := Nat.div_add_mod p n
  have hlt := Nat.mod_lt p hn
  rcases Nat.lt_or_ge (p % n + 1) n with h | h
  · have e : p + 1 = p % n + 1 + n * (p / n) := by omega
    rw [gridTerm]
    nth_rw 1 2 3 [e]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h]
  · have e : p + 1 = (p / n + 1) * n := by rw [Nat.add_mul, one_mul, mul_comm]; omega
    rw [e, gridTerm_mul S T hn, T.last _ h, cell, inf_bot_eq, sup_bot_eq]

/-- The refinement of `S` by `T`. -/
def grid (S : Series G m) (T : Series G n) (hn : 0 < n) : Series G (m * n) where
  term := gridTerm S T
  first := by rw [← zero_mul n, gridTerm_mul S T hn, S.first]
  last p hp := by
    have h : m ≤ p / n := (Nat.le_div_iff_mul_le hn).mpr hp
    rw [gridTerm, S.last _ h, S.last _ (h.trans (Nat.le_succ _)), cell, bot_inf_eq, sup_bot_eq]
  le p := by
    rw [gridTerm_succ S T hn]
    exact sup_le_sup_left (inf_le_inf_left _ (T.le _)) _
  normal p := by
    rw [gridTerm_succ S T hn]
    exact (cell_step (S.le _) (T.le _) (T.normal _)).1

lemma grid_refines (S : Series G m) (T : Series G n) (hn : 0 < n) : Refines (grid S T hn) S :=
  ⟨fun i => i * n, fun _ _ h => Nat.mul_lt_mul_of_pos_right h hn, zero_mul n, rfl,
    fun i _ => gridTerm_mul S T hn i⟩

/-- The quotient at `p` is the quotient `(A ∩ C) / (A' ∩ C)(A ∩ C')` at its place in the table. -/
lemma grid_quot (S : Series G m) (T : Series G n) (hn : 0 < n) (p : ℕ) :
    ∃ _ : ((below (S.term (p / n)) (S.term (p / n + 1)) (T.term (p % n))
        (T.term (p % n + 1))).subgroupOf (S.term (p / n) ⊓ T.term (p % n))).Normal,
      Nonempty ((grid S T hn).Quot p ≃* (↥(S.term (p / n) ⊓ T.term (p % n)) ⧸
        (below (S.term (p / n)) (S.term (p / n + 1)) (T.term (p % n))
          (T.term (p % n + 1))).subgroupOf (S.term (p / n) ⊓ T.term (p % n)))) := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := cell_step (S.le (p / n)) (T.le (p % n)) (T.normal (p % n))
  have h0 : ((gridTerm S T (p + 1)).subgroupOf
      (cell (S.term (p / n)) (S.term (p / n + 1)) (T.term (p % n)))).Normal :=
    (grid S T hn).normal p
  obtain ⟨e'⟩ := quot_congr (gridTerm_succ S T hn p) h0 h1
  exact ⟨h2, ⟨e'.trans e⟩⟩

/-- Schreier's refinement theorem, part 1: two subnormal series of length at least `1` have
equivalent refinements. -/
theorem schreier (S : Series G m) (T : Series G n) (hm : 0 < m) (hn : 0 < n) :
    ∃ (S' : Series G (m * n)) (T' : Series G (n * m)),
      Refines S' S ∧ Refines T' T ∧ Equivalent S' T' := by
  refine ⟨grid S T hn, grid T S hm, grid_refines S T hn, grid_refines T S hm,
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv, fun p => ?_⟩
  set q := ((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv) p with hq
  have hval : (q : ℕ) = p / n + m * (p % n) := rfl
  have hi : (p : ℕ) / n < m := Nat.div_lt_of_lt_mul (p.isLt.trans_eq (mul_comm m n))
  have h1 : (q : ℕ) / m = p % n := by
    rw [hval, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hi, zero_add]
  have h2 : (q : ℕ) % m = p / n := by
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  obtain ⟨_, ⟨e⟩⟩ := grid_quot S T hn p
  have h := grid_quot T S hm q
  rw [h1, h2, below_swap, inf_comm] at h
  obtain ⟨_, ⟨e'⟩⟩ := h
  exact ⟨e.trans e'.symm⟩

end Arche.Lessons.Next.N2Pieces.Refinement
