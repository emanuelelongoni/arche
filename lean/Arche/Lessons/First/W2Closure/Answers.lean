import Mathlib.Data.PNat.Prime
import Mathlib.Data.PNat.Interval
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic
import Arche.Lessons.Category.Polarity

/-! # Closed sets of some relations

`cols R` is the map `ρ` and `rows R` the map `λ` of a relation `R`. -/

namespace Arche.Lessons.First.W2Closure.Answers
open Arche.Polarity

/-- `A` is closed on the left: `λρ(A) = A`. -/
def Closed {X Y : Type*} (R : X → Y → Prop) (A : Set X) : Prop := rows R (cols R A) = A

/-- The closed sets on the left are the sets `λ(B)`. -/
lemma closed_iff {X Y : Type*} (R : X → Y → Prop) (A : Set X) :
    Closed R A ↔ ∃ B, rows R B = A := (images R A ∅).1

/-! ## Divisors and multiples -/

/-- `a` divides `b`, for positive whole numbers. -/
def Div (a b : ℕ+) : Prop := a ∣ b

/-- The set `D(n)` of all divisors of `n`. -/
def D (n : ℕ+) : Set ℕ+ := {d | d ∣ n}

/-- A nonempty set `B` has a greatest common divisor `n`, and the common divisors of `B` are the
divisors of `n`. For a common divisor `d` the least common multiple of `d` and `n` is a common
divisor too, so it is `n`. -/
theorem common {B : Set ℕ+} (hB : B.Nonempty) :
    ∃ n, IsGreatest {d | ∀ b ∈ B, d ∣ b} n ∧ rows Div B = D n := by
  obtain ⟨b, hb⟩ := hB
  have fin : {d : ℕ+ | ∀ b ∈ B, d ∣ b}.Finite :=
    (Set.finite_Icc 1 b).subset fun d hd => ⟨PNat.le_of_dvd (one_dvd d), PNat.le_of_dvd (hd b hb)⟩
  obtain ⟨n, hn, top⟩ := Set.exists_max_image _ id fin ⟨1, fun b _ => one_dvd b⟩
  refine ⟨n, ⟨hn, top⟩, ?_⟩
  ext d
  refine ⟨fun hd => ?_, fun hd b hb => dvd_trans hd (hn b hb)⟩
  have small : PNat.lcm d n ≤ n := top _ fun b hb => PNat.lcm_dvd (hd b hb) (hn b hb)
  have eq : PNat.lcm d n = n := le_antisymm small (PNat.le_of_dvd (PNat.dvd_lcm_right d n))
  exact eq ▸ PNat.dvd_lcm_left d n

theorem rows_empty {X Y : Type*} (R : X → Y → Prop) : rows R ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h => h.elim

/-- The closed sets are the sets `D(n)` and the whole set. -/
theorem div_closed (A : Set ℕ+) : Closed Div A ↔ (∃ n, A = D n) ∨ A = Set.univ := by
  rw [closed_iff]
  constructor
  · rintro ⟨B, rfl⟩
    rcases B.eq_empty_or_nonempty with rfl | hB
    · exact .inr (rows_empty Div)
    · obtain ⟨n, -, h⟩ := common hB
      exact .inl ⟨n, h⟩
  · rintro (⟨n, rfl⟩ | rfl)
    · exact ⟨{n}, by ext d; simp [rows, D, Div]⟩
    · exact ⟨∅, rows_empty Div⟩

/-- The multiples of 4 and 6 are the multiples of 12. -/
theorem four_six : cols Div {4, 6} = {m | 12 ∣ m} := by
  ext m
  simp only [cols, Div, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Set.mem_ofPred_eq, PNat.dvd_iff]
  change 4 ∣ (m : ℕ) ∧ 6 ∣ (m : ℕ) ↔ 12 ∣ (m : ℕ)
  omega

theorem closure_four_six : rows Div (cols Div {4, 6}) = D 12 := by
  rw [four_six]
  ext d
  exact ⟨fun h => h 12 (dvd_refl 12), fun h _ hm => dvd_trans h hm⟩

theorem divisors_twelve : D 12 = {1, 2, 3, 4, 6, 12} := by
  ext d
  constructor
  · intro h
    have le : d ≤ 12 := PNat.le_of_dvd h
    change d ∣ 12 at h
    revert h
    have pos := d.pos
    have le' : (d : ℕ) ≤ 12 := le
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (d : ℕ) = k := ⟨_, rfl⟩
    rw [PNat.dvd_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj]
    rw [hk] at pos le' ⊢
    change k ∣ 12 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 12
    interval_cases k <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact PNat.dvd_iff.2 (by decide)

/-! ## Perpendicular vectors -/

/-- The space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `x · y = 0`. -/
def Perp {n : ℕ} (x y : E n) : Prop := ∑ i, x i * y i = 0

variable {n : ℕ}

lemma perp_iff (x y : E n) : Perp x y ↔ inner ℝ x y = 0 := by
  simp [Perp, PiLp.inner_apply, mul_comm]

lemma perp_comm (x y : E n) : Perp x y ↔ Perp y x := by simp only [Perp, mul_comm]

lemma rows_eq_cols (A : Set (E n)) : rows Perp A = cols Perp A := by
  ext x
  exact forall₂_congr fun y _ => perp_comm x y

/-- The vectors perpendicular to `A` are those perpendicular to the span of `A`. -/
theorem perp_span (A : Set (E n)) : cols Perp A = ((Submodule.span ℝ A)ᗮ : Submodule ℝ (E n)) := by
  ext y
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact (perp_iff x y).1 (h x hx)
    | zero => exact inner_zero_left y
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r u _ hu => rw [inner_smul_left, hu, mul_zero]
  · exact fun h x hx => (perp_iff x y).2 (h x (Submodule.subset_span hx))

/-- `λρ(A)` is the span of `A`. -/
theorem perp_closure (A : Set (E n)) : rows Perp (cols Perp A) = Submodule.span ℝ A := by
  rw [rows_eq_cols, perp_span, perp_span, Submodule.span_eq, Submodule.orthogonal_orthogonal]

/-- The closed sets are the subspaces. -/
theorem perp_closed (A : Set (E n)) : Closed Perp A ↔ ∃ W : Submodule ℝ (E n), A = W := by
  constructor
  · exact fun h => ⟨_, h.symm.trans (perp_closure A)⟩
  · rintro ⟨W, rfl⟩
    rw [Closed, perp_closure, Submodule.span_eq]

/-- In `ℝ³` a line and the plane perpendicular to it answer each other. -/
theorem line_plane (W : Submodule ℝ (E 3)) (hW : Module.finrank ℝ W = 1) :
    ∃ P : Submodule ℝ (E 3), Module.finrank ℝ P = 2 ∧
      cols Perp (W : Set (E 3)) = P ∧ rows Perp (P : Set (E 3)) = W := by
  have plane : cols Perp (W : Set (E 3)) = (Wᗮ : Submodule ℝ (E 3)) := by
    rw [perp_span, Submodule.span_eq]
  refine ⟨Wᗮ, ?_, plane, ?_⟩
  · have := Submodule.finrank_add_finrank_orthogonal W
    rw [hW, finrank_euclideanSpace_fin] at this
    omega
  · rw [← plane, perp_closure, Submodule.span_eq]

/-! ## Bounds of fractions -/

/-- The relation `≤` on the fractions. -/
def Le (x y : ℚ) : Prop := x ≤ y

/-- A fraction as an element of the line with `-∞` and `+∞`. -/
def up (x : ℚ) : EReal := ((x : ℝ) : EReal)

lemma up_le {x y : ℚ} : up x ≤ up y ↔ x ≤ y := by simp [up]

/-- The fractions up to `r`. -/
def below (r : EReal) : Set ℚ := {x | up x ≤ r}

/-- Between two different elements of the extended line lies a fraction. -/
theorem below_subset (r s : EReal) : below r ⊆ below s ↔ r ≤ s := by
  refine ⟨fun h => ?_, fun h x hx => le_trans hx h⟩
  by_contra lt
  obtain ⟨q, h₁, h₂⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 lt)
  exact absurd (h (show up q ≤ r from h₂.le)) (not_le.2 h₁)

/-- A set of lower bounds is `below r` for the infimum `r` in the extended line. -/
theorem lower (B : Set ℚ) : rows Le B = below (sInf (up '' B)) := by
  ext x
  constructor
  · intro h
    change up x ≤ sInf (up '' B)
    refine le_sInf ?_
    rintro _ ⟨b, hb, rfl⟩
    exact up_le.2 (h b hb)
  · intro h b hb
    have low : sInf (up '' B) ≤ up b := sInf_le ⟨b, hb, rfl⟩
    exact up_le.1 (le_trans h low)

/-- Each set `below r` is the set of lower bounds of the fractions above `r`. -/
theorem below_closed (r : EReal) : Closed Le (below r) := by
  refine (closed_iff _ _).2 ⟨{b | r ≤ up b}, ?_⟩
  ext x
  refine ⟨fun h => ?_, fun h b hb => up_le.1 (le_trans h hb)⟩
  by_contra lt
  obtain ⟨q, h₁, h₂⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 lt)
  exact absurd (up_le.2 (h q h₁.le)) (not_le.2 h₂)

/-- The closed sets, ordered by inclusion, are the real numbers with `-∞` and `+∞`. -/
noncomputable def line : EReal ≃o {A : Set ℚ // Closed Le A} where
  toEquiv := Equiv.ofBijective (fun r => ⟨below r, below_closed r⟩)
    ⟨fun r s h => by
      have eq : below r = below s := congrArg Subtype.val h
      exact le_antisymm ((below_subset r s).1 eq.subset) ((below_subset s r).1 eq.symm.subset),
    fun ⟨A, hA⟩ => by
      obtain ⟨B, rfl⟩ := (closed_iff _ _).1 hA
      exact ⟨_, Subtype.ext (lower B).symm⟩⟩
  map_rel_iff' := fun {r s} => below_subset r s

lemma below_bot : below ⊥ = ∅ := by ext x; simp [below, up]
lemma below_top : below ⊤ = Set.univ := by ext x; simp [below]
lemma below_real (r : ℝ) : below r = {x : ℚ | (x : ℝ) ≤ r} := by ext x; simp [below, up]

/-- The closed sets are `∅`, `ℚ` and the sets of all fractions up to a real number. -/
theorem le_closed (A : Set ℚ) :
    Closed Le A ↔ A = ∅ ∨ A = Set.univ ∨ ∃ r : ℝ, A = {x : ℚ | (x : ℝ) ≤ r} := by
  constructor
  · intro h
    obtain ⟨B, rfl⟩ := (closed_iff _ _).1 h
    rw [lower]
    induction sInf (up '' B) with
    | bot => exact .inl below_bot
    | top => exact .inr (.inl below_top)
    | coe r => exact .inr (.inr ⟨r, below_real r⟩)
  · rintro (rfl | rfl | ⟨r, rfl⟩)
    · exact below_bot ▸ below_closed ⊥
    · exact below_top ▸ below_closed ⊤
    · exact below_real r ▸ below_closed r

/-! ## The first three lines of the table -/

/-- Elements that commute: the closed sets are the centralisers. -/
theorem commuting {G : Type*} [Group G] (A : Set G) :
    Closed (fun x y : G => x * y = y * x) A ↔
      ∃ B : Set G, A = (Subgroup.centralizer B : Subgroup G) := by
  rw [closed_iff]
  refine exists_congr fun B => ?_
  have eq : rows (fun x y : G => x * y = y * x) B = (Subgroup.centralizer B : Subgroup G) := by
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact forall₂_congr fun _ _ => eq_comm
  rw [eq, eq_comm]

/-- Permutations in a group: the closed sets are the sets of common fixed points. -/
theorem fixed {X : Type*} (G : Subgroup (Equiv.Perm X)) (A : Set X) :
    Closed (fun (x : X) (y : G) => y.1 x = x) A ↔
      ∃ B : Set G, A = {x | ∀ y ∈ B, y.1 x = x} := by
  rw [closed_iff]
  exact exists_congr fun B => eq_comm

/-- Points and polynomials: the closed sets are the sets of common zeros. -/
theorem zeros {K : Type*} [Field K] {m : ℕ} (A : Set (Fin m → K)) :
    Closed (fun (x : Fin m → K) (y : MvPolynomial (Fin m) K) => MvPolynomial.eval x y = 0) A ↔
      ∃ B : Set (MvPolynomial (Fin m) K), A = {x | ∀ y ∈ B, MvPolynomial.eval x y = 0} := by
  rw [closed_iff]
  exact exists_congr fun B => eq_comm

/-- `alg.closure.eg-answers`: the three examples, in the order of the text. The lines of the table
are `commuting`, `fixed` and `zeros`. -/
theorem eg_answers :
    -- divisors and multiples
    ((∀ B : Set ℕ+, B.Nonempty →
        ∃ n, IsGreatest {d | ∀ b ∈ B, d ∣ b} n ∧ rows Div B = {d | d ∣ n}) ∧
      rows Div ∅ = Set.univ ∧
      (∀ A, rows Div (cols Div A) = A ↔ (∃ n, A = {d | d ∣ n}) ∨ A = Set.univ) ∧
      cols Div {4, 6} = {m | 12 ∣ m} ∧
      rows Div (cols Div {4, 6}) = {d | d ∣ 12} ∧
      {d : ℕ+ | d ∣ 12} = {1, 2, 3, 4, 6, 12}) ∧
    -- perpendicular vectors
    ((∀ (n : ℕ) (A : Set (E n)),
        (rows Perp (cols Perp A) = A ↔ ∃ W : Submodule ℝ (E n), A = W) ∧
        rows Perp (cols Perp A) = Submodule.span ℝ A) ∧
      ∀ W : Submodule ℝ (E 3), Module.finrank ℝ W = 1 →
        ∃ P : Submodule ℝ (E 3), Module.finrank ℝ P = 2 ∧
          cols Perp (W : Set (E 3)) = P ∧ rows Perp (P : Set (E 3)) = W) ∧
    -- bounds of fractions
    ((∀ A : Set ℚ, cols Le A = upperBounds A ∧ rows Le (cols Le A) = lowerBounds (upperBounds A)) ∧
      (∀ A : Set ℚ, rows Le (cols Le A) = A ↔
        A = ∅ ∨ A = Set.univ ∨ ∃ r : ℝ, A = {x : ℚ | (x : ℝ) ≤ r}) ∧
      ∃ e : EReal ≃o {A : Set ℚ // rows Le (cols Le A) = A},
        (e ⊥).1 = ∅ ∧ (e ⊤).1 = Set.univ ∧ ∀ r : ℝ, (e r).1 = {x : ℚ | (x : ℝ) ≤ r}) :=
  ⟨⟨fun _ h => common h, rows_empty Div, div_closed, four_six, closure_four_six, divisors_twelve⟩,
    ⟨fun _ A => ⟨perp_closed A, perp_closure A⟩, line_plane⟩,
    fun _ => ⟨rfl, rfl⟩, le_closed, line, below_bot, below_top, below_real⟩

end Arche.Lessons.First.W2Closure.Answers
