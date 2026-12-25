import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.PNat.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Certificates for `set.maps.gluing.proof`, `set.maps.false-glue-injective.witness` and
`set.maps.false-finite-to-infinite.witness`. -/

namespace Arche.Lessons.First.W1Maps.Gluing

open Function

universe u v w

/-! ### Gluing maps that agree on the overlaps -/

section Gluing
variable {I : Type u} {X : Type v} {Y : Type w}

/-- The restriction of `f` to every piece `P i` is the given map `F i`. -/
def Restricts (P : I → Set X) (F : ∀ i, P i → Y) (f : X → Y) : Prop :=
  ∀ i, (P i).domRestrict f = F i

/-- Condition (b): the pieces of the map agree on the overlaps. -/
def Agree (P : I → Set X) (F : ∀ i, P i → Y) : Prop :=
  ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), F i ⟨x, hi⟩ = F j ⟨x, hj⟩

variable {P : I → Set X} {F : ∀ i, P i → Y}

/-- set.maps.gluing.proof, step 1. -/
theorem agree_of_restricts {f : X → Y} (hf : Restricts P F f) : Agree P F := by
  intro i j x hi hj
  have h1 : f x = F i ⟨x, hi⟩ := congrFun (hf i) ⟨x, hi⟩
  have h2 : f x = F j ⟨x, hj⟩ := congrFun (hf j) ⟨x, hj⟩
  exact h1.symm.trans h2

/-- The set `V(x)` of the values that the pieces containing `x` propose. -/
def V (P : I → Set X) (F : ∀ i, P i → Y) (x : X) : Set Y := {y | ∃ i, ∃ h : x ∈ P i, y = F i ⟨x, h⟩}

/-- `V(x)` has exactly one element, by the covering and by (b). -/
theorem V_unique (hP : ⋃ i, P i = Set.univ) (h : Agree P F) (x : X) : ∃! y, y ∈ V P F x := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ P i := Set.mem_iUnion.1 (hP ▸ Set.mem_univ x)
  refine ⟨F i ⟨x, hi⟩, ⟨i, hi, rfl⟩, ?_⟩
  rintro y ⟨j, hj, rfl⟩
  exact h j i x hj hi

/-- set.maps.gluing.proof, step 2. The value at `x` is the only element of `V(x)`. -/
theorem exists_glued (hP : ⋃ i, P i = Set.univ) (h : Agree P F) : ∃ f : X → Y, Restricts P F f := by
  choose f hf using V_unique hP h
  refine ⟨f, fun i => funext fun ⟨x, hx⟩ => ?_⟩
  have h1 : F i ⟨x, hx⟩ ∈ V P F x := ⟨i, hx, rfl⟩
  exact ((hf x).2 _ h1).symm

/-- set.maps.gluing.proof, step 3. -/
theorem glued_unique (hP : ⋃ i, P i = Set.univ) {f f' : X → Y} (hf : Restricts P F f)
    (hf' : Restricts P F f') : f = f' := by
  funext x
  obtain ⟨i, hi⟩ : ∃ i, x ∈ P i := Set.mem_iUnion.1 (hP ▸ Set.mem_univ x)
  calc f x = F i ⟨x, hi⟩ := congrFun (hf i) ⟨x, hi⟩
    _ = f' x := (congrFun (hf' i) ⟨x, hi⟩).symm

/-- **set.maps.gluing.proof.** (a) and (b) are equivalent, and if they hold, there is exactly one
such map. -/
theorem gluing (P : I → Set X) (hP : ⋃ i, P i = Set.univ) (F : ∀ i, P i → Y) :
    ((∃ f : X → Y, ∀ i, (P i).domRestrict f = F i) ↔
      ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), F i ⟨x, hi⟩ = F j ⟨x, hj⟩) ∧
    ((∃ f : X → Y, ∀ i, (P i).domRestrict f = F i) →
      ∃! f : X → Y, ∀ i, (P i).domRestrict f = F i) :=
  ⟨⟨fun ⟨_, hf⟩ => agree_of_restricts hf, exists_glued hP⟩,
    fun ⟨f, hf⟩ => ⟨f, hf, fun _ hf' => glued_unique hP hf' hf⟩⟩

/-- set.maps.gluing.proof, the remark on the disjoint union of the pieces. The maps `F i` are one
map there, the covering says that `(i, x) ↦ x` is surjective, and (b) says that the one map is
constant on the fibres of `(i, x) ↦ x`. -/
theorem read_on_union (P : I → Set X) (F : ∀ i, P i → Y) :
    (∃! b : (Σ i, P i) → Y, ∀ i x, b ⟨i, x⟩ = F i x) ∧
    (⋃ i, P i = Set.univ ↔ Surjective (fun z : Σ i, P i => (z.2 : X))) ∧
    (Agree P F ↔ ∀ z z' : Σ i, P i, (z.2 : X) = z'.2 → F z.1 z.2 = F z'.1 z'.2) := by
  refine ⟨⟨fun z => F z.1 z.2, fun _ _ => rfl, fun b hb => funext fun z => hb z.1 z.2⟩, ?_, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    constructor
    · intro h x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h x)
      exact ⟨⟨i, x, hi⟩, rfl⟩
    · intro h x
      obtain ⟨⟨i, y, hy⟩, rfl⟩ := h x
      exact Set.mem_iUnion.2 ⟨i, hy⟩
  · constructor
    · rintro h ⟨i, x, hx⟩ ⟨j, y, hy⟩ (e : x = y)
      subst e
      exact h i j x hx hy
    · intro h i j x hi hj
      exact h ⟨i, x, hi⟩ ⟨j, x, hj⟩ rfl

end Gluing

/-! ### Injective on every piece, hence injective -/

/-- The refuted claim `set.maps.false-glue-injective`. -/
def InjectiveOnPieces : Prop :=
  ∀ (I X Y : Type) (P : I → Set X) (f : X → Y), ⋃ i, P i = Set.univ →
    (∀ i, Injective ((P i).domRestrict f)) → Injective f

/-- The two pieces of the integers: `n ≥ 0` for the index `0`, `n ≤ 0` for the index `1`. -/
def piece : Fin 2 → Set ℤ := ![{n | 0 ≤ n}, {n | n ≤ 0}]

theorem piece_cover : ⋃ i, piece i = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro n
  rcases le_total 0 n with h | h
  · exact Set.mem_iUnion.2 ⟨0, h⟩
  · exact Set.mem_iUnion.2 ⟨1, h⟩

/-- `m² = n²` gives `(m - n)(m + n) = 0`, so `m = n` or `m = -n`. -/
theorem eq_or_neg {m n : ℤ} (h : m ^ 2 = n ^ 2) : m = n ∨ m = -n := by
  have h1 : (m - n) * (m + n) = 0 := by ring_nf; omega
  rcases mul_eq_zero.1 h1 with h2 | h2
  · left; omega
  · right; omega

theorem square_nonneg_inj {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m ^ 2 = n ^ 2) : m = n := by
  rcases eq_or_neg h with h1 | h1
  · exact h1
  · have : m = 0 ∧ n = 0 := by omega
    omega

theorem square_nonpos_inj {m n : ℤ} (hm : m ≤ 0) (hn : n ≤ 0) (h : m ^ 2 = n ^ 2) : m = n := by
  rcases eq_or_neg h with h1 | h1
  · exact h1
  · have : m = 0 ∧ n = 0 := by omega
    omega

/-- When any two points lie in a common piece, the claim is true. -/
theorem common_piece {I X Y : Type*} (P : I → Set X) (f : X → Y)
    (hP : ∀ x x', ∃ i, x ∈ P i ∧ x' ∈ P i) (hf : ∀ i, Injective ((P i).domRestrict f)) :
    Injective f := by
  intro x x' e
  obtain ⟨i, hx, hx'⟩ := hP x x'
  exact congrArg Subtype.val (@hf i ⟨x, hx⟩ ⟨x', hx'⟩ e)

/-- When of any two pieces one contains the other, any two points lie in a common piece. -/
theorem nested_pieces {I X : Type*} (P : I → Set X) (hP : ⋃ i, P i = Set.univ)
    (hn : ∀ i j, P i ⊆ P j ∨ P j ⊆ P i) (x x' : X) : ∃ i, x ∈ P i ∧ x' ∈ P i := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ P i := Set.mem_iUnion.1 (hP ▸ Set.mem_univ x)
  obtain ⟨j, hj⟩ : ∃ j, x' ∈ P j := Set.mem_iUnion.1 (hP ▸ Set.mem_univ x')
  rcases hn i j with h | h
  · exact ⟨j, h hi, hj⟩
  · exact ⟨i, hi, h hj⟩

/-- The example: squaring on the integers with the two pieces. -/
theorem squares :
    (⋃ i, piece i = Set.univ) ∧ piece 0 ∩ piece 1 = {0} ∧
      (∀ i, Injective ((piece i).domRestrict fun n : ℤ => n ^ 2)) ∧
      ((1 : ℤ) ^ 2 = (-1) ^ 2 ∧ ¬ Injective fun n : ℤ => n ^ 2) ∧
      ¬ ∃ i, (1 : ℤ) ∈ piece i ∧ (-1 : ℤ) ∈ piece i := by
  refine ⟨piece_cover, ?_, ?_, ⟨by norm_num, ?_⟩, ?_⟩
  · ext n
    change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
    omega
  · intro i
    fin_cases i
    · rintro ⟨m, hm⟩ ⟨n, hn⟩ h
      exact Subtype.ext (square_nonneg_inj hm hn h)
    · rintro ⟨m, hm⟩ ⟨n, hn⟩ h
      exact Subtype.ext (square_nonpos_inj hm hn h)
  · intro h
    have h1 : (1 : ℤ) = -1 := h (by norm_num)
    omega
  · rintro ⟨i, h1, h2⟩
    fin_cases i
    · change (0 : ℤ) ≤ -1 at h2
      omega
    · change (1 : ℤ) ≤ 0 at h1
      omega

/-- **set.maps.false-glue-injective.witness.** The claim is false. The example is squaring on the
integers, with the pieces `n ≥ 0` and `n ≤ 0`, which share only `0`; no piece contains `1` and `-1`.
The claim becomes true when any two points lie in a common piece, for example when the pieces are
nested. -/
theorem glue_injective_false :
    ¬ InjectiveOnPieces ∧
    ((⋃ i, piece i = Set.univ) ∧ piece 0 ∩ piece 1 = {0} ∧
      (∀ i, Injective ((piece i).domRestrict fun n : ℤ => n ^ 2)) ∧
      ((1 : ℤ) ^ 2 = (-1) ^ 2 ∧ ¬ Injective fun n : ℤ => n ^ 2) ∧
      ¬ ∃ i, (1 : ℤ) ∈ piece i ∧ (-1 : ℤ) ∈ piece i) ∧
    (∀ (I X Y : Type) (P : I → Set X) (f : X → Y), (∀ x x', ∃ i, x ∈ P i ∧ x' ∈ P i) →
      (∀ i, Injective ((P i).domRestrict f)) → Injective f) ∧
    (∀ (I X Y : Type) (P : I → Set X) (f : X → Y), ⋃ i, P i = Set.univ →
      (∀ i j, P i ⊆ P j ∨ P j ⊆ P i) →
      (∀ i, Injective ((P i).domRestrict f)) → Injective f) := by
  obtain ⟨h1, _, h3, h4, _⟩ := squares
  exact ⟨fun h => h4.2 (h _ _ _ piece _ h1 h3), squares, fun _ _ _ => common_piece,
    fun _ _ _ P f hP hn => common_piece P f (nested_pieces P hP hn)⟩

/-- The remark in `set.maps.false-glue-injective`: if one restriction is surjective, so is `f`. -/
theorem one_restriction_surjective {I X Y : Type*} (P : I → Set X) (f : X → Y) (i : I)
    (h : Surjective ((P i).domRestrict f)) : Surjective f := by
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, hx⟩

/-! ### True for finitely many factors, hence for infinitely many

The factors are `X 1, X 2, …`, indexed by the positive integers. The product `X 1 × ⋯ × X n` is
the type of families with the entry `x i` in `X (i + 1)` for `i < n`. -/

/-- The product of the first `n` factors. -/
abbrev FirstFactors (X : ℕ+ → Type u) (n : ℕ) : Type u := ∀ i : Fin n, X (Nat.succPNat i)

/-- The refuted claim `set.maps.false-finite-to-infinite`: a statement `S` about products that is
true for `X 1 × ⋯ × X n` for every `n ≥ 1` is true for the product of the whole sequence. -/
def FiniteToInfinite : Prop :=
  ∀ (S : Type → Prop) (X : ℕ+ → Type), (∀ n, 1 ≤ n → S (FirstFactors X n)) → S (∀ k, X k)

/-- The product of `n` sets with two elements is finite and has `2 ^ n` elements. -/
theorem finite_product (n : ℕ) :
    Finite (FirstFactors (fun _ => Fin 2) n) ∧
      Nat.card (FirstFactors (fun _ => Fin 2) n) = 2 ^ n := by
  refine ⟨inferInstance, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    -- one factor more doubles the number
    have e : Nat.card (Fin (n + 1) → Fin 2) = Nat.card (Fin 2 × (Fin n → Fin 2)) :=
      Nat.card_congr (Fin.consEquiv fun _ => Fin 2).symm
    change Nat.card (Fin n → Fin 2) = 2 ^ n at ih
    change Nat.card (Fin (n + 1) → Fin 2) = 2 ^ (n + 1)
    rw [e, Nat.card_prod, ih, Nat.card_eq_fintype_card, Fintype.card_fin, pow_succ, mul_comm]

/-- The sequence with `1` at the place `k` and `0` elsewhere. -/
def e (k : ℕ+) : ℕ+ → Fin 2 := fun l => if l = k then 1 else 0

/-- For `k ≠ l` the sequences `e k` and `e l` differ at the place `k`. -/
theorem e_differ {k l : ℕ+} (h : k ≠ l) : e k k ≠ e l k := by
  have h1 : e k k = 1 := ite_eq_left rfl
  have h2 : e l k = 0 := ite_eq_right h
  rw [h1, h2]
  decide

theorem e_injective : Injective e := by
  intro k l h
  by_contra hkl
  exact e_differ hkl (congrFun h k)

/-- So there are infinitely many sequences of zeros and ones. -/
theorem infinite_product : Infinite (ℕ+ → Fin 2) := Infinite.of_injective e e_injective

/-- After `n` steps some factor has not been taken. -/
theorem factor_left (n : ℕ) : ∃ k : ℕ+, ∀ i : Fin n, Nat.succPNat i ≠ k := by
  refine ⟨Nat.succPNat n, fun i h => ?_⟩
  have h1 : (i : ℕ) = n := Nat.succPNat_injective h
  exact absurd i.2 (by omega)

/-- The induction that is used for finitely many choices. -/
theorem finite_choice (n : ℕ) (X : Fin n → Type u) (h : ∀ i, Nonempty (X i)) :
    Nonempty (∀ i, X i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x⟩ := h 0
    obtain ⟨y⟩ := ih (fun i => X i.succ) fun i => h i.succ
    exact ⟨Fin.cons x y⟩

/-- **set.maps.false-finite-to-infinite.witness.** The claim is false for the statement "the product
is a finite set" and factors with two elements: the product of the first `n` has `2 ^ n` elements,
and the sequences `e k` are infinitely many elements of the whole product. After `n` steps some
factor is left. For each finite number of nonempty sets the induction does give a choice. -/
theorem finite_to_infinite_false :
    (∀ n, Finite (FirstFactors (fun _ => Fin 2) n) ∧
      Nat.card (FirstFactors (fun _ => Fin 2) n) = 2 ^ n) ∧
    (∀ k l, k ≠ l → e k k ≠ e l k) ∧ Infinite (ℕ+ → Fin 2) ∧
    ¬ FiniteToInfinite ∧
    (∀ n : ℕ, ∃ k : ℕ+, ∀ i : Fin n, Nat.succPNat i ≠ k) ∧
    ∀ (n : ℕ) (X : Fin n → Type), (∀ i, Nonempty (X i)) → Nonempty (∀ i, X i) := by
  refine ⟨finite_product, fun _ _ => e_differ, infinite_product, fun h => ?_, factor_left,
    finite_choice⟩
  have h1 : Finite (ℕ+ → Fin 2) := h Finite (fun _ => Fin 2) fun n _ => (finite_product n).1
  exact infinite_product.not_finite h1

end Arche.Lessons.First.W1Maps.Gluing
