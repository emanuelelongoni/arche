import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
Edges inside a subset of the cube. The first section holds for words over any alphabet with two
letters; `σ` exchanges the letters. The bound itself is proved for `{0,1}^n`, as in the text.
-/

set_option linter.unusedSectionVars false
namespace Arche.Lessons.YesNoFunctions.CubeEdges
open Finset

section Words
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The unordered pairs of elements of `A` that differ at exactly one place. -/
def edges (A : Finset (ι → α)) : Finset (Finset (ι → α)) :=
  (A.powersetCard 2).filter fun s => ∃ x y, s = {x, y} ∧ hammingDist x y = 1

/-- The ordered pairs from `A` and `B` that differ at exactly one place. -/
def pairs (A B : Finset (ι → α)) : Finset ((ι → α) × (ι → α)) :=
  (A ×ˢ B).filter fun p => hammingDist p.1 p.2 = 1

lemma ne_of_one {x y : ι → α} (h : hammingDist x y = 1) : x ≠ y := by
  rintro rfl; simp at h

/-- Every edge is counted twice by ordered pairs. -/
lemma two_edges (A : Finset (ι → α)) : (pairs A A).card = 2 * (edges A).card := by
  have maps : ∀ p ∈ pairs A A, ({p.1, p.2} : Finset (ι → α)) ∈ edges A := by
    rintro ⟨x, y⟩ h
    simp only [pairs, mem_filter, mem_product] at h
    simp only [edges, mem_filter, mem_powersetCard]
    exact ⟨⟨by simp [insert_subset_iff, h.1.1, h.1.2], card_pair (ne_of_one h.2)⟩, x, y, rfl, h.2⟩
  rw [card_eq_sum_card_fiberwise maps, sum_const_nat (m := 2), mul_comm]
  intro s hs
  simp only [edges, mem_filter, mem_powersetCard] at hs
  obtain ⟨⟨sA, -⟩, x, y, rfl, d⟩ := hs
  have ne := ne_of_one d
  have hx : x ∈ A := sA (by simp)
  have hy : y ∈ A := sA (by simp)
  have : (pairs A A).filter (fun p => ({p.1, p.2} : Finset (ι → α)) = {x, y})
      = {(x, y), (y, x)} := by
    ext ⟨u, v⟩
    simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, d'⟩, e⟩
      have ne' := ne_of_one d'
      have hu : u ∈ ({x, y} : Finset (ι → α)) := e ▸ (by simp)
      have hv : v ∈ ({x, y} : Finset (ι → α)) := e ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hu hv
      grind
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hx, hy⟩, d⟩, rfl⟩
      · exact ⟨⟨⟨hy, hx⟩, by rw [hammingDist_comm]; exact d⟩, pair_comm _ _⟩
  rw [this, card_pair]
  simp [ne]

/-- The neighbour of `x` at the place `i`. -/
def change (σ : α → α) (i : ι) (x : ι → α) : ι → α := Function.update x i (σ (x i))

variable {σ : α → α} (two : ∀ a b : α, b ≠ a ↔ b = σ a)
include two

lemma change_inj (x : ι → α) : Function.Injective fun i => change σ i x := by
  intro i j e
  by_contra ne
  have h := congrFun e i
  simp only [change, Function.update_self, Function.update_of_ne ne] at h
  exact (two (x i) (σ (x i))).mpr rfl h

lemma dist_one_iff (x y : ι → α) : hammingDist x y = 1 ↔ ∃ i, y = change σ i x := by
  rw [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj := Finset.ext_iff.mp h j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj
    by_cases e : j = i
    · subst e
      simpa [change] using (two (x j) (y j)).mp (hj.mpr rfl).symm
    · simpa [change, e, eq_comm] using hj
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    rw [mem_filter, mem_singleton]
    simp only [mem_univ, true_and, change]
    by_cases e : j = i
    · subst e
      simpa using ((two (x j) (σ (x j))).mpr rfl).symm
    · simp [e]

/-- Each point has one neighbour for each place, so ordered pairs are counted by places. -/
lemma pairs_card (A B : Finset (ι → α)) :
    (pairs A B).card = ∑ x ∈ A, (univ.filter fun i => change σ i x ∈ B).card := by
  rw [pairs, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_image_of_injective _ (change_inj two x)]
  congr 1
  ext y
  simp only [mem_filter, mem_image, mem_univ, true_and, dist_one_iff two]
  constructor
  · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩

end Words

/-! ### Step 1: two numbers -/

/-- `g m = ½ m log₂ m`; `g 0 = 0`. -/
noncomputable def g (m : ℝ) : ℝ := 1 / 2 * m * Real.logb 2 m

/-- The function `h` is concave with `h 0 = 0` and `h ½ = 1`, so it is above its chord. -/
lemma chord {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    2 * t * Real.log 2 ≤ Real.binEntropy t := by
  have c := Real.strictConcave_binEntropy.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero, zero_add] at c
  rwa [show 2 * t * 2⁻¹ = t by ring] at c

lemma step1 {a b : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (a0 : 0 < a) : g a + g b + b ≤ g (a + b) := by
  rcases b0.eq_or_lt with rfl | b0
  · simp [g]
  have s0 : 0 < a + b := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c := chord (t := b / (a + b)) (by positivity) (by rw [div_le_iff₀ s0]; linarith)
  have e : (a + b) * Real.binEntropy (b / (a + b))
      = (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by
    have q : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [Real.binEntropy, q, Real.log_inv, Real.log_inv, Real.log_div b0.ne' s0.ne',
      Real.log_div a0.ne' s0.ne']
    field_simp
    ring
  have m := mul_le_mul_of_nonneg_left c s0.le
  rw [e, show (a + b) * (2 * (b / (a + b)) * Real.log 2) = 2 * b * Real.log 2 by field_simp] at m
  simp only [g, Real.logb]
  rw [← sub_nonneg]
  have : 1 / 2 * (a + b) * (Real.log (a + b) / Real.log 2) - (1 / 2 * a * (Real.log a / Real.log 2)
      + 1 / 2 * b * (Real.log b / Real.log 2) + b)
      = ((a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b - 2 * b * Real.log 2)
        / (2 * Real.log 2) := by field_simp; ring
  rw [this]
  exact div_nonneg (by linarith) (by linarith)

/-! ### Step 2: induction on the number of places -/

/-- The part of `A` with the last coordinate `c`, without this coordinate. -/
def half {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) (c : Bool) : Finset (Fin n → Bool) :=
  univ.filter fun x => Fin.snoc (α := fun _ => Bool) x c ∈ A

lemma notTwo (a b : Bool) : b ≠ a ↔ b = !a := by cases a <;> cases b <;> simp

lemma sum_cut {n : ℕ} (F : (Fin (n + 1) → Bool) → ℕ) :
    ∑ x, F x = ∑ x : Fin n → Bool, F (Fin.snoc (α := fun _ => Bool) x false)
      + ∑ x : Fin n → Bool, F (Fin.snoc (α := fun _ => Bool) x true) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

lemma card_cut {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) :
    A.card = (half A false).card + (half A true).card := by
  have h (B : Finset (Fin (n + 1) → Bool)) : B.card = ∑ x, if x ∈ B then 1 else 0 := by simp
  rw [h, sum_cut]; simp [half]

lemma change_last {n : ℕ} (x : Fin n → Bool) (c : Bool) :
    change (!·) (Fin.last n) (Fin.snoc (α := fun _ => Bool) x c)
      = Fin.snoc (α := fun _ => Bool) x (!c) := by
  rw [change, Fin.snoc_last]; exact Fin.update_snoc_last (α := fun _ => Bool) ..

lemma change_castSucc {n : ℕ} (x : Fin n → Bool) (c : Bool) (i : Fin n) :
    change (!·) i.castSucc (Fin.snoc (α := fun _ => Bool) x c)
      = Fin.snoc (α := fun _ => Bool) (change (!·) i x) c := by
  simp [change, Fin.snoc_update]

/-- An edge lies in one half, or it has the last direction and belongs to an element of both. -/
lemma edges_cut {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) :
    (edges A).card = (edges (half A false)).card + (edges (half A true)).card
      + (half A false ∩ half A true).card := by
  have key (c : Bool) : (∑ x : Fin n → Bool, if Fin.snoc (α := fun _ => Bool) x c ∈ A then
      (univ.filter fun i => change (!·) i (Fin.snoc (α := fun _ => Bool) x c) ∈ A).card else 0)
      = (pairs (half A c) (half A c)).card + (half A false ∩ half A true).card := by
    rw [pairs_card notTwo, card_eq_sum_ones (half A false ∩ half A true), half, half, half,
      sum_filter, ← filter_and, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : Fin.snoc (α := fun _ => Bool) x c ∈ A
    · simp only [h, ite_true, card_filter, Fin.sum_univ_castSucc, change_last, change_castSucc,
        mem_filter, mem_univ, true_and]
      cases c <;> simp [h]
    · cases c <;> simp [h]
  have all : (pairs A A).card = ∑ x, if x ∈ A then
      (univ.filter fun i => change (!·) i x ∈ A).card else 0 := by
    rw [pairs_card notTwo]; simp
  rw [sum_cut, key, key, two_edges, two_edges, two_edges] at all
  omega

/-- prob.entropy.cube.proof-by-halves, the inequality: `e(A) ≤ ½|A| log₂|A|`. -/
theorem bound {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n → Bool)) :
    ((edges A).card : ℝ) ≤ 1 / 2 * A.card * Real.logb 2 A.card := by
  induction n, hn using Nat.le_induction with
  | base =>
    have small : ∀ A : Finset (Fin 1 → Bool),
        (pairs A A).card = 0 ∨ (pairs A A).card = 2 ∧ A.card = 2 := by decide
    rcases small A with h | ⟨h, h'⟩
    · rw [two_edges] at h
      rw [show (edges A).card = 0 by omega]
      have : 0 ≤ Real.logb 2 A.card := div_nonneg (Real.log_natCast_nonneg _)
        (Real.log_nonneg (by norm_num))
      push_cast; positivity
    · rw [two_edges] at h
      rw [show (edges A).card = 1 by omega, h']
      norm_num
  | succ n _ ih =>
    have h0 := ih (half A false)
    have h1 := ih (half A true)
    rw [card_cut A, edges_cut A]
    have m0 : (half A false ∩ half A true).card ≤ (half A false).card :=
      card_le_card inter_subset_left
    have m1 : (half A false ∩ half A true).card ≤ (half A true).card :=
      card_le_card inter_subset_right
    have two (a b m : ℕ) (ba : b ≤ a) (mb : m ≤ b) :
        g a + g b + m ≤ g (a + b) := by
      rcases Nat.eq_zero_or_pos a with rfl | a0
      · obtain rfl : b = 0 := by omega
        obtain rfl : m = 0 := by omega
        simp [g]
      · have := step1 (a := a) (b := b) (by positivity) (by exact_mod_cast ba) (by exact_mod_cast a0)
        have : (m : ℝ) ≤ b := by exact_mod_cast mb
        linarith
    change _ ≤ g ((half A false).card) at h0
    change _ ≤ g ((half A true).card) at h1
    push_cast
    change _ ≤ g _
    rcases le_total (half A true).card (half A false).card with c | c
    · linarith [two _ _ _ c m1]
    · have := two _ _ _ c m0
      rw [add_comm ((half A true).card : ℝ)] at this
      linarith

/-! ### Sets given by fixed values at some places -/

section Face
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The points with the values of `c` at the places in `K`. -/
def face (K : Finset ι) (c : ι → α) : Finset (ι → α) := univ.filter fun x => ∀ i ∈ K, x i = c i

variable {σ : α → α} (two : ∀ a b : α, b ≠ a ↔ b = σ a)

lemma face_card (hα : Fintype.card α = 2) (K : Finset ι) (c : ι → α) :
    (face K c).card = 2 ^ (Fintype.card ι - K.card) := by
  have : face K c = Fintype.piFinset fun i => if i ∈ K then {c i} else univ := by
    ext x
    simp only [face, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ K <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have (i : ι) : (if i ∈ K then ({c i} : Finset α) else univ).card = if i ∈ K then 1 else 2 := by
    split_ifs <;> simp [hα]
  simp only [this]
  rw [prod_ite]
  simp [filter_not, ← compl_eq_univ_sdiff, card_compl]

include two in
/-- A change at `i` leaves the set if and only if the value at `i` is given. -/
lemma change_face {K : Finset ι} {c x : ι → α} (hx : x ∈ face K c) (i : ι) :
    change σ i x ∈ face K c ↔ i ∉ K := by
  simp only [face, mem_filter, mem_univ, true_and] at hx ⊢
  constructor
  · intro h hi
    have := h i hi
    rw [change, Function.update_self, ← hx i hi] at this
    exact (two (x i) (σ (x i))).mpr rfl this
  · intro hi j hj
    rw [change, Function.update_of_ne (by rintro rfl; exact hi hj)]
    exact hx j hj

end Face

/-- prob.entropy.cube.proof-by-halves, equality for given values at `n - k` places. -/
theorem equality {n : ℕ} (K : Finset (Fin n)) (c : Fin n → Bool) :
    ((edges (face K c)).card : ℝ) = 1 / 2 * (face K c).card * Real.logb 2 (face K c).card := by
  have h := pairs_card notTwo (face K c) (face K c)
  rw [two_edges, sum_congr rfl fun x hx => by simp only [change_face notTwo hx]; rfl, sum_const,
    filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, smul_eq_mul] at h
  have hc := face_card (α := Bool) (by simp) K c
  have l : Real.logb 2 (face K c).card = (Fintype.card (Fin n) - K.card : ℕ) := by
    rw [hc]; push_cast; rw [Real.logb_pow]; simp
  rw [l]
  have : (2 : ℝ) * (edges (face K c)).card = (face K c).card * (Fintype.card (Fin n) - K.card : ℕ) := by
    exact_mod_cast h
  linarith

/-- prob.entropy.cube.proof-by-halves: both parts of prob.entropy.cube. -/
theorem cube {n : ℕ} (hn : 1 ≤ n) :
    (∀ A : Finset (Fin n → Bool), A.Nonempty →
      ((edges A).card : ℝ) ≤ 1 / 2 * A.card * Real.logb 2 A.card) ∧
    ∀ k ≤ n, ∀ (K : Finset (Fin n)) (c : Fin n → Bool), K.card = n - k →
      (face K c).card = 2 ^ k ∧
      ((edges (face K c)).card : ℝ) = 1 / 2 * (face K c).card * Real.logb 2 (face K c).card := by
  refine ⟨fun A _ => bound hn A, fun k hk K c hK => ⟨?_, equality K c⟩⟩
  rw [face_card (by simp) K c, Fintype.card_fin, hK]
  congr 1; omega

/-- The same bound for words over any two letters, as it is used for signs. -/
theorem bound_letters {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α ≃ Bool) (A : Finset (Fin n → α)) :
    ((edges A).card : ℝ) ≤ 1 / 2 * A.card * Real.logb 2 A.card := by
  let ψ : (Fin n → α) ≃ (Fin n → Bool) := Equiv.arrowCongr (Equiv.refl _) φ
  have d (x y) : hammingDist (ψ x) (ψ y) = hammingDist x y :=
    hammingDist_comp (fun _ => φ) fun _ => φ.injective
  have c : (A.map ψ.toEmbedding).card = A.card := card_map _
  have e : (pairs (A.map ψ.toEmbedding) (A.map ψ.toEmbedding)).card = (pairs A A).card := by
    refine (card_bij (fun p _ => (ψ p.1, ψ p.2)) ?_ ?_ ?_).symm
    · rintro ⟨x, y⟩ h
      simpa [pairs, d] using h
    · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
      simpa using h
    · rintro ⟨x, y⟩ h
      refine ⟨(ψ.symm x, ψ.symm y), ?_, by simp⟩
      have := d (ψ.symm x) (ψ.symm y)
      simp only [Equiv.apply_symm_apply] at this
      simp only [pairs, mem_filter, mem_product, mem_map_equiv] at h ⊢
      exact ⟨h.1, this ▸ h.2⟩
  have b := bound hn (A.map ψ.toEmbedding)
  rw [two_edges, two_edges] at e
  rwa [c, show (edges (A.map ψ.toEmbedding)).card = (edges A).card by omega] at b

end Arche.Lessons.YesNoFunctions.CubeEdges
