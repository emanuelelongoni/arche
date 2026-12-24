import Arche.Lessons.IsingModel.Border
import Arche.Lessons.IsingModel.Expansion
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! `prob.ising.duality.proof`: even sets of edges are borders. -/

noncomputable section
namespace Arche.Lessons.IsingModel.Duality
open Finset Contours Border Arche.Lessons.IsingModel.Monotone Arche.Lessons.IsingModel.Expansion

variable (a b : ℕ)

/-- The vertices of `G`: `(i, j)` stands for `(i + 1/2, j + 1/2)`. -/
def box : Finset (ℤ × ℤ) := Icc (0, 0) ((a : ℤ), (b : ℤ))

/-- The set `{1, …, a} × {1, …, b}`. -/
def rect : Finset (Fin 2 → ℤ) := Icc ![1, 1] ![(a : ℤ), (b : ℤ)]

/-- The Ising model on `G`: two vertices at distance 1 have the coupling `K`, no fields. -/
def free (K : ℝ) : Finset (box a b) → ℝ :=
  ising (fun p q => if |p.1.1 - q.1.1| + |p.1.2 - q.1.2| = 1 then K else 0) fun _ => 0

variable {a b}

lemma mem_box {p : ℤ × ℤ} : p ∈ box a b ↔ (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ a ∧ p.2 ≤ b := by
  simp [box, mem_Icc, Prod.le_def]

lemma mem_rect {x : Fin 2 → ℤ} : x ∈ rect a b ↔ (1 ≤ x 0 ∧ 1 ≤ x 1) ∧ x 0 ≤ a ∧ x 1 ≤ b := by
  simp [rect, mem_Icc, Pi.le_def, Fin.forall_fin_two]

/-- The edges with an end in the rectangle: the horizontal ones and the vertical ones. -/
lemma touching_eq (ha : 1 ≤ a) (hb : 1 ≤ b) : touching (rect a b) =
    {true} ×ˢ (Icc 0 (a : ℤ) ×ˢ Icc 1 (b : ℤ)) ∪ {false} ×ˢ (Icc 1 (a : ℤ) ×ˢ Icc 0 (b : ℤ)) := by
  ext ⟨t, i, j⟩
  rw [mem_touching, mem_rect, mem_rect]
  cases t <;> simp [e1, e2] <;> omega

/-- The number of edges. -/
lemma card_touching (ha : 1 ≤ a) (hb : 1 ≤ b) :
    #(touching (rect a b)) = a * (b + 1) + b * (a + 1) := by
  rw [touching_eq ha hb, card_union_of_disjoint]
  · simp only [card_product, card_singleton, Int.card_Icc]
    rw [show ((a : ℤ) + 1 - 0).toNat = a + 1 by omega, show ((b : ℤ) + 1 - 1).toNat = b by omega,
      show ((a : ℤ) + 1 - 1).toNat = a by omega, show ((b : ℤ) + 1 - 0).toNat = b + 1 by omega]
    ring
  · rw [disjoint_left]; rintro ⟨t, i⟩ h h'; simp at h h'; rw [h.2] at h'; exact absurd h'.2 (by simp)

lemma card_box : Fintype.card (box a b) = (a + 1) * (b + 1) := by
  rw [Fintype.card_coe, box, ← Finset.Icc_product_Icc]
  simp

/-- The ends of an edge that crosses an edge with an end in the rectangle are vertices of `G`. -/
lemma ends_sub (ha : 1 ≤ a) (hb : 1 ≤ b) {e : D} (he : e ∈ touching (rect a b)) :
    ends e ⊆ box a b := by
  rw [touching_eq ha hb] at he
  obtain ⟨_ | _, i, j⟩ := e <;> simp at he <;> intro p hp <;> simp only [ends, mem_insert,
    mem_singleton] at hp <;> rw [mem_box] <;> rcases hp with rfl | rfl <;> simp only <;> omega

/-- A dual edge as a pair of vertices of `G`. -/
def edge (e : D) : Finset (box a b) := (ends e).subtype (· ∈ box a b)

lemma mem_edge {e : D} {x : box a b} : x ∈ edge e ↔ x.1 ∈ ends e := by simp [edge]

lemma ends_inj : Function.Injective ends := by
  rintro ⟨s, i, j⟩ ⟨t, k, l⟩ h
  have h1 (p : ℤ × ℤ) : p ∈ ends (s, i, j) ↔ p ∈ ends (t, k, l) := by rw [h]
  have a1 := h1 (i, j)
  have a2 := h1 (k, l)
  have a3 := h1 (i, j - 1)
  have a4 := h1 (i - 1, j)
  cases s <;> cases t <;> simp [ends] at a1 a2 a3 a4 ⊢ <;> omega

lemma edge_inj (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Set.InjOn (edge : D → Finset (box a b)) (touching (rect a b)) := by
  intro e he f hf h
  refine ends_inj ?_
  ext p
  constructor
  · intro hp
    exact mem_edge.mp (h ▸ (mem_edge (x := ⟨p, ends_sub ha hb he hp⟩)).mpr hp)
  · intro hp
    exact mem_edge.mp (h ▸ (mem_edge (x := ⟨p, ends_sub ha hb hf hp⟩)).mpr hp)

/-- The edges of `G`. -/
def edges (a b : ℕ) : Finset (Finset (box a b)) := (touching (rect a b)).image edge

/-- The coupling at a pair is `K` for the edges of `G` and 0 for the other pairs. -/
lemma free_pair (ha : 1 ≤ a) (hb : 1 ≤ b) (K : ℝ) {A : Finset (box a b)} (hA : A.card = 2) :
    free a b K A = if A ∈ edges a b then K else 0 := by
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp hA
  rw [free, ising_pair (fun x y => by simp only [abs_sub_comm]) _ ne]
  congr 1
  rw [eq_iff_iff]
  have key (e : D) : edge e = ({x, y} : Finset (box a b)) ↔
      ∀ z : box a b, z.1 ∈ ends e ↔ z = x ∨ z = y := by
    rw [Finset.ext_iff]; simp [mem_edge]
  obtain ⟨⟨i, j⟩, hx⟩ := x
  obtain ⟨⟨k, l⟩, hy⟩ := y
  have bx := mem_box.mp hx
  have by' := mem_box.mp hy
  simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at ne bx by'
  simp only [edges, mem_image, key, Subtype.forall, Subtype.mk.injEq]
  constructor
  · intro h
    have : (i = k ∧ l = j - 1) ∨ (i = k ∧ j = l - 1) ∨ (j = l ∧ k = i - 1) ∨ (j = l ∧ i = k - 1) := by
      rcases abs_cases (i - k) with h | h <;> rcases abs_cases (j - l) with k | k <;> omega
    have use (e : D) (h1 : e ∈ touching (rect a b)) (h2 : ends e = {(i, j), (k, l)}) :
        ∃ e ∈ touching (rect a b), ∀ (z : ℤ × ℤ), z ∈ box a b →
          (z ∈ ends e ↔ z = (i, j) ∨ z = (k, l)) :=
      ⟨e, h1, fun z _ => by rw [h2]; simp⟩
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine use (true, i, j) ?_ (by rw [ends, pair_comm])
      rw [touching_eq ha hb]; simp; omega
    · refine use (true, i, l) ?_ (by rw [ends])
      rw [touching_eq ha hb]; simp; omega
    · refine use (false, i, j) ?_ (by rw [ends, pair_comm])
      rw [touching_eq ha hb]; simp; omega
    · refine use (false, k, j) ?_ (by rw [ends])
      rw [touching_eq ha hb]; simp; omega
  · rintro ⟨e, he, h⟩
    have h1 := (h (i, j) hx).mpr (.inl rfl)
    have h2 := (h (k, l) hy).mpr (.inr rfl)
    obtain ⟨_ | _, m, n⟩ := e <;> simp only [ends, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 <;>
      rcases abs_cases (i - k) with h | h <;> rcases abs_cases (j - l) with k | k <;> omega

/-- The even sets of edges of `G`, as sets of dual edges. -/
def evens (a b : ℕ) : Finset (Finset D) :=
  @filter _ Ev (Classical.decPred _) (touching (rect a b)).powerset

lemma mem_evens {F : Finset D} : F ∈ evens a b ↔ F ⊆ touching (rect a b) ∧ Ev F := by
  simp [evens]

/-- The two meanings of "even" agree. -/
lemma odd_iff (ha : 1 ≤ a) (hb : 1 ≤ b) {F : Finset D} (sub : F ⊆ touching (rect a b)) :
    odd (F.image (edge : D → Finset (box a b))) = ∅ ↔ Ev F := by
  have deg (x : box a b) : #{A ∈ F.image edge | x ∈ A} = #{e ∈ F | x.1 ∈ ends e} := by
    rw [filter_image, card_image_of_injOn ((edge_inj ha hb).mono fun e he =>
      sub (mem_filter.mp he).1)]
    simp only [mem_edge]
  simp only [eq_empty_iff_forall_notMem, mem_odd, deg, Nat.not_odd_iff_even, Subtype.forall]
  constructor
  · intro h p
    by_cases hp : p ∈ box a b
    · exact h p hp
    · rw [filter_eq_empty_iff.mpr fun e he k => hp (ends_sub ha hb (sub he) k)]; simp
  · exact fun h p _ => h p

lemma edges_card_two (ha : 1 ≤ a) (hb : 1 ≤ b) {A : Finset (box a b)} (hA : A ∈ edges a b) :
    A.card = 2 := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hA
  have : (edge e : Finset (box a b)).map (Function.Embedding.subtype _) = ends e :=
    subtype_map_of_mem fun p hp => ends_sub ha hb he hp
  rw [← card_map (Function.Embedding.subtype _), this]
  obtain ⟨_ | _, i, j⟩ := e <;> rw [ends, card_pair (by simp)]

lemma edges_pairs (ha : 1 ≤ a) (hb : 1 ≤ b) : edges a b ⊆ pairs (box a b) := fun _ hA =>
  mem_pairs.mpr (edges_card_two ha hb hA)

lemma card_edges (ha : 1 ≤ a) (hb : 1 ≤ b) : #(edges a b) = a * (b + 1) + b * (a + 1) := by
  rw [edges, card_image_of_injOn (edge_inj ha hb), card_touching ha hb]

/-- Pairs that are not edges have the factor `cosh 0 = 1`. -/
lemma prod_cosh (ha : 1 ≤ a) (hb : 1 ≤ b) (K : ℝ) :
    ∏ A ∈ pairs (box a b), Real.cosh (free a b K A) =
      Real.cosh K ^ (a * (b + 1) + b * (a + 1)) := by
  rw [← card_edges ha hb, ← prod_const, ← prod_subset (edges_pairs ha hb)]
  · exact prod_congr rfl fun A hA => by
      rw [free_pair ha hb K (edges_card_two ha hb hA), ite_eq_left hA]
  · intro A hA no
    rw [free_pair ha hb K (mem_pairs.mp hA), ite_eq_right no, Real.cosh_zero]

/-- Sets with a pair that is not an edge have the factor `tanh 0 = 0`. -/
lemma sum_tanh (ha : 1 ≤ a) (hb : 1 ≤ b) (K : ℝ) :
    ∑ F ∈ evens a b, Real.tanh K ^ #F =
      ∑ F ∈ (pairs (box a b)).powerset with odd F = ∅, ∏ A ∈ F, Real.tanh (free a b K A) := by
  refine sum_of_injOn (fun F => F.image edge) ?_ ?_ ?_ ?_
  · intro F hF G hG h
    have hF := (mem_evens.mp hF).1
    have hG := (mem_evens.mp hG).1
    exact (image_eq_image_iff_of_injOn (edge_inj ha hb) hF hG).mp h
  · intro F hF
    obtain ⟨sub, ev⟩ := mem_evens.mp hF
    exact mem_filter.mpr ⟨mem_powerset.mpr ((image_subset_image sub).trans (edges_pairs ha hb)),
      (odd_iff ha hb sub).mpr ev⟩
  · intro G hG no
    obtain ⟨hG, o⟩ := mem_filter.mp hG
    have hG := mem_powerset.mp hG
    have : ∃ A ∈ G, A ∉ edges a b := by
      by_contra all
      push Not at all
      obtain ⟨F, sub, rfl⟩ := subset_image_iff.mp (show G ⊆ edges a b from all)
      have sub : F ⊆ touching (rect a b) := by exact_mod_cast sub
      exact no ⟨F, mem_evens.mpr ⟨sub, (odd_iff ha hb sub).mp o⟩, rfl⟩
    obtain ⟨A, hA, hE⟩ := this
    exact prod_eq_zero hA (by
      rw [free_pair ha hb K (mem_pairs.mp (hG hA)), ite_eq_right hE, Real.tanh_zero])
  · intro F hF
    have sub := (mem_evens.mp hF).1
    have each : ∀ A ∈ F.image edge, Real.tanh (free a b K A) = Real.tanh K := fun A hA => by
      have hA : A ∈ edges a b := image_subset_image sub hA
      rw [free_pair ha hb K (edges_card_two ha hb hA), ite_eq_left hA]
    rw [prod_congr rfl each, prod_const, card_image_of_injOn ((edge_inj ha hb).mono sub)]

/-- Step 1, the high temperature sum on `G`. -/
lemma high (ha : 1 ≤ a) (hb : 1 ≤ b) (K : ℝ) : part (free a b K) =
    2 ^ ((a + 1) * (b + 1)) * Real.cosh K ^ (a * (b + 1) + b * (a + 1)) *
      ∑ F ∈ evens a b, Real.tanh K ^ #F := by
  have ex := (Expansion.certificate (free a b K) (ising_only _) ∅).1
  simp only [mon_empty, one_mul] at ex
  rw [part, ex, card_box, prod_cosh ha hb, sum_tanh ha hb]

/-- Step 1, the low temperature sum on the rectangle. -/
lemma low (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℝ) : part (bc (rect a b) L plus) =
    Real.exp (L * (a * (b + 1) + b * (a + 1) : ℕ)) *
      ∑ σ : ↥(rect a b) → Bool, Real.exp (-2 * L * #(border (rect a b) (ext _ σ))) := by
  rw [part, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [weight_plus, ← Real.exp_add, ← card_touching ha hb]
  have (e : D) : pr (ext (rect a b) σ) e =
      1 - 2 * if ext _ σ (e1 e) ≠ ext _ σ (e2 e) then 1 else 0 := by
    rw [pr]; cases ext _ σ (e1 e) <;> cases ext _ σ (e2 e) <;> norm_num
  rw [sum_congr rfl fun e _ => this e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, border]
  congr 1
  simp only [nsmul_eq_mul]; ring

/-- Step 2: the configurations on the rectangle correspond to the even sets of edges of `G`. -/
lemma bijection : Set.BijOn (fun σ : ↥(rect a b) → Bool => border (rect a b) (ext _ σ))
    Set.univ (evens a b) := by
  have out (σ : ↥(rect a b) → Bool) : ∀ x ∉ rect a b, ext _ σ x = true := fun x hx => ext_out σ hx
  refine ⟨fun σ _ => mem_evens.mpr ⟨filter_subset _ _, border_ev (out σ)⟩, ?_, ?_⟩
  · intro σ _ τ _ h
    have h := congrArg inn h
    simp only [border_inn (out _)] at h
    rw [← res_ext _ σ, ← res_ext _ τ]
    funext x
    have := congrFun h x.1
    simp only [neg] at this
    simp only [res]
    cases h1 : ext _ σ x.1 <;> cases h2 : ext _ τ x.1 <;> simp_all
  · intro F hF
    obtain ⟨sub, ev⟩ := mem_evens.mp hF
    refine ⟨fun x => decide (inn F x.1 = 0), Set.mem_univ _, ?_⟩
    have same (x : Fin 2 → ℤ) : neg (ext (rect a b) fun x => decide (inn F x.1 = 0)) x = inn F x := by
      by_cases hx : x ∈ rect a b
      · simp only [neg, Monotone.ext, hx, dite_true, decide_eq_true_eq]
        generalize inn F x = u
        revert u; decide
      · rw [neg, out _ x hx, inn_out ev (fun e he => mem_touching.mp (sub he)) hx]; rfl
    ext e
    have h := border_change (out fun x => decide (inn F x.1 = 0)) e
    rw [same, same, inn_change ev] at h
    simp only [chi] at h
    by_cases h1 : e ∈ F <;>       by_cases h2 : e ∈ border (rect a b) (ext (rect a b) fun x => decide (inn F x.1 = 0)) <;>
      simp only [h1, h2, ite_true, ite_false] at h ⊢
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- The dual number `K*`. -/
def star (K : ℝ) : ℝ := -Real.log (Real.tanh K) / 2

lemma tanh_pos {K : ℝ} (h : 0 < K) : 0 < Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos K)

lemma tanh_lt_one (K : ℝ) : Real.tanh K < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos K)]; exact Real.sinh_lt_cosh K

lemma exp_star {K : ℝ} (h : 0 < K) : Real.exp (-2 * star K) = Real.tanh K := by
  rw [star, show -2 * (-Real.log (Real.tanh K) / 2) = Real.log (Real.tanh K) by ring,
    Real.exp_log (tanh_pos h)]

lemma star_pos {K : ℝ} (h : 0 < K) : 0 < star K := by
  have := Real.log_neg (tanh_pos h) (tanh_lt_one K)
  rw [star]; linarith

/-- The factor at each edge. -/
lemma factor {K : ℝ} (h : 0 < K) :
    Real.cosh K * Real.exp (-star K) = √(Real.sinh (2 * K) / 2) := by
  have e : Real.exp (-star K) = √(Real.tanh K) := by
    rw [← exp_star h, show -2 * star K = -star K + -star K by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have c := Real.cosh_pos K
  rw [e, ← Real.sqrt_sq c.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
  field_simp

/-- Step 2, the end: the two sums agree. -/
lemma dual_sums (ha : 1 ≤ a) (hb : 1 ≤ b) {K : ℝ} (h : 0 < K) : part (free a b K) =
    2 ^ ((a + 1) * (b + 1)) * (Real.sinh (2 * K) / 2) ^ (((a * (b + 1) + b * (a + 1) : ℕ) : ℝ) / 2) *
      part (bc (rect a b) (star K) plus) := by
  have s : ∑ σ : ↥(rect a b) → Bool, Real.exp (-2 * star K * #(border (rect a b) (ext _ σ))) =
      ∑ F ∈ evens a b, Real.tanh K ^ #F := by
    refine sum_nbij (fun σ => border (rect a b) (ext _ σ)) (fun σ _ => bijection.mapsTo trivial)
      (by simpa using bijection.injOn) (by simpa using bijection.surjOn) fun σ _ => ?_
    rw [← exp_star h, ← Real.exp_natCast_mul, mul_comm]
  rw [high ha hb, low ha hb, s]
  have pos : 0 ≤ Real.sinh (2 * K) / 2 :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (by norm_num)
  generalize a * (b + 1) + b * (a + 1) = e
  have f : (Real.sinh (2 * K) / 2) ^ ((e : ℝ) / 2) = Real.cosh K ^ e * Real.exp (-star K) ^ e := by
    rw [← mul_pow, factor h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pos]
    congr 1; ring
  have g : Real.exp (-star K) ^ e * Real.exp (star K * e) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [f]
  linear_combination (-(2 ^ ((a + 1) * (b + 1)) * Real.cosh K ^ e *
    ∑ F ∈ evens a b, Real.tanh K ^ #F)) * g

/-- Step 3, the formula. -/
lemma sinh_star {K : ℝ} (h : 0 < K) : Real.sinh (2 * star K) = 1 / Real.sinh (2 * K) := by
  have s := Real.sinh_pos_iff.mpr h
  have c := Real.cosh_pos K
  have i : Real.exp (2 * star K) = 1 / Real.tanh K := by
    rw [← exp_star h, one_div, ← Real.exp_neg]; congr 1; ring
  have half : Real.sinh (2 * star K) = (1 / Real.tanh K - Real.tanh K) / 2 := by
    rw [Real.sinh_eq, i, show -(2 * star K) = -2 * star K by ring, exp_star h]
  rw [half, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
  have := Real.cosh_sq K
  field_simp
  linarith

lemma eq_star {K L : ℝ} (hK : 0 < K) :
    L = star K ↔ Real.sinh (2 * K) * Real.sinh (2 * L) = 1 := by
  have p : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  rw [mul_comm, ← eq_div_iff p.ne', ← sinh_star hK, Real.sinh_inj]
  constructor <;> intro h <;> linarith

lemma self_dual {K : ℝ} (hK : 0 < K) : K = star K ↔ K = Real.log (1 + √2) / 2 := by
  have p : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  have r : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 := Real.sqrt_nonneg 2
  have m : Real.exp (2 * K) * Real.exp (-(2 * K)) = 1 := by rw [← Real.exp_add]; simp
  have pos := Real.exp_pos (2 * K)
  rw [eq_star hK]
  trans Real.exp (2 * K) = 1 + √2
  · have one : Real.sinh (2 * K) * Real.sinh (2 * K) = 1 ↔ Real.sinh (2 * K) = 1 :=
      ⟨fun h => by nlinarith, fun h => by rw [h]; norm_num⟩
    rw [one, Real.sinh_eq]
    generalize Real.exp (2 * K) = x at *
    generalize Real.exp (-(2 * K)) = y at *
    constructor
    · intro h
      -- the quadratic equation for `x = exp (2 K)`
      have q : (x - (1 + √2)) * (x - 1 + √2) = 0 := by nlinarith
      rcases mul_eq_zero.mp q with h | h
      · linarith
      · nlinarith
    · rintro rfl
      nlinarith
  · constructor
    · intro h; rw [← h, Real.log_exp]; ring
    · intro h; rw [h, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]

/-- `prob.ising.duality.proof`. First the number `K*`, then (a) the duality of the partition
functions, then (b) the equation for `K*` with its three consequences. -/
theorem certificate :
    (∀ K : ℝ, 0 < K → 0 < star K ∧ Real.exp (-2 * star K) = Real.tanh K ∧
      ∀ L, Real.exp (-2 * L) = Real.tanh K → L = star K) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      Fintype.card (box a b) = (a + 1) * (b + 1) ∧
      #((univ : Finset (Finset (box a b))).filter fun A => A.card = 2 ∧ free a b 1 A = 1) =
        a * (b + 1) + b * (a + 1) ∧
      ∀ K : ℝ, 0 < K → part (free a b K) =
        2 ^ ((a + 1) * (b + 1)) *
          (Real.sinh (2 * K) / 2) ^ (((a * (b + 1) + b * (a + 1) : ℕ) : ℝ) / 2) *
          part (bc (rect a b) (star K) plus)) ∧
    (∀ K L : ℝ, 0 < K → 0 < L → (L = star K ↔ Real.sinh (2 * K) * Real.sinh (2 * L) = 1)) ∧
    (∀ K : ℝ, 0 < K → star (star K) = K) ∧
    (∀ K L : ℝ, 0 < K → K < L → star L < star K) ∧
    ∀ K : ℝ, 0 < K → (K = star K ↔ K = 1 / 2 * Real.log (1 + √2)) := by
  refine ⟨fun K h => ⟨star_pos h, exp_star h, fun L hL => ?_⟩, fun a b ha hb => ⟨card_box, ?_,
    fun K h => dual_sums ha hb h⟩, fun K L hK _ => eq_star hK, fun K h => ?_, fun K L hK h => ?_,
    fun K h => ?_⟩
  · have := Real.exp_injective (hL.trans (exp_star h).symm); linarith
  · rw [← card_edges ha hb]
    congr 1
    ext A
    rw [mem_filter, and_iff_right (mem_univ A)]
    constructor
    · rintro ⟨h2, h⟩
      by_contra no
      rw [free_pair ha hb 1 h2, ite_eq_right no] at h
      exact zero_ne_one h
    · intro h
      have h2 := edges_card_two ha hb h
      exact ⟨h2, by rw [free_pair ha hb 1 h2, ite_eq_left h]⟩
  · exact ((eq_star (star_pos h)).mpr (by rw [mul_comm]; exact (eq_star h).mp rfl)).symm
  · have p : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
    have lt : Real.sinh (2 * K) < Real.sinh (2 * L) := Real.sinh_lt_sinh.mpr (by linarith)
    have := one_div_lt_one_div_of_lt p lt
    rw [← sinh_star hK, ← sinh_star (hK.trans h), Real.sinh_lt_sinh] at this
    linarith
  · rw [self_dual h, div_eq_inv_mul, one_div]

end Arche.Lessons.IsingModel.Duality
