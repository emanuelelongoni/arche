import Mathlib

namespace Arche.Lessons.Astra.ClaimsWalks1.Fan
open Finset

abbrev V := Fin 3 → ℤ

def unit (i : Fin 3) : V := Pi.single i 1

def level (x : V) : ℤ := ∑ i, x i

def advance (k : ℕ) (r : V × Fin 3) : V := r.1 + (k : ℤ) • unit r.2

def ends : ℕ → Finset V
  | 0 => {0}
  | j+1 => (ends j ×ˢ univ).image (advance (2^j))

def rays (j : ℕ) := ends j ×ˢ (univ : Finset (Fin 3))

def edge (a : (V × Fin 3) × ℕ) : V × V :=
  (advance a.2 a.1, advance (a.2 + 1) a.1)

def stageEdges (j : ℕ) := (rays j ×ˢ range (2^j)).image edge

def street (e : V × V) : Prop := ∃ j, e ∈ stageEdges j

lemma advance_level (k : ℕ) (r : V × Fin 3) :
    level (advance k r) = level r.1 + k := by
  simp [level, advance, unit, Pi.single_apply, sum_add_distrib]

lemma advance_step (k : ℕ) (r : V × Fin 3) :
    advance (k+1) r = advance k r + unit r.2 := by
  simp [advance, add_smul, add_assoc]

lemma ends_prop {j : ℕ} {x : V} (h : x ∈ ends j) :
    level x = 2^j - 1 ∧ ∀ i, 0 ≤ x i := by
  induction j generalizing x with
  | zero =>
    simp [ends] at h
    simp [h, level]
  | succ j ih =>
    rw [ends] at h
    obtain ⟨⟨y,i⟩,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hn⟩ := ih (mem_product.mp hy).1
    constructor
    · rw [advance_level, hl, pow_succ]
      push_cast
      ring
    · intro k
      simp only [advance, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply add_nonneg (hn k)
      apply mul_nonneg (by positivity)
      simp [unit, Pi.single_apply]
      split <;> simp

lemma ends_lt {j : ℕ} {x : V} (h : x ∈ ends j) (i : Fin 3) : x i < 2^j := by
  obtain ⟨hl, hn⟩ := ends_prop h
  have hi : x i ≤ level x := single_le_sum (fun a _ => hn a) (mem_univ i)
  omega

lemma ends_inj (j : ℕ) : Set.InjOn (advance (2^j)) (rays j) := by
  rintro ⟨x,i⟩ hx ⟨y,k⟩ hy e
  have xx : x ∈ ends j := (mem_product.mp hx).1
  have yy : y ∈ ends j := (mem_product.mp hy).1
  have h : i = k := by
    by_contra ne
    have f := congrFun e i
    simp [advance, unit, ne] at f
    linarith [(ends_prop xx).2 i, ends_lt yy i]
  subst k
  simpa [advance] using e

lemma card_ends (j : ℕ) : (ends j).card = 3^j := by
  induction j with
  | zero => simp [ends]
  | succ j ih =>
    change ((rays j).image (advance (2^j))).card = _
    rw [card_image_of_injOn (ends_inj j), rays, card_product, ih, pow_succ]
    simp

lemma edge_inj (j : ℕ) : Set.InjOn edge (↑(rays j ×ˢ range (2^j))) := by
  rintro ⟨⟨x,i⟩,k⟩ hx ⟨⟨y,r⟩,l⟩ hy e
  have xx : x ∈ ends j := (mem_product.mp (mem_product.mp hx).1).1
  have yy : y ∈ ends j := (mem_product.mp (mem_product.mp hy).1).1
  simp only [edge, Prod.mk.injEq, advance_step] at e
  have kl : k = l := by
    have eq := congrArg level e.1
    rw [advance_level, advance_level, (ends_prop xx).1, (ends_prop yy).1] at eq
    omega
  subst l
  have ir : i = r := by
    have h := e.2
    rw [e.1, add_right_inj] at h
    by_contra ne
    simpa [unit, Pi.single_apply, ne] using congrFun h i
  subst r
  simpa [advance] using e.1

lemma card_stage (j : ℕ) : (stageEdges j).card = 3^(j+1) * 2^j := by
  rw [stageEdges, card_image_of_injOn (edge_inj j)]
  simp [rays, card_ends, pow_succ]

lemma band {j : ℕ} {e : V × V} (h : e ∈ stageEdges j) :
    (2:ℤ)^j ≤ level e.1 + 1 ∧ level e.1 + 1 < 2^(j+1) := by
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := mem_image.mp h
  have xx : r.1 ∈ ends j := (mem_product.mp (mem_product.mp hr).1).1
  have hk : (k : ℤ) < 2^j := by exact_mod_cast mem_range.mp (mem_product.mp hr).2
  simp only [edge, advance_level, (ends_prop xx).1, pow_succ]
  omega

lemma stages : Pairwise (fun i j => Disjoint (stageEdges i) (stageEdges j)) := by
  have ord (i j : ℕ) (h : i < j) : Disjoint (stageEdges i) (stageEdges j) := by
    refine disjoint_left.mpr (fun e hi hj => ?_)
    have p : (2:ℤ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
    exact (band hi).2.not_ge (p.trans (band hj).1)
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact ord i j h
  · exact (ord j i h).symm

lemma shape {e : V × V} (h : street e) : (∀ i, 0 ≤ e.1 i) ∧ ∃ i, e.2 = e.1 + unit i := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := mem_image.mp hj
  have xx : r.1 ∈ ends j := (mem_product.mp (mem_product.mp hr).1).1
  refine ⟨fun i => ?_, r.2, advance_step k r⟩
  apply add_nonneg ((ends_prop xx).2 i)
  simp [unit, Pi.single_apply]
  split <;> simp

lemma at_origin (i : Fin 3) : street (0, unit i) := by
  exact ⟨0,mem_image.mpr ⟨((0,i),0), by simp [rays,ends], by simp [edge,advance]⟩⟩

noncomputable section

def weight (j : ℕ) : ℝ := 1/3^(j+1)

lemma square_stage (j : ℕ) : ∑ _ ∈ stageEdges j, weight j ^ 2 = 1/3 * (2/3:ℝ)^j := by
  rw [sum_const, card_stage, nsmul_eq_mul, weight]
  push_cast
  rw [div_pow (2:ℝ) 3 j, pow_succ 3 j]
  field_simp

lemma squares : HasSum (fun j => ∑ _ ∈ stageEdges j, weight j ^ 2) 1 := by
  simp_rw [square_stage]
  convert (hasSum_geometric_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)).mul_left
    (1/3:ℝ) using 1
  norm_num

def avg (f : V → ℝ) (j : ℕ) := (∑ x ∈ ends j, f x) / 3^j

def fall (f : V → ℝ) (e : V × V) := f e.1 - f e.2

lemma stage_drop (f : V → ℝ) (j : ℕ) :
    ∑ e ∈ stageEdges j, weight j * fall f e = avg f j - avg f (j+1) := by
  have ray (r : V × Fin 3) : ∑ k ∈ range (2^j), fall f (edge (r,k)) =
      f r.1 - f (advance (2^j) r) := by
    simp only [fall, edge]
    rw [sum_range_sub' (fun k => f (advance k r))]
    simp [advance]
  have starts : ∑ r ∈ rays j, f r.1 = 3 * ∑ x ∈ ends j, f x := by
    rw [rays, sum_product, mul_sum]
    simp
  have finish : ∑ r ∈ rays j, f (advance (2^j) r) = ∑ x ∈ ends (j+1), f x :=
    (sum_image (f := f) (ends_inj j)).symm
  rw [← mul_sum, stageEdges, sum_image (edge_inj j), sum_product]
  simp_rw [ray]
  rw [sum_sub_distrib, starts, finish, weight, avg, avg, pow_succ]
  ring

lemma stage_bound (f : V → ℝ) (j : ℕ) :
    2 * (avg f j - avg f (j+1)) ≤
      (∑ _ ∈ stageEdges j, weight j ^ 2) + ∑ e ∈ stageEdges j, fall f e ^ 2 := by
  rw [← stage_drop, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (weight j - fall f e)]

theorem energy (f : V → ℝ) (hf : (Function.support f).Finite) (h0 : f 0 = 1) :
    ∃ s : Finset (V × V), (∀ e ∈ s, street e) ∧ 1 ≤ ∑ e ∈ s, (f e.1 - f e.2)^2 := by
  obtain ⟨M,hM⟩ := (hf.image level).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M+1) (show (1:ℤ) < 2 by decide)
  have hz : avg f n = 0 := by
    unfold avg
    rw [sum_eq_zero, zero_div]
    intro x hx
    by_contra ne
    have l : level x ≤ M := hM ⟨x,ne,rfl⟩
    linarith [(ends_prop hx).1]
  have one : avg f 0 = 1 := by simp [avg,ends,h0]
  refine ⟨(range n).biUnion stageEdges, ?_, ?_⟩
  · intro e h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact ⟨j,hj⟩
  · have h := sum_le_sum (s := range n) (fun j _ => stage_bound f j)
    rw [← mul_sum, sum_range_sub', one, hz, sum_add_distrib] at h
    have w := sum_le_hasSum (range n) (fun j _ => sum_nonneg (fun _ _ => sq_nonneg _)) squares
    rw [sum_biUnion (fun i _ j _ h => stages h)]
    unfold fall at h
    linarith

/-- Starting masses are transported by uniform independent choices of direction.
The incoming ray at each new endpoint is unique. -/
lemma transport (j : ℕ) (x : V) (hx : x ∈ ends (j+1)) :
    (∑ r ∈ rays j with advance (2^j) r = x, (1 / 3^j : ℝ) * (1/3)) = 1 / 3^(j+1) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  have h : (rays j).filter (fun t => advance (2^j) t = advance (2^j) r) = {r} := by
    ext t
    rw [mem_filter,mem_singleton]
    exact ⟨fun ⟨ht,e⟩ => ends_inj j ht hr e, fun e => e.symm ▸ ⟨hr,rfl⟩⟩
  rw [h,sum_singleton,pow_succ]
  ring

/-- Under the uniform law on all direction histories through stage j, counted
by their ray, the fraction using a given street of that stage is its weight. -/
lemma chance (j : ℕ) (e : V × V) (he : e ∈ stageEdges j) :
    ((rays j).filter (fun r => e ∈ (range (2^j)).image (fun k => edge (r,k)))).card /
      ((rays j).card : ℝ) = weight j := by
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := mem_image.mp he
  obtain ⟨hr',hk⟩ := mem_product.mp hr
  have h : (rays j).filter (fun t => edge (r,k) ∈ (range (2^j)).image (fun l => edge (t,l))) = {r} := by
    ext t
    rw [mem_filter,mem_image,mem_singleton]
    constructor
    · rintro ⟨ht,l,hl,eq⟩
      exact congrArg Prod.fst (edge_inj j (mem_product.mpr ⟨ht,hl⟩) hr eq)
    · rintro rfl
      exact ⟨hr',k,hk,rfl⟩
  rw [h,card_singleton,rays,card_product,card_ends]
  simp [weight,pow_succ]

end
end Arche.Lessons.Astra.ClaimsWalks1.Fan
