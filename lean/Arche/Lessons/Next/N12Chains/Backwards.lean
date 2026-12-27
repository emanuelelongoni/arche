import Arche.Lessons.MarkovChains.Kac
import Arche.Lessons.MarkovChains.Steps

/-!
# The film run backwards

`chance C π k B` is the chance of an event `B` about the first `k` steps, if the start has the
distribution `π`: the sum of the weights of the paths in `B`. Balance moves the weight of the start
through the product, one factor after the other.
-/

set_option autoImplicit false

open Finset
open Arche.Lessons.MarkovChains.HittingFinite (Chain Reach)
open Arche.Lessons.MarkovChains.ReturnTimes (Stationary)
open Arche.Lessons.MarkovChains.Steps (paths)
noncomputable section
namespace Arche.Lessons.Next.N12Chains.Backwards

section general
variable {S : Type} [Fintype S] (C : Chain S) (π : S → ℝ)

/-- The chance `P_π((X₀, …, X_k) ∈ B)` for the chain whose start has the distribution `π`. -/
def chance (k : ℕ) (B : Set (List S)) : ℝ := ∑ x, π x * paths C.p k x (B.indicator 1)

/-- The product `p_{x₀x₁} ⋯ p_{x_{k-1}x_k}`. -/
def weight {k : ℕ} (x : Fin (k + 1) → S) : ℝ := ∏ i : Fin k, C.p (x i.castSucc) (x i.succ)

/-- The recursive sums over paths are sums over all courses of states with a given start. -/
lemma paths_eq (k : ℕ) (x : S) (F : List S → ℝ) :
    paths C.p k x F = ∑ c : Fin k → S,
      weight C (Fin.cons x c : Fin (k + 1) → S) * F (x :: List.ofFn c) := by
  induction k generalizing x F with
  | zero => simp [paths, weight]
  | succ k ih =>
    rw [paths, ← (Fin.consEquiv fun _ : Fin (k + 1) => S).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [weight, Fin.consEquiv_apply]
    rw [Fin.prod_univ_succ, mul_assoc]
    simp [List.ofFn_succ]

/-- So a chance is the sum over the courses in the event. -/
lemma chance_eq (k : ℕ) (B : Set (List S)) :
    chance C π k B = ∑ c : Fin (k + 1) → S,
      π (c 0) * weight C c * B.indicator 1 (List.ofFn c) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => S).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [paths_eq, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp [Fin.consEquiv_apply, List.ofFn_succ, mul_assoc]

/-- The chance of one course is a product. -/
lemma course (k : ℕ) (x : Fin (k + 1) → S) :
    chance C π k {List.ofFn x} = π (x 0) * weight C x := by
  classical
  rw [chance_eq, sum_eq_single x]
  · simp
  · intro c _ ne
    rw [Set.indicator_of_notMem, mul_zero]
    exact fun h => ne (List.ofFn_injective h)
  · simp

variable {C π}

/-- Step 2: after `k` uses of the balance the weight of the start has passed all factors, and each of
them is turned round. -/
lemma push (bal : ∀ x y, π x * C.p x y = π y * C.p y x) (k : ℕ) (x : Fin (k + 1) → S) :
    π (x 0) * weight C x = (∏ i : Fin k, C.p (x i.succ) (x i.castSucc)) * π (x (Fin.last k)) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have h := ih fun i => x i.castSucc
    simp only [weight] at h ⊢
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.castSucc_zero] at h
    simp only [Fin.succ_castSucc, h, Fin.succ_last]
    have b := bal (x (Fin.last k).castSucc) (x (Fin.last (k + 1)))
    rw [mul_assoc, b]
    ring

/-- The turned product is the weight of the course that is run backwards. -/
lemma weight_rev (k : ℕ) (x : Fin (k + 1) → S) :
    weight C (x ∘ Fin.rev) = ∏ i : Fin k, C.p (x i.succ) (x i.castSucc) := by
  rw [weight, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ => ?_
  simp [Fin.rev_castSucc, Fin.rev_succ]

lemma turn (bal : ∀ x y, π x * C.p x y = π y * C.p y x) (k : ℕ) (x : Fin (k + 1) → S) :
    π (x 0) * weight C x = π ((x ∘ Fin.rev) 0) * weight C (x ∘ Fin.rev) := by
  rw [push bal, weight_rev, mul_comm]
  simp

/-- prob.chains.backwards.proof. The equivalence, and the sentence on events: `{l | l.reverse ∈ B}` is
the event that the film run backwards belongs to `B`. -/
theorem backwards [Nonempty S] (_stat : Stationary C π) :
    ((∀ x y, π x * C.p x y = π y * C.p y x) ↔
      ∀ (k : ℕ) (x : Fin (k + 1) → S),
        chance C π k {List.ofFn x} = chance C π k {List.ofFn (x ∘ Fin.rev)}) ∧
    ((∀ x y, π x * C.p x y = π y * C.p y x) →
      ∀ (k : ℕ) (B : Set (List S)), chance C π k {l | l.reverse ∈ B} = chance C π k B) := by
  refine ⟨⟨fun bal k x => ?_, fun h x y => ?_⟩, fun bal k B => ?_⟩
  · rw [course, course, turn bal]
  · -- Step 1: the case `k = 1`
    have := h 1 ![x, y]
    rw [course, course] at this
    simpa [weight] using this
  · rw [chance_eq, chance_eq, ← (Equiv.arrowCongr Fin.revPerm (Equiv.refl S)).sum_comp]
    refine sum_congr rfl fun c _ => ?_
    have e : (Equiv.arrowCongr Fin.revPerm (Equiv.refl S)) c = c ∘ Fin.rev := by
      funext i; simp [Equiv.arrowCongr]
    have r : (List.ofFn (c ∘ Fin.rev)).reverse = List.ofFn c := by
      
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
      congr 1
      ext
      simp only [Fin.val_rev]
      simp at h2
      omega
    rw [e, ← turn bal]
    congr 1
    by_cases m : List.ofFn c ∈ B
    · rw [Set.indicator_of_mem (by simpa only [Set.mem_ofPred_eq, r] using m), Set.indicator_of_mem m]
      rfl
    · rw [Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq, r] using m),
        Set.indicator_of_notMem m]

end general

/-! ### The round dance -/

lemma sum_three (f : ZMod 3 → ℝ) (z : ZMod 3) : ∑ y, f y = f (z - 1) + f (z + 1) + f z := by
  have e : (univ : Finset (ZMod 3)) = {z - 1, z + 1, z} := by revert z; decide
  have a : z - 1 ∉ ({z + 1, z} : Finset (ZMod 3)) := by revert z; decide
  have b : z + 1 ∉ ({z} : Finset (ZMod 3)) := by revert z; decide
  rw [e, sum_insert a, sum_insert b, sum_singleton, add_assoc]

/-- The walker on three places in a circle: from `x` to `x + 1` with the chance `3/4`, to `x - 1` with
the chance `1/4`. -/
def dance : Chain (ZMod 3) where
  p := Matrix.of fun x y => if y = x + 1 then 3 / 4 else if y = x - 1 then 1 / 4 else 0
  pos x y := by simp only [Matrix.of_apply]; split_ifs <;> norm_num
  row x := by
    have a : x - 1 ≠ x + 1 := by revert x; decide
    have b : x ≠ x + 1 := by revert x; decide
    have c : x ≠ x - 1 := by revert x; decide
    rw [sum_three _ x]
    simp only [Matrix.of_apply, a, b, c, ite_true, ite_false]
    norm_num

lemma up (x : ZMod 3) : dance.p x (x + 1) = 3 / 4 := by simp [dance]

lemma down (x : ZMod 3) : dance.p x (x - 1) = 1 / 4 := by
  have : x - 1 ≠ x + 1 := by revert x; decide
  simp [dance, this]

lemma stay (x : ZMod 3) : dance.p x x = 0 := by
  have a : x ≠ x + 1 := by revert x; decide
  have b : x ≠ x - 1 := by revert x; decide
  simp only [dance, Matrix.of_apply, a, b, ite_false]

/-- Into each place come `3/4` of one neighbour and `1/4` of the other. -/
lemma uniform : Stationary dance fun _ => 1 / 3 := by
  refine ⟨fun _ => by norm_num, by simp [ZMod.card], fun z => ?_⟩
  have u := up (z - 1)
  have d := down (z + 1)
  rw [sub_add_cancel] at u
  rw [add_sub_cancel_right] at d
  rw [sum_three _ z, u, d, stay]
  norm_num

lemma everywhere (x y : ZMod 3) : Reach dance x y := by
  have one (x : ZMod 3) : Reach dance x (x + 1) := .single (by rw [up]; norm_num)
  obtain rfl | rfl | rfl : y = x ∨ y = x + 1 ∨ y = x + 1 + 1 := by revert x y; decide
  · exact .refl
  · exact one x
  · exact (one x).trans (one _)

/-- prob.chains.eg-round-dance. The equilibrium; the two courses and their quotient; the two weights
that flow between `0` and `1`, and that as much flows into a place on one side as out of it on the
other. -/
theorem round_dance :
    (Stationary dance (fun _ => 1 / 3) ∧ (∀ x y, Reach dance x y) ∧
      ∀ μ, Stationary dance μ → μ = fun _ => 1 / 3) ∧
    (chance dance (fun _ => 1 / 3) 3 {[0, 1, 2, 0]} = 9 / 64 ∧
      chance dance (fun _ => 1 / 3) 3 {[0, 2, 1, 0]} = 1 / 192 ∧
      chance dance (fun _ => 1 / 3) 3 {[0, 1, 2, 0]} =
        27 * chance dance (fun _ => 1 / 3) 3 {[0, 2, 1, 0]}) ∧
    ((1 / 3 : ℝ) * dance.p 0 1 = 1 / 4 ∧ (1 / 3 : ℝ) * dance.p 1 0 = 1 / 12 ∧
      ∀ x, (1 / 3 : ℝ) * dance.p (x - 1) x = 1 / 3 * dance.p x (x + 1) ∧
        (1 / 3 : ℝ) * dance.p (x + 1) x = 1 / 3 * dance.p x (x - 1)) := by
  have p01 : dance.p 0 1 = 3 / 4 := up 0
  have p12 : dance.p 1 2 = 3 / 4 := up 1
  have p20 : dance.p 2 0 = 3 / 4 := up 2
  have p10 : dance.p 1 0 = 1 / 4 := down 1
  have p21 : dance.p 2 1 = 1 / 4 := down 2
  have p02 : dance.p 0 2 = 1 / 4 := down 0
  have a : chance dance (fun _ => 1 / 3) 3 {[0, 1, 2, 0]} = 9 / 64 := by
    have := course dance (fun _ => 1 / 3) 3 ![0, 1, 2, 0]
    simp [weight, Fin.prod_univ_succ, p01, p12, p20] at this
    simp only [one_div, this]; norm_num
  have b : chance dance (fun _ => 1 / 3) 3 {[0, 2, 1, 0]} = 1 / 192 := by
    have := course dance (fun _ => 1 / 3) 3 ![0, 2, 1, 0]
    simp [weight, Fin.prod_univ_succ, p10, p21, p02] at this
    simp only [one_div, this]; norm_num
  refine ⟨⟨uniform, everywhere, fun μ h => MarkovChains.Kac.onlyOne dance everywhere _ μ uniform h⟩,
    ⟨a, b, by rw [a, b]; norm_num⟩, by rw [p01]; norm_num, by rw [p10]; norm_num, fun x => ?_⟩
  have u := up (x - 1)
  have d := down (x + 1)
  rw [sub_add_cancel] at u
  rw [add_sub_cancel_right] at d
  rw [u, d, up, down]
  exact ⟨rfl, rfl⟩

end Arche.Lessons.Next.N12Chains.Backwards
