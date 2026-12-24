import Mathlib
import Arche.Lessons.MarkovChains.Kac
import Arche.Lessons.MarkovChains.Hitting

namespace Arche.Lessons.MarkovChains.Commute

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → ℝ)

def deg (x : V) := ∑ y, A x y
def lap (f : V → ℝ) (x : V) := deg A x * f x - ∑ y, A x y * f y

def Hit (b : V) (h : V → ℝ) :=
  h b = 0 ∧ ∀ x, x ≠ b → h x = 1 + (∑ y, A x y * h y) / deg A x

omit [DecidableEq V] in
lemma cancel (sym : ∀ x y, A x y = A y x) (h : V → ℝ) : ∑ x, lap A h x = 0 := by
  unfold lap
  rw [sum_sub_distrib,sum_comm (f := fun x y => A x y * h y),sub_eq_zero]
  apply sum_congr rfl
  intro i _
  rw [deg,sum_mul]
  exact sum_congr rfl fun j _ => by rw [sym i j]

lemma current (sym : ∀ x y, A x y = A y x) (pos : ∀ x, 0 < deg A x)
    (e : ℕ) (hand : ∑ x, deg A x = 2 * e) (b : V) (h : V → ℝ) (hit : Hit A b h)
    (x : V) : lap A h x = deg A x - if x = b then 2 * (e : ℝ) else 0 := by
  have away (i : V) (ne : i ≠ b) : lap A h i = deg A i := by
    unfold lap
    rw [hit.2 i ne,mul_add,mul_one,mul_div_cancel₀ _ (pos i).ne']
    ring
  by_cases ne : x = b
  · subst x
    simp only [↓reduceIte]
    have z := cancel A sym h
    rw [← add_sum_erase _ _ (mem_univ b)] at z hand
    have eq : ∑ i ∈ univ.erase b, lap A h i = ∑ i ∈ univ.erase b, deg A i :=
      sum_congr rfl fun i hi => away i (ne_of_mem_erase hi)
    linarith
  simp [away x ne,ne]

noncomputable section
open Matrix SimpleGraph
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma degreeEq (x : V) : deg (G.adjMatrix ℝ) x = G.degree x := by
  have h := G.adjMatrix_mulVec_apply x (fun _ => (1:ℝ))
  simpa [deg,Matrix.mulVec,dotProduct] using h

omit [DecidableEq V] in
lemma pos (conn : G.Connected) (a b : V) (ne : a ≠ b) (x : V) :
    0 < deg (G.adjMatrix ℝ) x := by
  have : Nontrivial V := ⟨a,b,ne⟩
  rw [degreeEq]
  exact_mod_cast (G.degree_pos_iff_exists_adj x).mpr (conn.preconnected.exists_adj_of_nontrivial x)

def walk (conn : G.Connected) (a b : V) (ne : a ≠ b) : Kac.Chain V where
  p := Matrix.of fun x y => G.adjMatrix ℝ x y / deg (G.adjMatrix ℝ) x
  pos := fun x y => div_nonneg (by change 0 ≤ (if G.Adj x y then (1:ℝ) else 0); split <;> norm_num)
    (pos G conn a b ne x).le
  row := fun x => by
    simp only [of_apply,← sum_div]
    exact div_self (pos G conn a b ne x).ne'

def time (C : Kac.Chain V) (b x : V) := ∑' t, Kac.q C {b} t x

lemma hitting (conn : G.Connected) (a b : V) (ne : a ≠ b) (z : V) :
    Hit (G.adjMatrix ℝ) z (time (walk G conn a b ne) z) := by
  let C := walk G conn a b ne
  have : Nonempty V := ⟨a⟩
  have reach (x) : ∃ y ∈ ({z} : Finset V), Kac.Reach C x y := by
    refine ⟨z,by simp,?_⟩
    have path := (G.reachable_iff_reflTransGen x z).mp (conn x z)
    induction path with
    | refl => exact .refl
    | @tail u v _ h ih =>
      apply Relation.ReflTransGen.tail ih
      change 0 < G.adjMatrix ℝ u v / deg (G.adjMatrix ℝ) u
      rw [adjMatrix_apply,ite_eq_left h]
      exact div_pos one_pos (pos G conn a b ne u)
  obtain ⟨_,_,_,_,_,_,summ⟩ := (Kac.geometric C {z} reach).1
  let P := Matrix.of fun x y => ENNReal.ofReal (C.p x y)
  have nn (t x) := (Kac.bounds C {z} t x).1
  have bridge (x) : Hitting.mean P {z} x = ENNReal.ofReal (time C z x) := by
    rw [time,ENNReal.ofReal_tsum_of_nonneg (fun t => nn t x) (summ x)]
    apply tsum_congr
    intro t
    induction t generalizing x with
    | zero => by_cases e : x = z <;> simp [Hitting.tail,Kac.q,e]
    | succ t ih =>
      by_cases e : x = z
      · simp [Hitting.tail,Kac.q,e]
      simp only [Hitting.tail,Kac.q,Set.mem_singleton_iff,mem_singleton,e,ite_false,ih]
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (C.pos x y) (nn t y))]
      simp only [ENNReal.ofReal_mul (C.pos x _),P,of_apply]
  have eq (x) := Hitting.equation P {z} x
  simp only [bridge,Set.mem_singleton_iff] at eq
  have nonneg (x) : 0 ≤ time C z x := tsum_nonneg fun t => nn t x
  constructor
  · have h := congrArg ENNReal.toReal (eq z)
    simpa [ENNReal.toReal_ofReal (nonneg z)] using h
  intro x hx
  have h := eq x
  rw [ite_eq_right hx] at h
  have realEq : time C z x = 1 + ∑ y, C.p x y * time C z y := by
    apply (ENNReal.ofReal_eq_ofReal_iff (nonneg x)
      (add_nonneg zero_le_one (sum_nonneg fun y _ => mul_nonneg (C.pos x y) (nonneg y)))).mp
    rw [h,ENNReal.ofReal_add zero_le_one (sum_nonneg fun y _ =>
      mul_nonneg (C.pos x y) (nonneg y)),ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (C.pos x y) (nonneg y))]
    simp only [ENNReal.ofReal_mul (C.pos x _),P,of_apply]
  simpa only [C,walk,of_apply,div_mul_eq_mul_div,← sum_div] using realEq

/-- prob.chains.commute.proof. Resistance is the drop across any unit-current solution.
The first conjunct constructs such a solution. -/
theorem commute (conn : G.Connected) (a b : V) (ne : a ≠ b) :
    let C := walk G conn a b ne
    let j := fun x => if x = a then (1:ℝ) else if x = b then -1 else 0
    (∃ f, G.lapMatrix ℝ *ᵥ f = j) ∧ ∀ φ, G.lapMatrix ℝ *ᵥ φ = j →
    time C b a + time C a b = 2 * (G.edgeFinset.card:ℝ) * (φ a - φ b) := by
  intro C j
  let A := G.adjMatrix ℝ
  let e := G.edgeFinset.card
  let h := time C b
  let k := time C a
  have hb := hitting G conn a b ne b
  have ka := hitting G conn a b ne a
  have sym (x y) : A x y = A y x := by simp [A,adjMatrix_apply,adj_comm]
  have hand : ∑ x, deg A x = 2 * (e:ℝ) := by
    simp only [A,degreeEq,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,
      Nat.cast_ofNat,e]
  have lh := current A sym (pos G conn a b ne) e hand b h hb
  have lk := current A sym (pos G conn a b ne) e hand a k ka
  have net (x) : lap A (h-k) x = 2 * e * j x := by
    have lin : lap A (h-k) x = lap A h x - lap A k x := by
      simp only [lap,Pi.sub_apply,mul_sub,sum_sub_distrib]
      ring
    rw [lin,lh,lk]
    unfold j
    split_ifs <;> grind
  have nz : 2 * (e : ℝ) ≠ 0 := by
    rw [← hand]
    exact (sum_pos (fun i _ => pos G conn a b ne i) ⟨a,mem_univ _⟩).ne'
  let f := fun x => (h-k) x / (2 * e)
  have unit : G.lapMatrix ℝ *ᵥ f = j := by
    funext x
    have lin : lap A f x = lap A (h-k) x / (2 * e) := by
      simp only [lap,f,← mul_div_assoc,← sum_div,sub_div]
    rw [lapMatrix_mulVec_apply,← adjMatrix_mulVec_apply,← degreeEq]
    change lap A f x = _
    rw [lin,net,mul_div_cancel_left₀ _ nz]
  refine ⟨⟨f,unit⟩,fun φ hp => ?_⟩
  have zero : G.lapMatrix ℝ *ᵥ (f-φ) = 0 := by rw [mulVec_sub,unit,hp,sub_self]
  have same := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp zero) a b (conn a b)
  have drop : f a - f b = φ a - φ b := by simp only [Pi.sub_apply] at same; linarith
  have h0 : h b = 0 := hb.1
  have k0 : k a = 0 := ka.1
  simp only [f,Pi.sub_apply,h0,k0,sub_zero,zero_sub,neg_div,sub_neg_eq_add,← add_div] at drop
  exact ((div_eq_iff nz).mp drop).trans (mul_comm _ _)

end
end Arche.Lessons.MarkovChains.Commute
