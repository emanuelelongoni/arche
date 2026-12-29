import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
import Arche.Lessons.Next.N12Walks.Visits

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Paths
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

open Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {α : Type} [Countable α] {G : SimpleGraph α} [LF G] {a : α} {X : ℕ → Ω → α}

lemma uncondition (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v)
    {A : Set Ω} (hA : MeasurableSet A) (k : ℕ) (f : α → ℝ)
    (h : ∀ x, μ.real (Pre X x k ∩ A) = μ.real (Pre X x k) * f (x k)) :
    μ.real A = (graph G d).P k f a := by
  have := H.prob
  induction k generalizing f with
  | zero =>
    have h0 : μ.real (Pre X (fun _ => a) 0) = 1 := by
      simpa using H.pre_zero univ
    rw [← H.pre_zero A, h, h0, one_mul]
    rfl
  | succ k ih =>
    rw [Rule.plus]
    refine ih _ fun x => ?_
    rw [H.split d x k hA, Rule.step]
    change _ = _ * ((∑ y ∈ nb G (x k), f y) / (deg G (x k):ℝ))
    rw [Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [h, pre_update, Function.update_self]
    have he := H.step k x y (mem_nb.mp hy)
    change μ.real (Pre X x k ∩ {ω | X (k+1) ω = y}) = μ.real (Pre X x k) / _ at he
    rw [he]
    ring

lemma at_time (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v) (A : Set α) (k : ℕ) :
    μ.real {ω | X k ω ∈ A} = (graph G d).P k (fun y => if y ∈ A then 1 else 0) a := by
  refine uncondition H d (H.meas_in _ _) k _ fun x => ?_
  by_cases hx : x k ∈ A
  · have hs : Pre X x k ⊆ {ω | X k ω ∈ A} := fun ω hω =>
      show X k ω ∈ A from (hω k le_rfl).symm ▸ hx
    rw [ite_eq_left hx, mul_one, inter_eq_left.mpr hs]
  · have h : Disjoint (Pre X x k) {ω | X k ω ∈ A} :=
      disjoint_left.mpr fun ω hω he => hx ((hω _ le_rfl) ▸ (show X k ω ∈ A from he))
    rw [ite_eq_right hx,mul_zero,disjoint_iff_inter_eq_empty.mp h,measureReal_empty]

lemma reach (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v) (A : Set α) (k : ℕ) :
    μ.real (Reach X A ∅ k) = (graph G d).P k (W G A ∅) a :=
  uncondition H d (H.meas_reach _ _ _) k _ (H.pre_reach d _ _ _)

lemma visits (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v) (A : Set α) :
    (∫⁻ ω, ({k | X k ω ∈ A}.encard : ℝ≥0∞) ∂μ) =
      ∑' k, ENNReal.ofReal ((graph G d).P k (fun y => if y ∈ A then 1 else 0) a) := by
  have := H.prob
  have key (ω : Ω) : ({k | X k ω ∈ A}.encard : ℝ≥0∞) =
      ∑' k, {ω | X k ω ∈ A}.indicator 1 ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
    rfl
  simp_rw [key]
  rw [Arche.Lessons.Next.N12Walks.Visits.mean_sum (fun n => H.meas_in n A)]
  apply tsum_congr
  intro k
  rw [← at_time H d A k, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

omit [MeasurableSpace Ω] [Countable α] in
lemma late (X : ℕ → Ω → α) (A : Set α) (ω : Ω) :
    {n | X n ω ∈ A}.Infinite ↔ ∀ k, ω ∈ Reach X A ∅ k := by
  constructor
  · intro h k
    by_contra ht
    exact h ((finite_Iio k).subset fun n hn => by
      change n < k
      by_contra! hle
      exact ht ⟨n-k,by simpa [Nat.add_sub_of_le hle] using hn,by simp⟩)
  · intro h hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨j,hj,_⟩ := h (b+1)
    have : b+1+j ≤ b := hb hj
    omega

variable {v w : V} {Y Z : ℕ → Ω → V}
def both (Y Z : ℕ → Ω → V) (n : ℕ) (ω : Ω) := (Y n ω,Z n ω)

lemma cylinder (i : IndepFun (fun ω n => Y n ω) (fun ω n => Z n ω) μ)
    (x : ℕ → V × V) (k : ℕ) :
    μ.real (Pre (both Y Z) x k) =
      μ.real (Pre Y (fun n => (x n).1) k) * μ.real (Pre Z (fun n => (x n).2) k) := by
  let B (y : ℕ → V) := {u : ℕ → V | ∀ m ≤ k, u m = y m}
  have mb (y : ℕ → V) : MeasurableSet (B y) := by
    simp only [B, Set.ofPred_forall]
    exact .iInter fun m => .iInter fun _ => measurableSet_eq_fun
      (measurable_pi_apply m) measurable_const
  have e := i.measure_inter_preimage_eq_mul _ _
    (mb fun n => (x n).1) (mb fun n => (x n).2)
  have he : Pre (both Y Z) x k =
      (fun ω n => Y n ω) ⁻¹' (B fun n => (x n).1) ∩
      (fun ω n => Z n ω) ⁻¹' (B fun n => (x n).2) := by
    ext ω
    simp only [Pre, both, mem_inter_iff, mem_preimage, B, Set.mem_ofPred_eq, Prod.ext_iff]
    exact ⟨fun h => ⟨fun m l => (h m l).1,fun m l => (h m l).2⟩,
      fun h m l => ⟨h.1 m l,h.2 m l⟩⟩
  rw [he, measureReal_def,e,ENNReal.toReal_mul]
  rfl

lemma two (h : IsWalk comb v μ Y) (k : IsWalk comb w μ Z)
    (i : IndepFun (fun ω n => Y n ω) (fun ω n => Z n ω) μ) :
    IsWalk pair (v,w) μ (both Y Z) where
  prob := h.prob
  meas n z := by
    convert (h.meas n z.1).inter (k.meas n z.2) using 1
    ext ω
    exact Prod.ext_iff
  start := by filter_upwards [h.start,k.start] with ω u t; exact Prod.ext u t
  step n x y hy := by
    change μ.real (Pre (both Y Z) x n ∩ {ω | both Y Z (n+1) ω = y}) =
      μ.real (Pre (both Y Z) x n) / _
    have aux (proj : V × V → V) :
        (fun j => proj (Function.update x (n+1) y j)) =
        Function.update (fun j => proj (x j)) (n+1) (proj y) := by
      funext j
      by_cases hj : j = n+1 <;> simp [hj]
    rw [← pre_update, cylinder i, cylinder i, deg_pair, Nat.cast_mul,
      aux Prod.fst,aux Prod.snd,pre_update, pre_update]
    have a1 := h.step n (fun j => (x j).1) y.1 hy.1
    have a2 := k.step n (fun j => (x j).2) y.2 hy.2
    change μ.real (Pre Y (fun j => (x j).1) n ∩ {ω | Y (n+1) ω = y.1}) =
      μ.real (Pre Y (fun j => (x j).1) n) / _ at a1
    change μ.real (Pre Z (fun j => (x j).2) n ∩ {ω | Z (n+1) ω = y.2}) =
      μ.real (Pre Z (fun j => (x j).2) n) / _ at a2
    rw [a1,a2,div_mul_div_comm]

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Paths
