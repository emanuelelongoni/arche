import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Routes
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Paths
import Arche.Lessons.Next.N12Walks.ClosedStreets
import Arche.Lessons.FiniteChance.Polya

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Returns
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

open Arche.Lessons.Next.N12Walks
open ClosedStreets FewerStreets Escape
open Arche.Lessons.FiniteChance

lemma grid_avg (f : V → ℝ) (p : V) :
    (∑ y ∈ nb grid p, f y) / deg grid p =
      Polya.avg fun i => f (Polya.plane p i) := by
  rcases p with ⟨x,y⟩
  have eq : nb grid (x,y) = {(x+1,y),(x-1,y),(x,y+1),(x,y-1)} := by
    ext ⟨a,b⟩
    simp only [mem_nb,grid,Layers.lattice,four,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,Prod.mk_sub_mk]
    omega
  rw [deg,eq,Polya.avg,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    [Finset.sum_insert,Finset.card_insert_of_notMem,Polya.plane,Polya.line]
  ring

def B (a p : V) := (∑ y ∈ nb grid p, W grid {a} ∅ y) / deg grid p

lemma shift (p a : V) (i : Bool × Bool) :
    Polya.plane (p-a) i = Polya.plane p i - a := by
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp [Polya.plane,Polya.line,Prod.ext_iff] <;> ring

/-- Compare the translated first-return probabilities of the finite
Pólya walk with hitting after the first step of the graph walk. -/
lemma hits (a p : V) (m : ℕ) :
    ∑ j ∈ range m, Polya.hit Polya.plane j (p-a) ≤ B a p := by
  induction m generalizing p with
  | zero =>
    rw [Finset.sum_range_zero]
    exact div_nonneg (sum_nonneg fun y _ => (W_mem y).1) (by positivity)
  | succ m ih =>
    rw [B,grid_avg,Finset.sum_range_succ',Polya.hit]
    simp only [Polya.hit,Polya.avg,← sum_div,← add_div]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    simp only [shift,Polya.u,sub_eq_zero]
    by_cases h : Polya.plane p i = a
    · simp [h,W_A (G := grid) (A := {a}) (B := ∅) (x := a) (by simp) (by simp)]
    have b : W grid {a} ∅ (Polya.plane p i) = B a (Polya.plane p i) :=
      W_avg (by simpa) (by simp)
    simpa [h,b] using ih (Polya.plane p i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a : V} {X : ℕ → Ω → V}

lemma polya_grid (H : IsWalk grid a μ X) : μ.real (returns X a) = 1 := by
  have := H.prob
  apply le_antisymm measureReal_le_one
  rw [H.returns_eq (deg_pos (grid_count a).1),← Polya.recurrentPlane]
  exact le_of_tendsto' (Polya.finiteHit Polya.plane).hasSum.tendsto_sum_nat
    (fun n => by simpa only [sub_self,B] using hits a a n)

lemma subgrid : comb.edgeSet ⊆ grid.edgeSet := by
  intro e he
  induction e with | _ p q => ?_
  change comb.Adj p q at he
  change grid.Adj p q
  simp only [comb] at he
  simp only [grid,Layers.lattice,four,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub]
  omega

/-- Fewer streets on the same vertex set. -/
lemma energy_le {f : V → ℝ} (fin : f.support.Finite) : energy comb f ≤ energy grid f := by
  have F := square_finite (G := grid) fin
  have F' := F.subset (Set.inter_subset_inter_left (square f).support subgrid)
  rw [energy,energy,← finsum_mem_inter_support,← finsum_mem_inter_support (square f) grid.edgeSet,
    finsum_mem_eq_finite_toFinset_sum _ F,finsum_mem_eq_finite_toFinset_sum _ F']
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.2 (Set.inter_subset_inter_left _ subgrid))
    fun e _ _ => square_nonneg f e

lemma once (H : IsWalk comb a μ X) : μ.real (returns X a) = 1 := by
  have := H.prob
  have conn := (grid_count a).1
  obtain ⟨_,P,K⟩ := exists_walk grid (deg_pos conn) a
  have b : (deg comb a:ℝ) * (1 - μ.real (returns X a)) ≤
      deg grid a * (1 - P.real (returns (fun n ω => ω n) a)) := by
    apply (infimum conn K).2
    rintro E ⟨f,hf,fin,rfl⟩
    exact ((infimum Routes.conn H).1 ⟨f,hf,fin,rfl⟩).trans (energy_le fin)
  rw [polya_grid K,sub_self,mul_zero] at b
  have hp : (0:ℝ) < deg comb a := by exact_mod_cast dpos a
  exact le_antisymm measureReal_le_one (by nlinarith)

/-- Certainty of returning at a gives certainty of hitting a from
everywhere. An average of numbers at most one is one only if each is. -/
lemma again (H : IsWalk comb a μ X) (x : V) : W comb {a} ∅ x = 1 := by
  let f := W comb {a} ∅
  have prop {y z : V} (hy : f y = 1) (adj : comb.Adj y z) : f z = 1 := by
    have avg : (∑ t ∈ nb comb y, f t) / deg comb y = 1 := by
      by_cases e : y = a
      · subst y
        exact (H.returns_eq dpos).symm.trans (once H)
      exact (W_avg (G := comb) (A := {a}) (B := ∅) (x := y) (by simpa) (by simp)).symm.trans hy
    refine le_antisymm (W_mem _).2 ?_
    by_contra! h
    have lt : ∑ t ∈ nb comb y, f t < ∑ _t ∈ nb comb y, (1:ℝ) :=
      Finset.sum_lt_sum (fun t _ => (W_mem t).2) ⟨z,mem_nb.mpr adj,h⟩
    have hp : (0:ℝ) < deg comb y := by exact_mod_cast dpos y
    rw [div_eq_iff hp.ne',one_mul] at avg
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,avg] at lt
    exact (lt_irrefl _ lt)
  suffices ∀ n : ℕ, ∀ z, comb.dist a z ≤ n → f z = 1 from this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    by_cases h : z = a
    · exact W_A (by simpa) (by simp)
    obtain ⟨y,_,he⟩ := closer Routes.conn h
    omega
  | succ n ih =>
    intro z hz
    by_cases h : z = a
    · exact W_A (by simpa) (by simp)
    obtain ⟨y,hy,he⟩ := closer Routes.conn h
    exact prop (ih y (by omega)) hy.symm

/-- Step 1. Starting anew at each deterministic cutoff instead of
enumerating the (random) successive return times. -/
theorem infinite (H : IsWalk comb a μ X) : ∀ᵐ ω ∂μ, {n | X n ω = a}.Infinite := by
  have := H.prob
  have all : ∀ᵐ ω ∂μ, ∀ k, ω ∈ Reach X {a} ∅ k := by
    rw [ae_all_iff]
    intro k
    apply ae_iff.mpr
    change μ (Reach X {a} ∅ k)ᶜ = 0
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    rw [probReal_compl_eq_one_sub (H.meas_reach _ _ _),Paths.reach H dpos,
      show W comb {a} ∅ = fun _ => 1 from funext (again H),Rule.cn,sub_self]
  exact all.mono fun ω h => (Paths.late X {a} ω).mpr h

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Returns
