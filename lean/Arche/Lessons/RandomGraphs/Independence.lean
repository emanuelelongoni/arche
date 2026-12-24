import Mathlib
import Arche.Lessons.RandomGraphs.Shared

/-! Auxiliary for the folder `RandomGraphs`: some pairs of a random graph are chosen anew, functions
of disjoint sets of pairs are independent, and a union of independent random graphs is a random
graph. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Independence
open Arche.Lessons.RandomGraphs.Shared

variable {V : Type} [Fintype V]

/-! ### Choosing some of the pairs anew -/

/-- The graph that agrees with `G` on the pairs in `S` and with `H` on the other pairs. -/
def mix (S : Set (Sym2 V)) (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := if s(u, v) ∈ S then G.Adj u v else H.Adj u v
  symm := ⟨fun u v h => by rw [Sym2.eq_swap, G.adj_comm, H.adj_comm]; exact h⟩
  loopless := ⟨fun u h => by split_ifs at h <;> exact h.ne rfl⟩

omit [Fintype V] in
lemma mem_mix (S : Set (Sym2 V)) (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ (mix S G H).edgeSet ↔ if e ∈ S then e ∈ G.edgeSet else e ∈ H.edgeSet := by
  induction e with | _ u v => rfl

omit [Fintype V] in
lemma mix_mix (S : Set (Sym2 V)) (G H : SimpleGraph V) : mix S (mix S G H) (mix S H G) = G := by
  rw [← edgeSet_inj]
  ext e
  by_cases h : e ∈ S <;> simp [mem_mix, h]

lemma weight_mix (p : ℝ) (S : Set (Sym2 V)) (G H : SimpleGraph V) :
    weight p (mix S G H) * weight p (mix S H G) = weight p G * weight p H := by
  simp_rw [weight_eq, ← prod_mul_distrib, mem_mix]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : e.1 ∈ S <;> simp [h, mul_comm]

/-- Two independent random graphs may exchange the pairs outside `S`. -/
lemma mean_mean_mix (p : ℝ) (S : Set (Sym2 V)) (f : SimpleGraph V → SimpleGraph V → ℝ) :
    mean p (fun G => mean p fun H => f (mix S G H) (mix S H G)) =
      mean p fun G => mean p fun H => f G H := by
  have e : ∀ f : SimpleGraph V → SimpleGraph V → ℝ, (mean p fun G => mean p fun H => f G H) =
      ∑ z : SimpleGraph V × SimpleGraph V, weight p z.1 * weight p z.2 * f z.1 z.2 := by
    intro f
    simp only [mean, mul_sum, Fintype.sum_prod_type, mul_assoc]
  rw [e fun G H => f (mix S G H) (mix S H G), e]
  refine Fintype.sum_equiv ⟨fun z => (mix S z.1 z.2, mix S z.2 z.1),
    fun z => (mix S z.1 z.2, mix S z.2 z.1), fun z => Prod.ext (mix_mix S _ _) (mix_mix S _ _),
    fun z => Prod.ext (mix_mix S _ _) (mix_mix S _ _)⟩ _ _ fun z => ?_
  simp only [Equiv.coe_fn_mk, weight_mix]

/-- A graph that is composed of two independent random graphs is a random graph. -/
lemma mean_mix (p : ℝ) (S : Set (Sym2 V)) (f : SimpleGraph V → ℝ) :
    mean p (fun G => mean p fun H => f (mix S G H)) = mean p f := by
  rw [mean_mean_mix p S fun G _ => f G]
  simp only [mean_const]

/-- `f` depends only on the pairs in `S`. -/
def DependsOn {α : Type*} (f : SimpleGraph V → α) (S : Set (Sym2 V)) : Prop :=
  ∀ G H : SimpleGraph V, (∀ e ∈ S, e ∈ G.edgeSet ↔ e ∈ H.edgeSet) → f G = f H

omit [Fintype V] in
lemma DependsOn.mono {α : Type*} {f : SimpleGraph V → α} {S T : Set (Sym2 V)}
    (h : DependsOn f S) (hST : S ⊆ T) : DependsOn f T :=
  fun G H e => h G H fun x hx => e x (hST hx)

/-- Functions of disjoint sets of pairs are independent. -/
lemma mean_mul_of_disjoint (p : ℝ) {f g : SimpleGraph V → ℝ} {S T : Set (Sym2 V)}
    (hf : DependsOn f S) (hg : DependsOn g T) (h : Disjoint S T) :
    mean p (fun G => f G * g G) = mean p f * mean p g := by
  rw [← mean_mix p S]
  have e : ∀ G H, f (mix S G H) * g (mix S G H) = f G * g H := fun G H => by
    rw [hf (mix S G H) G fun e he => by simp [mem_mix, he],
      hg (mix S G H) H fun e he => by simp [mem_mix, Set.disjoint_right.mp h he]]
  simp_rw [e, mean_smul]
  simp only [mean, sum_mul, mul_assoc]

/-- Events that depend on disjoint sets of pairs are independent. -/
lemma prob_and_of_disjoint (p : ℝ) {A B : SimpleGraph V → Prop} {S T : Set (Sym2 V)}
    (hA : DependsOn A S) (hB : DependsOn B T) (h : Disjoint S T) :
    prob p (fun G => A G ∧ B G) = prob p A * prob p B := by
  unfold prob
  rw [← mean_mul_of_disjoint p (S := S) (T := T) (fun G H e => by simp only [hA G H e])
    (fun G H e => by simp only [hB G H e]) h]
  simp only [ind_and]

/-- Functions of pairwise disjoint sets of pairs are independent. -/
lemma mean_prod_of_disjoint (p : ℝ) {ι : Type*} (s : Finset ι) (f : ι → SimpleGraph V → ℝ)
    (S : ι → Set (Sym2 V)) (hf : ∀ i ∈ s, DependsOn (f i) (S i))
    (h : (s : Set ι).PairwiseDisjoint S) :
    mean p (fun G => ∏ i ∈ s, f i G) = ∏ i ∈ s, mean p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mean_const]
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [← ih (fun i hi => hf i (mem_insert_of_mem hi)) (h.subset (by simp))]
    refine mean_mul_of_disjoint p (hf a (mem_insert_self _ _)) (T := ⋃ i ∈ s, S i) ?_ ?_
    · intro G H e
      exact prod_congr rfl fun i hi => hf i (mem_insert_of_mem hi) G H fun x hx =>
        e x (Set.mem_biUnion hi hx)
    · refine Set.disjoint_iUnion₂_right.mpr fun i hi => h (by simp) (by simp [hi]) ?_
      rintro rfl; exact ha hi

/-- The conditional expectation of `f` if the pairs in `S` are known. -/
def reveal (p : ℝ) (S : Set (Sym2 V)) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ :=
  mean p fun H => f (mix S G H)

lemma reveal_dependsOn (p : ℝ) (S : Set (Sym2 V)) (f : SimpleGraph V → ℝ) :
    DependsOn (reveal p S f) S := by
  intro G H e
  unfold reveal
  have : ∀ K, mix S G K = mix S H K := fun K => by
    rw [← edgeSet_inj]
    ext x
    rw [mem_mix, mem_mix]
    split_ifs with h
    · exact e x h
    · rfl
  simp_rw [this]

/-- The conditional expectation has the mean of `f` against every function of the known pairs. -/
lemma mean_mul_reveal (p : ℝ) {S : Set (Sym2 V)} {a : SimpleGraph V → ℝ} (ha : DependsOn a S)
    (f : SimpleGraph V → ℝ) : mean p (fun G => a G * reveal p S f G) = mean p fun G => a G * f G := by
  rw [← mean_mix p S fun G => a G * f G]
  simp only [reveal, ← mean_smul]
  congr 1; funext G; congr 1; funext H
  rw [ha (mix S G H) G fun e he => by simp [mem_mix, he]]

/-! ### The union of independent random graphs -/

/-- The union of independent `G(n,p)` and `G(n,r)` is `G(n,q)` with `1 - q = (1 - p)(1 - r)`. -/
lemma mean_union (p r : ℝ) (f : SimpleGraph V → ℝ) :
    mean p (fun G => mean r fun H => f (G ⊔ H)) = mean (1 - (1 - p) * (1 - r)) f := by
  have one : ∀ K : SimpleGraph V, (mean p fun G => mean r fun H => ind (G ⊔ H = K)) =
      weight (1 - (1 - p) * (1 - r)) K := by
    intro K
    have l : ∀ G H : SimpleGraph V, ind (G ⊔ H = K) =
        ∏ e : Pair V, ind ((e.1 ∈ G.edgeSet ∨ e.1 ∈ H.edgeSet) ↔ e.1 ∈ K.edgeSet) := by
      intro G H
      rw [ind_forall]
      congr 1
      rw [eq_iff_iff, ← choices.injective.eq_iff, funext_iff]
      refine forall_congr' fun e => ?_
      simp [choices]
    have m : ∀ G : SimpleGraph V, (mean r fun H => ind (G ⊔ H = K)) =
        ∏ e : Pair V, (r * ind ((e.1 ∈ G.edgeSet ∨ True) ↔ e.1 ∈ K.edgeSet) +
          (1 - r) * ind ((e.1 ∈ G.edgeSet ∨ False) ↔ e.1 ∈ K.edgeSet)) := fun G => by
      simp_rw [l G]
      exact mean_prod r fun e a => ind ((e.1 ∈ G.edgeSet ∨ a) ↔ e.1 ∈ K.edgeSet)
    simp_rw [m]
    refine (mean_prod p fun e b => r * ind ((b ∨ True) ↔ e.1 ∈ K.edgeSet) +
      (1 - r) * ind ((b ∨ False) ↔ e.1 ∈ K.edgeSet)).trans ?_
    rw [weight_eq]
    refine prod_congr rfl fun e _ => ?_
    by_cases h : e.1 ∈ K.edgeSet
    · simp [h, coin]; ring
    · simp [h, coin]
  have s : ∀ G : SimpleGraph V, f G = ∑ K, f K * ind (G = K) := fun G => by simp [ind]
  have t : ∀ G H : SimpleGraph V, f (G ⊔ H) = ∑ K, f K * ind (G ⊔ H = K) := fun G H => s _
  simp_rw [t, mean_sum, mean_smul, one]
  exact sum_congr rfl fun K _ => mul_comm _ _

end Arche.Lessons.RandomGraphs.Independence
