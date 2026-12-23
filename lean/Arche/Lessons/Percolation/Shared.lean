import Mathlib

/-! Definitions for the folder `Percolation`, and what the files of the folder share.

A configuration on a set `E` of edges is a function `E → Bool`, where `true` means open. `law E p`
is the product measure under which each edge is open with the probability `p`, independently of the
others. For a graph `G` the set `E` is `G.edgeSet`; `openGraph ω` is the graph of the open edges,
`cluster ω v` the cluster of `v`, `θ G v p` the probability that it is infinite, and `pc G` the
critical value. Configurations are ordered by `false < true` for each edge, so that an increasing
event is a set `A` with `IsUpperSet A`, and an event depends only on the edges in `S` if
`DependsOn (· ∈ A) S`. -/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval Set
open scoped ENNReal Classical
namespace Arche.Lessons.Percolation.Shared

/-! ### Independent coins -/

section Coins
variable {E : Type*} {p : I}

/-- One edge: open with the probability `p`. -/
def coin (p : I) : Measure Bool := bernoulliMeasure true false p

instance : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance

variable (E p) in
/-- All edges are open with the probability `p`, independently of each other. -/
def law : Measure (E → Bool) := Measure.infinitePi fun _ => coin p

instance : IsProbabilityMeasure (law E p) := by unfold law; infer_instance

lemma coin_true : (coin p) {true} = ENNReal.ofReal p := by
  rw [coin, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp only [mem_singleton_iff, ite_true, reduceCtorEq, ite_false]
  exact congrArg _ (NNReal.coe_injective (Real.coe_toNNReal _ p.2.1).symm)

lemma coin_false : (coin p) {false} = ENNReal.ofReal (1 - p) := by
  rw [coin, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp only [mem_singleton_iff, ite_true, reduceCtorEq, ite_false]
  exact congrArg _ (NNReal.coe_injective (Real.coe_toNNReal _ (σ p).2.1).symm)

lemma law_pi (s : Finset E) (t : E → Set Bool) :
    law E p (Set.pi s t) = ∏ e ∈ s, coin p (t e) :=
  Measure.infinitePi_pi _ fun _ _ => .of_discrete

/-- The probability that all edges in `s` are open. -/
lemma law_open (s : Finset E) : law E p {ω | ∀ e ∈ s, ω e = true} = ENNReal.ofReal p ^ s.card := by
  have := law_pi (p := p) s fun _ => {true}
  rw [Finset.prod_const, coin_true] at this
  exact this

/-- The probability that all edges in `s` are closed. -/
lemma law_closed (s : Finset E) :
    law E p {ω | ∀ e ∈ s, ω e = false} = ENNReal.ofReal (1 - p) ^ s.card := by
  have := law_pi (p := p) s fun _ => {false}
  rw [Finset.prod_const, coin_false] at this
  exact this

/-- The configuration that agrees with `x` on `S` and with `y` on the other edges. -/
def mix (S : Set E) (x y : E → Bool) : E → Bool := fun e => if e ∈ S then x e else y e

lemma mix_of_mem {S : Set E} {x y : E → Bool} {e : E} (h : e ∈ S) : mix S x y e = x e := ite_eq_left h
lemma mix_of_notMem {S : Set E} {x y : E → Bool} {e : E} (h : e ∉ S) : mix S x y e = y e :=
  ite_eq_right h

lemma mix_mono (S : Set E) {x x' y y' : E → Bool} (h : x ≤ x') (h' : y ≤ y') :
    mix S x y ≤ mix S x' y' := fun e => by
  by_cases a : e ∈ S
  · simpa only [mix_of_mem a] using h e
  · simpa only [mix_of_notMem a] using h' e

lemma measurable_mix (S : Set E) : Measurable fun z : (E → Bool) × (E → Bool) => mix S z.1 z.2 := by
  refine .of_eval fun e => ?_
  by_cases a : e ∈ S
  · simp only [mix_of_mem a]; fun_prop
  · simp only [mix_of_notMem a]; fun_prop

/-- Two independent configurations give a third one: take the first one on `S` and the second one
on the other edges. -/
lemma map_mix (S : Set E) :
    ((law E p).prod (law E p)).map (fun z => mix S z.1 z.2) = law E p := by
  refine Measure.eq_infinitePi _ fun s t _ => ?_
  rw [Measure.map_apply (measurable_mix S) (.pi s.countable_toSet fun _ _ => .of_discrete)]
  have h : (fun z : (E → Bool) × (E → Bool) => mix S z.1 z.2) ⁻¹' Set.pi s t =
      Set.pi (s.filter (· ∈ S)) t ×ˢ Set.pi (s.filter (· ∉ S)) t := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · exact fun a => ⟨fun e he => mix_of_mem (x := z.1) (y := z.2) he.2 ▸ a e he.1,
        fun e he => mix_of_notMem (x := z.1) (y := z.2) he.2 ▸ a e he.1⟩
    · intro a e he
      by_cases m : e ∈ S
      · rw [mix_of_mem m]; exact a.1 e ⟨he, m⟩
      · rw [mix_of_notMem m]; exact a.2 e ⟨he, m⟩
  rw [h, Measure.prod_prod, law_pi, law_pi, Finset.prod_filter_mul_prod_filter_not]

/-- Events that depend on disjoint sets of edges are independent. -/
lemma law_inter {A B : Set (E → Bool)} {S T : Set E} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (hA : DependsOn (· ∈ A) S) (hB : DependsOn (· ∈ B) T) (h : Disjoint S T) :
    law E p (A ∩ B) = law E p A * law E p B := by
  conv_lhs => rw [← map_mix S]
  rw [Measure.map_apply (measurable_mix S) (mA.inter mB), ← Measure.prod_prod]
  congr 1
  ext z
  have a : (mix S z.1 z.2 ∈ A) = (z.1 ∈ A) := hA fun e he => mix_of_mem he
  have b : (mix S z.1 z.2 ∈ B) = (z.2 ∈ B) :=
    hB fun e he => mix_of_notMem (Set.disjoint_right.mp h he)
  simp only [mem_preimage, mem_inter_iff, a, b, mem_prod]

lemma dependsOn_iInter {ι : Type*} {s : Set ι} {A : ι → Set (E → Bool)} {S : ι → Set E}
    (h : ∀ i ∈ s, DependsOn (· ∈ A i) (S i)) :
    DependsOn (· ∈ ⋂ i ∈ s, A i) (⋃ i ∈ s, S i) := by
  intro x y e
  simp only [mem_iInter, eq_iff_iff]
  exact forall₂_congr fun i hi => (h i hi fun a ha => e a (mem_biUnion hi ha)).to_iff

/-- Finitely many events that depend on pairwise disjoint sets of edges are independent. -/
lemma law_biInter {ι : Type*} (s : Finset ι) {A : ι → Set (E → Bool)} {S : ι → Set E}
    (mA : ∀ i ∈ s, MeasurableSet (A i)) (hA : ∀ i ∈ s, DependsOn (· ∈ A i) (S i))
    (h : (s : Set ι).PairwiseDisjoint S) :
    law E p (⋂ i ∈ s, A i) = ∏ i ∈ s, law E p (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert,
      ← ih (fun i hi => mA i (Finset.mem_insert_of_mem hi))
        (fun i hi => hA i (Finset.mem_insert_of_mem hi)) (h.subset (by simp))]
    refine law_inter (mA a (Finset.mem_insert_self _ _))
      (Finset.measurableSet_biInter _ fun i hi => mA i (Finset.mem_insert_of_mem hi))
      (hA a (Finset.mem_insert_self _ _))
      (dependsOn_iInter (s := (s : Set ι)) fun i hi => hA i (Finset.mem_insert_of_mem hi)) ?_
    refine Set.disjoint_iUnion₂_right.mpr fun i hi => h (by simp) (by simp [Finset.mem_coe.mp hi]) ?_
    rintro rfl; exact ha hi

/-- A part of the edges, perhaps with new names, is again a set of independent edges. -/
lemma map_reindex {F : Type*} {j : F → E} (hj : Function.Injective j) :
    (law E p).map (fun ω f => ω (j f)) = law F p := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : E => coin p) hj

end Coins

/-! ### Clusters -/

section Clusters
variable {V : Type*} {G : SimpleGraph V}

/-- The graph of the open edges. -/
def openGraph (ω : G.edgeSet → Bool) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, ω ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, a⟩ => ⟨h.symm, by simpa only [Sym2.eq_swap] using a⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The cluster of `v`: the vertices that are connected with `v` by open edges. -/
def cluster (ω : G.edgeSet → Bool) (v : V) : Set V := {w | (openGraph ω).Reachable v w}

/-- There is an infinite cluster. -/
def Percolates (ω : G.edgeSet → Bool) : Prop := ∃ v, (cluster ω v).Infinite

variable (G) in
/-- The probability that the cluster of `v` is infinite. -/
def θ (v : V) (p : I) : ℝ := (law G.edgeSet p).real {ω | (cluster ω v).Infinite}

variable (G) in
/-- The critical value: the supremum of the `p` for which there is almost surely no infinite
cluster. -/
def pc : I := sSup {p : I | law G.edgeSet p {ω | Percolates ω} = 0}

lemma openGraph_mono {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') : openGraph ω ≤ openGraph ω' :=
  fun _ _ ⟨a, b⟩ => ⟨a, h _ b⟩

lemma openGraph_le (ω : G.edgeSet → Bool) : openGraph ω ≤ G := fun _ _ h => h.1

lemma mem_cluster_self (ω : G.edgeSet → Bool) (v : V) : v ∈ cluster ω v := .refl v

lemma cluster_mono {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') (v : V) : cluster ω v ⊆ cluster ω' v :=
  fun _ a => a.mono (openGraph_mono h)

lemma cluster_eq {ω : G.edgeSet → Bool} {v w : V} (h : (openGraph ω).Reachable v w) :
    cluster ω v = cluster ω w :=
  Set.ext fun _ => ⟨fun a => h.symm.trans a, fun a => h.trans a⟩

lemma isUpperSet_infinite (v : V) : IsUpperSet {ω : G.edgeSet → Bool | (cluster ω v).Infinite} :=
  fun _ _ h a => Set.Infinite.mono (cluster_mono h v) a

lemma measurableSet_adj (u v : V) :
    MeasurableSet {ω : G.edgeSet → Bool | (openGraph ω).Adj u v} := by
  by_cases h : G.Adj u v
  · have : {ω : G.edgeSet → Bool | (openGraph ω).Adj u v} = {ω | ω ⟨s(u, v), h⟩ = true} := by
      ext ω; exact ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
    rw [this]
    exact (by fun_prop : Measurable fun ω : G.edgeSet → Bool => ω ⟨s(u, v), h⟩)
      (measurableSet_singleton true)
  · have : {ω : G.edgeSet → Bool | (openGraph ω).Adj u v} = ∅ :=
      eq_empty_of_forall_notMem fun ω a => h a.1
    rw [this]; exact .empty

variable [Countable V]

lemma measurableSet_reachable (u v : V) :
    MeasurableSet {ω : G.edgeSet → Bool | (openGraph ω).Reachable u v} := by
  have step : ∀ (n : ℕ) (u : V), MeasurableSet
      {ω : G.edgeSet → Bool | ∃ w : (openGraph ω).Walk u v, w.length = n} := by
    intro n
    induction n with
    | zero =>
      intro u
      by_cases h : u = v
      · subst h
        have : {ω : G.edgeSet → Bool | ∃ w : (openGraph ω).Walk u u, w.length = 0} = univ :=
          eq_univ_of_forall fun ω => ⟨.nil, rfl⟩
        rw [this]; exact .univ
      · have : {ω : G.edgeSet → Bool | ∃ w : (openGraph ω).Walk u v, w.length = 0} = ∅ :=
          eq_empty_of_forall_notMem fun ω ⟨w, hw⟩ => h (SimpleGraph.Walk.eq_of_length_eq_zero hw)
        rw [this]; exact .empty
    | succ n ih =>
      intro u
      have : {ω : G.edgeSet → Bool | ∃ w : (openGraph ω).Walk u v, w.length = n + 1} =
          ⋃ x, {ω | (openGraph ω).Adj u x} ∩ {ω | ∃ w : (openGraph ω).Walk x v, w.length = n} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | cons h w => exact ⟨_, h, w, by simpa using hw⟩
        · rintro ⟨x, h, w, hw⟩
          exact ⟨.cons h w, by simp [hw]⟩
      rw [this]
      exact .iUnion fun x => (measurableSet_adj u x).inter (ih x)
  have : {ω : G.edgeSet → Bool | (openGraph ω).Reachable u v} =
      ⋃ n, {ω | ∃ w : (openGraph ω).Walk u v, w.length = n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨w⟩ => ⟨_, w, rfl⟩, fun ⟨_, w, _⟩ => ⟨w⟩⟩
  rw [this]
  exact .iUnion fun n => step n u

lemma measurableSet_infinite (v : V) :
    MeasurableSet {ω : G.edgeSet → Bool | (cluster ω v).Infinite} := by
  have : {ω : G.edgeSet → Bool | (cluster ω v).Infinite} =
      ⋂ s : Finset V, ⋃ w : V, ⋃ _ : w ∉ s, {ω | (openGraph ω).Reachable v w} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · intro h s
      obtain ⟨w, hw, a⟩ := h.exists_notMem_finset s
      exact ⟨w, a, hw⟩
    · intro h f
      obtain ⟨w, a, hw⟩ := h f.toFinset
      exact a (f.mem_toFinset.mpr hw)
  rw [this]
  exact .iInter fun s => .iUnion fun w => .iUnion fun _ => measurableSet_reachable v w

lemma measurableSet_percolates : MeasurableSet {ω : G.edgeSet → Bool | Percolates ω} := by
  have : {ω : G.edgeSet → Bool | Percolates ω} = ⋃ v, {ω | (cluster ω v).Infinite} := by
    ext ω; simp [Percolates]
  rw [this]
  exact .iUnion measurableSet_infinite

end Clusters

end Arche.Lessons.Percolation.Shared
