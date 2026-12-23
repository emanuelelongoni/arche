import Mathlib
import Arche.Lessons.Percolation.Tree

/-! On a tree there are almost surely infinitely many infinite clusters between the critical value
and `1`. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.FalseMany
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Population
open Arche.Lessons.Percolation.Tree

/-- The infinite clusters of a configuration. -/
def infiniteClusters {V : Type*} {G : SimpleGraph V} (ω : G.edgeSet → Bool) : Set (Set V) :=
  {C | C.Infinite ∧ ∃ v, C = cluster ω v}

/-- prob.percolation.false-many: almost surely at most one infinite cluster, for all infinite
connected graphs with finite degrees and all `p`. -/
def Claim : Prop := ∀ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.Connected →
  (∀ v, (G.neighborSet v).Finite) → ∀ p : I,
  ∀ᵐ ω ∂law G.edgeSet p, (infiniteClusters ω).Subsingleton

variable {d : ℕ} {p : I}

/-- The event `A_v` for `v = i :: u`: the edge from `v` to its parent `u` is closed, and the family
of `v` never dies out. -/
def Separate (x : Edge d → Bool) : List (Fin d) → Prop
  | [] => False
  | i :: u => x (u, i) = false ∧ ∀ t, Alive x t (i :: u)

/-- The edges on which `A_v` depends. -/
def support (v : List (Fin d)) : Set (Edge d) := {e | v <:+ e.2 :: e.1}

lemma support_disjoint {v w : List (Fin d)} (h : v ≠ w) (l : v.length = w.length) :
    Disjoint (support v) (support w) :=
  Set.disjoint_left.mpr fun _ a b =>
    h ((List.suffix_of_suffix_length_le a b l.le).eq_of_length l)

lemma dependsOn_separate (v : List (Fin d)) :
    DependsOn (· ∈ {x : Edge d → Bool | Separate x v}) (support v) := by
  intro x y h
  cases v with
  | nil => rfl
  | cons i u =>
    simp only [mem_ofPred_eq, Separate, h (u, i) (List.suffix_refl _), eq_iff_iff]
    refine and_congr_right fun _ => forall_congr' fun t => ?_
    exact (dependsOn_alive t (i :: u) fun e he => h e (below_subset_branch u i he)).to_iff

lemma measurableSet_closed (e : Edge d) : MeasurableSet {x : Edge d → Bool | x e = false} :=
  (by fun_prop : Measurable fun x : Edge d → Bool => x e) (measurableSet_singleton false)

lemma measurableSet_separate (v : List (Fin d)) :
    MeasurableSet {x : Edge d → Bool | Separate x v} := by
  cases v with
  | nil => exact MeasurableSet.empty
  | cons i u => exact (measurableSet_closed _).inter (measurableSet_survives _)

/-- `P(A_v) = (1 - p) θ`. -/
lemma prob_separate (i : Fin d) (u : List (Fin d)) :
    (law (Edge d) p).real {x | Separate x (i :: u)} = (1 - p) * θ (tree d) [] p := by
  have dep : DependsOn (· ∈ {x : Edge d → Bool | x (u, i) = false}) {(u, i)} := fun x y h => by
    simp only [mem_ofPred_eq, h (u, i) rfl]
  have dep' : DependsOn (· ∈ {x : Edge d → Bool | ∀ t, Alive x t (i :: u)}) (below (i :: u)) :=
    fun x y h => by
      simp only [mem_ofPred_eq, eq_iff_iff]
      exact forall_congr' fun t => (dependsOn_alive t (i :: u) h).to_iff
  have dis : Disjoint {(u, i)} (below (i :: u)) := by
    rw [Set.disjoint_singleton_left]
    intro h
    have := h.length_le
    simp at this
  have e : {x : Edge d → Bool | Separate x (i :: u)} =
      {x | x (u, i) = false} ∩ {x | ∀ t, Alive x t (i :: u)} := rfl
  rw [e, measureReal_def, law_inter (measurableSet_closed _) (measurableSet_survives _) dep dep' dis,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have := law_closed (p := p) ({(u, i)} : Finset (Edge d))
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
  rw [measureReal_def, this, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), θ_root,
    tendsto_nhds_unique (living_tendsto (i :: u)) (living_tendsto [])]

/-! ### Many of the events occur -/

variable (d) in
/-- The vertices of generation `k`. -/
def level (k : ℕ) : Finset (List (Fin d)) := (List.finite_length_eq (Fin d) k).toFinset

lemma mem_level {k : ℕ} {v : List (Fin d)} : v ∈ level d k ↔ v.length = k := by simp [level]

lemma card_level (k : ℕ) : (level d k).card = d ^ k := by
  let _ : Fintype {v : List (Fin d) // v.length = k} :=
    inferInstanceAs (Fintype (List.Vector (Fin d) k))
  rw [← Fintype.card_of_subtype (p := fun v : List (Fin d) => v.length = k) (level d k)
    fun _ => mem_level]
  exact (card_vector k).trans (by simp)

/-- The number of the events `A_v` in generation `k` that occur. -/
def number (k : ℕ) (x : Edge d → Bool) : ℕ := ((level d k).filter (Separate x)).card

/-- None of the `d ^ i` vertices of generation `i + |u|` above `u` is separate, with the probability
`(1 - a) ^ (d ^ i)`. -/
lemma prob_none (hi : 0 < i) (u : List (Fin d)) :
    (law (Edge d) p).real (⋂ w ∈ level d i, {x | Separate x (w ++ u)}ᶜ) =
      (1 - (1 - p) * θ (tree d) [] p) ^ d ^ i := by
  rw [measureReal_def, law_biInter _ (fun w _ => (measurableSet_separate _).compl)
    (S := fun w => support (w ++ u)) (fun w _ x y h => by
      simp only [mem_compl_iff, dependsOn_separate (w ++ u) h])
    (fun v hv w hw h => support_disjoint (fun e => h (List.append_cancel_right e))
      (by simp [mem_level.mp hv, mem_level.mp hw])), ENNReal.toReal_prod, ← card_level,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_separate _)]
  cases w with
  | nil => rw [mem_level] at hw; simp at hw; omega
  | cons j w => rw [List.cons_append, prob_separate]

/-- For each `m` the probability that at least `m` of the events `A_v` in generation `k` occur tends
to `1`: above each of the `d ^ m ≥ m` vertices of generation `m` one of them occurs. -/
lemma number_tendsto (hd : 2 ≤ d) (h1 : p < 1) (hθ : 0 < θ (tree d) [] p) (m : ℕ) :
    Tendsto (fun k => (law (Edge d) p).real {x | m ≤ number k x}) atTop (𝓝 1) := by
  set a := (1 - p : ℝ) * θ (tree d) [] p
  have q : (0 : ℝ) < 1 - p := sub_pos.mpr h1
  have a0 : 0 < a := mul_pos q hθ
  have a1 : a ≤ 1 := (mul_le_mul (by linarith [p.2.1] : (1 - p : ℝ) ≤ 1) measureReal_le_one
    hθ.le zero_le_one).trans_eq (mul_one 1)
  have low : ∀ i, 0 < i → 1 - (d : ℝ) ^ m * (1 - a) ^ d ^ i ≤
      (law (Edge d) p).real {x | m ≤ number (i + m) x} := by
    intro i hi
    let N : Set (Edge d → Bool) :=
      ⋃ u ∈ level d m, ⋂ w ∈ level d i, {x | Separate x (w ++ u)}ᶜ
    have mN : MeasurableSet N := Finset.measurableSet_biUnion _ fun u _ =>
      Finset.measurableSet_biInter _ fun w _ => (measurableSet_separate _).compl
    have le : (law (Edge d) p).real N ≤ (d : ℝ) ^ m * (1 - a) ^ d ^ i := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      simp only [prob_none hi, Finset.sum_const, card_level, nsmul_eq_mul, Nat.cast_pow]
      exact le_rfl
    have sub : Nᶜ ⊆ {x | m ≤ number (i + m) x} := by
      intro x hx
      have h : ∀ u ∈ level d m, ∃ w ∈ level d i, Separate x (w ++ u) := by
        simpa [N] using hx
      choose! w hw s using h
      have c : (level d m).card ≤ number (i + m) x := by
        refine Finset.card_le_card_of_injOn (fun u => w u ++ u) (fun u hu => ?_) fun u hu v hv e => ?_
        · exact Finset.mem_filter.mpr ⟨mem_level.mpr (by
            rw [List.length_append, mem_level.mp (hw u hu), mem_level.mp hu]), s u hu⟩
        · exact (List.append_inj' e ((mem_level.mp hu).trans (mem_level.mp hv).symm)).2
      rw [card_level] at c
      exact ((Nat.lt_pow_self (by omega)).le).trans c
    have := measureReal_mono (μ := law (Edge d) p) sub
    rw [probReal_compl_eq_one_sub mN] at this
    linarith
  have lim : Tendsto (fun i => 1 - (d : ℝ) ^ m * (1 - a) ^ d ^ i) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith : 1 - a < 1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < d))
    simpa using (this.const_mul ((d : ℝ) ^ m)).const_sub 1
  refine (tendsto_add_atTop_iff_nat m).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le' lim
    tendsto_const_nhds ?_ (.of_forall fun _ => measureReal_le_one))
  filter_upwards [eventually_gt_atTop 0] with i hi using low i hi

/-- Almost surely each number `m` is reached in some generation. -/
lemma ae_number (hd : 2 ≤ d) (h1 : p < 1) (hθ : 0 < θ (tree d) [] p) :
    ∀ᵐ x ∂law (Edge d) p, ∀ m, ∃ k, m ≤ number k x := by
  refine ae_all_iff.mpr fun m => ?_
  have m1 : ∀ k, MeasurableSet {x : Edge d → Bool | m ≤ number k x} := fun k => by
    have : Measurable (number (d := d) k) := by
      have e : number (d := d) k = fun x => ∑ v ∈ level d k, if Separate x v then 1 else 0 := by
        funext x; rw [number, Finset.card_filter]
      rw [e]
      exact Finset.measurable_sum _ fun v _ =>
        Measurable.ite (measurableSet_separate v) measurable_const measurable_const
    exact this measurableSet_Ici
  have h := (number_tendsto hd h1 hθ m).const_sub 1
  rw [sub_self] at h
  have z : (law (Edge d) p).real {x | ¬ ∃ k, m ≤ number k x} = 0 := by
    refine le_antisymm (ge_of_tendsto' h fun k => ?_) measureReal_nonneg
    rw [← probReal_compl_eq_one_sub (m1 k)]
    exact measureReal_mono fun x hx => fun a => hx ⟨k, a⟩
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z

/-! ### Different branches have different clusters -/

/-- If the edge above `v` is closed, the cluster of `v` lies in the tree of its descendants. -/
lemma cluster_above {ω : (tree d).edgeSet → Bool} {v w : List (Fin d)}
    (s : Separate (names ω) v) (h : w ∈ cluster ω v) : v <:+ w := by
  replace h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
  induction h with
  | refl => exact List.suffix_refl _
  | @tail x y _ hxy ih =>
    rcases adj_iff hxy with ⟨j, rfl, -⟩ | ⟨j, rfl, o⟩
    · exact ih.trans (List.suffix_cons _ _)
    · rcases List.suffix_cons_iff.mp ih with rfl | h
      · exact absurd (s.1.symm.trans o) Bool.false_ne_true
      · exact h

lemma infinite_of_number {ω : (tree d).edgeSet → Bool} (h : ∀ m, ∃ k, m ≤ number k (names ω)) :
    (infiniteClusters ω).Infinite := by
  intro fin
  obtain ⟨k, hk⟩ := h (fin.toFinset.card + 1)
  refine absurd hk (not_le.mpr (Nat.lt_succ_of_le ?_))
  refine Finset.card_le_card_of_injOn (cluster ω) (fun v hv => ?_) fun v hv w hw e => ?_
  · have s := (Finset.mem_filter.mp hv).2
    refine fin.mem_toFinset.mpr ⟨infinite_of_alive ?_, v, rfl⟩
    cases v with
    | nil => exact s.elim
    | cons i u => exact s.2
  · have hv := Finset.mem_filter.mp hv
    have hw := Finset.mem_filter.mp hw
    have : w ∈ cluster ω v := (show cluster ω v = cluster ω w from e) ▸ mem_cluster_self ω w
    exact (cluster_above hv.2 this).eq_of_length
      ((mem_level.mp hv.1).trans (mem_level.mp hw.1).symm)

/-- For `1/d < p < 1` there are almost surely infinitely many infinite clusters. -/
theorem infinitely_many (hd : 2 ≤ d) (h0 : 1 / (d : ℝ) < p) (h1 : p < 1) :
    ∀ᵐ ω ∂law (tree d).edgeSet p, (infiniteClusters ω).Infinite := by
  have dpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp : 0 < p := show (0 : ℝ) < p from (by positivity : (0 : ℝ) < 1 / d).trans h0
  have hθ := (root_iff hp h1).mpr ((div_lt_iff₀' dpos).mp h0)
  have h := ae_number hd h1 hθ
  rw [← map_names] at h
  have m : Measurable (names (d := d)) := by unfold names; fun_prop
  filter_upwards [ae_of_ae_map m.aemeasurable h] with ω a using infinite_of_number a

lemma neighbours_finite (v : List (Fin d)) : ((tree d).neighborSet v).Finite := by
  refine ((Set.finite_range fun i => i :: v).union (Set.finite_singleton v.tail)).subset ?_
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .inl ⟨i, rfl⟩
  · exact .inr rfl

/-- prob.percolation.false-many.witness. The tree in which each vertex has `d ≥ 2` children refutes
the claim for each `p` between `1/d` and `1`. -/
theorem witness : (∀ d : ℕ, 2 ≤ d → (Infinite (List (Fin d))) ∧ (tree d).Connected ∧
      (∀ v, ((tree d).neighborSet v).Finite) ∧ ∀ p : I, 1 / (d : ℝ) < p → p < 1 →
        ∀ᵐ ω ∂law (tree d).edgeSet p, (infiniteClusters ω).Infinite) ∧ ¬ Claim := by
  have h : ∀ d : ℕ, 2 ≤ d → (Infinite (List (Fin d))) := fun d hd => by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  refine ⟨fun d hd => ⟨h d hd, connected d, neighbours_finite, fun p => infinitely_many hd⟩,
    fun c => ?_⟩
  let p : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have a := c _ (h 2 le_rfl) (tree 2) (connected 2) neighbours_finite p
  have b := infinitely_many (d := 2) (p := p) le_rfl (by norm_num [p])
    (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨ω, a, b⟩ := (a.and b).exists
  exact b a.finite

end Arche.Lessons.Percolation.FalseMany
