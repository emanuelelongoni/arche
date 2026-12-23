import Mathlib
import Arche.Lessons.Percolation.Shared

/-! The tree with a root in which each vertex has `d` children, and the family tree of a random
population: its generations, their probabilities, and the cluster of the root. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Population
open Arche.Lessons.Percolation.Shared

/-- The infinite tree: the root is the empty list, and the children of `v` are the lists `i :: v`
with `i < d`. -/
def tree (d : ℕ) : SimpleGraph (List (Fin d)) where
  Adj u v := (∃ i, v = i :: u) ∨ ∃ i, u = i :: v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨i, h⟩ | ⟨i, h⟩ <;> simpa using congrArg List.length h⟩

variable {d : ℕ} {p : I}

/-- The edges, named by the parent `v` and the number `i` of the child. -/
abbrev Edge (d : ℕ) := List (Fin d) × Fin d

/-- The edge from `v` to its child `i :: v`. -/
def up (e : Edge d) : (tree d).edgeSet := ⟨s(e.1, e.2 :: e.1), .inl ⟨e.2, rfl⟩⟩

lemma up_injective : Function.Injective (up (d := d)) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2; subst h1; simpa using h2
  · have a := congrArg List.length h1
    have b := congrArg List.length h2
    simp at a b; omega

lemma up_surjective : Function.Surjective (up (d := d)) := by
  rintro ⟨e, he⟩
  induction e with
  | _ u v =>
    have he' : (tree d).Adj u v := he
    obtain ⟨i, h⟩ | ⟨i, h⟩ := he'
    · subst h; exact ⟨(u, i), rfl⟩
    · subst h; exact ⟨(v, i), Subtype.ext Sym2.eq_swap⟩

lemma connected (d : ℕ) : (tree d).Connected := by
  have r : ∀ v, (tree d).Reachable [] v := fun v => by
    induction v with
    | nil => exact .refl _
    | cons i v ih =>
      have a : (tree d).Adj v (i :: v) := .inl ⟨i, rfl⟩
      exact ih.trans a.reachable
  exact { preconnected := fun u v => (r u).symm.trans (r v), nonempty := ⟨[]⟩ }

/-! ### The population -/

/-- The descendants of `v` have somebody in generation `t`: a child is a descendant if the edge to it
is open. -/
def Alive (x : Edge d → Bool) : ℕ → List (Fin d) → Prop
  | 0, _ => True
  | t + 1, v => ∃ i, x (v, i) = true ∧ Alive x t (i :: v)

/-- The edges below `v`. -/
def below (v : List (Fin d)) : Set (Edge d) := {e | v <:+ e.1}

/-- The edges below `i :: v`, with the edge from `v` to `i :: v`. -/
def branch (v : List (Fin d)) (i : Fin d) : Set (Edge d) := {e | i :: v <:+ e.2 :: e.1}

lemma below_subset_branch (v : List (Fin d)) (i : Fin d) : below (i :: v) ⊆ branch v i :=
  fun _ h => List.IsSuffix.trans h (List.suffix_cons _ _)

lemma branch_subset_below (v : List (Fin d)) (i : Fin d) : branch v i ⊆ below v := by
  intro e h
  rcases List.suffix_cons_iff.mp h with h | h
  · rw [below, mem_ofPred_eq, (List.cons.inj h).2]
  · exact (List.suffix_cons i v).trans h

lemma branch_disjoint (v : List (Fin d)) {i j : Fin d} (h : i ≠ j) :
    Disjoint (branch v i) (branch v j) := by
  refine Set.disjoint_left.mpr fun e a b => h ?_
  have := List.suffix_of_suffix_length_le a b (by simp)
  exact (List.cons.inj (this.eq_of_length (by simp))).1

lemma dependsOn_alive (t : ℕ) : ∀ v : List (Fin d),
    DependsOn (· ∈ {x : Edge d → Bool | Alive x t v}) (below v) := by
  induction t with
  | zero => intro v x y _; rfl
  | succ t ih =>
    intro v x y h
    simp only [mem_ofPred_eq, Alive, eq_iff_iff]
    refine exists_congr fun i => ?_
    rw [h (v, i) (List.suffix_refl v)]
    exact and_congr_right fun _ => (ih (i :: v) fun e he =>
      h e (branch_subset_below v i (below_subset_branch v i he))).to_iff

lemma measurableSet_open (e : Edge d) : MeasurableSet {x : Edge d → Bool | x e = true} :=
  (by fun_prop : Measurable fun x : Edge d → Bool => x e) (measurableSet_singleton true)

lemma measurableSet_alive (t : ℕ) : ∀ v : List (Fin d),
    MeasurableSet {x : Edge d → Bool | Alive x t v} := by
  induction t with
  | zero => intro v; exact MeasurableSet.univ
  | succ t ih =>
    intro v
    have : {x : Edge d → Bool | Alive x (t + 1) v} =
        ⋃ i, {x | x (v, i) = true} ∩ {x | Alive x t (i :: v)} := by ext x; simp [Alive]
    rw [this]
    exact .iUnion fun i => (measurableSet_open _).inter (ih _)

/-- The probability that somebody is in generation `t`. -/
def living (d : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => 1 - (1 - p * living d p t) ^ d

/-- The families of the children are independent of each other and of the edges to the children. -/
lemma prob_alive (t : ℕ) : ∀ v : List (Fin d),
    (law (Edge d) p).real {x | Alive x t v} = living d p t := by
  induction t with
  | zero => intro v; exact probReal_univ
  | succ t ih =>
    intro v
    let A : Fin d → Set (Edge d → Bool) :=
      fun i => {x | x (v, i) = true} ∩ {x | Alive x t (i :: v)}
    have mA : ∀ i, MeasurableSet (A i) := fun i => (measurableSet_open _).inter
      (measurableSet_alive _ _)
    have pA : ∀ i, (law (Edge d) p).real (A i) = p * living d p t := fun i => by
      have dep : DependsOn (· ∈ {x : Edge d → Bool | x (v, i) = true}) {(v, i)} := fun x y h => by
        simp only [mem_ofPred_eq, h (v, i) rfl]
      have dis : Disjoint {(v, i)} (below (i :: v)) := by
        rw [Set.disjoint_singleton_left]
        intro h
        have := h.length_le
        simp at this
      rw [measureReal_def, law_inter (measurableSet_open _) (measurableSet_alive _ _) dep
        (dependsOn_alive _ _) dis, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih]
      have := law_open (p := p) ({(v, i)} : Finset (Edge d))
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
      rw [measureReal_def, this, ENNReal.toReal_ofReal p.2.1]
    have dA : ∀ i, DependsOn (· ∈ (A i)ᶜ) (branch v i) := fun i x y h => by
      simp only [A, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, h (v, i) (List.suffix_refl _)]
      rw [show Alive x t (i :: v) = Alive y t (i :: v) from
        dependsOn_alive t (i :: v) fun e he => h e (below_subset_branch v i he)]
    have eq : {x | Alive x (t + 1) v} = (⋂ i ∈ (Finset.univ : Finset (Fin d)), (A i)ᶜ)ᶜ := by
      ext x; simp [Alive, A]
    rw [eq, probReal_compl_eq_one_sub (Finset.measurableSet_biInter _ fun i _ => (mA i).compl),
      measureReal_def, law_biInter _ (fun i _ => (mA i).compl) (fun i _ => dA i)
        fun i _ j _ h => branch_disjoint v h, ENNReal.toReal_prod]
    have : ∀ i, ((law (Edge d) p) (A i)ᶜ).toReal = 1 - p * living d p t := fun i => by
      rw [← measureReal_def, probReal_compl_eq_one_sub (mA i), pA]
    simp [this, living]

lemma alive_succ (x : Edge d → Bool) (t : ℕ) : ∀ v, Alive x (t + 1) v → Alive x t v := by
  induction t with
  | zero => intro v _; trivial
  | succ t ih => rintro v ⟨i, a, h⟩; exact ⟨i, a, ih _ h⟩

/-- The probability that the family of `v` never dies out is the limit of the probabilities that
somebody is in generation `t`, for each `v`. -/
lemma living_tendsto (v : List (Fin d)) : Tendsto (living d p) atTop
    (𝓝 ((law (Edge d) p).real {x | ∀ t, Alive x t v})) := by
  have anti : Antitone fun t => {x : Edge d → Bool | Alive x t v} :=
    antitone_nat_of_succ_le fun t x h => alive_succ x t v h
  have h := tendsto_measure_iInter_atTop (μ := law (Edge d) p)
    (fun t => (measurableSet_alive t v).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have e : (⋂ t, {x : Edge d → Bool | Alive x t v}) = {x | ∀ t, Alive x t v} := by ext; simp
  rw [e] at h
  refine h.congr fun t => ?_
  exact prob_alive t v

/-! ### The cluster of the root -/

/-- The edges that are open in `ω`. -/
def names (ω : (tree d).edgeSet → Bool) : Edge d → Bool := fun e => ω (up e)

lemma map_names : (law (tree d).edgeSet p).map names = law (Edge d) p := map_reindex up_injective

lemma adj_child {ω : (tree d).edgeSet → Bool} {v : List (Fin d)} {i : Fin d}
    (h : names ω (v, i) = true) : (openGraph ω).Adj v (i :: v) := ⟨.inl ⟨i, rfl⟩, h⟩

lemma adj_iff {ω : (tree d).edgeSet → Bool} {u v : List (Fin d)} (h : (openGraph ω).Adj u v) :
    (∃ i, v = i :: u ∧ names ω (u, i) = true) ∨ ∃ i, u = i :: v ∧ names ω (v, i) = true := by
  obtain ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, o⟩ := h
  · exact .inl ⟨i, rfl, o⟩
  · refine .inr ⟨i, rfl, ?_⟩
    rw [← o]; exact congrArg ω (Subtype.ext Sym2.eq_swap)

lemma alive_reaches {ω : (tree d).edgeSet → Bool} (t : ℕ) : ∀ v, Alive (names ω) t v →
    ∃ w ∈ cluster ω v, w.length = v.length + t := by
  induction t with
  | zero => exact fun v _ => ⟨v, mem_cluster_self _ _, rfl⟩
  | succ t ih =>
    rintro v ⟨i, a, h⟩
    obtain ⟨w, hw, l⟩ := ih _ h
    exact ⟨w, (adj_child a).reachable.trans hw, by simp only [List.length_cons] at l; omega⟩

/-- A family that never dies out gives an infinite cluster. -/
lemma infinite_of_alive {ω : (tree d).edgeSet → Bool} {v : List (Fin d)}
    (h : ∀ t, Alive (names ω) t v) : (cluster ω v).Infinite := by
  intro fin
  obtain ⟨m, hm⟩ := (fin.image List.length).bddAbove
  obtain ⟨w, hw, l⟩ := alive_reaches (m + 1) v (h _)
  have := hm ⟨w, hw, rfl⟩
  omega

/-- All edges between `w` and the root are open if `w` is in the cluster of the root. -/
lemma open_above {ω : (tree d).edgeSet → Bool} {w : List (Fin d)} (h : w ∈ cluster ω []) :
    ∀ u i, i :: u <:+ w → names ω (u, i) = true := by
  replace h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
  induction h with
  | refl => intro u i h; simp at h
  | @tail x y _ hxy ih =>
    intro u i h
    rcases adj_iff hxy with ⟨j, rfl, o⟩ | ⟨j, rfl, -⟩
    · rcases List.suffix_cons_iff.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact o
      · exact ih u i h
    · exact ih u i (h.trans (List.suffix_cons _ _))

lemma alive_of_open {x : Edge d → Bool} {w : List (Fin d)}
    (h : ∀ u i, i :: u <:+ w → x (u, i) = true) (t : ℕ) :
    ∀ u v : List (Fin d), w = u ++ v → t ≤ u.length → Alive x t v := by
  induction t with
  | zero => intros; trivial
  | succ t ih =>
    intro u v e l
    obtain ⟨u', i, rfl⟩ : ∃ u' i, u = u' ++ [i] :=
      ⟨_, _, (List.dropLast_append_getLast (l := u) (by rintro rfl; simp at l)).symm⟩
    have e' : w = u' ++ (i :: v) := by simpa using e
    exact ⟨i, h v i ⟨u', e'.symm⟩, ih u' _ e' (by simpa using l)⟩

/-- As the vertices have finitely many children, an infinite cluster of the root has members in each
generation. -/
lemma infinite_iff (ω : (tree d).edgeSet → Bool) :
    (cluster ω []).Infinite ↔ ∀ t, Alive (names ω) t [] := by
  refine ⟨fun h t => ?_, infinite_of_alive⟩
  obtain ⟨w, hw, l⟩ := h.exists_notMem_finset (List.finite_length_lt (Fin d) t).toFinset
  exact alive_of_open (open_above hw) t w [] (by simp) (by simpa using l)

lemma measurableSet_survives (v : List (Fin d)) :
    MeasurableSet {x : Edge d → Bool | ∀ t, Alive x t v} := by
  simp only [ofPred_forall]; exact .iInter fun t => measurableSet_alive t v

lemma θ_root : θ (tree d) [] p = (law (Edge d) p).real {x | ∀ t, Alive x t []} := by
  have m : Measurable (names (d := d)) := by unfold names; fun_prop
  rw [θ, ← map_names, measureReal_def, measureReal_def,
    Measure.map_apply m (measurableSet_survives _)]
  congr 2
  ext ω
  exact infinite_iff ω

end Arche.Lessons.Percolation.Population
