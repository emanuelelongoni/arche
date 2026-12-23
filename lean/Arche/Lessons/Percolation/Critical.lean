import Mathlib
import Arche.Lessons.LimitTheorems.ZeroOne
import Arche.Lessons.Percolation.Shared

/-! Percolation on a graph with countably many vertices: `θ` is monotone, it is positive at all
vertices or at none, and the existence of an infinite cluster has the probability `0` or `1`. -/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval Set
open scoped ENNReal Classical
namespace Arche.Lessons.Percolation.Critical
open Arche.Lessons.Percolation.Shared

variable {V : Type*} {G : SimpleGraph V} {p : I}

/-! ### Step 1: one random number for each edge -/

/-- Independent random numbers, uniformly distributed in `[0,1]`. -/
def numbers (E : Type*) : Measure (E → I) := Measure.infinitePi fun _ => volume

/-- The edge `e` is open for `p` if its number is at most `p`. -/
def openAt {E : Type*} (p : I) (u : E → I) : E → Bool := fun e => decide (u e ≤ p)

lemma measurable_decide : Measurable fun x : I => decide (x ≤ p) :=
  measurable_to_bool (by
    have : (fun x : I => decide (x ≤ p)) ⁻¹' {true} = Iic p := by ext x; simp
    rw [this]; exact measurableSet_Iic)

lemma map_openAt (E : Type*) (p : I) : (numbers E).map (openAt p) = law E p := by
  unfold numbers law
  have h := Measure.infinitePi_map_pi (fun _ : E => (volume : Measure I))
    fun _ => measurable_decide (p := p)
  refine h.trans (congrArg _ (funext fun _ => ?_))
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply measurable_decide (measurableSet_singleton _)]
  cases b with
  | true =>
    have : (fun x : I => decide (x ≤ p)) ⁻¹' {true} = Iic p := by ext x; simp
    rw [this, coin_true, unitInterval.volume_Iic]
  | false =>
    have : (fun x : I => decide (x ≤ p)) ⁻¹' {false} = Ioi p := by ext x; simp
    rw [this, coin_false, unitInterval.volume_Ioi]

lemma openAt_mono {E : Type*} (u : E → I) {p q : I} (h : p ≤ q) : openAt p u ≤ openAt q u := by
  intro e
  simp only [openAt, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun a => a.trans h

lemma law_le_law {E : Type*} {A : Set (E → Bool)} (mA : MeasurableSet A) (hA : IsUpperSet A)
    {p q : I} (h : p ≤ q) : law E p A ≤ law E q A := by
  have m : ∀ p : I, Measurable (openAt (E := E) p) := fun p =>
    .of_eval fun e => measurable_decide.comp (measurable_pi_apply e)
  rw [← map_openAt E p, ← map_openAt E q, Measure.map_apply (m p) mA, Measure.map_apply (m q) mA]
  exact measure_mono fun u a => hA (openAt_mono u h) a

/-- Step 1. -/
theorem θ_mono [Countable V] (v : V) : Monotone (θ G v) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _)
    (law_le_law (measurableSet_infinite v) (isUpperSet_infinite v) h)

/-! ### Step 2: all vertices -/

lemma reachable_of_open {v w : V} (P : G.Walk v w) {ω : G.edgeSet → Bool}
    (h : ∀ e : G.edgeSet, e.1 ∈ P.edges → ω e = true) : (openGraph ω).Reachable v w := by
  induction P with
  | nil => exact .refl _
  | cons a P ih =>
    have o : (openGraph ω).Adj _ _ := ⟨a, h ⟨_, a⟩ (by simp)⟩
    exact o.reachable.trans (ih fun e he => h e (by simp [he]))

/-- The edges of a walk. -/
def edgesOf {v w : V} (P : G.Walk v w) : Finset G.edgeSet :=
  P.edges.toFinset.subtype (· ∈ G.edgeSet)

lemma mem_edgesOf {v w : V} {P : G.Walk v w} {e : G.edgeSet} : e ∈ edgesOf P ↔ e.1 ∈ P.edges := by
  simp [edgesOf]

/-- Step 2: `θ_w(p) ≥ p ^ k θ_v(p)`, where `k` is the number of the edges of a walk `P`. -/
lemma θ_ge [Countable V] {v w : V} (P : G.Walk v w) :
    (p : ℝ) ^ (edgesOf P).card * θ G v p ≤ θ G w p := by
  let S : Set G.edgeSet := edgesOf P
  let A : Set (G.edgeSet → Bool) :=
    {ω | (cluster (mix S (fun _ => true) ω) v).Infinite}
  let B : Set (G.edgeSet → Bool) := {ω | ∀ e ∈ edgesOf P, ω e = true}
  have mA : MeasurableSet A := by
    have : Measurable fun ω => mix S (fun _ => true) ω :=
      (measurable_mix S).comp (measurable_const.prodMk measurable_id)
    exact this (measurableSet_infinite v)
  have mB : MeasurableSet B := by
    have : B = Set.pi (edgesOf P : Set G.edgeSet) fun _ => {true} := rfl
    rw [this]; exact .pi (Finset.countable_toSet _) fun _ _ => .of_discrete
  have hA : DependsOn (· ∈ A) Sᶜ := by
    intro x y h
    have : mix S (fun _ => true) x = mix S (fun _ => true) y := by
      funext e
      by_cases a : e ∈ S
      · rw [mix_of_mem a, mix_of_mem a]
      · rw [mix_of_notMem a, mix_of_notMem a, h e a]
    simp only [A, mem_ofPred_eq, this]
  have hB : DependsOn (· ∈ B) S := by
    intro x y h
    simp only [B, mem_ofPred_eq, eq_iff_iff]
    exact forall₂_congr fun e he => by rw [h e he]
  have i := law_inter (p := p) mB mA hB hA disjoint_compl_right
  rw [law_open] at i
  have le : law G.edgeSet p {ω | (cluster ω v).Infinite} ≤ law G.edgeSet p A := by
    refine measure_mono fun ω a => Set.Infinite.mono (cluster_mono (fun e => ?_) v) a
    by_cases h : e ∈ S
    · rw [mix_of_mem h]; exact Bool.le_true _
    · rw [mix_of_notMem h]
  have sub : B ∩ A ⊆ {ω | (cluster ω w).Infinite} := by
    rintro ω ⟨b, a⟩
    have : mix S (fun _ => true) ω = ω := by
      funext e
      by_cases h : e ∈ S
      · rw [mix_of_mem h, b e h]
      · rw [mix_of_notMem h]
    change (cluster (mix S (fun _ => true) ω) v).Infinite at a
    rw [this, cluster_eq (reachable_of_open P fun e he => b e (mem_edgesOf.mpr he))] at a
    exact a
  have key := (mul_le_mul_right le (ENNReal.ofReal p ^ (edgesOf P).card)).trans
    (i.symm.trans_le (measure_mono sub))
  have := ENNReal.toReal_mono (measure_ne_top _ _) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal p.2.1] at this

theorem θ_pos [Countable V] (hG : G.Connected) (hp : 0 < p) {v : V} (h : 0 < θ G v p) (w : V) :
    0 < θ G w p := by
  obtain ⟨P⟩ := hG.preconnected v w
  exact (mul_pos (pow_pos (show (0 : ℝ) < p from hp) _) h).trans_le (θ_ge P)

/-! ### Step 3: finitely many edges do not matter -/

/-- If one edge `ab` is closed, an infinite cluster falls into parts, one of which is infinite. -/
lemma percolates_close (ω : G.edgeSet → Bool) (e : G.edgeSet) (h : Percolates ω) :
    Percolates (Function.update ω e false) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨⟨a, b⟩, he⟩ := e
  set ω' := Function.update ω ⟨s(a, b), he⟩ false
  have sub : cluster ω v ⊆ cluster ω' v ∪ (cluster ω' a ∪ cluster ω' b) := by
    intro x hx
    replace hx := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hx
    induction hx with
    | refl => exact .inl (mem_cluster_self _ _)
    | @tail x y _ hxy ih =>
      obtain ⟨g, o⟩ := hxy
      by_cases c : s(x, y) = s(a, b)
      · rcases Sym2.eq_iff.mp c with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .inr (.inr (mem_cluster_self _ _))
        · exact .inr (.inl (mem_cluster_self _ _))
      · have adj : (openGraph ω').Adj x y := by
          refine ⟨g, ?_⟩
          rw [← o]
          exact Function.update_of_ne (fun h => c (congrArg Subtype.val h)) _ _
        exact ih.imp (fun r => r.trans adj.reachable) fun r =>
          r.imp (fun r => r.trans adj.reachable) fun r => r.trans adj.reachable
  rcases Set.infinite_union.mp (hv.mono sub) with h | h
  · exact ⟨v, h⟩
  · rcases Set.infinite_union.mp h with h | h
    exacts [⟨a, h⟩, ⟨b, h⟩]

lemma percolates_mono {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') : Percolates ω → Percolates ω' :=
  fun ⟨v, a⟩ => ⟨v, Set.Infinite.mono (cluster_mono h v) a⟩

/-- If two configurations differ at finitely many edges only, both or none have an infinite
cluster. -/
lemma percolates_of_finite {ω ω' : G.edgeSet → Bool} (s : Finset G.edgeSet)
    (h : ∀ e ∉ s, ω e = ω' e) (a : Percolates ω) : Percolates ω' := by
  have c : ∀ s : Finset G.edgeSet, Percolates (mix (s : Set G.edgeSet) (fun _ => false) ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert a using 1
      funext e; exact mix_of_notMem (by simp)
    | insert e s _ ih =>
      refine percolates_mono (fun f => ?_) (percolates_close _ e ih)
      by_cases hf : f = e
      · subst hf; rw [Function.update_self]; exact Bool.false_le _
      · rw [Function.update_of_ne hf]
        by_cases hs : f ∈ (s : Set G.edgeSet)
        · rw [mix_of_mem hs]; exact Bool.false_le _
        · rw [mix_of_notMem hs, mix_of_notMem (by simpa [hf] using hs)]
  refine percolates_mono (fun e => ?_) (c s)
  by_cases hs : e ∈ (s : Set G.edgeSet)
  · rw [mix_of_mem hs]; exact Bool.false_le _
  · rw [mix_of_notMem hs, h e hs]

/-- Step 3: the existence of an infinite cluster is a tail event, so its probability is `0` or
`1`. The edges are numbered, and the coordinates of `ℕ → Bool` are the independent variables. -/
theorem zero_or_one [Countable V] (p : I) :
    law G.edgeSet p {ω | Percolates ω} = 0 ∨ law G.edgeSet p {ω | Percolates ω} = 1 := by
  obtain ⟨j, hj⟩ := exists_injective_nat G.edgeSet
  let A : Set (ℕ → Bool) := {ω | Percolates fun e : G.edgeSet => ω (j e)}
  have mr : Measurable fun (ω : ℕ → Bool) (e : G.edgeSet) => ω (j e) := by fun_prop
  have mA : MeasurableSet A := mr measurableSet_percolates
  have eq : law G.edgeSet p {ω | Percolates ω} = law ℕ p A := by
    rw [← map_reindex hj, Measure.map_apply mr measurableSet_percolates]; rfl
  rw [eq]
  let m : ℕ → MeasurableSpace (ℕ → Bool) := fun i => .comap (fun ω => ω i) inferInstance
  have ind : iIndep m (law ℕ p) := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => coin p) (X := fun _ x => x)
      fun _ => measurable_id
    exact this
  refine LimitTheorems.ZeroOne.tailEvent (fun i => (measurable_pi_apply i).comap_le) ind fun n => ?_
  let T : (ℕ → Bool) → ℕ → Bool := fun ω i => if i < n then false else ω i
  have mT : @Measurable _ _ (⨆ i ∈ Ici n, m i) _ T := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
    by_cases h : i < n
    · simp only [T, h, ite_true]; exact @measurable_const _ _ _ (_) _
    · simp only [T, h, ite_false]
      exact Measurable.mono (comap_measurable fun ω : ℕ → Bool => ω i)
        (le_iSup₂ (f := fun i (_ : i ∈ Ici n) => m i) i (not_lt.mp h)) le_rfl
  have : A = T ⁻¹' A := by
    ext ω
    have fin : {e : G.edgeSet | j e < n}.Finite := (Set.finite_lt_nat n).preimage hj.injOn
    have d : ∀ e ∉ fin.toFinset, ω (j e) = T ω (j e) := fun e he => by
      have : ¬ j e < n := fun h => he (by simpa using h)
      simp [T, this]
    exact ⟨percolates_of_finite _ d, percolates_of_finite _ fun e he => (d e he).symm⟩
  rw [this]
  exact mT mA

/-- The probability of an infinite cluster is at least `θ_v(p)`, and it is `0` if all `θ_v(p)`
are `0`. -/
theorem percolates_iff [Countable V] (p : I) :
    ((∃ v, 0 < θ G v p) → ∀ᵐ ω ∂law G.edgeSet p, Percolates ω) ∧
    ((∀ v, θ G v p = 0) → ∀ᵐ ω ∂law G.edgeSet p, ¬ Percolates ω) := by
  constructor
  · rintro ⟨v, hv⟩
    have pos : law G.edgeSet p {ω | Percolates ω} ≠ 0 := fun h => by
      have : law G.edgeSet p {ω | (cluster ω v).Infinite} = 0 :=
        measure_mono_null (fun ω (a : (cluster ω v).Infinite) => (⟨v, a⟩ : Percolates ω)) h
      rw [θ, measureReal_def, this] at hv
      exact lt_irrefl _ hv
    exact (prob_compl_eq_zero_iff measurableSet_percolates).mpr
      ((zero_or_one p).resolve_left pos)
  · intro h
    have : ∀ v, ∀ᵐ ω ∂law G.edgeSet p, ¬ (cluster ω v).Infinite := fun v => by
      have := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (h v)
      simpa [ae_iff] using this
    filter_upwards [ae_all_iff.mpr this] with ω a ⟨v, b⟩
    exact a v b

/-- Below the critical value there is no infinite cluster, and above it there is one. -/
theorem critical_value [Countable V] :
    (∀ p < pc G, ∀ᵐ ω ∂law G.edgeSet p, ¬ Percolates ω) ∧
    ∀ p > pc G, ∀ᵐ ω ∂law G.edgeSet p, Percolates ω := by
  have up : IsUpperSet {ω : G.edgeSet → Bool | Percolates ω} := fun _ _ h => percolates_mono h
  constructor
  · intro p hp
    obtain ⟨q, hq, l⟩ := lt_sSup_iff.mp hp
    have : law G.edgeSet p {ω | Percolates ω} = 0 :=
      le_antisymm ((law_le_law measurableSet_percolates up l.le).trans_eq hq) zero_le
    simpa [ae_iff] using this
  · intro p hp
    exact (prob_compl_eq_zero_iff measurableSet_percolates).mpr
      ((zero_or_one p).resolve_left fun h => (le_sSup h).not_gt hp)

/-- prob.percolation.critical.proof. -/
theorem critical [Countable V] (hG : G.Connected) :
    (∀ v, Monotone (θ G v)) ∧
    (∀ p : I, 0 < p → (∀ v, 0 < θ G v p) ∨ ∀ v, θ G v p = 0) ∧
    (∀ p : I, ((∃ v, 0 < θ G v p) → ∀ᵐ ω ∂law G.edgeSet p, Percolates ω) ∧
      ((¬ ∃ v, 0 < θ G v p) → ∀ᵐ ω ∂law G.edgeSet p, ¬ Percolates ω)) ∧
    (∀ p < pc G, ∀ᵐ ω ∂law G.edgeSet p, ¬ Percolates ω) ∧
    ∀ p > pc G, ∀ᵐ ω ∂law G.edgeSet p, Percolates ω := by
  have zero : ∀ p : I, (¬ ∃ v, 0 < θ G v p) → ∀ v, θ G v p = 0 := fun p h v =>
    le_antisymm (not_lt.mp fun a => h ⟨v, a⟩) measureReal_nonneg
  refine ⟨θ_mono, fun p hp => ?_, fun p => ⟨(percolates_iff p).1, fun h =>
    (percolates_iff p).2 (zero p h)⟩, critical_value⟩
  by_cases h : ∃ v, 0 < θ G v p
  · obtain ⟨v, hv⟩ := h
    exact .inl (θ_pos hG hp hv)
  · exact .inr (zero p h)

end Arche.Lessons.Percolation.Critical
