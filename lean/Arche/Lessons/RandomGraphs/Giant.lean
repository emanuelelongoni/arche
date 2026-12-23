import Mathlib
import Arche.Lessons.RandomGraphs.GiantLarge
import Arche.Lessons.RandomGraphs.GiantLimit

/-! The birth of the giant component (Erdős and Rényi), by the exploration of the graph vertex by
vertex. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Giant
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Exploration Arche.Lessons.RandomGraphs.SmallComponents
open Arche.Lessons.RandomGraphs.GiantLarge Arche.Lessons.RandomGraphs.GiantLimit

/-! ### The sizes of the components in order -/

section
variable {V : Type} [Fintype V]

/-- The components, the largest first. -/
def ordered (G : SimpleGraph V) : List G.ConnectedComponent :=
  (univ : Finset G.ConnectedComponent).toList.insertionSort fun C D => D.supp.ncard ≤ C.supp.ncard

/-- `L_1 ≥ L_2 ≥ …`, the numbers of vertices of the components, with `L G 0 = L_1`. For an `i` that is
too large the value is `0`. -/
def L (G : SimpleGraph V) (i : ℕ) : ℕ := ((ordered G).map fun C => C.supp.ncard).getD i 0

lemma mem_ordered (G : SimpleGraph V) (C : G.ConnectedComponent) : C ∈ ordered G := by
  rw [ordered, List.mem_insertionSort]; simp

lemma sorted (G : SimpleGraph V) :
    (ordered G).Pairwise fun C D => D.supp.ncard ≤ C.supp.ncard := by
  have : Std.Total fun C D : G.ConnectedComponent => D.supp.ncard ≤ C.supp.ncard :=
    ⟨fun C D => le_total _ _⟩
  have : IsTrans G.ConnectedComponent fun C D => D.supp.ncard ≤ C.supp.ncard :=
    ⟨fun _ _ _ a b => b.trans a⟩
  exact List.pairwise_insertionSort _ _

lemma nodup (G : SimpleGraph V) : (ordered G).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (nodup_toList _)

/-- `L_1` is the largest number. -/
lemma le_first (G : SimpleGraph V) (v : V) : size G v ≤ L G 0 := by
  have m := mem_ordered G (G.connectedComponentMk v)
  have s := sorted G
  unfold L size
  cases h : ordered G with
  | nil => rw [h] at m; simp at m
  | cons C l =>
    rw [h] at m s
    simp only [List.map_cons, List.getD_cons_zero]
    rcases List.mem_cons.mp m with e | e
    · rw [e]
    · exact (List.pairwise_cons.mp s).1 _ e

/-- If `L_1 > 0`, it is the size of a component. -/
lemma first_eq (G : SimpleGraph V) (h : 0 < L G 0) : ∃ v, size G v = L G 0 := by
  unfold L at h ⊢
  cases e : ordered G with
  | nil => rw [e] at h; simp at h
  | cons C l =>
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact ⟨v, rfl⟩

/-- If `L_2 > 0`, then `L_1` and `L_2` are the sizes of two different components. -/
lemma second_eq (G : SimpleGraph V) (h : 0 < L G 1) : ∃ v w, size G v = L G 0 ∧ size G w = L G 1 ∧
    G.connectedComponentMk v ≠ G.connectedComponentMk w := by
  have d := nodup G
  unfold L at h ⊢
  match e : ordered G with
  | [] => rw [e] at h; simp at h
  | [C] => rw [e] at h; simp at h
  | C :: D :: l =>
    rw [e] at d
    obtain ⟨v, rfl⟩ := C.exists_rep
    obtain ⟨w, rfl⟩ := D.exists_rep
    refine ⟨v, w, rfl, rfl, fun q => ?_⟩
    exact (List.nodup_cons.mp d).1 (List.mem_cons.mpr (.inl q))

lemma second_le (G : SimpleGraph V) : L G 1 ≤ L G 0 := by
  rcases Nat.eq_zero_or_pos (L G 1) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨_, w, -, e, -⟩ := second_eq G h
    rw [← e]; exact le_first G w

end

section
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- `Y ≥ L_1` if `L_1 ≥ k`. -/
lemma first_le_Y {k : ℕ} (hk : 1 ≤ k) (h : k ≤ L G 0) : L G 0 ≤ Y k G := by
  obtain ⟨v, e⟩ := first_eq G (by omega)
  rw [← e, size, Set.ncard_eq_toFinset_card']
  refine card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, ?_⟩
  have : G.connectedComponentMk w = G.connectedComponentMk v := by simpa using hw
  rw [size, this]
  exact h.trans_eq e.symm

/-- `L_2 < k` or `L_1 + L_2 ≤ Y`. -/
lemma second_le_Y {k : ℕ} (hk : 1 ≤ k) (h : k ≤ L G 1) : L G 0 + L G 1 ≤ Y k G := by
  obtain ⟨v, w, ev, ew, ne⟩ := second_eq G (by omega)
  have dis : Disjoint (G.connectedComponentMk v).supp.toFinset
      (G.connectedComponentMk w).supp.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ne ((show G.connectedComponentMk x = _ by simpa using hx).symm.trans (by simpa using hy))
  rw [← ev, ← ew, size, size, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    ← card_union_of_disjoint dis]
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hx with hx | hx
  · have : G.connectedComponentMk x = G.connectedComponentMk v := by simpa using hx
    rw [size, this]
    exact (h.trans (second_le G)).trans_eq ev.symm
  · have : G.connectedComponentMk x = G.connectedComponentMk w := by simpa using hx
    rw [size, this]
    exact h.trans_eq ew.symm

end

/-! ### Part (a) -/

/-- Step 1. -/
theorem below {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ K : ℝ, Whp (fun n => c / n) fun n G => (L G 0 : ℝ) ≤ K * Real.log n := by
  refine ⟨2 / α c, ?_⟩
  have lim : Tendsto (fun n : ℕ => 1 - 1 / (c * n)) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / c)).const_sub 1
    rw [sub_zero] at this
    exact this.congr fun n => by rw [div_div]
  have p : ∀ᶠ n : ℕ in atTop, 0 ≤ c / n ∧ c / n ≤ 1 := by
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const one_pos] with n h
    exact ⟨by positivity, h⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [p, eventually_ge_atTop 2] with n hp hn
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have l0 : 0 < 2 / α c * Real.log n :=
      mul_pos (div_pos two_pos (α_pos h0 h1)) (Real.log_pos (by exact_mod_cast hn))
    have s := none_large (V := Fin n) h0 h1 (k := ⌈2 / α c * Real.log n⌉₊) (Nat.ceil_pos.mpr l0) (by
      rw [Fintype.card_fin, mul_div_right_comm]; exact Nat.le_ceil _)
    rw [Fintype.card_fin] at s
    have u : prob (c / n) (fun G : SimpleGraph (Fin n) =>
        ¬ (L G 0 : ℝ) ≤ 2 / α c * Real.log n) ≤ 1 / (c * n) := by
      refine (prob_mono hp.1 hp.2 fun G h => ?_).trans s
      rw [not_le] at h
      obtain ⟨v, e⟩ := first_eq G (by exact_mod_cast l0.trans h)
      exact ⟨v, by rw [e]; exact Nat.ceil_le.mpr h.le⟩
    rw [prob_not] at u
    linarith
  · filter_upwards [p] with n hp using prob_le_one hp.1 hp.2 _

/-! ### Part (b) -/

/-- Markov's inequality for the random graph. -/
lemma markov {V : Type} [Fintype V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {Z : SimpleGraph V → ℝ}
    (hZ : ∀ G, 0 ≤ Z G) {a : ℝ} (ha : 0 < a) : prob p (fun G => a ≤ Z G) ≤ mean p Z / a := by
  have m := Deviations.markov (law (V := V) h0 h1) Z hZ ha
  rwa [P_law, E_law] at m

/-- Step 5 for one `n`: Markov's inequality for `Z = max (Y - (β - 2 η) n, 0)`. The number `θ` is the
probability that there is no component with `(β - 2 η) n` vertices. -/
lemma one_n {c β η : ℝ} {n k : ℕ} (hn : 0 < n) (h0 : 0 ≤ c / n) (h1 : c / n ≤ 1) (hη : 0 < η)
    (hβ : β < 1) (h2 : 2 * η < β) (hk : 1 ≤ k) (kn : (k : ℝ) ≤ (β - 2 * η) * n)
    (hY : mean (c / n) (fun G : SimpleGraph (Fin n) => (Y k G : ℝ)) ≤ (β + η) * n) :
    let θ := 1 - prob (c / n) fun G : SimpleGraph (Fin n) => ∃ v, (β - 2 * η) * n ≤ size G v
    1 - (θ + (3 * η + θ) / √η) ≤ prob (c / n) fun G : SimpleGraph (Fin n) =>
      (β - 2 * η) * n ≤ L G 0 ∧ (L G 0 : ℝ) ≤ (β + √η) * n ∧
        ((L G 1 : ℝ) < k ∨ (L G 1 : ℝ) ≤ (√η + 2 * η) * n) := by
  intro θ
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √η := Real.sqrt_pos.mpr hη
  set b := (β - 2 * η) * (n : ℝ) with hb
  have b0 : 0 < b := mul_pos (by linarith) n0
  have bn : b ≤ n := by nlinarith
  let A (G : SimpleGraph (Fin n)) : Prop := ∃ v, b ≤ size G v
  have first : ∀ G, A G → b ≤ L G 0 := by
    rintro G ⟨v, hv⟩
    exact hv.trans (by exact_mod_cast le_first G v)
  have YL : ∀ G, A G → (L G 0 : ℝ) ≤ Y k G := fun G a => by
    exact_mod_cast first_le_Y G hk (by exact_mod_cast kn.trans (first G a))
  let Z (G : SimpleGraph (Fin n)) : ℝ := max (Y k G - b) 0
  have θeq : prob (c / n) (fun G => ¬ A G) = θ := prob_not _ _
  -- the expectation of `Z`
  have EZ : mean (c / n) Z ≤ (3 * η + θ) * n := by
    have le : ∀ G, Z G ≤ (Y k G - b) + n * ind (¬ A G) := by
      intro G
      by_cases a : A G
      · rw [ind_neg (not_not.mpr a), mul_zero, add_zero]
        exact max_le le_rfl (by linarith [first G a, YL G a])
      · rw [ind_pos a, mul_one]
        have : (0 : ℝ) ≤ Y k G := Nat.cast_nonneg _
        exact max_le (by linarith) (by linarith)
    refine (mean_mono h0 h1 le).trans ?_
    rw [mean_add, mean_sub, mean_const, mean_smul]
    change _ - b + n * prob (c / n) (fun G => ¬ A G) ≤ _
    rw [θeq]
    linarith
  -- Markov's inequality
  have mk : prob (c / n) (fun G => √η * n ≤ Z G) ≤ (3 * η + θ) / √η := by
    have pos : 0 < √η * n := mul_pos s0 n0
    refine (markov h0 h1 (fun G => le_max_right _ _) pos).trans ?_
    rw [div_le_div_iff₀ pos s0]
    calc mean (c / n) Z * √η ≤ (3 * η + θ) * n * √η := by gcongr
      _ = _ := by ring
  have un : prob (c / n) (fun G : SimpleGraph (Fin n) => ¬ (b ≤ L G 0 ∧
      (L G 0 : ℝ) ≤ (β + √η) * n ∧ ((L G 1 : ℝ) < k ∨ (L G 1 : ℝ) ≤ (√η + 2 * η) * n))) ≤
      θ + (3 * η + θ) / √η := by
    refine (prob_mono h0 h1 (B := fun G => ¬ A G ∨ √η * n ≤ Z G) fun G h => ?_).trans
      ((prob_or_le h0 h1 _ _).trans (by rw [θeq]; linarith))
    by_contra! q
    obtain ⟨a, z⟩ := q
    have z : (Y k G : ℝ) - b < √η * n := (le_max_left _ _).trans_lt z
    have hηn : 0 < η * n := by positivity
    refine h ⟨first G a, ?_, ?_⟩
    · have := YL G a
      rw [hb] at z; linarith
    · rcases lt_or_ge (L G 1) k with l | l
      · exact .inl (by exact_mod_cast l)
      · right
        have : (L G 0 : ℝ) + L G 1 ≤ Y k G := by exact_mod_cast second_le_Y G hk l
        have := first G a
        linarith
  rw [prob_not] at un
  linarith

/-- prob.graphs.giant.proof. The numbers `L G 0 ≥ L G 1 ≥ …` are the sizes of the components of `G` in
order, that is, `L_1 = L G 0` and `L_2 = L G 1`. -/
theorem giant :
    (∀ c : ℝ, 0 < c → c < 1 →
      ∃ K : ℝ, Whp (fun n => c / n) fun n G => (L G 0 : ℝ) ≤ K * Real.log n) ∧
    ∀ c : ℝ, 1 < c → (∃! β : ℝ, 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β))) ∧
      ∀ β : ℝ, 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β)) →
        ∀ ε : ℝ, 0 < ε → Whp (fun n => c / n) fun n G =>
          |(L G 0 : ℝ) / n - β| ≤ ε ∧ (L G 1 : ℝ) / n ≤ ε := by
  refine ⟨fun c h0 h1 => below h0 h1, fun c hc => ⟨GiantEquation.exists_unique hc,
    fun β hβ ε hε => ?_⟩⟩
  have p : ∀ᶠ n : ℕ in atTop, 0 ≤ c / n ∧ c / n ≤ 1 := by
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const one_pos] with n h
    exact ⟨by have : 0 < c := by linarith
              positivity, h⟩
  -- it is enough to have a probability of at least `1 - 4 √η` for all small `η`
  suffices small : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, 1 - 4 * √η ≤ prob (c / n)
      fun G : SimpleGraph (Fin n) => |(L G 0 : ℝ) / n - β| ≤ ε ∧ (L G 1 : ℝ) / n ≤ ε by
    rw [Whp, Metric.tendsto_nhds]
    intro r hr
    have root : Tendsto (fun η : ℝ => 4 * √η) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => 4 * √η := by fun_prop
      have := this.tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨η, h, hη⟩ := (small.and (root.eventually_lt_const hr)).exists
    filter_upwards [h, p] with n hn hp
    rw [Real.dist_eq, abs_lt]
    have := prob_le_one hp.1 hp.2 fun G : SimpleGraph (Fin n) =>
      |(L G 0 : ℝ) / n - β| ≤ ε ∧ (L G 1 : ℝ) / n ≤ ε
    constructor <;> linarith
  have root : Tendsto (fun η : ℝ => √η + 2 * η) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => √η + 2 * η := by fun_prop
    have := this.tendsto 0
    rw [Real.sqrt_zero, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have half : Tendsto (fun η : ℝ => 2 * η) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => 2 * η := by fun_prop
    have := this.tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, root.eventually_le_const hε,
    half.eventually_lt_const hβ.1] with η hη hηε h2
  have hη : 0 < η := hη
  have s0 : 0 < √η := Real.sqrt_pos.mpr hη
  obtain ⟨k, hk, hY⟩ := expected hc hβ hη
  have θ := (large hc hβ hη h2).const_sub 1
  rw [sub_self] at θ
  have lim := θ.add ((θ.const_add (3 * η)).div_const √η)
  rw [add_zero, zero_add, show 3 * η / √η = 3 * √η by
    rw [div_eq_iff s0.ne', mul_assoc, Real.mul_self_sqrt hη.le]] at lim
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < β - 2 * η by linarith)
  have kε := tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
  filter_upwards [hY, p, eventually_ge_atTop 1, big.eventually_ge_atTop (k : ℝ),
    kε.eventually_le_const hε, lim.eventually_le_const (show 3 * √η < 4 * √η by linarith)]
    with n hYn hp hn kn kεn θn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have one := one_n (by omega) hp.1 hp.2 hη hβ.2.1 h2 hk kn hYn
  refine le_trans (by linarith) (one.trans (prob_mono hp.1 hp.2 fun G => ?_))
  rintro ⟨a, b, d⟩
  constructor
  · rw [abs_le]
    constructor
    · have : β - 2 * η ≤ L G 0 / n := by rwa [le_div_iff₀ n0]
      linarith
    · have : L G 0 / n ≤ β + √η := by rwa [div_le_iff₀ n0]
      linarith
  · rcases d with d | d
    · exact (div_le_div_of_nonneg_right d.le n0.le).trans kεn
    · have : L G 1 / n ≤ √η + 2 * η := by rwa [div_le_iff₀ n0]
      linarith

end Arche.Lessons.RandomGraphs.Giant
