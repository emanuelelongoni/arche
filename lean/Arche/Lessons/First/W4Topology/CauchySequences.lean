import Arche.Lessons.First.W4Topology.Entourages
import Arche.Lessons.First.W4Topology.ManyCoordinates

set_option autoImplicit false

/-!
A uniform space in which every Cauchy sequence converges and which is not complete: the functions
`ℝ → {0,1}` that are `1` at no more than countably many points. Then the way from Cauchy sequences
to Cauchy filters that a decreasing list of entourages opens, and metric spaces.
-/

namespace Arche.Lessons.First.W4Topology.CauchySequences

open Set _root_.Topology Bases Neighbourhoods Uniformities Entourages MetricTopology

/-- The set of all functions `ℝ → {0,1}`; `true` stands for `1`. -/
abbrev Fn := ℝ → Bool

/-- `E_T`: the pairs of functions that agree on `T`. -/
def E (T : Finset ℝ) : Set (Fn × Fn) := {p | ∀ t ∈ T, p.1 t = p.2 t}

theorem E_inter (T T' : Finset ℝ) : E T ∩ E T' = E (T ∪ T') := by
  ext p
  constructor
  · rintro ⟨h, h'⟩ t ht
    exact (Finset.mem_union.1 ht).elim (h t) (h' t)
  · exact fun h => ⟨fun t ht => h t (Finset.mem_union_left _ ht),
      fun t ht => h t (Finset.mem_union_right _ ht)⟩

theorem E_refl (T : Finset ℝ) (x : Fn) : (x, x) ∈ E T := fun _ _ => rfl

theorem inv_E (T : Finset ℝ) : inv (E T) = E T := by
  ext p
  exact forall₂_congr fun _ _ => eq_comm

theorem comp_E (T : Finset ℝ) : comp (E T) (E T) = E T := by
  ext p
  constructor
  · rintro ⟨y, h1, h2⟩ t ht
    exact (h1 t ht).trans (h2 t ht)
  · exact fun h => ⟨p.1, E_refl T _, h⟩

theorem isFilterBase : IsFilterBase (range E) where
  nonempty := ⟨_, ∅, rfl⟩
  sets := by
    rintro _ ⟨T, rfl⟩
    exact ⟨(fun _ => true, fun _ => true), E_refl T _⟩
  inter := by
    rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩
    exact ⟨_, ⟨T ∪ T', rfl⟩, (E_inter T T').ge⟩

/-- The uniformity on `X`: the sets that contain some `E_T`. -/
def agree : Uniformity Fn := by
  refine ofBase (range E) isFilterBase ?_ ?_ ?_
  · rintro _ ⟨T, rfl⟩ x
    exact E_refl T x
  · rintro _ ⟨T, rfl⟩
    exact ⟨_, ⟨T, rfl⟩, (inv_E T).ge⟩
  · rintro _ ⟨T, rfl⟩
    exact ⟨_, ⟨T, rfl⟩, (comp_E T).le⟩

theorem mem_agree (F : Set (Fn × Fn)) : F ∈ agree.ent ↔ ∃ T, E T ⊆ F := by
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, h⟩
    exact ⟨T, h⟩
  · rintro ⟨T, h⟩
    exact ⟨_, ⟨T, rfl⟩, h⟩

/-- Its topology is the product topology of the discrete spaces `{0,1}`: the sets `E_T[x]` are
products that restrict the coordinates in `T`, and each such product around `x` contains one. -/
theorem top_agree : agree.top = Pi.topologicalSpace := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    refine (Products.isBase_boxes.isOpen_iff U).2 (isUnion_of_forall fun x hx => ?_)
    obtain ⟨F, hF, h⟩ := hU x hx
    obtain ⟨T, hT⟩ := (mem_agree F).1 hF
    refine ⟨{y | ∀ t, y t ∈ {b : Bool | t ∈ T → x t = b}}, ⟨_, fun t => isOpen_discrete _, ?_, rfl⟩,
      fun t _ => rfl, fun y hy => h (hT fun t ht => hy t ht)⟩
    refine T.finite_toSet.subset fun t ht => ?_
    by_contra hn
    exact ht (eq_univ_of_forall fun b h' => absurd h' hn)
  · intro hU x hx
    obtain ⟨_, ⟨V, _, hf, rfl⟩, hxV, hVU⟩ := Products.isBase_boxes.2 U hU x hx
    refine ⟨E hf.toFinset, (mem_agree _).2 ⟨_, Subset.rfl⟩, fun y hy => hVU fun t => ?_⟩
    by_cases ht : V t = univ
    · rw [ht]
      trivial
    · have : x t = y t := hy t (hf.mem_toFinset.2 ht)
      exact this ▸ hxV t

/-- `A`: the functions with the value `1` at no more than countably many points. -/
abbrev A : Set Fn := ManyCoordinates.A

/-- The function that is constantly `1`. -/
abbrev u : Fn := ManyCoordinates.one

/-- `A` contains the limits of its sequences, by `top.filters.eg-many-coordinates`. -/
theorem limit_mem {a : ℕ → Fn} (ha : ∀ n, a n ∈ A) {x : Fn} (h : SeqTo agree.top a x) :
    x ∈ A := by
  rw [top_agree] at h
  exact ManyCoordinates.limit_mem ha h

/-- Each `E_T[u]` meets `A`: `u` lies in the closure of `A`. -/
theorem near_u_meets (T : Finset ℝ) : ∃ x ∈ A, (u, x) ∈ E T := by
  classical
  refine ⟨fun t => decide (t ∈ T), ?_, fun t ht => (decide_eq_true ht).symm⟩
  exact T.countable_toSet.mono fun t ht => of_decide_eq_true ht

/-- Every Cauchy sequence in `A` converges to a point of `A`. -/
theorem sequences_converge : SequencesConverge (restrict agree A) := by
  intro a ha
  have h1 : ∀ t : ℝ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (a m).1 t = (a n).1 t := by
    intro t
    obtain ⟨N, hN⟩ := ha _ ⟨E {t}, (mem_agree _).2 ⟨{t}, Subset.rfl⟩, rfl⟩
    exact ⟨N, fun m hm n hn => hN m hm n hn t (Finset.mem_singleton_self t)⟩
  choose N hN using h1
  -- `x(t)` is the final value of `x_n(t)`
  let x : Fn := fun t => (a (N t)).1 t
  have hx : SeqTo agree.top (fun n => (a n).1) x := by
    intro U hU hxU
    obtain ⟨F, hF, hFU⟩ := hU x hxU
    obtain ⟨T, hT⟩ := (mem_agree F).1 hF
    exact ⟨T.sup N, fun n hn => hFU (hT fun t ht =>
      hN t _ le_rfl n ((Finset.le_sup ht).trans hn))⟩
  refine ⟨⟨x, limit_mem (fun n => (a n).2) hx⟩, fun V hV hxV => ?_⟩
  obtain ⟨U, hU, rfl⟩ := (top_restrict agree A V).1 hV
  exact hx U hU hxV

/-- The sets `E_T[u] ∩ A`. -/
def nearU : Set (Set A) := range fun T => {x : A | (u, x.1) ∈ E T}

theorem isFilterBase_nearU : IsFilterBase nearU where
  nonempty := ⟨_, ∅, rfl⟩
  sets := by
    rintro _ ⟨T, rfl⟩
    obtain ⟨x, hx, h⟩ := near_u_meets T
    exact ⟨⟨x, hx⟩, h⟩
  inter := by
    rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩
    exact ⟨_, ⟨T ∪ T', rfl⟩, fun x hx => (E_inter T T').ge hx⟩

/-- They generate a Cauchy filter. -/
theorem cauchyFilter_nearU :
    CauchyFilter (restrict agree A) (Uniformities.generated nearU isFilterBase_nearU) := by
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨x, hx⟩ := isFilterBase_nearU.sets B hB
    exact h hx
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨T, hT⟩ := (mem_agree F).1 hF
    refine ⟨_, ⟨_, ⟨T, rfl⟩, Subset.rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hT fun t ht => (hx t ht).symm.trans (hy t ht)

/-- This filter converges to no point `x` of `A`: `E_{t}[x]` would meet `E_{t}[u]` for each `t`, so
that `x(t) = 1` for all `t`. -/
theorem not_filterTo (x : A) : ¬ FilterTo (restrict agree A).top
    (Uniformities.generated nearU isFilterBase_nearU) x := by
  intro h
  refine ManyCoordinates.one_notMem ?_
  have hx : x.1 = u := by
    funext t
    have hE : trace A (E {t}) ∈ (restrict agree A).ent :=
      ⟨_, (mem_agree _).2 ⟨{t}, Subset.rfl⟩, rfl⟩
    obtain ⟨V, hV, hxV, hVE⟩ := isNbhd_at _ hE x
    have h1 := Filter.mem_of_superset (h V hV hxV) hVE
    have h2 : {y : A | (u, y.1) ∈ E {t}} ∈
        Uniformities.generated nearU isFilterBase_nearU := ⟨_, ⟨{t}, rfl⟩, Subset.rfl⟩
    obtain ⟨B, hB, hBs⟩ := Filter.inter_mem h1 h2
    obtain ⟨y, hy⟩ := isFilterBase_nearU.sets B hB
    have hy' := hBs hy
    have ht := Finset.mem_singleton_self t
    exact (hy'.1 t ht).trans (hy'.2 t ht).symm
  have h3 : x.1 ∈ ManyCoordinates.A := x.2
  rwa [hx] at h3

theorem not_complete : ¬ Complete (restrict agree A) := fun h =>
  let ⟨x, hx⟩ := h _ cauchyFilter_nearU
  not_filterTo x hx

/-- No list `E_1, E_2, …` of entourages of `A` is such that every entourage contains one of them:
a number `t` outside countably many finite sets gives the entourage `E_{t}`, which contains none. -/
theorem no_list : ¬ ∃ L : ℕ → Set (A × A), (∀ n, L n ∈ (restrict agree A).ent) ∧
    ∀ F ∈ (restrict agree A).ent, ∃ n, L n ⊆ F := by
  classical
  rintro ⟨L, hL, h⟩
  have h1 : ∀ n, ∃ T : Finset ℝ, trace A (E T) ⊆ L n := by
    intro n
    obtain ⟨F, hF, hn⟩ := hL n
    obtain ⟨T, hT⟩ := (mem_agree F).1 hF
    exact ⟨T, hn ▸ fun p hp => hT hp⟩
  choose T hT using h1
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ n, (T n : Set ℝ) := by
    by_contra hn
    push Not at hn
    exact CountableComplements.real_uncountable
      ((countable_iUnion fun n => (T n).countable_toSet).mono fun t _ => hn t)
  obtain ⟨n, hn⟩ := h _ ⟨E {t}, (mem_agree _).2 ⟨{t}, Subset.rfl⟩, rfl⟩
  let x : A := ⟨fun _ => false, by simp [A, ManyCoordinates.A]⟩
  let y : A := ⟨fun r => decide (r = t), by simp [A, ManyCoordinates.A]⟩
  have h2 : (x, y) ∈ trace A (E (T n)) := fun r hr =>
    (decide_eq_false fun e : r = t => ht (mem_iUnion.2 ⟨n, e ▸ hr⟩)).symm
  have h3 : false = decide (t = t) := hn (hT n h2) t (Finset.mem_singleton_self t)
  simp at h3

/-! ### What is true -/

/-- If a decreasing list of entourages has a member inside every entourage, then points chosen from
`E_n`-small members of a Cauchy filter form a Cauchy sequence, and the filter converges where the
sequence does. So Cauchy sequences are enough. -/
theorem complete_of_list {Y : Type*} (𝒰 : Uniformity Y) (L : ℕ → Set (Y × Y))
    (hL : ∀ n, L n ∈ 𝒰.ent) (hanti : ∀ m n, m ≤ n → L n ⊆ L m)
    (hb : ∀ F ∈ 𝒰.ent, ∃ n, L n ⊆ F) (hs : SequencesConverge 𝒰) : Complete 𝒰 := by
  rintro 𝓕 ⟨hp, hc⟩
  have hne : ∀ B ∈ 𝓕, B.Nonempty := fun B hB =>
    ne_empty_iff_nonempty.1 fun e => hp (e ▸ hB)
  choose B hB hsmall using fun n => hc (L n) (hL n)
  choose a ha using fun n => hne (B n) (hB n)
  have hcauchy : CauchySequence 𝒰 a := by
    intro F hF
    obtain ⟨D, hD, hDF⟩ := 𝒰.half F hF
    obtain ⟨N, hN⟩ := hb D hD
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨z, hz⟩ := hne _ (Filter.inter_mem (hB m) (hB n))
    exact hDF ⟨z, hN (hanti N m hm (hsmall m ⟨ha m, hz.1⟩)),
      hN (hanti N n hn (hsmall n ⟨hz.2, ha n⟩))⟩
  obtain ⟨x, hx⟩ := hs a hcauchy
  refine ⟨x, fun U hU hxU => ?_⟩
  obtain ⟨F, hF, hFU⟩ := hU x hxU
  obtain ⟨D, hD, hDF⟩ := 𝒰.half F hF
  obtain ⟨V, hV, hxV, hVD⟩ := isNbhd_at 𝒰 hD x
  obtain ⟨M, hM⟩ := hx V hV hxV
  obtain ⟨N, hN⟩ := hb D hD
  have h1 := hVD (hM (max M N) (le_max_left _ _))
  exact Filter.mem_of_superset (hB (max M N)) fun y hy => hFU (hDF ⟨a (max M N), h1,
    hN (hanti _ _ (le_max_right M N) (hsmall _ ⟨ha _, hy⟩))⟩)

/-- The list has to be decreasing. On `{0,1}` with all sets that contain the diagonal as entourages,
let `E_0` be the diagonal and `E_n` the set of all pairs for `n ≥ 1`. Every entourage contains
`E_0`. In the Cauchy filter of all sets that contain `1` the members `{1}` and `{0,1}` are
`E_0`-small and `E_n`-small, but the points `1, 0, 1, 0, …` chosen from them are no Cauchy
sequence. -/
theorem list_must_decrease : ∃ (𝒰 : Uniformity Bool) (L : ℕ → Set (Bool × Bool))
    (𝓕 : Filter Bool) (B : ℕ → Set Bool) (a : ℕ → Bool),
    (∀ n, L n ∈ 𝒰.ent) ∧ (∀ F ∈ 𝒰.ent, ∃ n, L n ⊆ F) ∧ CauchyFilter 𝒰 𝓕 ∧
    (∀ n, B n ∈ 𝓕 ∧ Small (L n) (B n) ∧ a n ∈ B n) ∧ ¬ CauchySequence 𝒰 a := by
  let Δ : Set (Bool × Bool) := {p | p.1 = p.2}
  let 𝒰 : Uniformity Bool :=
    { ent := Filter.principal Δ
      refl := fun F hF x => hF (show (x, x) ∈ Δ from rfl)
      symm := fun F hF p hp => hF (show (p.2, p.1) ∈ Δ from hp.symm)
      half := fun F hF => ⟨Δ, Subset.rfl, fun p ⟨_, h1, h2⟩ => hF (h1.trans h2)⟩ }
  have hΔ : Small Δ {true} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hx.trans hy.symm
  refine ⟨𝒰, fun n => if n = 0 then Δ else univ, Filter.principal {true},
    fun n => if n = 0 then {true} else univ, fun n => decide (n % 2 = 0), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs
    · exact (Subset.rfl : Δ ⊆ Δ)
    · exact Filter.univ_mem
  · exact fun F hF => ⟨0, hF⟩
  · exact fun h => h (mem_singleton true)
  · exact fun F hF => ⟨{true}, Filter.mem_principal_self _, hΔ.trans hF⟩
  · intro n
    dsimp only
    split_ifs with h
    · exact ⟨Filter.mem_principal_self _, hΔ, by simp [h]⟩
    · exact ⟨Filter.univ_mem, subset_univ _, trivial⟩
  · intro h
    obtain ⟨N, hN⟩ := h Δ Subset.rfl
    have h1 : decide (2 * N % 2 = 0) = decide ((2 * N + 1) % 2 = 0) :=
      hN (2 * N) (by omega) (2 * N + 1) (by omega)
    rw [decide_eq_true (by omega), decide_eq_false (by omega)] at h1
    exact Bool.noConfusion h1

/-- In a metric space Cauchy sequences are enough: take the list of the sets `E_{1/(n+1)}`. -/
theorem metric {Y : Type*} [Nonempty Y] {d : Y → Y → ℝ} (hd : IsMetric d)
    (hs : SequencesConverge (ofMetric d hd)) : Complete (ofMetric d hd) := by
  refine complete_of_list _ (fun n => near d (1 / ((n : ℝ) + 1))) ?_ ?_ ?_ hs
  · exact fun n => (mem_ofMetric hd _).2 ⟨_, by positivity, Subset.rfl⟩
  · intro m n h p hp
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
    exact lt_of_lt_of_le hp (one_div_le_one_div_of_le (by positivity) h1)
  · intro F hF
    obtain ⟨r, hr, h⟩ := (mem_ofMetric hd F).1 hF
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨n, fun p hp => h (lt_trans hp hn)⟩

/-- Certifies `top.filters.false-cauchy-sequences.witness`. The sets that contain some `E_T` are a
uniformity on the functions `ℝ → {0,1}`, by the three equations of the atom, and its topology is
the product topology. In the subset `A` every Cauchy sequence converges; the sets `E_T[u] ∩ A`
generate a Cauchy filter that converges to no point of `A`; so `A` is not complete and the claim is
false. No countable list of entourages of `A` has a member inside every entourage. A decreasing list
with this property is enough, and so Cauchy sequences are enough in a metric space. -/
theorem false_cauchy_sequences :
    ((∀ F, F ∈ agree.ent ↔ ∃ T : Finset ℝ, {p : Fn × Fn | ∀ t ∈ T, p.1 t = p.2 t} ⊆ F) ∧
      (∀ T T', E T ∩ E T' = E (T ∪ T')) ∧
      (∀ T, comp (E T) (E T) = E T ∧ inv (E T) = E T) ∧ agree.top = Pi.topologicalSpace) ∧
    SequencesConverge (restrict agree A) ∧
    ((∀ T, ∃ x ∈ A, (u, x) ∈ E T) ∧
      CauchyFilter (restrict agree A) (Uniformities.generated nearU isFilterBase_nearU) ∧
      (∀ x, ¬ FilterTo (restrict agree A).top
        (Uniformities.generated nearU isFilterBase_nearU) x) ∧
      ¬ Complete (restrict agree A)) ∧
    (¬ ∀ (Y : Type) (𝒰 : Uniformity Y), SequencesConverge 𝒰 → Complete 𝒰) ∧
    (¬ ∃ L : ℕ → Set (A × A), (∀ n, L n ∈ (restrict agree A).ent) ∧
      ∀ F ∈ (restrict agree A).ent, ∃ n, L n ⊆ F) ∧
    (∀ (Y : Type) (𝒰 : Uniformity Y) (L : ℕ → Set (Y × Y)), (∀ n, L n ∈ 𝒰.ent) →
      (∀ m n, m ≤ n → L n ⊆ L m) → (∀ F ∈ 𝒰.ent, ∃ n, L n ⊆ F) →
      SequencesConverge 𝒰 → Complete 𝒰) ∧
    ∀ (Y : Type) [Nonempty Y] (d : Y → Y → ℝ) (hd : IsMetric d),
      SequencesConverge (ofMetric d hd) → Complete (ofMetric d hd) :=
  ⟨⟨mem_agree, E_inter, fun T => ⟨comp_E T, inv_E T⟩, top_agree⟩, sequences_converge,
    ⟨near_u_meets, cauchyFilter_nearU, not_filterTo, not_complete⟩,
    fun h => not_complete (h _ _ sequences_converge), no_list,
    fun _ => complete_of_list, fun _ _ _ hd => metric hd⟩

end Arche.Lessons.First.W4Topology.CauchySequences
