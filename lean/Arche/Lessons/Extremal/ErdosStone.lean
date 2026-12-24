import Arche.Lessons.Extremal.TuranWeights
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
open SimpleGraph Finset Filter
namespace Arche.Lessons.Extremal.ErdosStone
open scoped Classical Topology
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- There are `r` sets of `t` vertices of `S` each, such that vertices in different sets are always
neighbours. -/
def Blocks (S : Finset V) (r t : ℕ) : Prop :=
  ∃ A : Fin r → Finset V, (∀ i, A i ⊆ S ∧ #(A i) = t) ∧
    ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y

/-- The number of the neighbours of `v` in `S`. -/
noncomputable def deg (S : Finset V) (v : V) : ℕ := #{w ∈ S | G.Adj v w}

/-- The sum of the degrees within `S`, twice the number of the edges within `S`. -/
noncomputable def total (S : Finset V) : ℕ := ∑ v ∈ S, deg G S v

lemma total_erase (S : Finset V) (x : V) (hx : x ∈ S) :
    total G S = total G (S.erase x) + 2 * deg G S x := by
  have at' (v : V) : deg G S v = deg G (S.erase x) v + if G.Adj x v then 1 else 0 := by
    simp only [deg, card_filter, G.adj_comm x v]
    exact (sum_erase_add _ _ hx).symm
  have self : deg G S x = deg G (S.erase x) x := by simp [at' x]
  have count : ∑ v ∈ S.erase x, (if G.Adj x v then 1 else 0) = deg G (S.erase x) x := by
    rw [deg, card_filter]
  rw [total, ← sum_erase_add _ _ hx, sum_congr rfl fun v _ => at' v, sum_add_distrib, count,
    ← self, total]
  ring

/-- Step 1. As long as there is a vertex whose degree is less than `c` times the present number of
vertices, remove it. Only `c` times a sum of whole numbers is lost. -/
lemma remove (c : ℝ) (S : Finset V) :
    ∃ T ⊆ S, (∀ v ∈ T, c * #T ≤ deg G T v) ∧
      (total G S : ℝ) ≤ total G T + c * (#S * (#S + 1) - #T * (#T + 1)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v ∈ S, c * #S ≤ deg G S v
    · exact ⟨S, Subset.rfl, h, by simp⟩
    push Not at h
    obtain ⟨x, hx, small⟩ := h
    obtain ⟨T, sub, large, le⟩ := ih _ (erase_ssubset hx)
    refine ⟨T, sub.trans (erase_subset _ _), large, ?_⟩
    have e : (total G S : ℝ) = total G (S.erase x) + 2 * deg G S x := by
      exact_mod_cast total_erase G S x hx
    have k : (#S : ℝ) = #(S.erase x) + 1 := by exact_mod_cast (card_erase_add_one hx).symm
    rw [k] at small ⊢
    rw [e]
    linarith

/-- Step 2, the count of the pairs that are not joined. `A` has `r` parts with `u` elements, and
`W` is the set of the vertices outside with at least `t` neighbours in each part. -/
lemma manyCommon {r u t : ℕ} (S : Finset V) (ε : ℝ) (hr : 1 ≤ r) (hu : 2 * t / ε ≤ u) (e0 : 0 < ε)
    (e1 : ε < 1 / r) (u0 : 0 < u)
    (large : ∀ v ∈ S, (1 - 1 / r + ε) * #S ≤ deg G S v)
    (A : Fin r → Finset V) (hA : ∀ i, A i ⊆ S ∧ #(A i) = u)
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (#S : ℝ) - r * u - (1 - r * ε) / (1 - ε / 2) * #S ≤
      #{w ∈ S \ univ.biUnion A | ∀ i, t ≤ #{a ∈ A i | G.Adj w a}} := by
  let U := univ.biUnion A
  let W := {w ∈ S \ U | ∀ i, t ≤ #{a ∈ A i | G.Adj w a}}
  let R := {w ∈ S \ U | ¬∀ i, t ≤ #{a ∈ A i | G.Adj w a}}
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have uR : (0 : ℝ) < u := by exact_mod_cast u0
  have cU : #U = r * u := by
    rw [card_biUnion fun i _ j _ ne => dis i j ne, sum_congr rfl fun i _ => (hA i).2]
    simp
  have US : U ⊆ S := biUnion_subset.mpr fun i _ => (hA i).1
  have parts : (#W : ℝ) + #R + r * u = #S := by
    have a : #W + #R = #(S \ U) := card_filter_add_card_filter_not _
    have b := card_sdiff_add_card_eq_card US
    rw [cU] at b
    exact_mod_cast (by omega : #W + #R + r * u = #S)
  -- A vertex of `R` is not joined to many vertices of `U`.
  have many (w) (hw : w ∈ R) : (1 - ε / 2) * u ≤ #{a ∈ U | ¬G.Adj w a} := by
    obtain ⟨i, hi⟩ := not_forall.mp (mem_filter.mp hw).2
    have s : #{a ∈ A i | G.Adj w a} + #{a ∈ A i | ¬G.Adj w a} = u := by
      rw [card_filter_add_card_filter_not, (hA i).2]
    have le : #{a ∈ A i | ¬G.Adj w a} ≤ #{a ∈ U | ¬G.Adj w a} :=
      card_le_card (filter_subset_filter _ (subset_biUnion_of_mem A (mem_univ i)))
    have n : (u : ℝ) ≤ t + #{a ∈ U | ¬G.Adj w a} := by
      exact_mod_cast (by omega : u ≤ t + #{a ∈ U | ¬G.Adj w a})
    rw [div_le_iff₀ e0] at hu
    linarith
  -- A vertex of `U` is not joined to few vertices.
  have few (a) (ha : a ∈ U) : (#{w ∈ R | ¬G.Adj w a} : ℝ) ≤ (1 / r - ε) * #S := by
    have s : #{w ∈ S | G.Adj a w} + #{w ∈ S | ¬G.Adj a w} = #S :=
      card_filter_add_card_filter_not _
    have le : #{w ∈ R | ¬G.Adj w a} ≤ #{w ∈ S | ¬G.Adj a w} := card_le_card fun w hw => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h1).1).1, fun h => h2 h.symm⟩
    have l := large a (US ha)
    have n : (deg G S a : ℝ) + #{w ∈ R | ¬G.Adj w a} ≤ #S := by
      exact_mod_cast (by unfold deg; omega : deg G S a + #{w ∈ R | ¬G.Adj w a} ≤ #S)
    linarith
  have swap : ∑ w ∈ R, (#{a ∈ U | ¬G.Adj w a} : ℝ) = ∑ a ∈ U, (#{w ∈ R | ¬G.Adj w a} : ℝ) := by
    have : ∑ w ∈ R, #{a ∈ U | ¬G.Adj w a} = ∑ a ∈ U, #{w ∈ R | ¬G.Adj w a} := by
      simp only [card_filter]; exact sum_comm
    exact_mod_cast this
  have lo := card_nsmul_le_sum R _ _ many
  have hi := sum_le_card_nsmul U _ _ few
  rw [swap] at lo
  have both := lo.trans hi
  rw [nsmul_eq_mul, nsmul_eq_mul, cU, Nat.cast_mul] at both
  have e2 : ε < 1 := e1.trans_le (by rw [div_le_one r0]; exact r1)
  have pos : 0 < 1 - ε / 2 := by linarith
  have key : (#R : ℝ) ≤ (1 - r * ε) / (1 - ε / 2) * #S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    refine le_of_mul_le_mul_right ?_ uR
    calc (#R : ℝ) * (1 - ε / 2) * u = #R * ((1 - ε / 2) * u) := by ring
      _ ≤ r * u * ((1 / r - ε) * #S) := both
      _ = (1 - r * ε) * #S * u := by field_simp
  change _ ≤ (#W : ℝ)
  linarith

/-- Step 2, the common choice. Many vertices with `t` neighbours in each part give one more
part. -/
lemma another {r u t : ℕ} (S : Finset V) (tu : t ≤ u) (A : Fin r → Finset V)
    (hA : ∀ i, A i ⊆ S ∧ #(A i) = u)
    (adj : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y)
    (W : Finset V) (WS : W ⊆ S) (hW : ∀ w ∈ W, ∀ i, t ≤ #{a ∈ A i | G.Adj w a})
    (card : u.choose t ^ r * t ≤ #W) : Blocks G S (r + 1) t := by
  have choice (w : V) : ∃ T : Fin r → Finset V, w ∈ W →
      ∀ i, T i ⊆ A i ∧ #(T i) = t ∧ ∀ a ∈ T i, G.Adj w a := by
    by_cases hw : w ∈ W
    · choose T hT using fun i => exists_subset_card_eq (hW w hw i)
      exact ⟨T, fun _ i => ⟨(hT i).1.trans (filter_subset _ _), (hT i).2,
        fun a ha => (mem_filter.mp ((hT i).1 ha)).2⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hw⟩
  choose T hT using choice
  let P := Fintype.piFinset fun i => powersetCard t (A i)
  have cP : #P = u.choose t ^ r := by
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ => by rw [card_powersetCard, (hA i).2]]
    simp
  have maps (w) (hw : w ∈ W) : T w ∈ P := Fintype.mem_piFinset.mpr fun i =>
    mem_powersetCard.mpr ⟨(hT w hw i).1, (hT w hw i).2.1⟩
  have ne : P.Nonempty := card_pos.mp (by rw [cP]; exact pow_pos (Nat.choose_pos tu) r)
  obtain ⟨B, hB, big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps ne (by rwa [cP])
  obtain ⟨C, hC, cC⟩ := exists_subset_card_eq big
  have B' (i) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)
  have CB (x) (hx : x ∈ C) (i) (y) (hy : y ∈ B i) : G.Adj x y := by
    obtain ⟨xW, eq⟩ := mem_filter.mp (hC hx)
    subst eq
    exact (hT x xW i).2.2 y hy
  have CS : C ⊆ S := fun x hx => WS (mem_filter.mp (hC hx)).1
  have full : ∀ i j : Fin (r + 1), i ≠ j → ∀ x ∈ (Fin.cons C B : Fin (r + 1) → Finset V) i,
      ∀ y ∈ (Fin.cons C B : Fin (r + 1) → Finset V) j, G.Adj x y := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => absurd rfl h
    · exact fun _ x hx y hy => CB x hx j y hy
    · exact fun _ x hx y hy => (CB y hy i x hx).symm
    · exact fun h x hx y hy => (adj i j fun e => h (congrArg _ e)).2 x ((B' i).1 hx) y ((B' j).1 hy)
  refine ⟨Fin.cons C B, fun i => ?_, fun i j ne =>
    ⟨disjoint_left.mpr fun x hx hy => G.irrefl (full i j ne x hx x hy), full i j ne⟩⟩
  refine Fin.cases ⟨CS, cC⟩ (fun i => ?_) i
  exact ⟨(B' i).1.trans (hA i).1, (B' i).2⟩

/-- A set whose vertices all have degree at least `c` times its size has `c < 1`. -/
lemma noSuch (S : Finset V) (hS : 0 < #S) {c : ℝ} (hc : 1 ≤ c)
    (large : ∀ v ∈ S, c * #S ≤ deg G S v) : False := by
  obtain ⟨v, hv⟩ := card_pos.mp hS
  have : deg G S v < #S := card_lt_card (filter_ssubset.mpr ⟨v, hv, G.irrefl⟩)
  have a : (deg G S v : ℝ) < #S := by exact_mod_cast this
  have b := large v hv
  have p : (0 : ℝ) < #S := by exact_mod_cast hS
  nlinarith

/-- Step 2. Part (a) if each degree is at least `(1 - 1 / r + ε) n`, by induction on `r`. -/
lemma largeDegrees (r : ℕ) (hr : 1 ≤ r) : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S : Finset V), n₀ ≤ #S →
      (∀ v ∈ S, (1 - 1 / r + ε) * #S ≤ deg G S v) → Blocks G S (r + 1) t := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro t ht ε e0
    exact step 1 le_rfl t ht ε e0 fun u => ⟨u, fun V G S h _ => by
      obtain ⟨A, sub, card⟩ := exists_subset_card_eq h
      exact ⟨fun _ => A, fun _ => ⟨sub, card⟩, fun i j ne => absurd (Subsingleton.elim i j) ne⟩⟩
  | succ r hr ih =>
    intro t ht ε e0
    refine step (r + 1) (by omega) t ht ε e0 fun u => ?_
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    -- `1 - 1 / (r + 1) = 1 - 1 / r + ε'`
    have e' : (0 : ℝ) < 1 / r - 1 / (r + 1) := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt r0 (by linarith)
    obtain ⟨n₀, h⟩ := ih (max u 1) (le_max_right _ _) _ e'
    refine ⟨n₀, fun V G S hS large => ?_⟩
    obtain ⟨A, hA, adj⟩ := h V G S hS fun v hv => (large v hv).trans' <|
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    choose B hB using fun i => exists_subset_card_eq ((le_max_left u 1).trans_eq (hA i).2.symm)
    exact ⟨B, fun i => ⟨(hB i).1.trans (hA i).1, (hB i).2⟩, fun i j ne =>
      ⟨(adj i j ne).1.mono (hB i).1 (hB j).1,
        fun x hx y hy => (adj i j ne).2 x ((hB i).1 hx) y ((hB j).1 hy)⟩⟩
where
  /-- The step from `r` groups of any size to `r + 1` groups. -/
  step (r : ℕ) (hr : 1 ≤ r) (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (e0 : 0 < ε)
      (prev : ∀ u : ℕ, ∃ n₁ : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S : Finset V), n₁ ≤ #S →
        (∀ v ∈ S, (1 - 1 / r + ε) * #S ≤ deg G S v) → Blocks G S r u) :
      ∃ n₀ : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S : Finset V), n₀ ≤ #S →
        (∀ v ∈ S, (1 - 1 / r + ε) * #S ≤ deg G S v) → Blocks G S (r + 1) t := by
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    -- We may assume that `ε < 1 / r`.
    rcases le_or_gt (1 / (r : ℝ)) ε with e1 | e1
    · exact ⟨1, fun V G S hS large => (noSuch G S hS (by linarith) large).elim⟩
    have e2 : ε < 1 := e1.trans_le (by rw [div_le_one r0]; exact r1)
    have t1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    obtain ⟨u, hu⟩ := exists_nat_ge (2 * t / ε)
    have tu : t ≤ u := by
      have : (t : ℝ) ≤ 2 * t / ε := by rw [le_div_iff₀ e0]; nlinarith
      exact_mod_cast this.trans hu
    obtain ⟨n₁, h⟩ := prev u
    -- `|W| ≥ δ n - r u` with `δ > 0`.
    let δ := 1 - (1 - r * ε) / (1 - ε / 2)
    have δ0 : 0 < δ := by
      rw [sub_pos, div_lt_one (by linarith)]
      nlinarith
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((((u.choose t ^ r * t : ℕ) : ℝ) + r * u) / δ)
    refine ⟨max n₁ n₂, fun V G S hS large => ?_⟩
    obtain ⟨A, hA, adj⟩ := h V G S ((le_max_left _ _).trans hS) large
    have count := manyCommon G S ε hr hu e0 e1 (by omega) large A hA fun i j ne => (adj i j ne).1
    refine another G S tu A hA adj
      {w ∈ S \ univ.biUnion A | ∀ i, t ≤ #{a ∈ A i | G.Adj w a}} ((filter_subset _ _).trans sdiff_subset)
      (fun w hw => (mem_filter.mp hw).2) ?_
    have n : (n₂ : ℝ) ≤ #S := by exact_mod_cast (le_max_right _ _).trans hS
    have := hn₂.trans n
    rw [div_le_iff₀ δ0] at this
    have eq : (#S : ℝ) * δ = #S - (1 - r * ε) / (1 - ε / 2) * #S := by simp only [δ]; ring
    rw [eq] at this
    have last : ((u.choose t ^ r * t : ℕ) : ℝ) ≤
        #S - r * u - (1 - r * ε) / (1 - ε / 2) * #S := by linarith
    exact Nat.cast_le.mp (last.trans count)

/-- Steps 1 and 2 together: part (a). -/
theorem erdosStone (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (ε : ℝ) (e0 : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      (1 - 1 / r + ε) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ #G.edgeFinset →
      ∃ A : Fin (r + 1) → Finset V, (∀ i, #(A i) = t) ∧
        ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have r1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one r0]; exact_mod_cast hr
  have twice (V : Type u) [Fintype V] (G : SimpleGraph V) :
      (total G univ : ℝ) = 2 * #G.edgeFinset := by
    have : total G univ = 2 * #G.edgeFinset := by
      rw [← sum_degrees_eq_twice_card_edges, total]
      exact sum_congr rfl fun v _ => by
        rw [deg, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    exact_mod_cast this
  -- We may assume that `ε < 1 / r`, since otherwise there is no such graph.
  rcases le_or_gt (1 / (r : ℝ)) ε with e1 | e1
  · refine ⟨1, fun V _ G hn many => ?_⟩
    have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have lt : total G univ < Fintype.card V * Fintype.card V := by
      have : Nonempty V := Fintype.card_pos_iff.mp hn
      calc total G univ < ∑ _v : V, Fintype.card V := sum_lt_sum_of_nonempty univ_nonempty
            fun v _ => card_lt_card (filter_ssubset.mpr ⟨v, mem_univ v, G.irrefl⟩)
        _ = _ := by simp
    have lt : (total G univ : ℝ) < Fintype.card V * Fintype.card V := by exact_mod_cast lt
    rw [twice] at lt
    nlinarith
  obtain ⟨m, hm⟩ := largeDegrees.{u} r hr t ht (ε / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / ε)
  refine ⟨max k (m ^ 2), fun V _ G hn many => ?_⟩
  obtain ⟨T, _, large, lost⟩ := remove G (1 - 1 / r + ε / 2) univ
  suffices mT : m ≤ #T by
    obtain ⟨A, hA, adj⟩ := hm V G T mT large
    exact ⟨A, fun i => (hA i).2, adj⟩
  obtain ⟨n, n_eq⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  have few : (total G T : ℝ) ≤ #T ^ 2 := by
    have : total G T ≤ #T ^ 2 :=
      (sum_le_card_nsmul _ _ _ fun v _ => card_filter_le _ _).trans_eq (by rw [smul_eq_mul, sq])
    exact_mod_cast this
  rw [twice, card_univ, ← n_eq] at lost
  rw [← n_eq] at many
  have kn : (k : ℝ) ≤ n := by rw [n_eq]; exact_mod_cast (le_max_left _ _).trans hn
  have mn : (m : ℝ) ^ 2 ≤ n := by rw [n_eq]; exact_mod_cast (le_max_right _ _).trans hn
  have big : 4 ≤ n * ε := by
    have := hk.trans kn
    rwa [div_le_iff₀ e0] at this
  have n0 : 0 ≤ n := by rw [n_eq]; positivity
  have c0 : 0 ≤ 1 - 1 / (r : ℝ) + ε / 2 := by linarith
  have c1 : 1 - 1 / (r : ℝ) + ε / 2 ≤ 1 := by linarith
  -- `k ^ 2 ≥ ε n ^ 2 / 2 - n`
  have sq : ε / 2 * n ^ 2 - n ≤ (#T : ℝ) ^ 2 := by
    have a : (1 - 1 / (r : ℝ) + ε / 2) * n ≤ n := mul_le_of_le_one_left n0 c1
    have b : 0 ≤ (1 - 1 / (r : ℝ) + ε / 2) * (#T * (#T + 1)) := by positivity
    nlinarith
  have : (m : ℝ) ^ 2 ≤ (#T : ℝ) ^ 2 := by nlinarith
  exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp this

/-- Step 3. A colouring of `H` tells where to put its vertices. -/
lemma contains {W : Type*} [Fintype W] (H : SimpleGraph W) {k : ℕ} (c : H.Coloring (Fin k))
    (A : Fin k → Finset V) (card : ∀ i, #(A i) = Fintype.card W)
    (adj : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y) : H ⊑ G := by
  let e (i : Fin k) : W ≃ A i := Fintype.equivOfCardEq (by simp [card])
  refine ⟨⟨⟨fun w => e (c w) w, fun {v w} h =>
    (adj _ _ (c.valid h)).2 _ (e _ v).2 _ (e _ w).2⟩, fun v w h => ?_⟩⟩
  have h : (e (c v) v : V) = e (c w) w := h
  by_cases eq : c v = c w
  · rw [eq] at h
    exact (e _).injective (Subtype.ext h)
  · exact (disjoint_left.mp (adj _ _ eq).1 (e _ v).2 (h ▸ (e _ w).2)).elim

/-- Step 3. The graph of Turán with `r` groups does not contain `H`, and it has at least
`(1 - 1 / r) n ^ 2 / 2 - n / 2` edges. -/
lemma turanLower {W : Type*} (H : SimpleGraph W) (r n : ℕ) (hr : 1 ≤ r) (no : ¬H.Colorable r) :
    (1 - 1 / (r : ℝ)) * n ^ 2 - n ≤ 2 * extremalNumber n H := by
  obtain ⟨c, hc⟩ := TuranWeights.exists_even n r hr
  have free : H.Free (TuranWeights.groups c) := fun ⟨f⟩ =>
    no ⟨Coloring.mk (fun w => c (f w)) fun {v w} h => f.toHom.map_adj h⟩
  have ex := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_fin] at ex
  have sq := TuranWeights.levelSquares _ hc n (by rw [TuranWeights.sizes, Fintype.card_fin])
  have form := TuranWeights.groupEdges c
  rw [Fintype.card_fin] at form
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have sq' : (∑ i, (TuranWeights.size c i : ℝ) ^ 2) +
      r * ((n / r : ℕ) * ((n / r : ℕ) + 1)) = (2 * (n / r : ℕ) + 1) * n := by exact_mod_cast sq
  have form' : (2 : ℝ) * #(TuranWeights.groups c).edgeFinset +
      ∑ i, (TuranWeights.size c i : ℝ) ^ 2 = n ^ 2 := by exact_mod_cast form
  have ex' : (#(TuranWeights.groups c).edgeFinset : ℝ) ≤ extremalNumber n H := by
    exact_mod_cast ex
  have q0 : (0 : ℝ) ≤ (n / r : ℕ) := Nat.cast_nonneg _
  generalize ((n / r : ℕ) : ℝ) = q at sq' q0
  have square : 0 ≤ (n - r * q) ^ 2 / r := by positivity
  have expand : (n - r * q) ^ 2 / (r : ℝ) = 1 / r * n ^ 2 - 2 * n * q + r * q ^ 2 := by
    field_simp
    ring
  have rq : 0 ≤ (r : ℝ) * q := by positivity
  nlinarith

/-- Step 3: part (b), for the extremal number, the greatest number of
edges of a graph with `n` vertices that does not contain `H`. -/
theorem limit {W : Type*} [Fintype W] (H : SimpleGraph W) (edge : H ≠ ⊥) (χ : ℕ)
    (hχ : H.chromaticNumber = χ) :
    Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / ((n : ℝ) ^ 2 / 2)) atTop
      (𝓝 (1 - 1 / ((χ : ℝ) - 1))) := by
  have col : H.Colorable χ := chromaticNumber_le_iff_colorable.mp hχ.le
  have least (k : ℕ) (h : H.Colorable k) : χ ≤ k := by
    have := chromaticNumber_le_iff_colorable.mpr h
    rw [hχ] at this
    exact_mod_cast this
  obtain ⟨a, b, ab⟩ := ne_bot_iff_exists_adj.mp edge
  have two : 2 ≤ χ := by
    by_contra! h
    obtain ⟨c⟩ := col.mono (Nat.le_of_lt_succ h)
    exact c.valid ab (Subsingleton.elim _ _)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ χ)
  have hr : 1 ≤ r := by omega
  have no : ¬H.Colorable r := fun h => by have := least r h; omega
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have t1 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have r1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one r0]; exact_mod_cast hr
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - 1 / (r : ℝ) - x))
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have mn : (m : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have h := hm.trans_le mn
    rw [div_lt_iff₀ (by linarith)] at h
    have low := turanLower H r n hr no
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨m, hm⟩ := erdosStone.{0} r _ hr t1 ((x - (1 - 1 / r)) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have up : (extremalNumber n H : ℝ) ≤
        (1 - 1 / r + (x - (1 - 1 / r)) / 2) * ((n : ℝ) ^ 2 / 2) := by
      have c0 : 0 ≤ 1 - 1 / (r : ℝ) + (x - (1 - 1 / r)) / 2 := by linarith
      have := (extremalNumber_le_iff_of_nonneg (V := Fin n) H
        (m := (1 - 1 / (r : ℝ) + (x - (1 - 1 / r)) / 2) * ((n : ℝ) ^ 2 / 2)) (by positivity)).mpr
        fun G _ free => by
          by_contra! many
          obtain ⟨A, card, adj⟩ := hm (Fin n) G (by simpa using (le_max_left _ _).trans hn)
            (by rw [Fintype.card_fin]; convert many.le)
          exact free (contains G H col.some A card adj)
      rwa [Fintype.card_fin] at this
    rw [div_lt_iff₀ (by positivity)]
    refine up.trans_lt ?_
    gcongr
    linarith

/-- comb.extremal.erdos-stone.proof, parts (a) and (b). -/
theorem bothParts :
    (∀ r t : ℕ, 1 ≤ r → 1 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
        (1 - 1 / r + ε) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ #G.edgeFinset →
        ∃ A : Fin (r + 1) → Finset V, (∀ i, #(A i) = t) ∧
          ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y) ∧
    (∀ (W : Type u) [Fintype W] (H : SimpleGraph W), H ≠ ⊥ → ∀ χ : ℕ, H.chromaticNumber = χ →
      Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / ((n : ℝ) ^ 2 / 2)) atTop
        (𝓝 (1 - 1 / ((χ : ℝ) - 1)))) :=
  ⟨erdosStone, fun _ _ H edge χ hχ => limit H edge χ hχ⟩
end Arche.Lessons.Extremal.ErdosStone
