import Arche.Lessons.Partitions.Exponential
import Arche.Lessons.Counting.Signs
import Arche.Lessons.Species.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The numbers of connected graphs: their recursion by the component of the last vertex, their
exponential series, the share of the graphs that are not connected, and the graphs without a vertex
of degree `0`.
-/

namespace Arche.Lessons.Next.N7Series.Connected
open Finset SimpleGraph
open scoped Classical

/-- The number `c n` of connected graphs with the vertices `Fin n`. -/
noncomputable def conn (n : ℕ) : ℕ := Nat.card {G : SimpleGraph (Fin n) // G.Connected}

section Cut
variable {V : Type} [Fintype V]

/-- There are `2 ^ (n choose 2)` graphs with `n` given vertices. -/
lemma card_graphs (V : Type) [Finite V] :
    Nat.card (SimpleGraph V) = 2 ^ (Nat.card V).choose 2 := by
  rw [← Species.Connected.count_graphs, ← Species.Connected.graphs.card_str V]
  rfl

lemma card_conn (V : Type) [Finite V] :
    Nat.card {G : SimpleGraph V // G.Connected} = conn (Nat.card V) :=
  Species.Connected.connected.card_str V

/-- No edge of `G` leads from `A` to the rest. -/
def Cut (A : Finset V) (G : SimpleGraph V) : Prop := ∀ x ∈ A, ∀ y ∉ A, ¬G.Adj x y

/-- A graph without an edge between `A` and the rest is a graph on `A` and a graph on the rest. -/
def cutEquiv (A : Finset V) :
    {G : SimpleGraph V // Cut A G} ≃ SimpleGraph {x // x ∈ A} × SimpleGraph {x // x ∉ A} where
  toFun G := (G.1.comap Subtype.val, G.1.comap Subtype.val)
  invFun p := ⟨{
      Adj x y := (∃ hx hy, p.1.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨ ∃ hx hy, p.2.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨by
        rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
        · exact Or.inl ⟨hy, hx, h.symm⟩
        · exact Or.inr ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨by
        rintro x (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩) <;> exact h.ne rfl⟩ }, by
    rintro x hx y hy (⟨_, h, _⟩ | ⟨h, _, _⟩)
    · exact hy h
    · exact h hx⟩
  left_inv G := by
    refine Subtype.ext (SimpleGraph.ext (funext₂ fun x y => propext ⟨?_, fun h => ?_⟩))
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
    · by_cases hx : x ∈ A
      · exact Or.inl ⟨hx, by_contra fun hy => G.2 x hx y hy h, h⟩
      · exact Or.inr ⟨hx, fun hy => G.2 y hy x hx h.symm, h⟩
  right_inv p := by
    refine Prod.ext (SimpleGraph.ext (funext₂ fun x y => propext ⟨?_, fun h => ?_⟩))
      (SimpleGraph.ext (funext₂ fun x y => propext ⟨?_, fun h => ?_⟩))
    · rintro (⟨_, _, h⟩ | ⟨h, _, _⟩)
      · exact h
      · exact absurd x.2 h
    · exact Or.inl ⟨x.2, y.2, h⟩
    · rintro (⟨h, _, _⟩ | ⟨_, _, h⟩)
      · exact absurd h x.2
      · exact h
    · exact Or.inr ⟨x.2, y.2, h⟩

omit [Fintype V] in
lemma card_in (A : Finset V) : Nat.card {x // x ∈ A} = #A := by simp

lemma card_out (A : Finset V) : Nat.card {x // x ∉ A} = Fintype.card V - #A := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]

omit [Fintype V] in
/-- A walk that starts in `A` stays in `A`. -/
lemma stay {A : Finset V} {G : SimpleGraph V} (h : Cut A G) {x y : V} (r : G.Reachable x y)
    (hx : x ∈ A) : ∃ hy : y ∈ A,
      (G.comap (Subtype.val : {x // x ∈ A} → V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact ⟨hx, .rfl⟩
  | @cons x z y e w ih =>
    have hz : z ∈ A := by_contra fun hz => h x hx z hz e
    obtain ⟨hy, r⟩ := ih hz
    exact ⟨hy, (Adj.reachable (G := G.comap (Subtype.val : {x // x ∈ A} → V))
      (u := ⟨x, hx⟩) (v := ⟨z, hz⟩) e).trans r⟩

/-- The vertices of the component of `v`. -/
noncomputable def comp (v : V) (G : SimpleGraph V) : Finset V := univ.filter (G.Reachable v)

lemma mem_comp {v x : V} {G : SimpleGraph V} : x ∈ comp v G ↔ G.Reachable v x := by simp [comp]

lemma cut_comp (v : V) (G : SimpleGraph V) : Cut (comp v G) G := fun _ hx _ hy e =>
  hy (mem_comp.mpr ((mem_comp.mp hx).trans e.reachable))

/-- `A` is the component of `v` if and only if no edge leaves `A` and `G` is connected on `A`. -/
lemma comp_eq_iff {v : V} {A : Finset V} (hv : v ∈ A) (G : SimpleGraph V) :
    comp v G = A ↔ Cut A G ∧ (G.comap (Subtype.val : {x // x ∈ A} → V)).Connected := by
  constructor
  · rintro rfl
    refine ⟨cut_comp v G, ?_⟩
    have : Nonempty {x // x ∈ comp v G} := ⟨⟨v, hv⟩⟩
    exact ⟨fun x y =>
      (stay (cut_comp v G) ((mem_comp.mp x.2).symm.trans (mem_comp.mp y.2)) x.2).2⟩
  · rintro ⟨c, h⟩
    ext x
    rw [mem_comp]
    refine ⟨fun r => (stay c r hv).1, fun hx => ?_⟩
    exact (h.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map (⟨Subtype.val, fun e => e⟩ : G.comap Subtype.val →g G)

/-- Connected graphs on the component, and any graph on the other vertices. -/
lemma card_comp {v : V} {A : Finset V} (hv : v ∈ A) :
    Nat.card {G : SimpleGraph V // comp v G = A} =
      conn #A * 2 ^ (Fintype.card V - #A).choose 2 := by
  let q : SimpleGraph V → Prop := fun G => (G.comap (Subtype.val : {x // x ∈ A} → V)).Connected
  have e : {G : SimpleGraph V // comp v G = A} ≃
      {H : SimpleGraph {x // x ∈ A} // H.Connected} × SimpleGraph {x // x ∉ A} :=
    (Equiv.subtypeEquivRight (comp_eq_iff hv)).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (Cut A) q).symm.trans <|
        ((cutEquiv A).subtypeEquiv fun G => Iff.rfl).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun H : SimpleGraph {x // x ∈ A} => H.Connected))
  rw [Nat.card_congr e, Nat.card_prod, card_conn, card_graphs, card_in, card_out]

lemma card_cut (A : Finset V) : Nat.card {G : SimpleGraph V // Cut A G} =
    2 ^ (#A).choose 2 * 2 ^ (Fintype.card V - #A).choose 2 := by
  rw [Nat.card_congr (cutEquiv A), Nat.card_prod, card_graphs, card_graphs, card_in, card_out]

end Cut

/-! ### `comb.series.connected-graphs` -/

/-- Step 1: sort the graphs by the component of the last vertex. -/
lemma recursion (n : ℕ) : 2 ^ (n + 1).choose 2 =
    ∑ k ∈ range (n + 1), n.choose k * conn (k + 1) * 2 ^ (n - k).choose 2 := by
  let v := Fin.last n
  let F : Finset (Fin (n + 1)) → ℕ := fun A => Nat.card {G // comp v G = A}
  have h₁ : 2 ^ (n + 1).choose 2 = ∑ A, F A := by
    have h := card_graphs (Fin (n + 1))
    rw [Nat.card_fin] at h
    rw [← h, ← Nat.card_congr (Equiv.sigmaFiberEquiv (comp v)), Nat.card_sigma]
  have h₂ (A) (hA : v ∉ A) : F A = 0 := by
    have : IsEmpty {G // comp v G = A} := ⟨fun G => hA (G.2 ▸ mem_comp.mpr .rfl)⟩
    exact Nat.card_of_isEmpty
  have h₃ : ∑ A, F A = ∑ B ∈ (univ.erase v).powerset, F (insert v B) := by
    rw [← powerset_univ, ← insert_erase (mem_univ v), sum_powerset_insert (notMem_erase v _),
      insert_erase (mem_univ v), sum_eq_zero, zero_add]
    exact fun B hB => h₂ B fun hv => notMem_erase v _ (mem_powerset.mp hB hv)
  have h₄ : ∀ B ∈ (univ.erase v).powerset, F (insert v B) =
      (fun k => conn (k + 1) * 2 ^ (n - k).choose 2) #B := by
    intro B hB
    have hv : v ∉ B := fun hv => notMem_erase v _ (mem_powerset.mp hB hv)
    simp only [F]
    rw [card_comp (mem_insert_self v B), card_insert_of_notMem hv, Fintype.card_fin,
      Nat.add_sub_add_right]
  rw [h₁, h₃, sum_congr rfl h₄,
    sum_powerset_apply_card (fun k => conn (k + 1) * 2 ^ (n - k).choose 2), card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_assoc]

/-- Step 2: the term with `k = n` is `c (n+1)`, and the others contain only earlier numbers. -/
lemma determined {c d : ℕ → ℕ}
    (hc : ∀ n, 2 ^ (n + 1).choose 2 = ∑ k ∈ range (n + 1), n.choose k * c (k + 1) * 2 ^ (n - k).choose 2)
    (hd : ∀ n, 2 ^ (n + 1).choose 2 = ∑ k ∈ range (n + 1), n.choose k * d (k + 1) * 2 ^ (n - k).choose 2)
    (n : ℕ) : c (n + 1) = d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := (hc n).symm.trans (hd n)
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]] at h
    simpa using Nat.add_left_cancel h

lemma values : conn 1 = 1 ∧ conn 2 = 1 ∧ conn 3 = 4 ∧ conn 4 = 38 ∧ conn 5 = 728 := by
  have r₀ := recursion 0
  have r₁ := recursion 1
  have r₂ := recursion 2
  have r₃ := recursion 3
  have r₄ := recursion 4
  simp [sum_range_succ, Nat.choose] at r₀ r₁ r₂ r₃ r₄
  omega

/-- The exponential series of the graphs. -/
noncomputable def graphSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => 2 ^ n.choose 2 / n.factorial

/-- The exponential series of the connected graphs, without a constant term. -/
noncomputable def connSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (conn n : ℚ) / n.factorial

open Partitions in
/-- Step 3: divide the vertices into the components, use the exponential formula, and take the
logarithm. -/
lemma series_log : connSeries = ExpLog.L graphSeries := by
  have c (n : ℕ) : Exponential.connectedCount n = if n = 0 then 0 else (conn n : ℚ) := by
    split_ifs with h
    · subst h
      have : IsEmpty (Exponential.Conn (Fin 0)) := ⟨fun G => G.property.nonempty.elim Fin.elim0⟩
      simp [Exponential.connectedCount]
    · rw [Exponential.connectedCount, conn, Nat.card_eq_fintype_card]
  have e₁ : Exponential.egf Exponential.connectedCount = connSeries := by
    ext n
    rw [Exponential.egf, connSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, c]
    split_ifs <;> simp [Exponential.invFact, div_eq_mul_inv]
  have e₂ : Exponential.egf (Exponential.total Exponential.connectedCount) = graphSeries := by
    ext n
    rw [Exponential.graphTotal, Exponential.egf, graphSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, Exponential.graphs, Nat.choose_two_right]
    simp [Exponential.invFact, div_eq_mul_inv]
  have z : PowerSeries.constantCoeff connSeries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, connSeries, PowerSeries.coeff_mk]; simp
  have h := Exponential.exponential Exponential.connectedCount (by rw [c]; simp)
  rw [e₁, e₂] at h
  rw [h]
  exact (ExpLog.inverse (D := 1) z (by simp)).2.2.1.symm

/-- `comb.series.connected-graphs.proof`. The number of all graphs, the recursion (a), which
determines the numbers of the connected graphs, their first values, and the logarithm (b). -/
theorem connectedGraphs :
    (∀ n, Nat.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2) ∧
    (∀ n, 2 ^ (n + 1).choose 2 =
      ∑ k ∈ range (n + 1), n.choose k * conn (k + 1) * 2 ^ (n - k).choose 2) ∧
    (∀ c : ℕ → ℕ, (∀ n, 2 ^ (n + 1).choose 2 =
      ∑ k ∈ range (n + 1), n.choose k * c (k + 1) * 2 ^ (n - k).choose 2) →
      ∀ n, 1 ≤ n → c n = conn n) ∧
    (conn 1 = 1 ∧ conn 2 = 1 ∧ conn 3 = 4 ∧ conn 4 = 38 ∧ conn 5 = 728) ∧
    connSeries = Partitions.ExpLog.L graphSeries := by
  refine ⟨fun n => by rw [card_graphs, Nat.card_fin], recursion, fun c hc n hn => ?_, values,
    series_log⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact determined hc recursion m

/-! ### `comb.series.almost-connected` -/

lemma choose_two_add (k m : ℕ) : (k + m).choose 2 = k.choose 2 + m.choose 2 + k * m := by
  have step (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, step, ih, step]; ring

/-- Step 1: the share of the graphs without an edge between `A` and the rest. -/
lemma share_cut {n : ℕ} (A : Finset (Fin n)) :
    (Nat.card {G : SimpleGraph (Fin n) // Cut A G} : ℝ) / 2 ^ n.choose 2 =
      ((2 : ℝ) ^ (#A * (n - #A)))⁻¹ := by
  have h : #A ≤ n := (card_le_univ A).trans (Fintype.card_fin n).le
  have e := choose_two_add #A (n - #A)
  rw [Nat.add_sub_cancel' h] at e
  rw [card_cut, Fintype.card_fin, e, pow_add, pow_add, Nat.cast_mul]
  push_cast
  field_simp

/-- In a graph that is not connected some component has at most half of the vertices. -/
lemma small_component {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} (h : ¬G.Connected) :
    ∃ x, 1 ≤ #(comp x G) ∧ 2 * #(comp x G) ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : ∃ x y, ¬G.Reachable x y := by
    by_contra! p
    exact h ⟨p⟩
  obtain ⟨x, y, r⟩ := this
  have one (z) : 1 ≤ #(comp z G) := card_pos.mpr ⟨z, mem_comp.mpr .rfl⟩
  have d : Disjoint (comp x G) (comp y G) := disjoint_left.mpr fun z hx hy =>
    r ((mem_comp.mp hx).trans (mem_comp.mp hy).symm)
  have c := (card_union_of_disjoint d).symm.trans_le
    ((card_le_univ _).trans (Fintype.card_fin n).le)
  by_cases l : 2 * #(comp x G) ≤ n
  · exact ⟨x, one x, l⟩
  · exact ⟨y, one y, by omega⟩

/-- The number `q = n 2 ^ (-n/2)`. -/
noncomputable def q (n : ℕ) : ℝ := n * 2 ^ (-(n : ℝ) / 2)

lemma q_nonneg (n : ℕ) : 0 ≤ q n := by unfold q; positivity

lemma q_sq (n : ℕ) : q n ^ 2 = (n : ℝ) ^ 2 / 2 ^ n := by
  rw [q, mul_pow, ← Real.rpow_natCast (2 ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
    show -(n : ℝ) / 2 * (2 : ℕ) = -n by push_cast; ring, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, div_eq_mul_inv]

lemma q_lt_one {n : ℕ} (hn : 5 ≤ n) : q n < 1 := by
  have h : n ^ 2 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  have h' : (n : ℝ) ^ 2 < 2 ^ n := by exact_mod_cast h
  have : q n ^ 2 < 1 := by rw [q_sq, div_lt_one (by positivity)]; exact h'
  exact (sq_lt_one_iff₀ (q_nonneg n)).mp this

lemma q_tendsto : Filter.Tendsto q Filter.atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (r := 2) (by norm_num)
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun n => ?_
  rw [Function.comp_apply, ← q_sq, Real.sqrt_sq (q_nonneg n)]

/-- Step 2: one summand of the bound. -/
lemma term_le {n k : ℕ} (h : 2 * k ≤ n) :
    (n.choose k : ℝ) * ((2 : ℝ) ^ (k * (n - k)))⁻¹ ≤ q n ^ k := by
  rw [q, mul_pow]
  refine mul_le_mul (by exact_mod_cast Nat.choose_le_pow n k) ?_ (by positivity) (by positivity)
  rw [mul_comm k, pow_mul, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub (by omega)]
  have : (2 : ℝ) * k ≤ n := by exact_mod_cast h
  linarith

/-- `comb.series.almost-connected.proof`. For `n ≥ 5` we have `q < 1`, the share of the graphs that
are not connected is at most `q / (1 - q)`, and this bound tends to `0`. -/
theorem almostConnected :
    (∀ n, 5 ≤ n → q n < 1 ∧
      (Nat.card {G : SimpleGraph (Fin n) // ¬G.Connected} : ℝ) /
        Nat.card (SimpleGraph (Fin n)) ≤ q n / (1 - q n)) ∧
    (∀ n, Nat.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2) ∧
    Filter.Tendsto (fun n => q n / (1 - q n)) Filter.atTop (nhds 0) := by
  have total (n) : Nat.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
    rw [card_graphs, Nat.card_fin]
  refine ⟨fun n hn => ⟨q_lt_one hn, ?_⟩, total, ?_⟩
  · let F := (univ : Finset (Finset (Fin n))).filter fun A => 1 ≤ #A ∧ 2 * #A ≤ n
    have cover : Nat.card {G : SimpleGraph (Fin n) // ¬G.Connected} ≤
        ∑ A ∈ F, Nat.card {G : SimpleGraph (Fin n) // Cut A G} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (card_le_card fun G hG => ?_).trans card_biUnion_le
      obtain ⟨x, h₁, h₂⟩ := small_component (by omega) (mem_filter.mp hG).2
      exact mem_biUnion.mpr ⟨comp x G, mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩,
        mem_filter.mpr ⟨mem_univ _, cut_comp x G⟩⟩
    let w : ℕ → ℝ := fun k => if 1 ≤ k ∧ 2 * k ≤ n then ((2 : ℝ) ^ (k * (n - k)))⁻¹ else 0
    have q0 := q_nonneg n
    have q1 := q_lt_one hn
    calc (Nat.card {G : SimpleGraph (Fin n) // ¬G.Connected} : ℝ) / Nat.card (SimpleGraph (Fin n))
        ≤ (∑ A ∈ F, (Nat.card {G : SimpleGraph (Fin n) // Cut A G} : ℝ)) / 2 ^ n.choose 2 := by
          rw [total]
          push_cast
          exact div_le_div_of_nonneg_right (by exact_mod_cast cover) (by positivity)
      _ = ∑ A ∈ (univ : Finset (Fin n)).powerset, w #A := by
          rw [sum_div, sum_filter, powerset_univ]
          refine sum_congr rfl fun A _ => ?_
          simp only [w, share_cut]
      _ = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * w k := by
          rw [sum_powerset_apply_card, card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
      _ ≤ ∑ k ∈ range (n + 1), if k = 0 then 0 else q n ^ k := by
          refine sum_le_sum fun k _ => ?_
          simp only [w]
          split_ifs with h₁ h₂ h₂
          · omega
          · exact term_le h₁.2
          · simp
          · rw [mul_zero]; positivity
      _ = q n * ∑ k ∈ range n, q n ^ k := by
          rw [sum_range_succ', mul_sum]
          simp [pow_succ']
      _ ≤ q n / (1 - q n) := by
          rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one q0 q1]
          exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one q0 q1).sum_le_tsum _
            fun k _ => pow_nonneg q0 k) q0
  · have := q_tendsto.div (tendsto_const_nhds (x := (1 : ℝ)).sub q_tendsto) (by norm_num)
    rw [sub_zero, div_one] at this
    exact this

/-! ### `comb.series.false-pieces` -/
section FalsePieces
open Species.Shared PowerSeries

/-- One structure on each set with at most one element, and none on a larger set. -/
def atMostOne : Joyal := ⟨fun U _ => PLift (Nat.card U ≤ 1),
  fun σ a => ⟨(Nat.card_congr σ.symm).trans_le a.1⟩,
  fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The numbers `c n` with `∑ c n X ^ n / n! = log (∑ a n X ^ n / n!)`. -/
noncomputable def pieces (a : ℕ → ℕ) (n : ℕ) : ℚ :=
  n.factorial * coeff n (Partitions.ExpLog.L (mk fun n => (a n : ℚ) / n.factorial))

/-- `comb.series.false-pieces.witness`. For the structures that exist only on sets with at most one
element the series is `1 + X`, its logarithm has the coefficients `(-1) ^ (n+1) / n`, and `c 2 = -1`.
So the claim that all `c n` are integers `≥ 0` is false, already for `n = 2`. The inequality
`a 1 ^ 2 ≤ a 2`, which holds if structures can be put next to each other, is false here. -/
theorem falsePieces :
    ¬(∀ F : Joyal, F.count 0 = 1 → ∀ n, 1 ≤ n → ∃ m : ℕ, pieces F.count n = m) ∧
    atMostOne.count 0 = 1 ∧ atMostOne.count 1 = 1 ∧ (∀ n, 2 ≤ n → atMostOne.count n = 0) ∧
    (mk fun n => (atMostOne.count n : ℚ) / n.factorial) = 1 + X ∧
    (∀ n, coeff n (Partitions.ExpLog.L (1 + X : PowerSeries ℚ)) =
      if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n) ∧
    pieces atMostOne.count 2 = -1 ∧ ¬atMostOne.count 1 ^ 2 ≤ atMostOne.count 2 := by
  have one (n : ℕ) (h : n ≤ 1) : atMostOne.count n = 1 := by
    have : Unique (atMostOne.Str (Fin n)) := ⟨⟨⟨by simpa using h⟩⟩, fun _ => rfl⟩
    exact Nat.card_unique
  have zero (n : ℕ) (h : 2 ≤ n) : atMostOne.count n = 0 := by
    have : IsEmpty (atMostOne.Str (Fin n)) := ⟨fun a => by
      have := a.1
      rw [Nat.card_fin] at this
      omega⟩
    exact Nat.card_of_isEmpty
  have series : (mk fun n => (atMostOne.count n : ℚ) / n.factorial) = 1 + X := by
    ext n
    rw [coeff_mk, map_add, coeff_one, coeff_X]
    match n with
    | 0 => simp [one]
    | 1 => simp [one]
    | n + 2 => simp [zero (n + 2) (by omega)]
  have log (n : ℕ) : coeff n (Partitions.ExpLog.L (1 + X : PowerSeries ℚ)) =
      if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n := by
    rw [Partitions.ExpLog.L, add_sub_cancel_left, ← map_algebraMap_eq_subst_X, coeff_map, coeff_log]
    simp
  have two : pieces atMostOne.count 2 = -1 := by
    rw [pieces, series, log]; norm_num [Nat.factorial]
  refine ⟨fun h => ?_, one 0 (by norm_num), one 1 le_rfl, zero, series, log, two, ?_⟩
  · obtain ⟨m, hm⟩ := h atMostOne (one 0 (by norm_num)) 2 (by norm_num)
    rw [two] at hm
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [one 1 le_rfl, zero 2 le_rfl]; norm_num

end FalsePieces

/-! ### `x.comb.series.nobody-alone` -/

/-- The number of graphs with the vertices `Fin n` that have no vertex of degree `0`. -/
noncomputable def busy (n : ℕ) : ℕ := Nat.card {G : SimpleGraph (Fin n) // ∀ v, G.degree v ≠ 0}

section Busy
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma degree_ne (G : SimpleGraph V) (v : V) : G.degree v ≠ 0 ↔ ∃ w, G.Adj v w := by
  rw [← Nat.pos_iff_ne_zero, degree_pos_iff_exists_adj]

/-- If the vertices of `S` have the degree `0`, the others carry any graph. -/
lemma card_isolated (S : Finset V) :
    Nat.card {G : SimpleGraph V // ∀ v ∈ S, G.degree v = 0} =
      2 ^ (Fintype.card V - #S).choose 2 := by
  have e (G : SimpleGraph V) : (∀ v ∈ S, G.degree v = 0) ↔
      Cut S G ∧ G.comap (Subtype.val : {x // x ∈ S} → V) = ⊥ := by
    have d (v) : G.degree v = 0 ↔ ∀ w, ¬G.Adj v w := by
      rw [← not_iff_not, ← ne_eq, degree_ne]; push Not; rfl
    simp only [d]
    constructor
    · exact fun h => ⟨fun x hx y _ => h x hx y,
        SimpleGraph.ext (funext₂ fun x y => eq_false (h x x.2 y))⟩
    · rintro ⟨c, b⟩ v hv w a
      by_cases hw : w ∈ S
      · have : (G.comap (Subtype.val : {x // x ∈ S} → V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ := a
        rw [b] at this
        exact this
      · exact c v hv w hw a
  let q : SimpleGraph V → Prop := fun G => G.comap (Subtype.val : {x // x ∈ S} → V) = ⊥
  have f : {G : SimpleGraph V // ∀ v ∈ S, G.degree v = 0} ≃
      {H : SimpleGraph {x // x ∈ S} // H = ⊥} × SimpleGraph {x // x ∉ S} :=
    (Equiv.subtypeEquivRight e).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (Cut S) q).symm.trans <|
        ((cutEquiv S).subtypeEquiv fun G => Iff.rfl).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun H : SimpleGraph {x // x ∈ S} => H = ⊥))
  rw [Nat.card_congr f, Nat.card_prod, Nat.card_unique, one_mul, card_graphs, card_out]

/-- Step 1: inclusion and exclusion over the vertices of degree `0`. -/
lemma busy_eq (n : ℕ) : (busy n : ℤ) =
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * n.choose k * 2 ^ (n - k).choose 2 := by
  have h := Counting.Signs.singleElements (univ : Finset (SimpleGraph (Fin n)))
    (univ : Finset (Fin n)) fun v => univ.filter fun G => G.degree v = 0
  have l : #((univ : Finset (SimpleGraph (Fin n))).filter (Counting.Signs.avoids univ
      fun v => univ.filter fun G => G.degree v = 0)) = busy n := by
    rw [busy, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext G
    simp [Counting.Signs.avoids]
  have m (I : Finset (Fin n)) : #((univ : Finset (SimpleGraph (Fin n))).filter
      (Counting.Signs.inside (fun v => univ.filter fun G => G.degree v = 0) I)) =
        2 ^ (n - #I).choose 2 := by
    have := card_isolated I
    rw [Fintype.card_fin] at this
    rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext G
    simp [Counting.Signs.inside]
  rw [Counting.Signs.formula, l] at h
  simp only [m] at h
  rw [h, sum_powerset_apply_card (fun k => (-1 : ℤ) ^ k * ((2 ^ (n - k).choose 2 : ℕ) : ℤ)),
    card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  push_cast [nsmul_eq_mul]
  ring

omit [DecidableEq V] in
/-- In a connected graph with at least two vertices no vertex has the degree `0`. -/
lemma busy_of_connected [Nontrivial V] {G : SimpleGraph V} (h : G.Connected) (v : V) :
    G.degree v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons e _ => exact (degree_ne G v).mpr ⟨_, e⟩

omit [DecidableEq V] in
/-- A nonempty set of vertices without an edge to the rest has at least two elements. -/
lemma two_le {G : SimpleGraph V} (hG : ∀ v, G.degree v ≠ 0) {A : Finset V} (h : Cut A G) {v : V}
    (hv : v ∈ A) : 2 ≤ #A := by
  obtain ⟨w, e⟩ := (degree_ne G v).mp (hG v)
  exact one_lt_card.mpr ⟨v, hv, w, by_contra fun hw => h v hv w hw e, e.ne⟩

lemma cut_compl {G : SimpleGraph V} {A : Finset V} (h : Cut A G) : Cut Aᶜ G := fun x hx y hy e =>
  h y (by simpa using hy) x (by simpa using hx) e.symm

/-- If a graph without a vertex of degree `0` is not connected, a component and the rest have at
least two vertices each. -/
lemma sizes {G : SimpleGraph V} (hG : ∀ v, G.degree v ≠ 0) (h : ¬G.Connected) (v : V) :
    2 ≤ #(comp v G) ∧ 2 ≤ #(comp v G)ᶜ := by
  refine ⟨two_le hG (cut_comp v G) (mem_comp.mpr .rfl), ?_⟩
  have : ∃ w, w ∉ comp v G := by
    by_contra! a
    have : Nonempty V := ⟨v⟩
    exact h ⟨fun x y => (mem_comp.mp (a x)).symm.trans (mem_comp.mp (a y))⟩
  obtain ⟨w, hw⟩ := this
  exact two_le hG (cut_compl (cut_comp v G)) (mem_compl.mpr hw)

/-- The graph whose edges are the pairs inside `A` and the pairs outside `A`. If `A` and the rest
have two elements each, it consists of two separate edges. -/
def twoPairs (A : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∈ A ↔ y ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma eq_twoPairs {G : SimpleGraph V} (hG : ∀ v, G.degree v ≠ 0) {A : Finset V} (h : Cut A G)
    (h₁ : #A = 2) (h₂ : #Aᶜ = 2) : G = twoPairs A := by
  have side {B : Finset V} (hB : Cut B G) (c : #B = 2) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
      (ne : x ≠ y) : G.Adj x y := by
    obtain ⟨z, e⟩ := (degree_ne G x).mp (hG x)
    have hz : z ∈ B := by_contra fun hz => hB x hx z hz e
    have : z = y := by
      by_contra zy
      have t := card_le_card (show {x, y, z} ⊆ B by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption)
      rw [card_eq_three.mpr ⟨x, y, z, ne, e.ne, Ne.symm zy, rfl⟩] at t
      omega
    exact this ▸ e
  refine SimpleGraph.ext (funext₂ fun x y => propext ⟨fun e => ⟨e.ne, fun hx => ?_, fun hy => ?_⟩, ?_⟩)
  · exact by_contra fun hy => h x hx y hy e
  · exact by_contra fun hx => h y hy x hx e.symm
  · rintro ⟨ne, i⟩
    by_cases hx : x ∈ A
    · exact side h h₁ hx (i.mp hx) ne
    · exact side (cut_compl h) h₂ (mem_compl.mpr hx) (mem_compl.mpr fun hy => hx (i.mpr hy)) ne

end Busy

/-- Step 2 for three vertices. -/
lemma three (G : SimpleGraph (Fin 3)) : (∀ v, G.degree v ≠ 0) ↔ G.Connected := by
  refine ⟨fun hG => by_contra fun h => ?_, busy_of_connected⟩
  have s := sizes hG h 0
  have := card_add_card_compl (comp 0 G)
  rw [Fintype.card_fin] at this
  omega

/-- Step 2 for four vertices: the graphs with two separate edges. -/
lemma four (G : SimpleGraph (Fin 4)) : ((∀ v, G.degree v ≠ 0) ∧ ¬G.Connected) ↔
    ∃ A : Finset (Fin 4), 0 ∈ A ∧ #A = 2 ∧ twoPairs A = G := by
  constructor
  · rintro ⟨hG, h⟩
    have s := sizes hG h 0
    have := card_add_card_compl (comp 0 G)
    rw [Fintype.card_fin] at this
    exact ⟨comp 0 G, mem_comp.mpr .rfl, by omega,
      (eq_twoPairs hG (cut_comp 0 G) (by omega) (by omega)).symm⟩
  · rintro ⟨A, h₀, c, rfl⟩
    have c' : #Aᶜ = 2 := by rw [card_compl, c]; rfl
    refine ⟨fun v => (degree_ne _ v).mpr ?_, fun h => ?_⟩
    · by_cases hv : v ∈ A
      · obtain ⟨w, hw, ne⟩ := exists_mem_ne (by omega : 1 < #A) v
        exact ⟨w, ne.symm, by simp [hv, hw]⟩
      · obtain ⟨w, hw, ne⟩ := exists_mem_ne (by omega : 1 < #Aᶜ) v
        exact ⟨w, ne.symm, by simp [hv, mem_compl.mp hw]⟩
    · obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #Aᶜ)
      have cut : Cut A (twoPairs A) := fun x hx y hy e => hy (e.2.mp hx)
      exact mem_compl.mp hw (stay cut (h.preconnected 0 w) h₀).1

/-- There are three ways to divide four vertices into two pairs. -/
lemma card_four :
    Nat.card {G : SimpleGraph (Fin 4) // (∀ v, G.degree v ≠ 0) ∧ ¬G.Connected} = 3 := by
  have inj : Set.InjOn (twoPairs (V := Fin 4))
      ((univ : Finset (Finset (Fin 4))).filter fun A => 0 ∈ A ∧ #A = 2) := by
    intro A hA B hB e
    have hA := (mem_filter.mp hA).2.1
    have hB := (mem_filter.mp hB).2.1
    ext x
    by_cases h : 0 = x
    · subst h; exact iff_of_true hA hB
    · have := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 0 x) e
      simpa [twoPairs, h, hA, hB] using this
  have c : #((univ : Finset (Finset (Fin 4))).filter fun A => 0 ∈ A ∧ #A = 2) = 3 := by
    convert (by decide : #((univ : Finset (Finset (Fin 4))).filter fun A => 0 ∈ A ∧ #A = 2) = 3)
  rw [card_image_of_injOn inj |>.symm] at c
  have e : (univ.filter fun G : SimpleGraph (Fin 4) => (∀ v, G.degree v ≠ 0) ∧ ¬G.Connected) =
      ((univ : Finset (Finset (Fin 4))).filter fun A => 0 ∈ A ∧ #A = 2).image twoPairs := by
    ext G
    rw [mem_filter, four, mem_image]
    simp only [mem_filter, mem_univ, true_and, and_assoc]
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)).trans ((congrArg card e).trans c)

/-- The exponential series of the graphs without a vertex of degree `0`. -/
noncomputable def busySeries : PowerSeries ℚ := PowerSeries.mk fun n => (busy n : ℚ) / n.factorial

/-- `e ^ (-X)`, the coefficients. -/
lemma coeff_exp_neg (n : ℕ) :
    PowerSeries.coeff n (Partitions.ExpLog.E (-PowerSeries.X : PowerSeries ℚ)) =
      (-1) ^ n / n.factorial := by
  have h : (-PowerSeries.X : PowerSeries ℚ) = (-1 : ℚ) • PowerSeries.X := by simp
  rw [Partitions.ExpLog.E, h, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- Step 3: the series is `e ^ (-X) ∑ 2 ^ (n choose 2) X ^ n / n!`. -/
lemma busy_series : busySeries = Partitions.ExpLog.E (-PowerSeries.X) * graphSeries := by
  ext n
  have h : (busy n : ℚ) = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * n.choose k * 2 ^ (n - k).choose 2 := by
    exact_mod_cast busy_eq n
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, busySeries,
    PowerSeries.coeff_mk, h, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_exp_neg, graphSeries, PowerSeries.coeff_mk,
    Nat.cast_choose ℚ (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  field_simp

/-- `x.comb.series.nobody-alone.solution`. (a) The number of graphs without a vertex of degree `0`,
and its values for `n = 3` and `n = 4`. (b) For three vertices these are the connected graphs. For
four vertices there are three more, the ones with two separate edges. (c) The series is `e ^ (-X)`
times the series of all graphs, and its logarithm is the series of the connected graphs with at
least two vertices. -/
theorem nobodyAlone :
    ((∀ n, (busy n : ℤ) = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * n.choose k * 2 ^ (n - k).choose 2) ∧
      busy 3 = 4 ∧ busy 4 = 41) ∧
    ((∀ G : SimpleGraph (Fin 3), (∀ v, G.degree v ≠ 0) ↔ G.Connected) ∧ busy 3 = conn 3 ∧
      (∀ G : SimpleGraph (Fin 4), G.Connected → ∀ v, G.degree v ≠ 0) ∧
      (∀ G : SimpleGraph (Fin 4), ((∀ v, G.degree v ≠ 0) ∧ ¬G.Connected) ↔
        ∃ A : Finset (Fin 4), 0 ∈ A ∧ #A = 2 ∧ twoPairs A = G) ∧
      Nat.card {G : SimpleGraph (Fin 4) // (∀ v, G.degree v ≠ 0) ∧ ¬G.Connected} = 3 ∧
      conn 4 = 38 ∧ busy 4 = conn 4 + 3) ∧
    (busySeries = Partitions.ExpLog.E (-PowerSeries.X) * graphSeries ∧
      Partitions.ExpLog.L busySeries = connSeries - PowerSeries.X ∧
      Partitions.ExpLog.L busySeries =
        PowerSeries.mk fun n => if n < 2 then 0 else (conn n : ℚ) / n.factorial) := by
  have b₃ : busy 3 = 4 := by
    have := busy_eq 3
    simp [sum_range_succ, Nat.choose] at this
    omega
  have b₄ : busy 4 = 41 := by
    have := busy_eq 4
    simp [sum_range_succ, Nat.choose] at this
    omega
  obtain ⟨c₁, -, c₃, c₄, -⟩ := values
  have log : Partitions.ExpLog.L busySeries = connSeries - PowerSeries.X := by
    have x : PowerSeries.constantCoeff (-PowerSeries.X : PowerSeries ℚ) = 0 := by simp
    have g : PowerSeries.constantCoeff graphSeries = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, graphSeries, PowerSeries.coeff_mk]; simp
    rw [busy_series, (Partitions.ExpLog.laws x x (Partitions.ExpLog.ec x) g).2,
      (Partitions.ExpLog.inverse x g).2.2.1, ← series_log, neg_add_eq_sub]
  refine ⟨⟨busy_eq, b₃, b₄⟩, ⟨three, by rw [b₃, c₃], fun G => busy_of_connected, four, card_four, c₄,
    by rw [b₄, c₄]⟩, busy_series, log, ?_⟩
  rw [log]
  ext n
  rw [map_sub, connSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  match n with
  | 0 => simp
  | 1 => simp [c₁]
  | n + 2 => simp

end Arche.Lessons.Next.N7Series.Connected
