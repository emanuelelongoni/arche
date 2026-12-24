import Arche.Lessons.Species.Operations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
Structures that consist of connected ones: the recursion from the component of one point, and
the numbers of connected graphs.
-/

namespace Arche.Lessons.Species.Connected
open Shared Shared.Joyal Operations PowerSeries Finset

variable {F G : Joyal}

/-! ### Step 1: the recursion -/

lemma egf_sets : egf sets = PowerSeries.exp ℚ := by
  ext n
  have : sets.count n = 1 := Nat.card_unique (α := Unit)
  simp [egf, this, coeff_exp]

lemma fact_egf (F : Joyal) (n : ℕ) : (n.factorial : ℚ) * coeff n (egf F) = F.count n := by
  rw [egf, coeff_mk]; field_simp

/-- `F = e^G` by the formula for the substitution. -/
lemma egf_connected (h₀ : IsEmpty (G.Str Empty)) (e : Iso F (comp sets G)) :
    egf F = (PowerSeries.exp ℚ).subst (egf G) := by
  rw [egf_iso e, (operations sets G).2.2.2 h₀, egf_sets]

lemma hasSubst (h₀ : IsEmpty (G.Str Empty)) : HasSubst (egf G) := by
  refine .of_constantCoeff_zero' ?_
  have h := G.card_str Empty
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty] at h
  rw [← coeff_zero_eq_constantCoeff_apply, egf, coeff_mk, ← h]
  simp

/-- `F' = G' F`. -/
lemma derivative_connected (h₀ : IsEmpty (G.Str Empty)) (e : Iso F (comp sets G)) :
    derivative (egf F) = derivative (egf G) * egf F := by
  rw [egf_connected h₀ e, derivative_subst (hasSubst h₀), derivative_exp, mul_comm]

/-- `comb.species.connected.proof`, step 1. -/
theorem recursion (h₀ : IsEmpty (G.Str Empty)) (e : Iso F (comp sets G)) :
    egf F = (PowerSeries.exp ℚ).subst (egf G) ∧ F.count 0 = 1 ∧
      ∀ n, F.count (n + 1) = ∑ k ∈ range (n + 1), n.choose k * G.count (k + 1) * F.count (n - k) := by
  refine ⟨egf_connected h₀ e, ?_, fun n => ?_⟩
  · -- the empty set has one partition, without blocks
    have h : F.count 0 = Nat.card ((comp sets G).Str (Fin 0)) := e.count_eq 0
    have u : Unique ((comp sets G).Str (Fin 0)) := by
      have (s : Setoid (Fin 0)) : IsEmpty (Quotient s) := ⟨fun q => q.exists_rep.choose.elim0⟩
      have : Subsingleton (Setoid (Fin 0)) := ⟨fun s t => Setoid.ext fun x => x.elim0⟩
      refine ⟨⟨⟨⊥, (), fun q => isEmptyElim q⟩⟩, ?_⟩
      rintro ⟨s, a, b⟩
      obtain rfl : s = ⊥ := Subsingleton.elim _ _
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun q => isEmptyElim q)))
    rw [h, Nat.card_unique]
  · have h := congrArg (fun p => (n.factorial : ℚ) * coeff n p) (derivative_connected h₀ e)
    rw [← egf_deriv, ← egf_deriv] at h
    simp only [fact_egf, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at h
    have c (H : Joyal) (m : ℕ) : (deriv H).count m = H.count (m + 1) := by
      refine (H.card_str (Option (Fin m))).trans ?_
      simp
    rw [c] at h
    have h' : (F.count (n + 1) : ℚ) =
        ∑ k ∈ range (n + 1), (n.choose k * G.count (k + 1) * F.count (n - k) : ℚ) := by
      rw [h]
      refine sum_congr rfl fun k hk => ?_
      have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [← c G, ← fact_egf, ← fact_egf F]
      have f : (n.factorial : ℚ) = n.choose k * k.factorial * (n - k).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial hk]; push_cast; rfl
      rw [f]
      ring
    exact_mod_cast h'

/-! ### Step 2: graphs -/

/-- The species of graphs. -/
def graphs : Joyal where
  Str U _ := SimpleGraph U
  map σ H := H.comap σ.symm
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The species of connected graphs; the empty graph is not connected. -/
def connected : Joyal where
  Str U _ := {H : SimpleGraph U // H.Connected}
  map σ H := ⟨H.1.comap σ.symm, (SimpleGraph.Iso.comap σ.symm H.1).connected_iff.mpr H.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

section
variable {U : Type}

lemma reachable_block (H : SimpleGraph U) (q : Quotient H.reachableSetoid) {x y : U}
    (w : H.Walk x y) (hx : Quotient.mk _ x = q) (hy : Quotient.mk _ y = q) :
    (H.comap (Subtype.val : Block H.reachableSetoid q → U)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction w with
  | nil => rfl
  | @cons x z y h w ih =>
    have hz : Quotient.mk H.reachableSetoid z = q := by
      rw [← hx]; exact Quotient.sound h.reachable.symm
    exact (SimpleGraph.Adj.reachable (G := H.comap Subtype.val)
      (u := (⟨x, hx⟩ : Block H.reachableSetoid q)) (v := ⟨z, hz⟩) h).trans (ih hz hy)

/-- A graph gives the partition into components and a connected graph on each. -/
def split [Finite U] (H : SimpleGraph U) : (comp sets connected).Str U :=
  ⟨H.reachableSetoid, (), fun q => ⟨H.comap Subtype.val, by
    obtain ⟨x, rfl⟩ := q.exists_rep
    have : Nonempty (Block H.reachableSetoid (Quotient.mk _ x)) := ⟨⟨x, rfl⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ : H.Reachable a b := Quotient.exact (a.2.trans b.2.symm)
    exact reachable_block H _ w a.2 b.2⟩⟩

/-- Connected graphs on the blocks give a graph. -/
def glue [Finite U] (t : (comp sets connected).Str U) : SimpleGraph U where
  Adj x y := ∃ h : Quotient.mk t.1 x = Quotient.mk t.1 y, (t.2.2 (Quotient.mk t.1 y)).1.Adj ⟨x, h⟩ ⟨y, rfl⟩
  symm := ⟨by
    rintro x y ⟨h, a⟩
    refine ⟨h.symm, ?_⟩
    have (q) (hq : q = Quotient.mk t.1 y) : (t.2.2 q).1.Adj ⟨y, hq.symm⟩ ⟨x, h.trans hq.symm⟩ := by
      subst hq; exact a.symm
    exact this _ h⟩
  loopless := ⟨fun x h => h.2.ne rfl⟩

lemma glue_adj [Finite U] (t : (comp sets connected).Str U) (q : Quotient t.1) (x y : Block t.1 q) :
    (glue t).Adj x y ↔ (t.2.2 q).1.Adj x y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := y
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

lemma glue_reachable [Finite U] (t : (comp sets connected).Str U) (x y : U) :
    (glue t).Reachable x y ↔ t.1 x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact t.1.refl _
    | cons h _ ih => exact t.1.trans (Quotient.exact h.1) ih
  · intro h
    let f : (t.2.2 (Quotient.mk t.1 y)).1 →g glue t := ⟨Subtype.val, (glue_adj t _ _ _).mpr⟩
    exact ((t.2.2 (Quotient.mk t.1 y)).2.preconnected ⟨x, Quotient.sound h⟩ ⟨y, rfl⟩).map f
end

/-- A graph is a set of connected graphs on the blocks of a partition. -/
def components : Iso graphs (comp sets connected) where
  app U _ := ⟨split, glue, fun H => by
      refine SimpleGraph.ext (funext₂ fun x y => propext ?_)
      exact ⟨fun h => h.2, fun h => ⟨Quotient.sound h.reachable, h⟩⟩,
    fun t => by
      refine comp_ext (Setoid.ext fun x y => glue_reachable t x y) rfl fun x => ?_
      refine Subtype.ext (SimpleGraph.ext (funext₂ fun y z => propext ?_))
      exact glue_adj t _ y z⟩
  nat σ H := by
    refine comp_ext (Setoid.ext fun x y => ?_) rfl fun x => rfl
    exact (SimpleGraph.Iso.comap σ.symm H).reachable_iff.symm

lemma count_graphs (n : ℕ) : graphs.count n = 2 ^ n.choose 2 := by
  classical
  let D := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let e : SimpleGraph (Fin n) ≃ Set D :=
    ⟨fun H => {d | d.1 ∈ H.edgeSet}, fun s => .fromEdgeSet (Subtype.val '' s), fun H => by
      ext x y
      simp only [SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro ⟨⟨d, hd, h⟩, _⟩
        have : s(x, y) ∈ H.edgeSet := h ▸ hd
        exact this
      · intro h
        exact ⟨⟨⟨s(x, y), by simpa using h.ne⟩, h, rfl⟩, h.ne⟩,
    fun s => by
      ext ⟨d, hd⟩
      simp [SimpleGraph.edgeSet_fromEdgeSet, hd]⟩
  have h : Fintype.card D = n.choose 2 := by
    have := Sym2.card_subtype_not_diag (α := Fin n)
    rwa [Fintype.card_fin] at this
  rw [← h, ← Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

/-- `comb.species.connected.proof`: the formulas for `F ≅ E ∘ G`, the recursion for the numbers
`c n` of connected graphs, which determines them, and their first values. -/
theorem connectedStructures :
    (∀ F G : Joyal, IsEmpty (G.Str Empty) → Nonempty (Iso F (comp sets G)) →
      egf F = (PowerSeries.exp ℚ).subst (egf G) ∧ F.count 0 = 1 ∧
      ∀ n, F.count (n + 1) =
        ∑ k ∈ range (n + 1), n.choose k * G.count (k + 1) * F.count (n - k)) ∧
    (∀ c : ℕ → ℕ, (∀ n, 1 ≤ n → c n = Nat.card {H : SimpleGraph (Fin n) // H.Connected}) ↔
      ∀ n, 2 ^ (n + 1).choose 2 =
        ∑ k ∈ range (n + 1), n.choose k * c (k + 1) * 2 ^ (n - k).choose 2) ∧
    [connected.count 1, connected.count 2, connected.count 3, connected.count 4,
      connected.count 5] = [1, 1, 4, 38, 728] := by
  have h₀ : IsEmpty (connected.Str Empty) := ⟨fun H => H.2.nonempty.elim Empty.elim⟩
  have r := (recursion h₀ components).2.2
  simp only [count_graphs] at r
  refine ⟨fun F G h ⟨e⟩ => recursion h e, fun c => ⟨fun hc n => ?_, fun hc n => ?_⟩, ?_⟩
  · rw [r n]
    exact sum_congr rfl fun k _ => by rw [hc (k + 1) (by omega)]; rfl
  · -- the last summand determines the next number
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := (hc n).symm.trans (r n)
      rw [sum_range_succ, sum_range_succ, sum_congr rfl fun k hk => by
        rw [ih (k + 1) (by have := mem_range.mp hk; omega) (by omega)]] at h
      have := Nat.add_left_cancel h
      rw [Nat.choose_self, Nat.sub_self] at this
      have h' : c (n + 1) = connected.count (n + 1) := by simpa using this
      exact h'
  · have r₀ := r 0
    have r₁ := r 1
    have r₂ := r 2
    have r₃ := r 3
    have r₄ := r 4
    simp [sum_range_succ, Nat.choose] at r₀ r₁ r₂ r₃ r₄
    simp only [List.cons.injEq, and_true]
    omega

end Arche.Lessons.Species.Connected
