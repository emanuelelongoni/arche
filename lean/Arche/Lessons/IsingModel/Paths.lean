import Arche.Lessons.IsingModel.Expansion
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

/-!
Step 1 of `prob.ising.high-temperature.proof`: the correlation of two spins is at most the sum
over the paths between them. A path is a path of the complete graph on `V`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Paths
open Finset Arche.Lessons.IsingModel.Expansion

variable {V : Type*}

/-- Walks in the complete graph. -/
abbrev Way (x y : V) := (⊤ : SimpleGraph V).Walk x y

/-- The product of the numbers `t` along the steps of a walk. -/
def along (t : V → V → ℝ) : {x y : V} → Way x y → ℝ
  | _, _, .nil => 1
  | x, _, .cons (v := z) _ p => t x z * along t p

lemma along_nonneg {t : V → V → ℝ} (ht : ∀ x y, 0 ≤ t x y) {x y : V} (p : Way x y) :
    0 ≤ along t p := by
  induction p with
  | nil => simp [along]
  | cons h p ih => exact mul_nonneg (ht _ _) ih

variable [DecidableEq V]

/-- The pairs along a walk. -/
def steps : {x y : V} → Way x y → Finset (Finset V)
  | _, _, .nil => ∅
  | x, _, .cons (v := z) _ p => insert {x, z} (steps p)

lemma steps_support {x y : V} (p : Way x y) : ∀ e ∈ steps p, ∀ v ∈ e, v ∈ p.support := by
  induction p with
  | nil => simp [steps]
  | cons h p ih =>
    intro e he v hv
    rw [steps, mem_insert] at he
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr p.start_mem_support
    · exact Or.inr (ih e he v hv)

lemma steps_new {x y z : V} (h : (⊤ : SimpleGraph V).Adj x z) (p : Way z y)
    (path : (SimpleGraph.Walk.cons h p).IsPath) : ({x, z} : Finset V) ∉ steps p := fun m =>
  ((SimpleGraph.Walk.cons_isPath_iff h p).mp path).2 (steps_support p _ m x (by simp))

lemma steps_prod {J : Finset V → ℝ} {t : V → V → ℝ} (ht : ∀ x y, x ≠ y → t x y = J {x, y})
    {x y : V} (p : Way x y) (path : p.IsPath) : ∏ e ∈ steps p, J e = along t p := by
  induction p with
  | nil => simp [steps, along]
  | cons h p ih =>
    rw [steps, prod_insert (steps_new h p path), along, ih path.of_cons, ht _ _ h.ne]

variable [Fintype V]

lemma steps_pairs {x y : V} (p : Way x y) : steps p ⊆ pairs V := by
  induction p with
  | nil => simp [steps]
  | cons h p ih =>
    rw [steps, insert_subset_iff, mem_pairs]
    exact ⟨card_pair h.ne, ih⟩

/-- Taking away a part `P` of `F` changes the odd points by those of `P`. -/
lemma odd_sdiff {F P : Finset (Finset V)} (sub : P ⊆ F) :
    odd (F \ P) = symmDiff (odd F) (odd P) := by
  ext x
  have c : #{e ∈ F | x ∈ e} = #{e ∈ F \ P | x ∈ e} + #{e ∈ P | x ∈ e} := by
    rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
      sdiff_union_of_subset sub]
  rw [mem_symmDiff, mem_odd, mem_odd, mem_odd, c, Nat.odd_add]
  simp only [← Nat.not_odd_iff_even]
  tauto

lemma odd_pair (e : Finset V) : odd {e} = e := by
  ext x
  by_cases h : x ∈ e <;> simp [filter_singleton, h]

/-- The odd points of a path are its ends. -/
lemma odd_steps {x y : V} (p : Way x y) (path : p.IsPath) :
    odd (steps p) = symmDiff {x} {y} := by
  induction p with
  | nil => ext; simp [steps]
  | @cons x z y h p ih =>
    have new := steps_new h p path
    have a := odd_sdiff (F := insert {x, z} (steps p)) (P := {{x, z}}) (by simp)
    have b : insert {x, z} (steps p) \ {({x, z} : Finset V)} = steps p := by
      rw [sdiff_singleton_eq_erase, erase_insert new]
    rw [b, ih path.of_cons, odd_pair] at a
    have c : ({x, z} : Finset V) = symmDiff {x} {z} := by
      have := h.ne
      ext v; simp only [mem_insert, mem_singleton, mem_symmDiff]; grind
    rw [steps, ← symmDiff_symmDiff_cancel_right ({x, z} : Finset V) (odd (insert {x, z} (steps p))),
      ← a, c, symmDiff_comm, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- The set of pairs `F` as a graph. -/
def graph (F : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ F
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
lemma steps_graph {F : Finset (Finset V)} {x y : V} (p : (graph F).Walk x y) :
    steps (p.mapLe le_top) ⊆ F := by
  induction p with
  | nil => simp [steps]
  | cons h p ih =>
    change insert _ (steps (p.mapLe le_top)) ⊆ F
    exact insert_subset h.2 ih

/-- If `x` and `y` are the odd points of `F`, then `F` contains a path between them: the sum of
the degrees in the component of `x` is even. -/
lemma contains_path {F : Finset (Finset V)} (hF : F ⊆ pairs V) {x y : V} (ne : x ≠ y)
    (ends : odd F = {x, y}) : ∃ p : Way x y, p.IsPath ∧ steps p ⊆ F := by
  classical
  let C : Finset V := univ.filter fun v => (graph F).Reachable x v
  have degrees : ∑ v ∈ C, #{e ∈ F | v ∈ e} = ∑ e ∈ F, #{v ∈ C | v ∈ e} := by
    simp_rw [card_filter]; exact sum_comm
  have even : Even (∑ v ∈ C, #{e ∈ F | v ∈ e}) := by
    rw [degrees]
    refine even_sum _ fun e he => ?_
    obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp (mem_pairs.mp (hF he))
    have adj : (graph F).Adj u v := ⟨uv, he⟩
    have same : u ∈ C ↔ v ∈ C := by
      simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
    by_cases hu : u ∈ C
    · have : ({w ∈ C | w ∈ ({u, v} : Finset V)}) = {u, v} := by
        ext w; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hu, Or.inl rfl⟩
          · exact ⟨same.mp hu, Or.inr rfl⟩
      rw [this, card_pair uv]; exact even_two
    · have : ({w ∈ C | w ∈ ({u, v} : Finset V)}) = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw h
        rw [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact hu hw
        · exact hu (same.mpr hw)
      rw [this]; simp
  have reach : (graph F).Reachable x y := by
    by_contra no
    have one : ({v ∈ C | Odd (#{e ∈ F | v ∈ e})}) = {x} := by
      ext v
      rw [mem_filter, ← mem_odd, ends, mem_insert, mem_singleton, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · rfl
        · exact absurd (mem_filter.mp h).2 no
      · rintro rfl
        exact ⟨by simp [C], Or.inl rfl⟩
    have : Odd (∑ v ∈ C, #{e ∈ F | v ∈ e}) := by
      rw [odd_sum_iff_odd_card_odd, one]; simp
    exact (Nat.not_odd_iff_even.mpr even) this
  obtain ⟨p, hp⟩ := reach.exists_isPath
  exact ⟨p.mapLe le_top, hp.mapLe _, steps_graph p⟩

/-- All paths from `x` to `y`. -/
def paths (x y : V) : Finset (Way x y) :=
  (univ : Finset ((⊤ : SimpleGraph V).Path x y)).image Subtype.val

@[simp] lemma mem_paths {x y : V} {p : Way x y} : p ∈ paths x y ↔ p.IsPath := by simp [paths]

/-- Step 1. -/
theorem step1 (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (nonneg : ∀ x y, 0 ≤ K x y)
    {x y : V} (ne : x ≠ y) :
    0 ≤ avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ∧
    avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ≤
      ∑ p ∈ paths x y, along (fun u v => Real.tanh (K u v)) p := by
  set J := ising K fun _ => 0
  set t : Finset V → ℝ := fun e => Real.tanh (J e)
  have th {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le
  have tn (e : Finset V) : 0 ≤ t e := th (ising_nonneg nonneg (fun _ => le_rfl) e)
  have pn (F : Finset (Finset V)) : 0 ≤ ∏ e ∈ F, t e := prod_nonneg fun e _ => tn e
  obtain ⟨-, den, quot⟩ := Expansion.certificate J (ising_only K) {x, y}
  have f : (fun σ : V → Bool => sp (σ x) * sp (σ y)) = fun σ => mon σ {x, y} := by
    ext σ; rw [mon_pair σ ne]
  rw [f, quot]
  refine ⟨div_nonneg (sum_nonneg fun F _ => pn F) den.le, ?_⟩
  rw [div_le_iff₀ den, sum_mul]
  have wt (p : Way x y) (hp : p.IsPath) :
      along (fun u v => Real.tanh (K u v)) p = ∏ e ∈ steps p, t e :=
    (steps_prod (fun u v uv => by simp only [t, J, ising_pair sym _ uv]) p hp).symm
  calc ∑ F ∈ (pairs V).powerset with odd F = {x, y}, ∏ e ∈ F, t e
      ≤ ∑ F ∈ (pairs V).powerset with odd F = {x, y}, ∑ p ∈ paths x y,
          if steps p ⊆ F then (∏ e ∈ steps p, t e) * ∏ e ∈ F \ steps p, t e else 0 := by
        refine sum_le_sum fun F hF => ?_
        rw [mem_filter, mem_powerset] at hF
        obtain ⟨p, hp, sub⟩ := contains_path hF.1 ne hF.2
        refine le_trans (le_of_eq ?_) (single_le_sum (fun q _ => ?_) (mem_paths.mpr hp))
        · rw [ite_eq_left sub, mul_comm, prod_sdiff sub]
        · split_ifs
          · exact mul_nonneg (pn _) (pn _)
          · exact le_rfl
    _ = ∑ p ∈ paths x y, (∏ e ∈ steps p, t e) *
          ∑ F ∈ (pairs V).powerset with odd F = {x, y} ∧ steps p ⊆ F, ∏ e ∈ F \ steps p, t e := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_filter, mul_sum]
    _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_paths] at hp
        rw [wt p hp]
        refine mul_le_mul_of_nonneg_left ?_ (pn _)
        -- different sets `F` give different sets `F \ p`
        rw [← sum_image (s := (pairs V).powerset.filter fun F => odd F = {x, y} ∧ steps p ⊆ F)
          (g := fun F => F \ steps p) (f := fun F => ∏ e ∈ F, t e)]
        · refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => pn F
          intro F' h
          obtain ⟨F, hF, rfl⟩ := mem_image.mp h
          rw [mem_filter, mem_powerset] at hF
          rw [mem_filter, mem_powerset]
          refine ⟨sdiff_subset.trans hF.1, ?_⟩
          rw [odd_sdiff hF.2.2, hF.2.1, odd_steps p hp]
          have : ({x, y} : Finset V) = symmDiff {x} {y} := by
            ext v; simp only [mem_insert, mem_singleton, mem_symmDiff]; grind
          rw [this, symmDiff_self]; rfl
        · intro F hF G hG h
          simp only [coe_filter, Set.mem_ofPred_eq] at hF hG
          rw [← sdiff_union_of_subset hF.2.2, ← sdiff_union_of_subset hG.2.2]
          exact congrArg (· ∪ steps p) h

end Arche.Lessons.IsingModel.Paths
