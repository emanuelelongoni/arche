import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! In a graph with many edges there is a large set of vertices of which any two are joined by
many paths of length four. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Sumsets.GraphLemma
variable {V : Type*}

/-- N(b): the elements a of X with (a,b) ∈ E. -/
def nbr (X : Finset V) (E : Finset (V × V)) (b : V) : Finset V := {a ∈ X | (a, b) ∈ E}

/-- The elements b of X with a and a' in N(b). -/
def common (X : Finset V) (E : Finset (V × V)) (a a' : V) : Finset V :=
  {b ∈ X | a ∈ nbr X E b ∧ a' ∈ nbr X E b}

/-- A pair is bad if it has fewer than δ²n/16 common neighbours. -/
def Bad (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (a a' : V) : Prop :=
  (#(common X E a a') : ℝ) < δ ^ 2 * #X / 16

lemma bad_comm (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (a a' : V) :
    Bad X E δ a a' ↔ Bad X E δ a' a := by
  unfold Bad common; simp only [and_comm]

/-- The bad pairs in N(b)². Their number is Y(b). -/
def badPairs (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (b : V) : Finset (V × V) :=
  {q ∈ nbr X E b ×ˢ nbr X E b | Bad X E δ q.1 q.2}

/-- Step 1. The sum of the |N(b)| is |E|. -/
lemma sum_nbr (X : Finset V) (E : Finset (V × V)) (hE : E ⊆ X ×ˢ X) :
    ∑ b ∈ X, #(nbr X E b) = #E := by
  have : E = {q ∈ X ×ˢ X | q ∈ E} := by
    ext q; simp only [mem_filter]; exact ⟨fun h => ⟨hE h, h⟩, fun h => h.2⟩
  conv_rhs => rw [this]
  simp only [nbr, card_filter, sum_product]
  exact sum_comm

/-- Step 1. Each bad pair is counted for few elements b. -/
lemma few_bad (X : Finset V) (E : Finset (V × V)) (δ : ℝ) :
    ∑ b ∈ X, (#(badPairs X E δ b) : ℝ) ≤ δ ^ 2 * (#X : ℝ) ^ 3 / 16 := by
  have sub : ∀ b, badPairs X E δ b =
      {q ∈ X ×ˢ X | Bad X E δ q.1 q.2 ∧ q.1 ∈ nbr X E b ∧ q.2 ∈ nbr X E b} := by
    intro b; ext q
    simp only [badPairs, mem_filter, mem_product, nbr]; tauto
  calc ∑ b ∈ X, (#(badPairs X E δ b) : ℝ)
      = ∑ q ∈ X ×ˢ X, if Bad X E δ q.1 q.2 then (#(common X E q.1 q.2) : ℝ) else 0 := by
        simp_rw [sub, card_filter]
        push_cast
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        split_ifs with c <;> simp [c, common]
    _ ≤ ∑ q ∈ X ×ˢ X, δ ^ 2 * #X / 16 := by
        refine sum_le_sum fun q _ => ?_
        split_ifs with c
        · exact c.le
        · positivity
    _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

/-- Step 1. A neighbourhood that is large and has few bad pairs. -/
lemma good_nbr (X : Finset V) (ne : X.Nonempty) (E : Finset (V × V)) (hE : E ⊆ X ×ˢ X) (δ : ℝ)
    (hδ : 0 < δ) (h : δ * (#X : ℝ) ^ 2 ≤ #E) :
    ∃ b ∈ X, δ * #X / √2 ≤ #(nbr X E b) ∧
      (#(badPairs X E δ b) : ℝ) ≤ 1 / 8 * (#(nbr X E b) : ℝ) ^ 2 := by
  have pos : (0 : ℝ) < #X := by exact_mod_cast ne.card_pos
  rw [← sum_nbr X E hE] at h
  push_cast at h
  have cs := sq_sum_le_card_mul_sum_sq (s := X) (f := fun b => (#(nbr X E b) : ℝ))
  have sq1 := pow_le_pow_left₀ (by positivity) h 2
  have low : δ ^ 2 * (#X : ℝ) ^ 3 ≤ ∑ b ∈ X, (#(nbr X E b) : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ pos
    calc _ = (δ * (#X : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := sq1.trans cs
  have tot : ∑ b ∈ X, δ ^ 2 * (#X : ℝ) ^ 2 / 2 ≤
      ∑ b ∈ X, ((#(nbr X E b) : ℝ) ^ 2 - 8 * #(badPairs X E δ b)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have := few_bad X E δ
    nlinarith
  obtain ⟨b, hb, e⟩ := exists_le_of_sum_le ne tot
  have p1 : 0 ≤ δ ^ 2 * (#X : ℝ) ^ 2 / 2 := by positivity
  have p2 : (0 : ℝ) ≤ #(badPairs X E δ b) := by positivity
  refine ⟨b, hb, ?_, by linarith⟩
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow]
  linarith

/-- X': the elements of N that form a bad pair with at most |N|/4 elements of N. -/
def core (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (b : V) : Finset V :=
  {a ∈ nbr X E b | (#{z ∈ nbr X E b | Bad X E δ a z} : ℝ) ≤ #(nbr X E b) / 4}

/-- Step 2. At least half of N is in X'. -/
lemma core_large (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (b : V)
    (pos : (0 : ℝ) < #(nbr X E b))
    (h : (#(badPairs X E δ b) : ℝ) ≤ 1 / 8 * (#(nbr X E b) : ℝ) ^ 2) :
    (#(nbr X E b) : ℝ) / 2 ≤ #(core X E δ b) := by
  set N := nbr X E b with hN
  let T := {a ∈ N | ¬ (#{z ∈ N | Bad X E δ a z} : ℝ) ≤ #N / 4}
  have split : (#(core X E δ b) : ℝ) + #T = #N := by
    exact_mod_cast card_filter_add_card_filter_not (s := N)
      (fun a => (#{z ∈ N | Bad X E δ a z} : ℝ) ≤ #N / 4)
  have count : (#T : ℝ) * (#N / 4) ≤ #(badPairs X E δ b) := by
    calc (#T : ℝ) * (#N / 4) = ∑ a ∈ T, (#N / 4 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ T, (#{z ∈ N | Bad X E δ a z} : ℝ) :=
          sum_le_sum fun a ha => (not_le.mp (mem_filter.mp ha).2).le
      _ ≤ ∑ a ∈ N, (#{z ∈ N | Bad X E δ a z} : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by simp only [badPairs, card_filter, sum_product, ← hN]; push_cast; rfl
  have : (#T : ℝ) * #N ≤ (#N / 2) * #N := by nlinarith
  have := le_of_mul_le_mul_right this pos
  linarith

/-- The triples (b₁,z,b₂) in X³ with (a,b₁), (z,b₁), (z,b₂), (a',b₂) in E. -/
def paths (X : Finset V) (E : Finset (V × V)) (a a' : V) : Finset (V × V × V) :=
  {t ∈ X ×ˢ X ×ˢ X | (a, t.1) ∈ E ∧ (t.2.1, t.1) ∈ E ∧ (t.2.1, t.2.2) ∈ E ∧ (a', t.2.2) ∈ E}

/-- Step 3. Two elements of X' are joined by many paths. -/
lemma many_paths (X : Finset V) (E : Finset (V × V)) (δ : ℝ) (b a a' : V)
    (ha : a ∈ core X E δ b) (ha' : a' ∈ core X E δ b) :
    (#(nbr X E b) : ℝ) / 2 * (δ ^ 2 * #X / 16) ^ 2 ≤ #(paths X E a a') := by
  set N := nbr X E b with hN
  let Z := {z ∈ N | ¬ Bad X E δ a z ∧ ¬ Bad X E δ z a'}
  have hZ : (#N : ℝ) / 2 ≤ #Z := by
    have cover : N ⊆ Z ∪ ({z ∈ N | Bad X E δ a z} ∪ {z ∈ N | Bad X E δ a' z}) := by
      intro z hz
      simp only [Z, mem_union, mem_filter, bad_comm X E δ z a']; tauto
    have c1 : (#N : ℝ) ≤ #Z + (#{z ∈ N | Bad X E δ a z} + #{z ∈ N | Bad X E δ a' z}) := by
      exact_mod_cast (card_le_card cover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp ha').2
    linarith
  let T := Z.sigma fun z => common X E a z ×ˢ common X E z a'
  have hT : (#N : ℝ) / 2 * (δ ^ 2 * #X / 16) ^ 2 ≤ #T := by
    rw [card_sigma]; push_cast
    calc _ ≤ (#Z : ℝ) * (δ ^ 2 * #X / 16) ^ 2 := by gcongr
      _ = ∑ z ∈ Z, (δ ^ 2 * #X / 16) * (δ ^ 2 * #X / 16) := by
          rw [sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨-, g, g'⟩ := mem_filter.mp hz
          rw [card_product, Nat.cast_mul]
          exact mul_le_mul (not_lt.mp g) (not_lt.mp g') (by positivity) (by positivity)
  refine hT.trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
  · rintro ⟨z, u, v⟩ ht
    simp only [T, Z, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, common, mem_filter,
      nbr, hN] at ht
    simp only [paths, mem_coe, mem_filter, mem_product]
    tauto
  · rintro ⟨z, u, v⟩ - ⟨z', u', v'⟩ - e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl

/-- nt.sumsets.graph-lemma.proof -/
theorem graph_lemma (X : Finset V) (ne : X.Nonempty) (δ : ℝ) (hδ : 0 < δ)
    (E : Finset (V × V)) (hE : E ⊆ X ×ˢ X) (h : δ * (#X : ℝ) ^ 2 ≤ #E) :
    ∃ X' ⊆ X, ∃ m : ℝ, δ * #X / √2 ≤ m ∧ m / 2 ≤ #X' ∧
      ∀ a ∈ X', ∀ a' ∈ X', m / 2 * (δ ^ 2 * #X / 16) ^ 2 ≤
        #{t ∈ X ×ˢ X ×ˢ X |
          (a, t.1) ∈ E ∧ (t.2.1, t.1) ∈ E ∧ (t.2.1, t.2.2) ∈ E ∧ (a', t.2.2) ∈ E} := by
  have pos : (0 : ℝ) < #X := by exact_mod_cast ne.card_pos
  obtain ⟨b, -, s1, s1'⟩ := good_nbr X ne E hE δ hδ h
  have pN : (0 : ℝ) < #(nbr X E b) := lt_of_lt_of_le (by positivity) s1
  exact ⟨core X E δ b, (filter_subset _ _).trans (filter_subset _ _), #(nbr X E b), s1,
    core_large X E δ b pN s1', fun a ha a' ha' => many_paths X E δ b a a' ha ha'⟩

end Arche.Lessons.Sumsets.GraphLemma
