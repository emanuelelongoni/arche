import Arche.Lessons.Sumsets.GraphLemma
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

/-! The theorem of Balog, Szemerédi and Gowers by the graph of popular differences. -/

noncomputable section
open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Sumsets.BalogSzemerediGowers
variable {G : Type*} [AddCommGroup G]

/-- The additive energy: the number of the quadruples ((a,b),(c,d)) with a+b=c+d. -/
def energy (A : Finset G) : ℕ :=
  #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 + q.1.2 = q.2.1 + q.2.2}

/-- The pairs in A² with difference x. -/
def reps (A : Finset G) (x : G) : Finset (G × G) := {q ∈ A ×ˢ A | q.1 - q.2 = x}

def r (A : Finset G) (x : G) : ℕ := #(reps A x)

lemma r_le (A : Finset G) (x : G) : r A x ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' e => ?_
  · exact (mem_product.mp (mem_filter.mp hq).1).1
  · have h := (mem_filter.mp hq).2
    have h' := (mem_filter.mp hq').2
    refine Prod.ext e ?_
    rw [← h', e] at h
    exact sub_right_injective h

/-- a+b=c+d means a-c=d-b, so the energy is the sum of r(a-c) over all pairs. -/
lemma energy_eq (A : Finset G) : energy A = ∑ a ∈ A, ∑ c ∈ A, r A (a - c) := by
  simp only [energy, r, reps, card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  have : a + b = c + d ↔ d - b = a - c := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm d c]; exact eq_comm
  simp only [this]

lemma energy_bounds (A : Finset G) : #A ^ 2 ≤ energy A ∧ energy A ≤ #A ^ 3 := by
  constructor
  · rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun q => (q, q)) (fun q hq => ?_) fun q _ q' _ e =>
      congrArg Prod.fst e
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hq, hq⟩, rfl⟩
  · rw [energy_eq]
    calc _ ≤ ∑ a ∈ A, ∑ c ∈ A, #A := sum_le_sum fun a _ => sum_le_sum fun c _ => r_le A _
      _ = _ := by simp; ring

/-- The pairs (a,b) in A² whose difference is popular, that is, in the set S of all x with
r(x) ≥ δ|A|. -/
def pop (A : Finset G) (δ : ℝ) : Finset (G × G) := {q ∈ A ×ˢ A | δ * #A ≤ r A (q.1 - q.2)}

/-- Step 1. At least δn² pairs have a popular difference. -/
lemma popular (A : Finset G) (ne : A.Nonempty) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : 2 * δ * (#A : ℝ) ^ 3 ≤ energy A) : δ * (#A : ℝ) ^ 2 ≤ #(pop A δ) := by
  have pos : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have key : (energy A : ℝ) ≤ (#A : ℝ) * #(pop A δ) + (#A : ℝ) ^ 2 * (δ * #A) := by
    rw [energy_eq, ← sum_product']
    push_cast
    calc ∑ q ∈ A ×ˢ A, (r A (q.1 - q.2) : ℝ)
        ≤ ∑ q ∈ A ×ˢ A, ((if δ * #A ≤ r A (q.1 - q.2) then (#A : ℝ) else 0) +
            if δ * #A ≤ r A (q.1 - q.2) then 0 else δ * #A) := by
          refine sum_le_sum fun q _ => ?_
          have : (r A (q.1 - q.2) : ℝ) ≤ #A := by exact_mod_cast r_le A _
          split_ifs with c
          · linarith
          · push Not at c; linarith
      _ ≤ _ := by
          rw [sum_add_distrib]
          refine add_le_add (le_of_eq ?_) ?_
          · rw [← sum_filter, sum_const, nsmul_eq_mul]; exact mul_comm _ _
          · calc _ ≤ ∑ q ∈ A ×ˢ A, δ * (#A : ℝ) := by
                  refine sum_le_sum fun q _ => ?_
                  split_ifs
                  · positivity
                  · exact le_rfl
              _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
  refine le_of_mul_le_mul_left ?_ pos
  nlinarith

/-- The value (x₁-x₂)-(x₃-x₄)+(x₅-x₆)-(x₇-x₈). -/
def value (q : (G × G) × (G × G) × (G × G) × (G × G)) : G :=
  (q.1.1 - q.1.2) - (q.2.1.1 - q.2.1.2) + (q.2.2.1.1 - q.2.2.1.2) - (q.2.2.2.1 - q.2.2.2.2)

/-- All elements of A⁸. -/
def eight (A : Finset G) : Finset ((G × G) × (G × G) × (G × G) × (G × G)) :=
  (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)

/-- The triples of step 2: a-b₁, z-b₁, z-b₂ and a'-b₂ are popular. -/
def paths (A : Finset G) (δ : ℝ) (a a' : G) : Finset (G × G × G) :=
  {t ∈ A ×ˢ A ×ˢ A | (a, t.1) ∈ pop A δ ∧ (t.2.1, t.1) ∈ pop A δ ∧ (t.2.1, t.2.2) ∈ pop A δ ∧
    (a', t.2.2) ∈ pop A δ}

/-- Step 3, the paths. Each path writes a-a' in many ways by eight elements. -/
lemma many (A : Finset G) (δ : ℝ) (hδ : 0 ≤ δ) (a a' : G) :
    (#(paths A δ a a') : ℝ) * (δ * #A) ^ 4 ≤ #{q ∈ eight A | value q = a - a'} := by
  let T := paths A δ a a'
  let F (t : G × G × G) := reps A (a - t.1) ×ˢ reps A (t.2.1 - t.1) ×ˢ
    reps A (t.2.1 - t.2.2) ×ˢ reps A (a' - t.2.2)
  have disj : (T : Set (G × G × G)).PairwiseDisjoint F := by
    rintro ⟨u, z, v⟩ - ⟨u', z', v'⟩ - ne
    refine disjoint_left.mpr fun q hq hq' => ne ?_
    simp only [F, mem_product, reps, mem_filter] at hq hq'
    have e1 : u = u' := sub_right_injective (hq.1.2.symm.trans hq'.1.2)
    subst e1
    have e2 : z = z' := sub_left_injective (hq.2.1.2.symm.trans hq'.2.1.2)
    subst e2
    have e3 : v = v' := sub_right_injective (hq.2.2.1.2.symm.trans hq'.2.2.1.2)
    subst e3; rfl
  have sub : T.biUnion F ⊆ {q ∈ eight A | value q = a - a'} := by
    intro q hq
    obtain ⟨⟨u, z, v⟩, -, hq⟩ := mem_biUnion.mp hq
    simp only [F, mem_product, reps, mem_filter] at hq
    obtain ⟨⟨p1, e1⟩, ⟨p2, e2⟩, ⟨p3, e3⟩, p4, e4⟩ := hq
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [eight, mem_product]; exact ⟨p1, p2, p3, p4⟩
    · rw [value, e1, e2, e3, e4]; abel
  have big : ∀ t ∈ T, (δ * #A) ^ 4 ≤ (#(F t) : ℝ) := by
    rintro ⟨u, z, v⟩ ht
    simp only [T, paths, pop, mem_filter] at ht
    obtain ⟨-, ⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, h4⟩ := ht
    have p : 0 ≤ δ * #A := by positivity
    simp only [F, card_product]; push_cast
    calc (δ * #A) ^ 4 = (δ * #A) * ((δ * #A) * ((δ * #A) * (δ * #A))) := by ring
      _ ≤ _ := by
        unfold r at h1 h2 h3 h4
        gcongr
  calc _ = ∑ t ∈ T, (δ * #A) ^ 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, (#(F t) : ℝ) := sum_le_sum big
    _ = #(T.biUnion F) := by rw [card_biUnion disj]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast card_le_card sub

/-- Step 3, the count. The representations of different differences are disjoint. -/
lemma few_differences (A A' : Finset G) (δ c : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ a ∈ A', ∀ a' ∈ A', c ≤ #(paths A δ a a')) :
    (#(A' - A') : ℝ) * (c * (δ * #A) ^ 4) ≤ (#A : ℝ) ^ 8 := by
  have tot : ∑ x ∈ A' - A', #{q ∈ eight A | value q = x} ≤ #(eight A) := by
    rw [← card_biUnion fun x _ y _ ne => disjoint_left.mpr fun q h h' =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)]
    exact card_le_card (biUnion_subset.mpr fun x _ => filter_subset _ _)
  have size : (#(eight A) : ℝ) = (#A : ℝ) ^ 8 := by
    simp only [eight, card_product]; push_cast; ring
  rw [← size, ← nsmul_eq_mul, ← sum_const]
  have tot' : ∑ x ∈ A' - A', (#{q ∈ eight A | value q = x} : ℝ) ≤
      #(eight A) := by exact_mod_cast tot
  refine le_trans (sum_le_sum fun x hx => ?_) tot'
  obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.mp hx
  exact le_trans (by gcongr; exact h a ha a' ha') (many A δ hδ a a')

/-- nt.sumsets.balog-szemeredi-gowers.proof -/
theorem balog_szemeredi_gowers (A : Finset G) (ne : A.Nonempty) :
    (#A ^ 2 ≤ energy A ∧ energy A ≤ #A ^ 3) ∧
    ∀ K : ℝ, 1 ≤ K → (#A : ℝ) ^ 3 / K ≤ energy A →
      ∃ A' ⊆ A, (#A : ℝ) / (6 * K) ≤ #A' ∧
        (#(A' - A') : ℝ) ≤ 2 ^ 21 * K ^ 10 * #A' := by
  refine ⟨energy_bounds A, fun K hK h => ?_⟩
  have pK : 0 < K := by linarith
  have pn : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * K) := ⟨_, rfl⟩
  have pδ : 0 < δ := by rw [hδ]; positivity
  have dK : δ * K = 1 / 2 := by rw [hδ]; field_simp
  have s1 := popular A ne δ pδ.le (by
    refine le_trans (le_of_eq ?_) h
    rw [hδ]; field_simp)
  -- Step 2: the graph lemma for the pairs of step 1.
  obtain ⟨A', sub, N, s2, s3, path⟩ :=
    GraphLemma.graph_lemma A ne δ pδ (pop A δ) (filter_subset _ _) s1
  have pN : 0 < N := lt_of_lt_of_le (by positivity) s2
  have s2' : δ ^ 2 * (#A : ℝ) ^ 2 / 2 ≤ N ^ 2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) s2 2)
    rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow]
  have s4 := few_differences A A' δ _ pδ.le path
  refine ⟨A', sub, ?_, ?_⟩
  · refine le_trans ?_ s3
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have : (#A : ℝ) / (6 * K) = δ * #A / 3 := by rw [hδ]; field_simp; norm_num
    rw [this]
    nlinarith [sq_nonneg (δ * #A)]
  · set n : ℝ := (#A : ℝ)
    set D : ℝ := (#(A' - A') : ℝ)
    set c : ℝ := (#A' : ℝ)
    have e1 : D * (N * δ ^ 8) ≤ 512 * n ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < n ^ 6)
      calc _ = 512 * (D * (N / 2 * (δ ^ 2 * n / 16) ^ 2 * (δ * n) ^ 4)) := by ring
        _ ≤ 512 * n ^ 8 := by gcongr
        _ = _ := by ring
    have e2 : 512 * n ^ 2 * δ ^ 2 ≤ 1024 * N ^ 2 := by nlinarith
    have e3 : D * δ ^ 10 ≤ 2048 * c := by
      refine le_of_mul_le_mul_right ?_ pN
      calc _ = D * (N * δ ^ 8) * δ ^ 2 := by ring
        _ ≤ 512 * n ^ 2 * δ ^ 2 := by gcongr
        _ ≤ 1024 * N ^ 2 := e2
        _ ≤ _ := by nlinarith
    calc D = D * δ ^ 10 * (2 * K) ^ 10 := by
            rw [mul_assoc, ← mul_pow, show δ * (2 * K) = 1 by linarith]; ring
      _ ≤ 2048 * c * (2 * K) ^ 10 := by gcongr
      _ = _ := by ring
end Arche.Lessons.Sumsets.BalogSzemerediGowers
