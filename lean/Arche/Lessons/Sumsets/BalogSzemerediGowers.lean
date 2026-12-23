import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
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

/-- N(b): the elements a of A whose difference a-b is popular. -/
def nbr (A : Finset G) (δ : ℝ) (b : G) : Finset G := {a ∈ A | δ * #A ≤ r A (a - b)}

/-- Step 1. The popular differences have many pairs. -/
lemma popular (A : Finset G) (ne : A.Nonempty) (δ : ℝ) (_hδ : 0 ≤ δ)
    (h : 2 * δ * (#A : ℝ) ^ 3 ≤ energy A) : δ * (#A : ℝ) ^ 2 ≤ ∑ b ∈ A, (#(nbr A δ b) : ℝ) := by
  have pos : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have key : (energy A : ℝ) ≤ ∑ b ∈ A, ((#A : ℝ) * #(nbr A δ b) + δ * (#A : ℝ) ^ 2) := by
    rw [energy_eq, sum_comm]
    push_cast
    refine sum_le_sum fun b _ => ?_
    calc ∑ a ∈ A, (r A (a - b) : ℝ)
        ≤ ∑ a ∈ A, ((if δ * #A ≤ r A (a - b) then (#A : ℝ) else 0) + δ * #A) := by
          refine sum_le_sum fun a _ => ?_
          have := r_le A (a - b)
          have : (r A (a - b) : ℝ) ≤ #A := by exact_mod_cast this
          split_ifs with c
          · nlinarith
          · push Not at c; linarith
      _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp only [sum_const, nsmul_eq_mul, nbr]
          ring
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at key
  refine le_of_mul_le_mul_left ?_ pos
  nlinarith

/-- The common neighbours of a and a'. -/
def common (A : Finset G) (δ : ℝ) (a a' : G) : Finset G :=
  {b ∈ A | a ∈ nbr A δ b ∧ a' ∈ nbr A δ b}

def Bad (A : Finset G) (δ : ℝ) (a a' : G) : Prop :=
  (#(common A δ a a') : ℝ) < δ ^ 2 * #A / 16

lemma bad_comm (A : Finset G) (δ : ℝ) (a a' : G) : Bad A δ a a' ↔ Bad A δ a' a := by
  unfold Bad common; simp only [and_comm]

/-- The bad pairs in N(b)². -/
def badPairs (A : Finset G) (δ : ℝ) (b : G) : Finset (G × G) :=
  {q ∈ nbr A δ b ×ˢ nbr A δ b | Bad A δ q.1 q.2}

/-- Each bad pair is counted for few elements b. -/
lemma few_bad (A : Finset G) (δ : ℝ) :
    ∑ b ∈ A, (#(badPairs A δ b) : ℝ) ≤ δ ^ 2 * (#A : ℝ) ^ 3 / 16 := by
  have sub : ∀ b, badPairs A δ b =
      {q ∈ A ×ˢ A | Bad A δ q.1 q.2 ∧ q.1 ∈ nbr A δ b ∧ q.2 ∈ nbr A δ b} := by
    intro b; ext q
    simp only [badPairs, mem_filter, mem_product, nbr]; tauto
  calc ∑ b ∈ A, (#(badPairs A δ b) : ℝ)
      = ∑ q ∈ A ×ˢ A, if Bad A δ q.1 q.2 then (#(common A δ q.1 q.2) : ℝ) else 0 := by
        simp_rw [sub, card_filter]
        push_cast
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        split_ifs with c <;> simp [c, common]
    _ ≤ ∑ q ∈ A ×ˢ A, δ ^ 2 * #A / 16 := by
        refine sum_le_sum fun q _ => ?_
        split_ifs with c
        · exact c.le
        · positivity
    _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

/-- Step 2. A neighbourhood that is large and has few bad pairs. -/
lemma good_nbr (A : Finset G) (ne : A.Nonempty) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : δ * (#A : ℝ) ^ 2 ≤ ∑ b ∈ A, (#(nbr A δ b) : ℝ)) :
    ∃ b ∈ A, δ ^ 2 * (#A : ℝ) ^ 2 / 2 ≤ (#(nbr A δ b) : ℝ) ^ 2 ∧
      8 * (#(badPairs A δ b) : ℝ) ≤ (#(nbr A δ b) : ℝ) ^ 2 := by
  have pos : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun b => (#(nbr A δ b) : ℝ))
  have sq1 := pow_le_pow_left₀ (by positivity) h 2
  have low : δ ^ 2 * (#A : ℝ) ^ 3 ≤ ∑ b ∈ A, (#(nbr A δ b) : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ pos
    calc _ = (δ * (#A : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := sq1.trans cs
  have tot : ∑ b ∈ A, δ ^ 2 * (#A : ℝ) ^ 2 / 2 ≤
      ∑ b ∈ A, ((#(nbr A δ b) : ℝ) ^ 2 - 8 * #(badPairs A δ b)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have := few_bad A δ
    nlinarith
  obtain ⟨b, hb, e⟩ := exists_le_of_sum_le ne tot
  have p1 : 0 ≤ δ ^ 2 * (#A : ℝ) ^ 2 / 2 := by positivity
  have p2 : (0 : ℝ) ≤ #(badPairs A δ b) := by positivity
  exact ⟨b, hb, by linarith, by linarith⟩

/-- A': the elements of N that form few bad pairs with elements of N. -/
def core (A : Finset G) (δ : ℝ) (b : G) : Finset G :=
  {a ∈ nbr A δ b | (#{z ∈ nbr A δ b | Bad A δ a z} : ℝ) ≤ #(nbr A δ b) / 4}

/-- Step 3. At least half of N is in A'. -/
lemma core_large (A : Finset G) (δ : ℝ) (b : G) (pos : (0 : ℝ) < #(nbr A δ b))
    (h : 8 * (#(badPairs A δ b) : ℝ) ≤ (#(nbr A δ b) : ℝ) ^ 2) :
    (#(nbr A δ b) : ℝ) / 2 ≤ #(core A δ b) := by
  set N := nbr A δ b with hN
  let T := {a ∈ N | ¬ (#{z ∈ N | Bad A δ a z} : ℝ) ≤ #N / 4}
  have split : (#(core A δ b) : ℝ) + #T = #N := by
    exact_mod_cast card_filter_add_card_filter_not (s := N)
      (fun a => (#{z ∈ N | Bad A δ a z} : ℝ) ≤ #N / 4)
  have count : (#T : ℝ) * (#N / 4) ≤ #(badPairs A δ b) := by
    calc (#T : ℝ) * (#N / 4) = ∑ a ∈ T, (#N / 4 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ T, (#{z ∈ N | Bad A δ a z} : ℝ) :=
          sum_le_sum fun a ha => (not_le.mp (mem_filter.mp ha).2).le
      _ ≤ ∑ a ∈ N, (#{z ∈ N | Bad A δ a z} : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by simp only [badPairs, card_filter, sum_product, ← hN]; push_cast; rfl
  have : (#T : ℝ) * #N ≤ (#N / 2) * #N := by nlinarith
  have := le_of_mul_le_mul_right this pos
  linarith

/-- The value (x₁-x₂)-(x₃-x₄)+(x₅-x₆)-(x₇-x₈). -/
def value (q : (G × G) × (G × G) × (G × G) × (G × G)) : G :=
  (q.1.1 - q.1.2) - (q.2.1.1 - q.2.1.2) + (q.2.2.1.1 - q.2.2.1.2) - (q.2.2.2.1 - q.2.2.2.2)

/-- All elements of A⁸. -/
def eight (A : Finset G) : Finset ((G × G) × (G × G) × (G × G) × (G × G)) :=
  (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)

/-- Step 4, the paths. Each difference in A'-A' is written in many ways by eight elements. -/
lemma many (A : Finset G) (δ : ℝ) (hδ : 0 ≤ δ) (b a a' : G) (ha : a ∈ core A δ b)
    (ha' : a' ∈ core A δ b) :
    (#(nbr A δ b) : ℝ) / 2 * (δ ^ 2 * #A / 16) ^ 2 * (δ * #A) ^ 4 ≤
      #{q ∈ eight A | value q = a - a'} := by
  set N := nbr A δ b
  let Z := {z ∈ N | ¬ Bad A δ a z ∧ ¬ Bad A δ z a'}
  have hZ : (#N : ℝ) / 2 ≤ #Z := by
    have cover : N ⊆ Z ∪ ({z ∈ N | Bad A δ a z} ∪ {z ∈ N | Bad A δ a' z}) := by
      intro z hz
      simp only [Z, mem_union, mem_filter, bad_comm A δ z a']; tauto
    have c1 : (#N : ℝ) ≤ #Z + (#{z ∈ N | Bad A δ a z} + #{z ∈ N | Bad A δ a' z}) := by
      exact_mod_cast (card_le_card cover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp ha').2
    linarith
  let T := Z.sigma fun z => common A δ a z ×ˢ common A δ z a'
  have hT : (#N : ℝ) / 2 * (δ ^ 2 * #A / 16) ^ 2 ≤ #T := by
    rw [card_sigma]; push_cast
    calc _ ≤ (#Z : ℝ) * (δ ^ 2 * #A / 16) ^ 2 := by gcongr
      _ = ∑ z ∈ Z, (δ ^ 2 * #A / 16) * (δ ^ 2 * #A / 16) := by
          rw [sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨-, g, g'⟩ := mem_filter.mp hz
          rw [card_product, Nat.cast_mul]
          exact mul_le_mul (not_lt.mp g) (not_lt.mp g') (by positivity) (by positivity)
  let F (t : Σ _ : G, G × G) := reps A (a - t.2.1) ×ˢ reps A (t.1 - t.2.1) ×ˢ
    reps A (t.1 - t.2.2) ×ˢ reps A (a' - t.2.2)
  have disj : (T : Set (Σ _ : G, G × G)).PairwiseDisjoint F := by
    rintro ⟨z, u, v⟩ - ⟨z', u', v'⟩ - ne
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
    obtain ⟨⟨z, u, v⟩, -, hq⟩ := mem_biUnion.mp hq
    simp only [F, mem_product, reps, mem_filter] at hq
    obtain ⟨⟨p1, e1⟩, ⟨p2, e2⟩, ⟨p3, e3⟩, p4, e4⟩ := hq
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [eight, mem_product]; exact ⟨p1, p2, p3, p4⟩
    · rw [value, e1, e2, e3, e4]; abel
  have big : ∀ t ∈ T, (δ * #A) ^ 4 ≤ (#(F t) : ℝ) := by
    rintro ⟨z, u, v⟩ ht
    simp only [T, mem_sigma, mem_product, common, mem_filter, nbr] at ht
    obtain ⟨-, ⟨-, ⟨-, h1⟩, -, h2⟩, -, ⟨-, h3⟩, -, h4⟩ := ht
    have p : 0 ≤ δ * #A := by positivity
    simp only [F, card_product]; push_cast
    calc (δ * #A) ^ 4 = (δ * #A) * ((δ * #A) * ((δ * #A) * (δ * #A))) := by ring
      _ ≤ _ := by
        unfold r at h1 h2 h3 h4
        gcongr
  calc _ ≤ (#T : ℝ) * (δ * #A) ^ 4 := by gcongr
    _ = ∑ t ∈ T, (δ * #A) ^ 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, (#(F t) : ℝ) := sum_le_sum big
    _ = #(T.biUnion F) := by rw [card_biUnion disj]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast card_le_card sub

/-- Step 4, the count. The representations of different differences are disjoint. -/
lemma few_differences (A : Finset G) (δ : ℝ) (hδ : 0 ≤ δ) (b : G) :
    (#(core A δ b - core A δ b) : ℝ) *
      ((#(nbr A δ b) : ℝ) / 2 * (δ ^ 2 * #A / 16) ^ 2 * (δ * #A) ^ 4) ≤ (#A : ℝ) ^ 8 := by
  have tot : ∑ x ∈ core A δ b - core A δ b, #{q ∈ eight A | value q = x} ≤ #(eight A) := by
    rw [← card_biUnion fun x _ y _ ne => disjoint_left.mpr fun q h h' =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)]
    exact card_le_card (biUnion_subset.mpr fun x _ => filter_subset _ _)
  have size : (#(eight A) : ℝ) = (#A : ℝ) ^ 8 := by
    simp only [eight, card_product]; push_cast; ring
  rw [← size, ← nsmul_eq_mul, ← sum_const]
  have tot' : ∑ x ∈ core A δ b - core A δ b, (#{q ∈ eight A | value q = x} : ℝ) ≤
      #(eight A) := by exact_mod_cast tot
  refine le_trans (sum_le_sum fun x hx => ?_) tot'
  obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.mp hx
  exact many A δ hδ b a a' ha ha'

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
  obtain ⟨b, -, s2, s2'⟩ := good_nbr A ne δ pδ.le s1
  have pN : (0 : ℝ) < #(nbr A δ b) := by
    have : 0 < δ ^ 2 * (#A : ℝ) ^ 2 / 2 := by positivity
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun e => ?_
    rw [← e] at s2
    norm_num at s2
    linarith
  have s3 := core_large A δ b pN s2'
  have s4 := few_differences A δ pδ.le b
  refine ⟨core A δ b, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · refine le_trans ?_ s3
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have : (#A : ℝ) / (6 * K) = δ * #A / 3 := by rw [hδ]; field_simp; norm_num
    rw [this]
    nlinarith [sq_nonneg (δ * #A)]
  · set N : ℝ := (#(nbr A δ b) : ℝ)
    set n : ℝ := (#A : ℝ)
    set D : ℝ := (#(core A δ b - core A δ b) : ℝ)
    set c : ℝ := (#(core A δ b) : ℝ)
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
