import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Roman III 1.8. Use the actual subspace and ring closure tests. Internal
identity is a separate question, even for subsets closed under products. -/

namespace Arche.SequenceRings

variable (K : Type*) [RCLike K]

def LinearPart {R : Type*} [AddCommGroup R] [Module K R] (S : Set R) : Prop :=
  0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ a : K, ∀ x ∈ S, a • x ∈ S)

def RingPart {R : Type*} [Ring R] (S : Set R) : Prop :=
  0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
  (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)

def Internal {R : Type*} [Ring R] (S : Set R) : Prop :=
  ∃ e ∈ S, ∀ x ∈ S, e * x = x ∧ x * e = x

theorem negatives {R : Type*} [AddCommGroup R] [Module K R] (S : Set R)
    (linear : LinearPart K S) : ∀ x ∈ S, -x ∈ S := by
  intro x hx
  simpa only [neg_one_smul] using linear.2.2 (-1) x hx

def sparse : Set (ℕ → K) := {x | {i | x i ≠ 0}.Finite}
def fades : Set (ℕ → K) := {x | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖x n‖ < ε}
def limited : Set (ℕ → K) := {x | ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖x n‖ ≤ M}

theorem sparseClosure : LinearPart K (sparse K) ∧ RingPart (sparse K) := by
  have zero : 0 ∈ sparse K := by simp [sparse]
  have sums : ∀ x ∈ sparse K, ∀ y ∈ sparse K, x + y ∈ sparse K := by
    intro x hx y hy
    refine ((Set.Finite.union hx hy) : {i | x i ≠ 0} ∪ {i | y i ≠ 0} |>.Finite).subset ?_
    intro i hi
    change x i + y i ≠ 0 at hi
    change x i ≠ 0 ∨ y i ≠ 0
    by_cases h : x i = 0
    · exact Or.inr (by simpa [h] using hi)
    · exact Or.inl h
  have scaling : ∀ a : K, ∀ x ∈ sparse K, a • x ∈ sparse K := by
    intro a x hx
    refine Set.Finite.subset (s := {i | x i ≠ 0}) hx ?_
    intro i hi h
    exact hi (by simp [show x i = 0 from h])
  have linear : LinearPart K (sparse K) := ⟨zero, sums, scaling⟩
  have products : ∀ x ∈ sparse K, ∀ y ∈ sparse K, x * y ∈ sparse K := by
    intro x hx y _
    refine Set.Finite.subset (s := {i | x i ≠ 0}) hx ?_
    intro i hi h
    exact hi (by simp [show x i = 0 from h])
  exact ⟨linear, zero, sums, negatives K _ linear, products⟩

theorem fadesClosure : LinearPart K (fades K) ∧ RingPart (fades K) := by
  have zero : 0 ∈ fades K := by
    intro ε hε
    exact ⟨0, fun n _ => by simpa using hε⟩
  have sums : ∀ x ∈ fades K, ∀ y ∈ fades K, x + y ∈ fades K := by
    intro x hx y hy ε hε
    obtain ⟨M, hM⟩ := hx (ε/2) (half_pos hε)
    obtain ⟨N, hN⟩ := hy (ε/2) (half_pos hε)
    refine ⟨max M N, fun n hn => ?_⟩
    obtain ⟨hm, hn⟩ := max_le_iff.mp hn
    exact (norm_add_le (x n) (y n)).trans_lt
      ((add_lt_add (hM n hm) (hN n hn)).trans_eq (add_halves ε))
  have scaling : ∀ a : K, ∀ x ∈ fades K, a • x ∈ fades K := by
    intro a x hx ε hε
    have pos : 0 < ‖a‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    obtain ⟨N, hN⟩ := hx (ε / (‖a‖ + 1)) (div_pos hε pos)
    refine ⟨N, fun n hn => ?_⟩
    calc ‖a * x n‖ = ‖a‖ * ‖x n‖ := norm_mul _ _
         _ ≤ (‖a‖ + 1) * ‖x n‖ :=
           mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
         _ < ε := (lt_div_iff₀' pos).mp (hN n hn)
  have linear : LinearPart K (fades K) := ⟨zero, sums, scaling⟩
  have products : ∀ x ∈ fades K, ∀ y ∈ fades K, x * y ∈ fades K := by
    intro x hx y hy ε hε
    obtain ⟨M, hM⟩ := hx ε hε
    obtain ⟨N, hN⟩ := hy 1 one_pos
    refine ⟨max M N, fun n hn => ?_⟩
    obtain ⟨hm, hn⟩ := max_le_iff.mp hn
    calc ‖x n * y n‖ = ‖x n‖ * ‖y n‖ := norm_mul _ _
         _ ≤ ‖x n‖ := mul_le_of_le_one_right (norm_nonneg _) (hN n hn).le
         _ < ε := hM n hm
  exact ⟨linear, zero, sums, negatives K _ linear, products⟩

theorem limitedClosure : LinearPart K (limited K) ∧ RingPart (limited K) := by
  have zero : 0 ∈ limited K := ⟨0, le_rfl, fun _ => by simp⟩
  have sums : ∀ x ∈ limited K, ∀ y ∈ limited K, x + y ∈ limited K := by
    rintro x ⟨M, hm, hx⟩ y ⟨N, hn, hy⟩
    exact ⟨M + N, add_nonneg hm hn, fun n =>
      (norm_add_le (x n) (y n)).trans (add_le_add (hx n) (hy n))⟩
  have scaling : ∀ a : K, ∀ x ∈ limited K, a • x ∈ limited K := by
    rintro a x ⟨M, hm, hx⟩
    exact ⟨‖a‖ * M, mul_nonneg (norm_nonneg _) hm, fun n =>
      (norm_mul a (x n)).trans_le (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))⟩
  have linear : LinearPart K (limited K) := ⟨zero, sums, scaling⟩
  have products : ∀ x ∈ limited K, ∀ y ∈ limited K, x * y ∈ limited K := by
    rintro x ⟨M, hm, hx⟩ y ⟨N, hn, hy⟩
    exact ⟨M * N, mul_nonneg hm hn, fun n =>
      (norm_mul (x n) (y n)).trans_le (mul_le_mul (hx n) (hy n) (norm_nonneg _) hm)⟩
  exact ⟨linear, zero, sums, negatives K _ linear, products⟩

def pulse (i n : ℕ) : K := if n = i then 1 else 0

theorem single (i : ℕ) (e : ℕ → K) :
    {n | pulse K i n ≠ 0} = {i} ∧ (∀ n ≥ i + 1, pulse K i n = 0) ∧
    (∀ n, ‖pulse K i n‖ ≤ 1) ∧ (∀ n, (e * pulse K i) n = if n = i then e i else 0) ∧
    pulse K i ∈ sparse K ∧ pulse K i ∈ fades K ∧ pulse K i ∈ limited K := by
  have support : {n | pulse K i n ≠ 0} = {i} := by
    ext n
    by_cases h : n = i <;> simp [pulse, h]
  have tail : ∀ n ≥ i + 1, pulse K i n = 0 := by
    intro n hn
    exact ite_eq_right (Nat.ne_of_gt hn)
  have bound : ∀ n, ‖pulse K i n‖ ≤ 1 := by
    intro n
    by_cases h : n = i <;> simp [pulse, h]
  have read : ∀ n, (e * pulse K i) n = if n = i then e i else 0 := by
    intro n
    by_cases h : n = i <;> simp [pulse, h]
  have finite : pulse K i ∈ sparse K := by
    change {n | pulse K i n ≠ 0}.Finite
    rw [support]
    exact Set.finite_singleton i
  exact ⟨support, tail, bound, read, finite,
    fun ε hε => ⟨i + 1, fun n hn => by simpa [tail n hn] using hε⟩, 1, zero_le_one, bound⟩

theorem forced (S : Set (ℕ → K)) (h : ∀ i, pulse K i ∈ S) (e : ℕ → K)
    (left : ∀ x ∈ S, e * x = x) : e = 1 := by
  funext i
  have law := congrFun (left _ (h i)) i
  simpa [pulse] using law

theorem sparseIdentity : 1 ∉ sparse K ∧ ¬ Internal (sparse K) := by
  have outside : 1 ∉ sparse K := by simp [sparse, Set.infinite_univ]
  refine ⟨outside, ?_⟩
  rintro ⟨e, he, laws⟩
  have eq := forced K _ (fun i => (single K i e).2.2.2.2.1) e (fun x hx => (laws x hx).1)
  exact outside (eq ▸ he)

theorem fadesIdentity : 1 ∉ fades K ∧ ¬ Internal (fades K) := by
  have outside : 1 ∉ fades K := by
    intro h
    obtain ⟨N, hN⟩ := h 1 one_pos
    simpa using hN N le_rfl
  refine ⟨outside, ?_⟩
  rintro ⟨e, he, laws⟩
  have eq := forced K _ (fun i => (single K i e).2.2.2.2.2.1) e (fun x hx => (laws x hx).1)
  exact outside (eq ▸ he)

theorem limitedIdentity : 1 ∈ limited K ∧ Internal (limited K) ∧
    ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x := by
  have inside : 1 ∈ limited K := ⟨1, zero_le_one, fun n => by simp⟩
  have laws : ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x :=
    fun x _ => ⟨one_mul x, mul_one x⟩
  exact ⟨inside, ⟨1, inside, laws⟩, laws⟩

theorem classify :
    (LinearPart K (sparse K) ∧ RingPart (sparse K) ∧ 1 ∉ sparse K ∧ ¬ Internal (sparse K)) ∧
    (LinearPart K (fades K) ∧ RingPart (fades K) ∧ 1 ∉ fades K ∧ ¬ Internal (fades K)) ∧
    (LinearPart K (limited K) ∧ RingPart (limited K) ∧ 1 ∈ limited K ∧ Internal (limited K) ∧
      ∀ x ∈ limited K, 1 * x = x ∧ x * 1 = x) :=
  ⟨⟨(sparseClosure K).1, (sparseClosure K).2, sparseIdentity K⟩,
   ⟨(fadesClosure K).1, (fadesClosure K).2, fadesIdentity K⟩,
   ⟨(limitedClosure K).1, (limitedClosure K).2, limitedIdentity K⟩⟩

theorem printedCounter : RingPart (sparse K) ∧ ¬ (RingPart (sparse K) ∧ 1 ∈ sparse K) :=
  ⟨(sparseClosure K).2, fun h => (sparseIdentity K).1 h.2⟩

def axis : Set (K × K) := {x | x.2 = 0}
def reverseLine : Set (K × K) := {x | x.2 = -x.1}

theorem twoLines : LinearPart K (axis K) ∧ LinearPart K (reverseLine K) ∧
    (∀ x ∈ axis K, -x ∈ axis K) ∧ (∀ x ∈ reverseLine K, -x ∈ reverseLine K) := by
  have a : LinearPart K (axis K) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx y hy
      change x.2 + y.2 = 0
      rw [show x.2 = 0 from hx, show y.2 = 0 from hy, add_zero]
    · intro r x hx
      change r * x.2 = 0
      rw [show x.2 = 0 from hx, mul_zero]
  have b : LinearPart K (reverseLine K) := by
    refine ⟨by simp [reverseLine], ?_, ?_⟩
    · intro x hx y hy
      change x.2 + y.2 = -(x.1 + y.1)
      rw [show x.2 = -x.1 from hx, show y.2 = -y.1 from hy, neg_add]
    · intro r x hx
      change r * x.2 = -(r * x.1)
      rw [show x.2 = -x.1 from hx, mul_neg]
  exact ⟨a, b, negatives K _ a, negatives K _ b⟩

theorem square : (1, -1) ∈ reverseLine K ∧
    ((1, -1) : K × K) * (1, -1) = (1, 1) ∧ (1, 1) ∉ reverseLine K ∧
    ¬ RingPart (reverseLine K) := by
  have member : (1, -1) ∈ reverseLine K := rfl
  have product : ((1, -1) : K × K) * (1, -1) = (1, 1) := by ext <;> simp
  have outside : (1, 1) ∉ reverseLine K := by
    change (1 : K) ≠ -1
    norm_num
  exact ⟨member, product, outside, fun h => outside (product ▸ h.2.2.2 _ member _ member)⟩

theorem productCounter : LinearPart K (reverseLine K) ∧
    ¬ (∀ x ∈ reverseLine K, ∀ y ∈ reverseLine K, x * y ∈ reverseLine K) := by
  obtain ⟨member, product, outside, _⟩ := square K
  exact ⟨(twoLines K).2.1, fun h => outside (product ▸ h _ member _ member)⟩

theorem own : RingPart (axis K) ∧ (1, 0) ∈ axis K ∧
    (∀ x ∈ axis K, (1, 0) * x = x ∧ x * (1, 0) = x) ∧
    Internal (axis K) ∧ 1 ∉ axis K ∧ (0, 1) ∉ axis K := by
  have a := (twoLines K).1
  have products : ∀ x ∈ axis K, ∀ y ∈ axis K, x * y ∈ axis K := by
    intro x hx y _
    change x.2 * y.2 = 0
    rw [show x.2 = 0 from hx, zero_mul]
  have member : (1, 0) ∈ axis K := rfl
  have laws : ∀ x ∈ axis K, (1, 0) * x = x ∧ x * (1, 0) = x := by
    intro x hx
    constructor <;> ext <;> simp [show x.2 = 0 from hx]
  exact ⟨⟨a.1, a.2.1, (twoLines K).2.2.1, products⟩, member, laws,
    ⟨(1, 0), member, laws⟩, one_ne_zero, one_ne_zero⟩

theorem pairs : (LinearPart K (axis K) ∧ RingPart (axis K) ∧ Internal (axis K) ∧ 1 ∉ axis K) ∧
    (LinearPart K (reverseLine K) ∧ ¬ RingPart (reverseLine K)) :=
  ⟨⟨(twoLines K).1, (own K).1, (own K).2.2.2.1, (own K).2.2.2.2.1⟩,
    ⟨(twoLines K).2.1, (square K).2.2.2⟩⟩

end Arche.SequenceRings
