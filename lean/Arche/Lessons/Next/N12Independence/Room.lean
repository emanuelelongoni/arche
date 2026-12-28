import Mathlib
import Arche.Lessons.FiniteChance.Expectation
import Arche.Lessons.Next.N12Chance.Symmetry
import Arche.Lessons.Next.N12Chance.Laws

/-!
# How much room independence needs

Variables with values in any sets on a finite probability space (`FiniteChance.Space`).
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Room
open Finset Arche.Lessons.FiniteChance.Space
open Arche.Lessons.Next.N12Chance.Laws (prob_filter law)
open Arche.Lessons.Next.N12Chance.Symmetry (Invariant constant_on_orbits equal_weights)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- The number of outcomes of positive weight. -/
def outcomes : ℕ := #{ω | 0 < p.w ω}

/-- `X_1, …, X_n` are independent. -/
def Independent {n : ℕ} {S : Fin n → Type} (X : ∀ i, Ω → S i) : Prop :=
  ∀ x : ∀ i, S i, P p (fun ω => ∀ i, X i ω = x i) = ∏ i, P p (fun ω => X i ω = x i)

/-- Two variables are independent. -/
def Independent₂ {S T : Type} (X : Ω → S) (Y : Ω → T) : Prop :=
  ∀ x y, P p (fun ω => X ω = x ∧ Y ω = y) = P p (fun ω => X ω = x) * P p (fun ω => Y ω = y)

lemma prob_pos {A : Ω → Prop} : 0 < P p A ↔ ∃ ω, A ω ∧ 0 < p.w ω := by
  rw [prob_filter, sum_pos_iff_of_nonneg fun i _ => p.pos i]
  simp

/-- A variable that does not take one value with the probability `1` takes at least two values with
positive probability. -/
lemma two_values {S : Type} (X : Ω → S) (h : ∀ x, P p (fun ω => X ω = x) ≠ 1) :
    ∃ a b, a ≠ b ∧ 0 < P p (fun ω => X ω = a) ∧ 0 < P p (fun ω => X ω = b) := by
  obtain ⟨u, _, hu⟩ : ∃ u ∈ (univ : Finset Ω), 0 < p.w u :=
    (sum_pos_iff_of_nonneg fun i _ => p.pos i).mp (p.total ▸ one_pos)
  have : ∃ v, X v ≠ X u ∧ 0 < p.w v := by
    by_contra k
    push Not at k
    apply h (X u)
    rw [prob_filter, ← p.total]
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    exact le_antisymm (k v (by simpa using hv)) (p.pos v)
  obtain ⟨v, hv, pos⟩ := this
  exact ⟨X u, X v, hv.symm, (prob_pos p).mpr ⟨u, rfl, hu⟩, (prob_pos p).mpr ⟨v, rfl, pos⟩⟩

/-- Step 1, part (a). Each of the `2 ^ n` combinations contains an outcome of positive weight. -/
theorem part_a {n : ℕ} {S : Fin n → Type} (X : ∀ i, Ω → S i)
    (h : ∀ i x, P p (fun ω => X i ω = x) ≠ 1) (ind : Independent p X) :
    2 ^ n ≤ outcomes p := by
  choose a b ne pa pb using fun i => two_values p (X i) (h i)
  let x (c : Fin n → Bool) (i : Fin n) : S i := if c i then a i else b i
  have pos (c : Fin n → Bool) : ∃ ω, (∀ i, X i ω = x c i) ∧ 0 < p.w ω := by
    rw [← prob_pos p, ind]
    refine prod_pos fun i _ => ?_
    cases e : c i <;> simp [x, e, pa, pb]
  choose f hf wf using pos
  -- different combinations have no common outcome
  have inj : Function.Injective f := by
    intro c d e
    funext i
    have k : x c i = x d i := by rw [← hf c i, ← hf d i, e]
    cases hc : c i <;> cases hd : d i <;> simp_all [x, (ne i).symm]
  calc 2 ^ n = #(univ : Finset (Fin n → Bool)) := by simp
    _ ≤ outcomes p := card_le_card_of_injOn f (fun c _ => by simp [wf]) inj.injOn

/-- The variable `1 - q` on the event `A` and `-q` elsewhere, for `q = P(A)`. -/
def centred (A : Ω → Prop) (ω : Ω) : ℝ := if A ω then 1 - P p A else -P p A

lemma centred_eq (A : Ω → Prop) (ω : Ω) :
    centred p A ω = (if A ω then 1 else 0) - P p A := by
  unfold centred; split <;> ring

lemma centred_mean (A : Ω → Prop) : E p (centred p A) = 0 := by
  have k := linear p 1 (-P p A) (fun ω => if A ω then 1 else 0) (fun _ => 1)
  rw [const] at k
  have : E p (fun ω => if A ω then 1 else 0) = P p A := rfl
  rw [this] at k
  convert k using 1
  · congr 1; ext ω; rw [centred_eq]; ring
  · ring

lemma centred_mul (A B : Ω → Prop) : E p (fun ω => centred p A ω * centred p B ω) =
    P p (fun ω => A ω ∧ B ω) - P p A * P p B := by
  have k := linear p 1 (-P p B) (fun ω => if A ω ∧ B ω then 1 else 0) (fun ω => if A ω then 1 else 0)
  have l := linear p 1 (-P p A) (fun ω => 1 * (if A ω ∧ B ω then 1 else 0) +
    -P p B * (if A ω then 1 else 0)) (centred p B)
  rw [k, centred_mean] at l
  have e : E p (fun ω => if A ω then 1 else 0) = P p A := rfl
  have e' : E p (fun ω => if A ω ∧ B ω then 1 else 0) = P p (fun ω => A ω ∧ B ω) := by
    unfold P; congr!
  rw [e, e'] at l
  convert l using 1
  · congr 1; ext ω
    simp only [centred_eq]
    by_cases a : A ω <;> by_cases b : B ω <;> simp [a, b] <;> ring
  · ring

/-- Step 2, part (b). The variables `Z_i` and the constant `1` are perpendicular, so they are
linearly independent functions on the outcomes of positive weight. -/
theorem part_b {n : ℕ} {S : Fin n → Type} (X : ∀ i, Ω → S i)
    (h : ∀ i x, P p (fun ω => X i ω = x) ≠ 1)
    (ind : ∀ i j, i ≠ j → Independent₂ p (X i) (X j)) : n + 1 ≤ outcomes p := by
  choose a b ne pa pb using fun i => two_values p (X i) (h i)
  let A (i : Fin n) (ω : Ω) : Prop := X i ω = a i
  have lt (i) : P p (A i) < 1 := by
    refine lt_of_le_of_ne ?_ (h i (a i))
    refine (mono p (Y := fun _ => 1) fun ω => ?_).trans_eq (const p 1)
    split <;> norm_num
  -- `Z none = 1` is the constant `Z_0`
  let Z : Option (Fin n) → Ω → ℝ := fun o => o.elim (fun _ => 1) fun i => centred p (A i)
  have cross (i j) (ij : i ≠ j) : E p (fun ω => Z i ω * Z j ω) = 0 := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl ij
    · simpa [Z] using centred_mean p (A j)
    · simpa [Z] using centred_mean p (A i)
    · have ne : i ≠ j := fun e => ij (e ▸ rfl)
      change E p (fun ω => centred p (A i) ω * centred p (A j) ω) = 0
      rw [centred_mul, ind i j ne (a i) (a j), sub_self]
  have square (j) : 0 < E p (fun ω => Z j ω * Z j ω) := by
    rcases j with _ | j
    · simp [Z, const]
    · change 0 < E p (fun ω => centred p (A j) ω * centred p (A j) ω)
      rw [centred_mul]
      simp only [and_self]
      have := mul_pos (pa j) (sub_pos.mpr (lt j))
      change 0 < P p (A j) * (1 - P p (A j)) at this
      change 0 < P p (A j) - P p (A j) * P p (A j)
      linarith
  have li : LinearIndependent ℝ fun (o : Option (Fin n)) (ω : {ω // 0 < p.w ω}) => Z o ω := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    -- multiply by `Z_j` and take the expectation
    have zero : E p (fun ω => ∑ i, c i * (Z i ω * Z j ω)) = 0 := by
      refine sum_eq_zero fun ω _ => ?_
      rcases (p.pos ω).eq_or_lt with w | w
      · rw [← w, mul_zero]
      · have := congrFun hc ⟨ω, w⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simp only [← mul_assoc]
        rw [← sum_mul, this, zero_mul, zero_mul]
    rw [sums p univ fun i ω => c i * (Z i ω * Z j ω)] at zero
    simp only [FiniteChance.Expectation.scale] at zero
    rw [sum_eq_single j (fun i _ ij => by rw [cross i j ij, mul_zero]) (by simp)] at zero
    exact (mul_eq_zero.mp zero).resolve_right (square j).ne'
  have k := li.fintype_card_le_finrank
  simpa [outcomes, Fintype.card_subtype] using k

/-! ## Step 3: parities of tosses -/

/-- The results of `k` tosses. `1` is heads and `0` is tails, and all results are equally likely. -/
abbrev Tosses (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ}

/-- `X_I` is `0` if the number of heads among the tosses in `I` is even, and `1` if it is odd. -/
def parity (I : Finset (Fin k)) (ω : Tosses k) : ZMod 2 :=
  if Even #{i ∈ I | ω i = 1} then 0 else 1

lemma parity_eq (I : Finset (Fin k)) (ω : Tosses k) : parity I ω = ∑ i ∈ I, ω i := by
  have two : ∀ z : ZMod 2, z = if z = 1 then 1 else 0 := by decide
  rw [sum_congr rfl fun i _ => two (ω i), sum_boole]
  unfold parity
  split_ifs with h
  · exact ((ZMod.natCast_eq_zero_iff_even).mpr h).symm
  · exact ((ZMod.natCast_eq_one_iff_odd).mpr (Nat.not_even_iff_odd.mp h)).symm

lemma parity_add (I : Finset (Fin k)) (g ω : Tosses k) :
    parity I (g + ω) = parity I g + parity I ω := by
  simp [parity_eq, sum_add_distrib]

/-- Turning over the toss `i` alone. -/
lemma parity_single (I : Finset (Fin k)) (i : Fin k) :
    parity I (Pi.single i 1) = if i ∈ I then 1 else 0 := by
  simp [parity_eq, Pi.single_apply]

/-- Turning over some of the tosses changes the pair of the values of `X_I` and `X_J`. -/
@[instance_reducible]
def turn (I J : Finset (Fin k)) : MulAction (Multiplicative (Tosses k)) (ZMod 2 × ZMod 2) where
  smul g v := (parity I g.toAdd + v.1, parity J g.toAdd + v.2)
  one_smul v := by
    change (parity I 0 + v.1, parity J 0 + v.2) = v
    simp [parity_eq]
  mul_smul g h v := by
    change (parity I (g.toAdd + h.toAdd) + v.1, parity J (g.toAdd + h.toAdd) + v.2) =
      (parity I g.toAdd + (parity I h.toAdd + v.1), parity J g.toAdd + (parity J h.toAdd + v.2))
    simp only [parity_add, add_assoc]

/-- The turnings carry each of the four pairs to every other. -/
lemma reach {I J : Finset (Fin k)} (hI : I.Nonempty) (hJ : J.Nonempty) (ne : I ≠ J)
    (s t : ZMod 2) : ∃ g : Tosses k, parity I g = s ∧ parity J g = t := by
  have scale (K : Finset (Fin k)) (c : ZMod 2) (g : Tosses k) :
      parity K (c • g) = c * parity K g := by simp [parity_eq, mul_sum]
  -- the case of an `i ∈ I` outside `J`
  have case (I J : Finset (Fin k)) (hJ : J.Nonempty) (i : Fin k) (iI : i ∈ I) (iJ : i ∉ J)
      (s t : ZMod 2) : ∃ g : Tosses k, parity I g = s ∧ parity J g = t := by
    obtain ⟨j, hj⟩ := hJ
    let q := parity I (Pi.single j 1)
    refine ⟨(s - t * q) • Pi.single i 1 + t • Pi.single j 1, ?_, ?_⟩
    · rw [parity_add, scale, scale, parity_single I i, ite_eq_left iI]
      change (s - t * q) * 1 + t * q = s
      ring
    · rw [parity_add, scale, scale, parity_single J i, parity_single J j, ite_eq_right iJ, ite_eq_left hj]
      ring
  by_cases sub : I ⊆ J
  · have : ¬ J ⊆ I := fun k => ne (sub.antisymm k)
    obtain ⟨i, iJ, iI⟩ := not_subset.mp this
    obtain ⟨g, a, b⟩ := case J I hI i iJ iI t s
    exact ⟨g, b, a⟩
  · obtain ⟨i, iI, iJ⟩ := not_subset.mp sub
    exact case I J hJ i iI iJ s t

/-- Turnings do not change chances. -/
lemma turned (g : Tosses k) (A : Tosses k → Prop) :
    P (uniform (Tosses k)) (fun ω => A (g + ω)) = P (uniform (Tosses k)) A := by
  unfold P E uniform
  exact Equiv.sum_comp (Equiv.addLeft g)
    fun ω => (if A ω then (1 : ℝ) else 0) * (Fintype.card (Tosses k) : ℝ)⁻¹

/-- Each of the four pairs has the probability `1/4`, by the theorem on symmetry. -/
lemma quarter {I J : Finset (Fin k)} (hI : I.Nonempty) (hJ : J.Nonempty) (ne : I ≠ J)
    (s t : ZMod 2) : P (uniform (Tosses k)) (fun ω => parity I ω = s ∧ parity J ω = t) = 1 / 4 := by
  let _ := turn I J
  let q := law (uniform (Tosses k)) fun ω => (parity I ω, parity J ω)
  have trans : MulAction.IsPretransitive (Multiplicative (Tosses k)) (ZMod 2 × ZMod 2) := by
    constructor
    intro v w
    obtain ⟨g, a, b⟩ := reach hI hJ ne (w.1 - v.1) (w.2 - v.2)
    refine ⟨Multiplicative.ofAdd g, ?_⟩
    change (parity I g + v.1, parity J g + v.2) = w
    rw [a, b, sub_add_cancel, sub_add_cancel]
  have inv : Invariant (Multiplicative (Tosses k)) q := by
    rw [constant_on_orbits]
    rintro v _ ⟨g, rfl⟩
    change P _ (fun ω => (parity I ω, parity J ω) = v) =
      P _ (fun ω => (parity I ω, parity J ω) = (parity I g.toAdd + v.1, parity J g.toAdd + v.2))
    rw [← turned g.toAdd fun ω =>
      (parity I ω, parity J ω) = (parity I g.toAdd + v.1, parity J g.toAdd + v.2)]
    congr 1
    funext ω
    simp [parity_add, Prod.ext_iff]
  have e := equal_weights inv (s, t)
  change P _ (fun ω => (parity I ω, parity J ω) = (s, t)) = _ at e
  simp only [Prod.mk.injEq] at e
  rw [e]
  norm_num [ZMod.card]

/-- A sum over the two values of a second parity. -/
lemma add_values (A : Tosses k → Prop) (J : Finset (Fin k)) :
    P (uniform (Tosses k)) A = P (uniform (Tosses k)) (fun ω => A ω ∧ parity J ω = 0) +
      P (uniform (Tosses k)) (fun ω => A ω ∧ parity J ω = 1) := by
  have e := linear (uniform (Tosses k)) 1 1 (fun ω => if A ω ∧ parity J ω = 0 then 1 else 0)
    (fun ω => if A ω ∧ parity J ω = 1 then 1 else 0)
  simp only [one_mul] at e
  have e' : P (uniform (Tosses k)) A = E (uniform (Tosses k)) (fun ω =>
      (if A ω ∧ parity J ω = 0 then 1 else 0) + if A ω ∧ parity J ω = 1 then 1 else 0) := by
    unfold P
    congr 1
    funext ω
    have : parity J ω = 0 ∨ parity J ω = 1 := by unfold parity; split <;> simp
    rcases this with h | h <;> simp [h]
  rw [e', e]
  unfold P
  congr!

/-- Each parity takes both values with the probability `1/2`. If there is a second nonempty set,
two quarters are added. Otherwise there is one toss, and this is turned over. -/
lemma half {I : Finset (Fin k)} (hI : I.Nonempty) (s : ZMod 2) :
    P (uniform (Tosses k)) (fun ω => parity I ω = s) = 1 / 2 := by
  by_cases h : ∃ J : Finset (Fin k), J.Nonempty ∧ I ≠ J
  · obtain ⟨J, hJ, ne⟩ := h
    rw [add_values _ J, quarter hI hJ ne, quarter hI hJ ne]
    norm_num
  · obtain ⟨i, hi⟩ := hI
    have flip (s : ZMod 2) : P (uniform (Tosses k)) (fun ω => parity I ω = s) =
        P (uniform (Tosses k)) (fun ω => parity I ω = s + 1) := by
      rw [← turned (Pi.single i 1) fun ω => parity I ω = s + 1]
      congr 1
      funext ω
      rw [parity_add, parity_single, ite_eq_left hi, add_comm s 1, add_right_inj]
    have one := add_values (fun _ : Tosses k => True) I
    have all : P (uniform (Tosses k)) (fun _ => True) = 1 := by
      simpa [P] using const (uniform (Tosses k)) 1
    simp only [true_and] at one
    have f0 := flip 0
    rw [zero_add] at f0
    rw [all] at one
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this s with rfl | rfl <;> linarith

/-- The number of the nonempty sets. -/
lemma count (k : ℕ) : Fintype.card {I : Finset (Fin k) // I.Nonempty} = 2 ^ k - 1 := by
  have : ({I : Finset (Fin k) | I.Nonempty} : Finset _) = univ.erase ∅ := by
    ext I; simp
  rw [Fintype.card_subtype, this, card_erase_of_mem (mem_univ _)]
  simp

/-- Step 3, part (c). -/
theorem part_c (k : ℕ) :
    Fintype.card (Tosses k) = 2 ^ k ∧
    Fintype.card {I : Finset (Fin k) // I.Nonempty} = 2 ^ k - 1 ∧
    (∀ (I : {I : Finset (Fin k) // I.Nonempty}) (s : ZMod 2),
      P (uniform (Tosses k)) (fun ω => parity I ω = s) = 1 / 2) ∧
    ∀ I J : {I : Finset (Fin k) // I.Nonempty}, I ≠ J →
      Independent₂ (uniform (Tosses k)) (parity I.1) (parity J.1) := by
  refine ⟨by simp [ZMod.card], count k, fun I => half I.2, fun I J ne s t => ?_⟩
  rw [quarter I.2 J.2 (fun e => ne (Subtype.ext e)), half I.2, half J.2]
  norm_num

/-- `prob.independence.room.proof`. All three parts. In (c) the values `0` and `1` are those of
`ZMod 2`, the outcomes are all equally likely, and the `2 ^ k - 1` variables are the parities. -/
theorem room :
    (∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (n : ℕ) (S : Fin n → Type) (X : ∀ i, Ω → S i),
      1 ≤ n → (∀ i x, P p (fun ω => X i ω = x) ≠ 1) →
      (Independent p X → 2 ^ n ≤ outcomes p) ∧
      ((∀ i j, i ≠ j → Independent₂ p (X i) (X j)) → n + 1 ≤ outcomes p)) ∧
    ∀ k n : ℕ, 1 ≤ k → n = 2 ^ k - 1 →
      Fintype.card (Tosses k) = n + 1 ∧
      ∃ X : Fin n → Tosses k → ZMod 2,
        (∀ i, P (uniform (Tosses k)) (fun ω => X i ω = 0) = 1 / 2 ∧
          P (uniform (Tosses k)) (fun ω => X i ω = 1) = 1 / 2) ∧
        ∀ i j, i ≠ j → Independent₂ (uniform (Tosses k)) (X i) (X j) := by
  refine ⟨fun Ω _ p n S X _ h => ⟨part_a p X h, part_b p X h⟩, ?_⟩
  rintro k n _ rfl
  obtain ⟨c, d, e, f⟩ := part_c k
  let q := (Fintype.equivFinOfCardEq d).symm
  refine ⟨by rw [c]; have := Nat.one_le_two_pow (n := k); omega, fun i => parity (q i).1,
    fun i => ⟨e _ _, e _ _⟩, fun i j ij => f _ _ fun k => ij (q.injective k)⟩

end Arche.Lessons.Next.N12Independence.Room
