import Arche.Lessons.Morse.Building
import Arche.Lessons.Morse.OneSimplex

/-! Morse's inequalities for an acyclic matching (top.morse.inequalities). -/
noncomputable section
namespace Arche.Lessons.Morse.Inequalities
open Relation Matching Building OneSimplex Finset
open Arche.Lessons.Simplicial.Chains (Complex Face H)
open Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Simplicial.Euler (alt)

variable {V : Type} [Finite V] {K : Complex V}

/-- The number of the critical simplices of dimension `n` that lie in `N`. -/
def countIn (M : SimplexMatching K) (N : Complex V) (n : ℕ) : ℕ :=
  {s | M.Critical s ∧ s ∈ N.faces ∧ s.card = n + 1}.ncard

/-- The number `c_n` of the critical simplices of dimension `n`. -/
def critical (M : SimplexMatching K) (n : ℕ) : ℕ := {s | M.Critical s ∧ s.card = n + 1}.ncard

/-- The sum `a_n - a_{n-1} + ⋯ + (-1)^n a_0`. -/
def sums (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range (n+1), (-1)^(n-i) * a i

lemma sums_zero (a : ℕ → ℤ) : sums a 0 = a 0 := by simp [sums]

lemma sums_succ (a : ℕ → ℤ) (n : ℕ) : sums a (n+1) = a (n+1) - sums a n := by
  unfold sums
  rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul,add_comm,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = (n - i) + 1 by have := mem_range.mp hi; omega,pow_succ]
  ring

lemma sums_sub (a b : ℕ → ℤ) (n : ℕ) : sums (fun i => a i - b i) n = sums a n - sums b n := by
  simp [sums,mul_sub]

/-- If the entries in the dimensions `m` and `m - 1` both increase by one, only the sum with the
number `m - 1` changes, and it increases by one. -/
lemma sums_change {a b : ℕ → ℤ} {m : ℕ} (pos : 0 < m) (h : ∀ n, b n = a n + (if n = m then 1 else 0) +
    if n + 1 = m then 1 else 0) (n : ℕ) : sums b n = sums a n + if n + 1 = m then 1 else 0 := by
  induction n with
  | zero =>
    rw [sums_zero,sums_zero,h,ite_eq_right pos.ne,add_zero]
  | succ n ih =>
    rw [sums_succ,sums_succ,ih,h]
    ring

variable [LinearOrder V] (R : Type) [Field R] (M : SimplexMatching K)

/-- The differences `c_n - b_n` for a subcomplex. -/
def excess (N : Complex V) (n : ℕ) : ℤ := countIn M N n - betti R N n

variable {R M} {L N : Complex V}

omit [LinearOrder V] in
/-- A new critical simplex counts in its dimension. -/
lemma countCritical {c : Finset V} {m : ℕ} (hc : M.Critical c) (no : c ∉ L.faces)
    (e : N.faces = insert c L.faces) (card : c.card = m + 1) (n : ℕ) :
    countIn M N n = countIn M L n + if n = m then 1 else 0 := by
  unfold countIn
  split
  · next h =>
    subst h
    rw [← Set.ncard_insert_of_notMem (a := c) (fun h : _ ∧ _ ∧ _ => no h.2.1) (Set.toFinite _)]
    congr 1
    ext s
    simp only [e,Set.mem_insert_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a,rfl | b,d⟩
      · exact .inl rfl
      · exact .inr ⟨a,b,d⟩
    · rintro (rfl | ⟨a,b,d⟩)
      · exact ⟨hc,.inl rfl,card⟩
      · exact ⟨a,.inr b,d⟩
  · next h =>
    rw [add_zero]
    congr 1
    ext s
    simp only [e,Set.mem_insert_iff,Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨?_,fun a => ⟨.inr a.1,a.2⟩⟩
    rintro ⟨rfl | b,d⟩
    · omega
    · exact ⟨b,d⟩

/-- A pair changes neither the numbers of critical simplices nor the homology. -/
lemma pair (h : AddPair M L N) (n : ℕ) : excess R M N n = excess R M L n := by
  obtain ⟨s,t,p,_,_,e,a,g,_,rfl⟩ := h
  have b : betti R N n = betti R (remove g) n :=
    (LinearEquiv.ofBijective _ (isomorphism g R false (n+1))).finrank_eq.symm
  have c : countIn M N n = countIn M (remove g) n := by
    unfold countIn
    congr 1
    ext x
    simp only [e,Set.mem_insert_iff,Set.mem_ofPred_eq]
    refine and_congr_right fun hx => ⟨?_,fun a => ⟨.inr (.inr a.1),a.2⟩⟩
    rintro ⟨rfl | rfl | b,d⟩
    · exact ((hx.2 _ p).1 rfl).elim
    · exact ((hx.2 _ p).2 rfl).elim
    · exact ⟨b,d⟩
  rw [excess,excess,b,c]

/-- Step 2, one step of the construction. No sum of the differences decreases. -/
lemma step (h : Add M L N) (n : ℕ) : sums (excess R M L) n ≤ sums (excess R M N) n := by
  rcases h with ⟨c,hc,no,e⟩ | h
  · obtain ⟨m,card⟩ : ∃ m, c.card = m + 1 :=
      ⟨c.card - 1,by have := hc.1.2.card_pos; omega⟩
    have cc := countCritical hc no e card
    rcases oneSimplex (R := R) e no card with b | ⟨pos,b⟩
    · apply le_of_eq
      congr 1
      funext i
      rw [excess,excess,cc i,b i]
      push_cast
      ring
    · rw [sums_change (a := excess R M L) (b := excess R M N) (m := m) pos]
      · split <;> simp
      · intro i
        rw [excess,excess,cc i,← b i]
        push_cast
        ring
  · rw [show excess R M N = excess R M L from funext (pair h)]

/-- Without simplices of dimension `n` there is no homology in this dimension. -/
lemma vanish {n : ℕ} (h : ∀ s ∈ N.faces, s.card ≠ n + 1) : betti R N n = 0 := by
  let := finiteE (V := V) R
  have zero : Simplicial.Chains.Z R N false (n+1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx,_⟩
    have empty : ((Simplicial.Chains.basis R).repr x).support = ∅ := by
      by_contra ne
      obtain ⟨s,hs⟩ := Finset.nonempty_of_ne_empty ne
      obtain ⟨a,b⟩ := supports.mp hx s hs
      exact h s a b
    simpa using empty
  have := cycles (R := R) N n
  rw [zero,finrank_bot] at this
  omega

/-- Step 2. All sums of the differences are nonnegative at the end. -/
lemma nonnegative (hM : M.Acyclic) (n : ℕ) : 0 ≤ sums (excess R M K) n := by
  obtain ⟨⟨r,F,first,final,h⟩,_⟩ := building K M hM
  have zero : sums (excess R M (void V)) n = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have b : betti R (void V) i = 0 := by
      refine vanish fun s hs => ?_
      rw [show s = ∅ from hs]
      simp
    have c : countIn M (void V) i = 0 := by
      unfold countIn
      rw [Set.ncard_eq_zero (Set.toFinite _),Set.eq_empty_iff_forall_notMem]
      rintro s ⟨hs,e,_⟩
      exact hs.1.2.ne_empty e
    rw [excess,b,c]
    simp
  have all (i : ℕ) (hi : i ≤ r) : 0 ≤ sums (excess R M (F i)) n := by
    induction i with
    | zero => rw [first,zero]
    | succ i ih => exact (ih (by omega)).trans (step (h i (by omega)).2 n)
  have := all r le_rfl
  rwa [final] at this

omit [LinearOrder V] in
lemma countAll (n : ℕ) : countIn M K n = critical M n := by
  unfold countIn critical
  congr 1
  ext s
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1.1,h.2⟩⟩

omit [Finite V] [LinearOrder V] in
/-- The alternating sum with the signs of the Euler characteristic. -/
lemma alternating (a : ℕ → ℤ) (n : ℕ) : alt (n+1) a = (-1)^n * sums a n := by
  unfold alt sums
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : n = i + (n - i) := by have := mem_range.mp hi; omega
  rw [← mul_assoc,← pow_add]
  congr 1
  rw [show n + (n - i) = i + 2 * (n - i) by omega,pow_add,pow_mul]
  simp

/-- top.morse.inequalities.proof. For each field `R`, with `c_n = critical M n` and
`b_n = betti R K n`: the inequalities between the alternating sums, `c_n ≥ b_n`, and the equality of
the alternating sums of all `c_n` and of all `b_n` with the Euler characteristic. The last sums run
over `n < |V|`; in the other dimensions `c_n = b_n = 0`. -/
theorem inequalities (R : Type) [Field R] (K : Complex V) (M : SimplexMatching K)
    (hM : M.Acyclic) :
    (∀ n, ∑ i ∈ range (n+1), (-1 : ℤ)^(n-i) * betti R K i ≤
      ∑ i ∈ range (n+1), (-1 : ℤ)^(n-i) * critical M i) ∧
    (∀ n, betti R K n ≤ critical M n) ∧
    (∀ n, Nat.card V ≤ n → critical M n = 0 ∧ betti R K n = 0) ∧
    ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * critical M n =
      ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * betti R K n ∧
    ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * betti R K n =
      ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * Nat.card (Face K (n+1)) := by
  have ex : excess R M K = fun n => (critical M n : ℤ) - betti R K n :=
    funext fun n => by rw [excess,countAll]
  have pos (n : ℕ) : 0 ≤ sums (excess R M K) n := nonnegative hM n
  have none (n : ℕ) (hn : Nat.card V ≤ n) (s : Finset V) : s.card ≠ n + 1 := by
    let := Fintype.ofFinite V
    have := s.card_le_univ
    rw [Nat.card_eq_fintype_card] at hn
    omega
  have large (n : ℕ) (hn : Nat.card V ≤ n) : critical M n = 0 ∧ betti R K n = 0 := by
    refine ⟨?_,vanish fun s _ => none n hn s⟩
    unfold critical
    rw [Set.ncard_eq_zero (Set.toFinite _),Set.eq_empty_iff_forall_notMem]
    exact fun s hs => none n hn s hs.2
  refine ⟨fun n => ?_,fun n => ?_,large,?_,(Simplicial.Euler.dimensions R K).symm⟩
  · have := pos n
    rw [ex,sums_sub] at this
    exact sub_nonneg.mp this
  · -- `c_n - b_n = s_n + s_{n-1}`
    have h : 0 ≤ excess R M K n := by
      cases n with
      | zero => rw [← sums_zero (excess R M K)]; exact pos 0
      | succ n =>
        have := sums_succ (excess R M K) n
        have := pos n
        have := pos (n+1)
        omega
    rw [ex] at h
    exact_mod_cast sub_nonneg.mp h
  · -- for large `n` both `s_n` and `s_{n-1} = -s_n` are nonnegative
    rcases hn : Nat.card V with _ | n
    · simp
    have e : excess R M K (n+1) = 0 := by
      have := large (n+1) hn.le
      rw [ex]
      simp [this]
    have zero : sums (excess R M K) n = 0 := by
      have := sums_succ (excess R M K) n
      have := pos n
      have := pos (n+1)
      omega
    have a : sums (fun i => (critical M i : ℤ)) n = sums (fun i => (betti R K i : ℤ)) n := by
      rw [ex,sums_sub] at zero
      exact sub_eq_zero.mp zero
    have := alternating (fun i => (critical M i : ℤ)) n
    rw [a,← alternating] at this
    exact this

end Arche.Lessons.Morse.Inequalities
