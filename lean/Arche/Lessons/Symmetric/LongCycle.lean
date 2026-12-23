import Mathlib

namespace Arche.Lessons.Symmetric.LongCycle
open Equiv

-- Write a nonempty partition as its first row and the remaining rows.
structure Shape (n : ℕ) where
  first : ℕ
  rest : List ℕ
  pos : 0 < first
  rows : ∀ a ∈ rest, 0 < a ∧ a ≤ first
  sorted : rest.Pairwise (· ≥ ·)
  size : first + rest.sum = n

variable {n : ℕ}

-- By downward closure any square forces a square in the top left.
def Square (s : Shape n) := ∃ a ∈ s.rest, 2 ≤ a

def hook (k : Fin n) : Shape n where
  first := n - k.val
  rest := List.replicate k.val 1
  pos := by omega
  rows := by
    intro a ha
    obtain rfl := (List.mem_replicate.mp ha).2
    omega
  sorted := by simp [List.pairwise_replicate]
  size := by simp [List.sum_replicate, Nat.sub_add_cancel k.isLt.le]

lemma allOnes (l : List ℕ) (h : ∀ a ∈ l, a = 1) :
    l = List.replicate l.length 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.length_cons, List.replicate_succ, h.1, ← ih h.2]

/-- x.grp.symmetric.long-cycle.solution, step 1. Square-free diagrams are
precisely hooks, with the height giving the unique index. -/
theorem classify (s : Shape n) : ¬ Square s ↔ ∃! k, hook k = s := by
  constructor
  · intro h
    have ones := allOnes s.rest fun a ha => by
      have := (s.rows a ha).1
      have : ¬ 2 ≤ a := fun e => h ⟨a, ha, e⟩
      omega
    have sz := s.size
    conv at sz => lhs; rhs; rw [ones]
    simp [List.sum_replicate] at sz
    have hp := s.pos
    refine ⟨⟨s.rest.length, by omega⟩, ?_, ?_⟩
    · have eq : n - s.rest.length = s.first := by omega
      cases s
      simp only [hook, Shape.mk.injEq] at *
      exact ⟨eq, ones.symm⟩
    · intro k e
      apply Fin.ext
      simpa [hook] using congrArg (fun t => t.rest.length) e
  · rintro ⟨k, rfl, _⟩ ⟨a,ha,he⟩
    have := (List.mem_replicate.mp ha).2
    omega

/-- x.grp.symmetric.long-cycle.solution, step 2. Sum of the squared
rim-hook signs over the height indices. -/
theorem signs (n : ℕ) : (∑ k : Fin n, ((-1 : ℤ) ^ k.val) ^ 2) = n := by
  have unit (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k, pow_mul]
    norm_num
  simp [unit]

-- Transitivity of the powers includes the singleton cycle.
variable (p : Perm (Fin n)) (x : Fin n)
  (orbit : ∀ y, ∃ i : ℕ, (p ^ i) x = y)
include orbit

lemma determined (q : Perm (Fin n)) (hq : Commute q p)
    (i : ℕ) (hi : (p ^ i) x = q x) : q = p ^ i := by
  apply Equiv.ext
  intro y
  obtain ⟨j,rfl⟩ := orbit y
  change (q * p ^ j) x = (p ^ i * p ^ j) x
  rw [(hq.pow_right j).eq, (Commute.pow_pow_self p i j).eq]
  simp [hi]

/-- x.grp.symmetric.long-cycle.solution, step 2. Evaluation at the
chosen point bijects commuting permutations with the underlying set. -/
theorem centralizer : Nat.card {q : Perm (Fin n) // Commute q p} = n := by
  let f : {q : Perm (Fin n) // Commute q p} → Fin n := fun q => q.val x
  have bij : Function.Bijective f := by
    constructor
    · intro q r e
      obtain ⟨i,hi⟩ := orbit (q.val x)
      exact Subtype.ext ((determined p x orbit q.val q.property i hi).trans
        (determined p x orbit r.val r.property i (hi.trans e)).symm)
    · intro y
      obtain ⟨i,hi⟩ := orbit y
      exact ⟨⟨p ^ i, (Commute.refl p).pow_left i⟩, hi⟩
  simpa using Nat.card_congr (Equiv.ofBijective f bij)

noncomputable def rimValue (s : Shape n) : ℤ := by
  classical
  exact if Square s then 0 else (-1) ^ s.rest.length

omit orbit in
lemma hookValue (k : Fin n) : rimValue (hook k) = (-1) ^ k.val := by
  have no : ¬ Square (hook k) := by
    rintro ⟨a,ha,he⟩
    have := (List.mem_replicate.mp ha).2
    omega
  rw [rimValue, ite_eq_right no]; simp [hook] -- use the height of the hook

/-- x.grp.symmetric.long-cycle.solution. The full sum over shapes
of the squared single-strip contributions equals the centralizer order. -/
theorem sumCheck : (∑ᶠ s : Shape n, rimValue s ^ 2) =
    (Nat.card {q : Perm (Fin n) // Commute q p} : ℤ) := by
  classical
  have inj : Function.Injective (hook (n := n)) := by
    intro k j h
    apply Fin.ext
    simpa [hook] using congrArg (fun t => t.rest.length) h
  rw [centralizer p x orbit, finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image (hook (n := n))) ?_, Finset.sum_image inj.injOn]
  · simp_rw [hookValue]
    exact signs n
  · intro s hs
    have no : ¬ Square s := by
      intro h
      exact hs (by simp [rimValue,h])
    obtain ⟨k,hk,_⟩ := (classify s).mp no
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩

end Arche.Lessons.Symmetric.LongCycle
