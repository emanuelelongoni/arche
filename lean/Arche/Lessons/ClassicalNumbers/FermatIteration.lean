import Arche.Lessons.ClassicalNumbers.ChebyshevPoints

namespace Arche.Lessons.ClassicalNumbers.FermatIteration

open Finset

section Cycles
variable {α : Type*} {f : α → α} {x : α}

/-- If two of the points `x, f x, …, f^{n-1} x` agree and `f^n x = x`, then `x`
returns after the difference of the two numbers of steps. -/
lemma early_return {n i j : ℕ} (ret : f^[n] x = x) (hij : i < j) (hj : j < n)
    (e : f^[i] x = f^[j] x) : f^[j - i] x = x := by
  have h := congrArg f^[n - i] e
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show n - i + i = n by omega, show n - i + j = (j - i) + n by omega,
    Function.iterate_add_apply, ret] at h
  exact h.symm

variable [DecidableEq α]

/-- The cycle `{x, f x, …, f^{n-1} x}`. -/
def cyc (f : α → α) (n : ℕ) (x : α) : Finset α := (range n).image fun i => f^[i] x

lemma self_mem {n : ℕ} (hn : 0 < n) : x ∈ cyc f n x :=
  mem_image.mpr ⟨0, mem_range.mpr hn, rfl⟩

lemma cyc_step {n : ℕ} (ret : f^[n] x = x) : cyc f n (f x) ⊆ cyc f n x := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  have hi := mem_range.mp hi
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with e | lt
  · refine mem_image.mpr ⟨0, mem_range.mpr (by omega), ?_⟩
    change x = f^[i] (f x)
    rw [← Function.iterate_succ_apply, e, ret]
  · exact mem_image.mpr ⟨i + 1, mem_range.mpr lt, Function.iterate_succ_apply f i x⟩

/-- A finite set that `f` maps into itself, and whose points return after `n`
steps and have `n` different points on their way, is divided into cycles of `n`
points each. -/
theorem divide {n : ℕ} (hn : 0 < n) (S : Finset α) (maps : ∀ x ∈ S, f x ∈ S)
    (ret : ∀ x ∈ S, f^[n] x = x)
    (diff : ∀ x ∈ S, Set.InjOn (fun i => f^[i] x) (range n)) :
    (∀ C ∈ S.image (cyc f n), C.card = n) ∧
    (S.image (cyc f n) : Set (Finset α)).PairwiseDisjoint id ∧
    (S.image (cyc f n)).biUnion id = S := by
  have size : ∀ x ∈ S, (cyc f n x).card = n := fun x hx => by
    rw [cyc, card_image_of_injOn (diff x hx), card_range]
  have stay : ∀ i, ∀ x ∈ S, f^[i] x ∈ S := by
    intro i
    induction i with
    | zero => exact fun x hx => hx
    | succ i ih => exact fun x hx => ih _ (maps x hx)
  have sub : ∀ i, ∀ x ∈ S, cyc f n (f^[i] x) ⊆ cyc f n x := by
    intro i
    induction i with
    | zero => exact fun x _ => Subset.rfl
    | succ i ih => exact fun x hx => (ih _ (maps x hx)).trans (cyc_step (ret x hx))
  -- A point of a cycle has the same cycle.
  have same : ∀ x ∈ S, ∀ y ∈ cyc f n x, cyc f n y = cyc f n x := by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact eq_of_subset_of_card_le (sub i x hx) (by rw [size x hx, size _ (stay i x hx)])
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    exact size x hx
  · intro C hC D hD ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hC)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hD)
    refine disjoint_left.mpr fun z hz hz' => ne ?_
    exact (same x hx z hz).symm.trans (same y hy z hz')
  · ext y
    simp only [mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      exact stay i x hx
    · exact fun hy => ⟨_, ⟨y, hy, rfl⟩, self_mem hn⟩

/-- So the size of the set is `n` times the number of cycles. -/
theorem card_divide {n : ℕ} (hn : 0 < n) (S : Finset α) (maps : ∀ x ∈ S, f x ∈ S)
    (ret : ∀ x ∈ S, f^[n] x = x)
    (diff : ∀ x ∈ S, Set.InjOn (fun i => f^[i] x) (range n)) :
    S.card = (S.image (cyc f n)).card * n := by
  obtain ⟨size, disj, union⟩ := divide hn S maps ret diff
  conv_lhs => rw [← union]
  rw [card_biUnion fun C hC D hD ne => disj hC hD ne]
  exact sum_const_nat size

end Cycles

/-- For a prime `p`, a point fixed by `f^p` and not by `f` has `p` different
points on its way. -/
lemma prime_different {α : Type*} {f : α → α} {p : ℕ} (hp : p.Prime) {x : α}
    (ret : f^[p] x = x) (ne : f x ≠ x) :
    Set.InjOn (fun i => f^[i] x) (range p) := by
  have key : ∀ i j, i < j → j < p → f^[i] x ≠ f^[j] x := by
    intro i j hij hj e
    have back := early_return ret hij hj e
    have cop : Nat.Coprime (j - i) p :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hp.one_lt
    -- `um = vp + 1`
    have split : (j - i) * u = p * ((j - i) * u / p) + 1 := by
      conv_lhs => rw [← Nat.div_add_mod ((j - i) * u) p, hu]
    have one : f^[(j - i) * u] x = x := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed back u
    have two : f^[(j - i) * u] x = f x := by
      rw [split, Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed ret]
      rfl
    exact ne (two.symm.trans one)
  intro i hi j hj e
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj' e).elim
  · exact h
  · exact (key j i h hi' e.symm).elim

/-- Step 2 for a map of any set to itself: a finite set that consists of the
points fixed by `f^p` but not by `f` is divided into cycles of `p` points. -/
theorem prime_cycles {α : Type*} [DecidableEq α] {f : α → α} {p : ℕ} (hp : p.Prime)
    (S : Finset α) (hS : ∀ x, x ∈ S ↔ f^[p] x = x ∧ f x ≠ x) :
    S.card = (S.image (cyc f p)).card * p := by
  refine card_divide hp.pos S ?_ (fun x hx => ((hS x).mp hx).1)
    fun x hx => prime_different hp ((hS x).mp hx).1 ((hS x).mp hx).2
  intro x hx
  obtain ⟨ret, ne⟩ := (hS x).mp hx
  have ret' : f^[p] (f x) = f x := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ret]
  refine (hS _).mpr ⟨ret', fun e => ne ?_⟩
  -- If `f (f x) = f x`, then `f x = f^{p-1} (f x) = f^p x = x`.
  have h := Function.iterate_fixed e (p - 1)
  rw [← Function.iterate_succ_apply, show (p - 1).succ = p from Nat.succ_pred_prime hp, ret] at h
  exact h.symm

/-- Step 3 for `a ≥ 2`: `a^p - a` is `p` times the number of cycles. -/
lemma large {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) : ∃ c : ℕ, a ^ p = a + c * p := by
  classical
  set f := ChebyshevPoints.map a
  have fin := ChebyshevPoints.finite ha hp.one_le
  have fin1 := ChebyshevPoints.finite ha le_rfl
  have cp := ChebyshevPoints.count ha hp.one_le
  have c1 := ChebyshevPoints.count ha le_rfl
  rw [Set.ncard_eq_toFinset_card _ fin] at cp
  rw [Set.ncard_eq_toFinset_card _ fin1, pow_one] at c1
  have sub : fin1.toFinset ⊆ fin.toFinset := by
    intro x hx
    have hx : f x = x := by simpa using hx
    simpa using Function.iterate_fixed hx p
  have cyc := prime_cycles (f := f) hp (fin.toFinset \ fin1.toFinset) fun x => by simp [f]
  have add := card_sdiff_add_card_eq_card sub
  rw [cp, c1] at add
  exact ⟨_, by rw [← cyc]; omega⟩

/-- grp.actions.fermat-congruence-by-rotating-words.proof-by-iterating-a-polynomial.
For a prime `p` and any integer `a`, `a^p` is congruent to `a` modulo `p`. -/
theorem fermat {p : ℕ} (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- A number `a' ≥ 2` with the same remainder.
  obtain ⟨b, hb, e⟩ : ∃ b : ℕ, 2 ≤ b ∧ (b : ℤ) ≡ a [ZMOD p] := by
    have h0 := Int.emod_nonneg a pos.ne'
    refine ⟨(a % p).toNat + 2 * p, by have := hp.pos; omega, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h0]
    simp [Int.ModEq]
  obtain ⟨c, hc⟩ := large hp hb
  have hc' : (b : ℤ) ^ p = b + c * p := by exact_mod_cast hc
  calc a ^ p ≡ b ^ p [ZMOD p] := (e.pow p).symm
    _ ≡ b [ZMOD p] := by rw [hc']; simp [Int.ModEq]
    _ ≡ a [ZMOD p] := e

end Arche.Lessons.ClassicalNumbers.FermatIteration
