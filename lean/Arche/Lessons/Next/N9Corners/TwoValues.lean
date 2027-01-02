import Arche.Lessons.Next.N9Corners.Votes
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.ZMod

/-! # Rows of zeros and ones that are closed under votes or under sums

Atom: `alg.corners.eg-two-values`. -/

namespace Arche.Lessons.Next.N9Corners.TwoValues
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev
open SharedB

/-! ## Votes -/

/-- The value that occurs at least twice. -/
def maj (a b c : ZMod 2) : ZMod 2 := if a = b then a else c

/-- One symbol with three places. -/
def voteSig : Signature := ⟨Unit, fun _ => 3⟩

/-- The algebra `{0,1}` with the majority. -/
def lamps : Alg.{0,0} voteSig := ⟨ZMod 2, fun _ (a : Fin 3 → ZMod 2) => maj (a 0) (a 1) (a 2)⟩

/-- The variety that `{0,1}` generates: all algebras in which its identities hold. -/
def Votes : Alg.{0,0} voteSig → Prop := Models (fun A => A = lamps) ℕ

lemma votes_variety : IsVariety Votes :=
  ⟨{p | Holds lamps p.1 p.2}, fun _ => ⟨fun h p hp => h p.1 p.2 fun _ e => e ▸ hp,
    fun h t t' k => h (t, t') (k _ rfl)⟩⟩

/-- The majority itself, as a term. -/
def voteTerm : Term voteSig Three := .app () (![.var .x, .var .y, .var .z] : Fin 3 → _)

lemma lamps_majority : Majority lamps voteTerm := by
  rw [majority_iff]
  exact (by decide : ∀ a b : ZMod 2, maj a a b = a ∧ maj a b a = a ∧ maj b a a = a)

/-- The identities of the majority hold in the whole variety. -/
lemma votes_majority : ∀ A, Votes A → Majority A voteTerm := by
  intro A hA
  have all := models_all (K := fun A => A = lamps) hA Two
  exact ⟨all _ _ fun _ e => e ▸ lamps_majority.1, all _ _ fun _ e => e ▸ lamps_majority.2.1,
    all _ _ fun _ e => e ▸ lamps_majority.2.2⟩

/-- The set `R` of rows is closed under the majority, taken at each place. -/
def VoteClosed {n : ℕ} (R : Set (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, (fun i => maj (x i) (y i) (z i)) ∈ R

/-- A row belongs to `R` exactly if each two of its places occur together in a row of `R`. -/
lemma vote_test {n : ℕ} (hn : 2 ≤ n) {R : Set (Fin n → ZMod 2)} (hR : VoteClosed R)
    (x : Fin n → ZMod 2) :
    x ∈ R ↔ ∀ i j, i < j → ∃ r ∈ R, r i = x i ∧ r j = x j := by
  refine ⟨fun h _ _ _ => ⟨x, h, rfl, rfl⟩, fun h => ?_⟩
  let U : Subalg (prod fun _ : Fin n => lamps) :=
    ⟨R, fun _ a ha => hR _ (ha (0 : Fin 3)) _ (ha (1 : Fin 3)) _ (ha (2 : Fin 3))⟩
  exact (Votes.pairs Votes votes_variety).mp ⟨voteTerm, votes_majority⟩ n hn (fun _ => lamps)
    (fun _ => Models.of_mem rfl) U x h

/-- Every set of pairs is closed under the majority: of three pairs two have the majority at the
first place and two at the second, so one has both. -/
lemma pairs_closed (P : Set (ZMod 2 × ZMod 2)) {p q r : ZMod 2 × ZMod 2} (hp : p ∈ P) (hq : q ∈ P)
    (hr : r ∈ P) : (maj p.1 q.1 r.1, maj p.2 q.2 r.2) ∈ P := by
  have two : ∀ a b c : ZMod 2, (a = maj a b c ∧ b = maj a b c) ∨ (a = maj a b c ∧ c = maj a b c) ∨
      (b = maj a b c ∧ c = maj a b c) := by decide
  have one : p = (maj p.1 q.1 r.1, maj p.2 q.2 r.2) ∨ q = (maj p.1 q.1 r.1, maj p.2 q.2 r.2) ∨
      r = (maj p.1 q.1 r.1, maj p.2 q.2 r.2) := by
    have h1 := two p.1 q.1 r.1
    have h2 := two p.2 q.2 r.2
    simp only [Prod.ext_iff]
    tauto
  rcases one with h | h | h
  · rwa [← h]
  · rwa [← h]
  · rwa [← h]

/-- The rows given by a condition on each two places. -/
def conditions {n : ℕ} (P : Fin n → Fin n → Set (ZMod 2 × ZMod 2)) : Set (Fin n → ZMod 2) :=
  {x | ∀ i j, i < j → (x i, x j) ∈ P i j}

lemma conditions_closed {n : ℕ} (P : Fin n → Fin n → Set (ZMod 2 × ZMod 2)) :
    VoteClosed (conditions P) :=
  fun _ hx _ hy _ hz i j hij => pairs_closed (P i j) (hx i j hij) (hy i j hij) (hz i j hij)

lemma votes_iff {n : ℕ} (hn : 2 ≤ n) (R : Set (Fin n → ZMod 2)) :
    VoteClosed R ↔ ∃ P, R = conditions P := by
  constructor
  · intro h
    refine ⟨fun i j => {p | ∃ r ∈ R, r i = p.1 ∧ r j = p.2}, Set.ext fun x => ?_⟩
    exact vote_test hn h x
  · rintro ⟨P, rfl⟩
    exact conditions_closed P

/-! ## Sums -/

/-- `R` is closed under `x + y + z` modulo `2`. -/
def SumClosed {n : ℕ} (R : Set (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x + y + z ∈ R

lemma twice {n : ℕ} (r : Fin n → ZMod 2) : r + r = 0 :=
  funext fun i => (by decide : ∀ a : ZMod 2, a + a = 0) (r i)

/-- The rows `x + r` with `x ∈ R` form a subspace. -/
def moved {n : ℕ} {R : Set (Fin n → ZMod 2)} (hR : SumClosed R) {r : Fin n → ZMod 2} (hr : r ∈ R) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {y | ∃ x ∈ R, y = x + r}
  zero_mem' := ⟨r, hr, (twice r).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y + r, hR x hx y hy r hr, by abel⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · exact ⟨r, hr, by rw [zero_smul, twice]⟩
    · exact ⟨x, hx, one_smul _ _⟩

lemma mem_iff_moved {n : ℕ} {R : Set (Fin n → ZMod 2)} (hR : SumClosed R) {r : Fin n → ZMod 2}
    (hr : r ∈ R) (x : Fin n → ZMod 2) : x ∈ R ↔ x + r ∈ moved hR hr := by
  constructor
  · exact fun h => ⟨x, h, rfl⟩
  · rintro ⟨y, hy, e⟩
    rwa [add_right_cancel e]

/-- A subspace, moved by `r`, is the set of the solutions of linear equations. -/
lemma equations {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : Fin n → ZMod 2) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2),
      ∀ x, x + r ∈ W ↔ M.mulVec x = b := by
  let e := (Module.finBasis (ZMod 2) ((Fin n → ZMod 2) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  have hf (x) : f x = 0 ↔ x ∈ W := by
    change e (W.mkQ x) = 0 ↔ _
    rw [e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hM (x) : (LinearMap.toMatrix' f).mulVec x = f x := LinearMap.toMatrix'_mulVec f x
  refine ⟨_, LinearMap.toMatrix' f, f r, fun x => ?_⟩
  rw [hM, ← hf, map_add]
  have t := twice (f r)
  constructor
  · intro h
    exact add_right_cancel (h.trans t.symm)
  · intro h
    rw [h, t]

lemma solutions_closed {n k : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2) :
    SumClosed {x | M.mulVec x = b} := by
  rintro x (hx : _ = b) y (hy : _ = b) z (hz : _ = b)
  change M.mulVec (x + y + z) = b
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy, hz, twice, zero_add]

/-! ## One of the two -/

/-- The rows of length `3` with `x₁ + x₂ + x₃ = 0`. -/
def even : Set (Fin 3 → ZMod 2) := {x | x 0 + x 1 + x 2 = 0}

lemma even_rows : even = {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} := by
  ext x
  change x 0 + x 1 + x 2 = 0 ↔ x = _ ∨ x = _ ∨ x = _ ∨ x = _
  revert x
  decide

/-- Every pair of values occurs at each two places. -/
lemma even_pairs : ∀ (i j : Fin 3), i < j → ∀ a b : ZMod 2, ∃ x ∈ even, x i = a ∧ x j = b := by
  change ∀ (i j : Fin 3), i < j → ∀ a b : ZMod 2, ∃ x : Fin 3 → ZMod 2,
    x 0 + x 1 + x 2 = 0 ∧ x i = a ∧ x j = b
  decide

lemma ones_not_even : ![1, 1, 1] ∉ even := by
  change ¬ ((![1, 1, 1] : Fin 3 → ZMod 2) 0 + ![1, 1, 1] 1 + ![1, 1, 1] 2 = 0)
  decide

/-- `alg.corners.eg-two-values`. Votes: for `n ≥ 2` the sets of rows closed under the majority are
those given by conditions on two places each, and membership is tested at two places at a time.
Sums: a non-empty set closed under `x + y + z` is a subspace moved by any of its rows, and the set
of solutions of linear equations; each such set is closed. One of the two: `x₁ + x₂ + x₃ = 0` is
closed under sums and cannot be replaced by conditions on two places. -/
theorem two_values :
    (∀ a b, maj a a b = a ∧ maj a b a = a ∧ maj b a a = a) ∧
    (∀ n, 2 ≤ n → ∀ R : Set (Fin n → ZMod 2),
      (VoteClosed R → ∀ x, x ∈ R ↔ ∀ i j, i < j → ∃ r ∈ R, r i = x i ∧ r j = x j) ∧
      (VoteClosed R ↔ ∃ P : Fin n → Fin n → Set (ZMod 2 × ZMod 2),
        R = {x | ∀ i j, i < j → (x i, x j) ∈ P i j})) ∧
    (∀ P : Set (ZMod 2 × ZMod 2), ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
      (maj p.1 q.1 r.1, maj p.2 q.2 r.2) ∈ P) ∧
    (∀ n, 2 ≤ n → ∀ R : Set (Fin n → ZMod 2),
      (SumClosed R → ∀ r ∈ R, ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        (W : Set (Fin n → ZMod 2)) = {y | ∃ x ∈ R, y = x + r} ∧ ∀ x, x ∈ R ↔ x + r ∈ W) ∧
      (R.Nonempty → SumClosed R → ∃ (k : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2))
        (b : Fin k → ZMod 2), R = {x | M.mulVec x = b}) ∧
      ∀ (k : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2),
        SumClosed {x | M.mulVec x = b}) ∧
    (even = {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} ∧ SumClosed even ∧
      (∀ i j : Fin 3, i < j → ∀ a b : ZMod 2, ∃ x ∈ even, x i = a ∧ x j = b) ∧
      ![1, 1, 1] ∉ even ∧
      (¬ ∃ P : Fin 3 → Fin 3 → Set (ZMod 2 × ZMod 2),
        even = {x | ∀ i j, i < j → (x i, x j) ∈ P i j}) ∧
      (fun i => maj (![0, 1, 1] i) (![1, 0, 1] i) (![1, 1, 0] i)) = ![1, 1, 1]) := by
  refine ⟨by decide, fun n hn R => ⟨fun h => vote_test hn h, votes_iff hn R⟩,
    fun P p hp q hq r hr => pairs_closed P hp hq hr,
    fun n _ R => ⟨fun h r hr => ⟨moved h hr, rfl, mem_iff_moved h hr⟩, ?_,
      fun _ => solutions_closed⟩, even_rows, ?_, even_pairs, ones_not_even, ?_, by decide⟩
  · rintro ⟨r, hr⟩ h
    obtain ⟨k, M, b, e⟩ := equations (moved h hr) r
    exact ⟨k, M, b, Set.ext fun x => (mem_iff_moved h hr x).trans (e x)⟩
  · intro x hx y hy z hz
    change (x 0 + y 0 + z 0) + (x 1 + y 1 + z 1) + (x 2 + y 2 + z 2) = 0
    have hx : x 0 + x 1 + x 2 = 0 := hx
    have hy : y 0 + y 1 + y 2 = 0 := hy
    have hz : z 0 + z 1 + z 2 = 0 := hz
    linear_combination hx + hy + hz
  · rintro ⟨P, e⟩
    apply ones_not_even
    rw [e]
    intro i j hij
    obtain ⟨x, hx, h1, h2⟩ := even_pairs i j hij (![1, 1, 1] i) (![1, 1, 1] j)
    rw [e] at hx
    have := hx i j hij
    rwa [h1, h2] at this

end Arche.Lessons.Next.N9Corners.TwoValues
