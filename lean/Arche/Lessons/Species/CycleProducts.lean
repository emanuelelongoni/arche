import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.PNat.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Products over the cycles of a permutation of a finite set. A fixed point is a cycle of
length `1`. -/

namespace Arche.Lessons.Species.CycleProducts
open Equiv
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V] {R : Type*} [CommMonoid R]

/-- The cycles of a permutation, with the fixed points as cycles of length `1`. -/
abbrev Cycles (σ : Perm U) : Type := Quotient (Perm.SameCycle.setoid σ)

/-- The elements of a cycle. -/
abbrev Support (σ : Perm U) (q : Cycles σ) : Type := {x : U // Quotient.mk _ x = q}

lemma mk_eq {σ : Perm U} {x y : U} :
    (Quotient.mk (Perm.SameCycle.setoid σ) x = Quotient.mk _ y) ↔ ∃ i : ℤ, (σ ^ i) x = y :=
  Quotient.eq (r := Perm.SameCycle.setoid σ)

/-- The length of a cycle. -/
noncomputable def len (σ : Perm U) (q : Cycles σ) : ℕ+ :=
  ⟨Nat.card (Support σ q), by
    have : Nonempty (Support σ q) := q.inductionOn fun x => ⟨⟨x, rfl⟩⟩
    exact Nat.card_pos⟩

/-- The product of `g (length)` over the cycles. -/
noncomputable def cycleProd (g : ℕ+ → R) (σ : Perm U) : R := ∏ᶠ q, g (len σ q)

lemma semiconj_zpow {σ : Perm U} {τ : Perm V} {φ : V → U} (h : ∀ x, φ (τ x) = σ (φ x)) (i : ℤ)
    (x : V) : φ ((τ ^ i) x) = (σ ^ i) (φ x) := by
  have nat (n : ℕ) (x : V) : φ ((τ ^ n) x) = (σ ^ n) (φ x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, h]
  cases i with
  | ofNat n => simpa using nat n x
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.eq_inv_iff_eq, ← nat, ← Perm.mul_apply, mul_inv_cancel,
      Perm.one_apply]

/-- An injection that commutes with the permutations carries cycles to cycles. -/
def mapCycle {σ : Perm U} {τ : Perm V} (φ : V → U) (h : ∀ x, φ (τ x) = σ (φ x)) :
    Cycles τ → Cycles σ :=
  Quotient.map φ fun x _ ⟨i, hi⟩ => ⟨i, by rw [← semiconj_zpow h, hi]⟩

lemma mapCycle_injective {σ : Perm U} {τ : Perm V} {φ : V → U} (h : ∀ x, φ (τ x) = σ (φ x))
    (inj : Function.Injective φ) : Function.Injective (mapCycle φ h) := by
  rintro ⟨x⟩ ⟨y⟩ e
  obtain ⟨i, hi⟩ := mk_eq.mp e
  exact mk_eq.mpr ⟨i, inj ((semiconj_zpow h i x).trans hi)⟩

lemma len_mapCycle {σ : Perm U} {τ : Perm V} {φ : V → U} (h : ∀ x, φ (τ x) = σ (φ x))
    (inj : Function.Injective φ) (q : Cycles τ) : len σ (mapCycle φ h q) = len τ q := by
  refine PNat.eq (Nat.card_congr (Equiv.ofBijective
    (fun x : Support τ q => (⟨φ x, congrArg (mapCycle φ h) x.2⟩ : Support σ (mapCycle φ h q)))
    ⟨fun x y e => Subtype.ext (inj (congrArg Subtype.val e)), ?_⟩)).symm
  rintro ⟨y, hy⟩
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨i, hi⟩ := mk_eq.mp hy.symm
    exact ⟨⟨(τ ^ i) x, mk_eq.mpr ⟨-i, by simp⟩⟩, Subtype.ext ((semiconj_zpow h i x).trans hi)⟩

/-- The product does not change under conjugation. -/
lemma cycleProd_conj (g : ℕ+ → R) (e : V ≃ U) (τ : Perm V) :
    cycleProd g (e.permCongr τ) = cycleProd g τ := by
  have h : ∀ x, e (τ x) = e.permCongr τ (e x) := fun x => by simp
  refine (finprod_eq_of_bijective (mapCycle e h) ⟨mapCycle_injective h e.injective, ?_⟩
    fun q => by rw [len_mapCycle h e.injective]).symm
  rintro ⟨y⟩
  exact ⟨Quotient.mk _ (e.symm y), congrArg _ (e.apply_symm_apply y)⟩

/-- The product over the cycles in an invariant set and over those in its complement. -/
lemma cycleProd_split (g : ℕ+ → R) (σ : Perm U) (A : Set U) (α : Perm A) (β : Perm (Aᶜ : Set U))
    (hα : ∀ x, (α x : U) = σ x) (hβ : ∀ x, (β x : U) = σ x) :
    cycleProd g σ = cycleProd g α * cycleProd g β := by
  classical
  have := Fintype.ofFinite (Cycles α)
  have := Fintype.ofFinite (Cycles β)
  have := Fintype.ofFinite (Cycles σ)
  unfold cycleProd
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (Fintype.prod_sum_type (Sum.elim (fun q => g (len α q)) fun q => g (len β q)))
  have mem (i : ℤ) (x : A) : (σ ^ i) x ∈ A := by
    rw [← semiconj_zpow (φ := Subtype.val) hα]; exact Subtype.prop _
  refine (Fintype.prod_bijective (Sum.elim (mapCycle Subtype.val hα) (mapCycle Subtype.val hβ))
    ⟨?_, ?_⟩ _ _ ?_).symm
  · refine (mapCycle_injective hα Subtype.val_injective).sumElim
      (mapCycle_injective hβ Subtype.val_injective) ?_
    rintro ⟨x⟩ ⟨y⟩ e
    obtain ⟨i, hi⟩ := mk_eq.mp e
    exact y.2 (hi ▸ mem i x)
  · rintro ⟨x⟩
    by_cases hx : x ∈ A
    · exact ⟨.inl (Quotient.mk _ ⟨x, hx⟩), rfl⟩
    · exact ⟨.inr (Quotient.mk _ ⟨x, hx⟩), rfl⟩
  · rintro (q | q)
    · simp [len_mapCycle hα Subtype.val_injective]
    · simp [len_mapCycle hβ Subtype.val_injective]

/-- If the points `σ ^ j (h x)`, `j < k`, are all points, each once, and `σ ^ k` returns to the
image of `h` as the permutation `τ`, then a cycle of `τ` of length `i` belongs to a cycle of `σ`
of length `k i`. -/
lemma cycleProd_return (g : ℕ+ → R) (σ : Perm U) (τ : Perm V) (h : V → U) (k : ℕ+)
    (ret : ∀ x, (σ ^ (k : ℕ)) (h x) = h (τ x))
    (bij : Function.Bijective fun z : V × Fin k => (σ ^ (z.2 : ℕ)) (h z.1)) :
    cycleProd g σ = cycleProd (fun i => g (k * i)) τ := by
  have ret' (a : ℤ) (x : V) : (σ ^ ((k : ℤ) * a)) (h x) = h ((τ ^ a) x) := by
    rw [zpow_mul, zpow_natCast]
    exact (semiconj_zpow (fun x => (ret x).symm) a x).symm
  have k0 : (0 : ℤ) < k := by exact_mod_cast k.pos
  -- the return to the image of `h`
  have back (i : ℤ) (x y : V) (e : (σ ^ i) (h x) = h y) : (τ ^ (i / k)) x = y := by
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i k0.ne')
    have hj' : j < k := by have := Int.emod_lt_of_pos i k0; omega
    have e' : (σ ^ j) (h ((τ ^ (i / k)) x)) = h y := by
      rw [← ret', ← zpow_natCast, ← Perm.mul_apply, ← zpow_add, ← e]
      congr 2
      have := Int.emod_add_mul_ediv i k
      omega
    exact congrArg Prod.fst (bij.1 (a₁ := ((τ ^ (i / k)) x, ⟨j, hj'⟩)) (a₂ := (y, ⟨0, k.pos⟩)) e')
  let F : Cycles τ → Cycles σ := Quotient.map h fun x _ ⟨a, ha⟩ => ⟨k * a, by rw [ret', ha]⟩
  refine (finprod_eq_of_bijective F ⟨?_, ?_⟩ fun q => ?_).symm
  · rintro ⟨x⟩ ⟨y⟩ e
    obtain ⟨i, hi⟩ := mk_eq.mp e
    exact mk_eq.mpr ⟨_, back i x y hi⟩
  · rintro ⟨u⟩
    obtain ⟨⟨x, j⟩, hu⟩ := bij.2 u
    exact ⟨Quotient.mk _ x, mk_eq.mpr ⟨(j : ℕ), by rw [zpow_natCast]; exact hu⟩⟩
  · refine congrArg g (PNat.eq ?_)
    have : Nat.card (Support σ (F q)) = Nat.card (Support τ q × Fin k) := by
      refine (Nat.card_congr (Equiv.ofBijective (fun z : Support τ q × Fin k =>
        (⟨(σ ^ (z.2 : ℕ)) (h z.1), (mk_eq.mpr ⟨-((z.2 : ℕ) : ℤ), by simp⟩ : _ = _).trans
          (congrArg F z.1.2)⟩ : Support σ (F q))) ⟨?_, ?_⟩)).symm
      · rintro ⟨x, i⟩ ⟨y, j⟩ e
        have := bij.1 (a₁ := ((x : V), i)) (a₂ := ((y : V), j)) (congrArg Subtype.val e)
        exact Prod.ext (Subtype.ext (congrArg (fun z : V × Fin k => z.1) this))
          (congrArg (fun z : V × Fin k => z.2) this)
      · rintro ⟨u, hu⟩
        obtain ⟨⟨y, j⟩, e⟩ := bij.2 u
        refine ⟨(⟨y, ?_⟩, j), Subtype.ext e⟩
        induction q using Quotient.inductionOn with
        | _ x =>
          obtain ⟨i, hi⟩ := mk_eq.mp hu.symm
          refine (mk_eq.mpr ⟨(i - (j : ℕ)) / k, back _ x y ?_⟩).symm
          rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, hi, ← e]
          simp
    change (k : ℕ) * Nat.card (Support τ q) = Nat.card (Support σ (F q))
    rw [this, Nat.card_prod, Nat.card_fin, mul_comm]

/-- The lengths of the cycles add up to the number of points. -/
lemma sum_len (σ : Perm U) : ∑ᶠ q, ((len σ q : ℕ+) : ℕ) = Nat.card U := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite (Cycles σ)
  rw [finsum_eq_sum_of_fintype, Nat.card_congr (Equiv.sigmaFiberEquiv
    (Quotient.mk (Perm.SameCycle.setoid σ))).symm, Nat.card_sigma]
  rfl

/-- One cycle. -/
lemma cycleProd_transitive [Nonempty U] (g : ℕ+ → R) (σ : Perm U)
    (h : ∀ x y, ∃ i : ℤ, (σ ^ i) x = y) (k : ℕ+) (hk : (k : ℕ) = Nat.card U) :
    cycleProd g σ = g k := by
  have : Unique (Cycles σ) := ⟨⟨Quotient.mk _ (Classical.arbitrary U)⟩, by
    rintro ⟨x⟩; exact mk_eq.mpr (h _ _)⟩
  have e := sum_len σ
  rw [finsum_unique] at e
  rw [cycleProd, finprod_unique]
  exact congrArg g (PNat.eq (e.trans hk.symm))

/-- No points, no cycles. -/
lemma cycleProd_empty [IsEmpty U] (g : ℕ+ → R) (σ : Perm U) : cycleProd g σ = 1 := by
  have : IsEmpty (Cycles σ) := ⟨fun q => q.inductionOn fun x => isEmptyElim x⟩
  exact finprod_of_isEmpty _

end Arche.Lessons.Species.CycleProducts
