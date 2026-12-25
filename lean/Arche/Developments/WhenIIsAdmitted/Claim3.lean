import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
section "The nearest point" ("What cannot be split is prime") and used in "The whole table".
-/

/-- The norm `N(a + bi) = a ^ 2 + b ^ 2`. -/
def N (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

/-- `π` cannot be split: in every product `π = α β` one factor is a unit. -/
def CannotBeSplit (π : GaussianInt) : Prop :=
  ∀ α β : GaussianInt, π = α * β → IsUnit α ∨ IsUnit β

/-- `π` divides a product of two Gaussian integers only if it divides one of the factors. -/
def DividesAFactor (π : GaussianInt) : Prop :=
  ∀ α β : GaussianInt, π ∣ α * β → π ∣ α ∨ π ∣ β

lemma irreducible_iff' {π : GaussianInt} (u : ¬ IsUnit π) : Irreducible π ↔ CannotBeSplit π :=
  ⟨fun h _ _ e => h.isUnit_or_isUnit e, fun h => ⟨u, fun _ _ e => h _ _ e⟩⟩

lemma split_iff {π : GaussianInt} (h0 : π ≠ 0) (u : ¬ IsUnit π) :
    CannotBeSplit π ↔ DividesAFactor π := by
  rw [← irreducible_iff' u, irreducible_iff_prime]
  exact ⟨fun h => h.2.2, fun h => ⟨h0, u, h⟩⟩

lemma irreducible_of_norm {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : N z = p) :
    Irreducible z := by
  have n (w : GaussianInt) : w.norm = N w := by rw [Zsqrtd.norm_def, N]; ring
  have e : z.norm.natAbs = p := by rw [n, h, Int.natAbs_natCast]
  refine ⟨fun u => hp.ne_one (e ▸ Zsqrtd.norm_eq_one_iff.mpr u), fun α β f => ?_⟩
  rw [f, Zsqrtd.norm_mul, Int.natAbs_mul] at e
  simp only [← Zsqrtd.norm_eq_one_iff]
  exact (Nat.prime_mul_iff.mp (e ▸ hp)).elim (fun h => .inr h.2) (fun h => .inl h.2)

/-- The claim `m3`. -/
theorem certificate :
    -- for a Gaussian integer that is neither 0 nor a unit: it cannot be split exactly if it divides
    -- a product only if it divides one of the factors
    (∀ π : GaussianInt, π ≠ 0 → ¬ IsUnit π → (CannotBeSplit π ↔ DividesAFactor π)) ∧
    -- every Gaussian integer that is neither 0 nor a unit is a finite product of numbers of this
    -- kind
    (∀ z : GaussianInt, z ≠ 0 → ¬ IsUnit z → ∃ s : List GaussianInt,
      (∀ π ∈ s, π ≠ 0 ∧ ¬ IsUnit π ∧ CannotBeSplit π ∧ DividesAFactor π) ∧ s.prod = z) ∧
    -- a Gaussian integer whose norm is a prime number is neither 0 nor a unit, and it cannot be
    -- split
    (∀ (z : GaussianInt) (p : ℕ), p.Prime → N z = p →
      z ≠ 0 ∧ ¬ IsUnit z ∧ CannotBeSplit z) := by
  refine ⟨fun π => split_iff, fun z h0 u => ?_, fun z p hp h => ?_⟩
  · obtain ⟨f, hf, e, -⟩ := (WfDvdMonoid.not_isUnit_iff_exists_factors_eq z h0).mp u
    refine ⟨f.toList, fun π hπ => ?_, by rw [Multiset.prod_toList, e]⟩
    have irr := hf π (Multiset.mem_toList.mp hπ)
    have c := (irreducible_iff' irr.not_isUnit).mp irr
    exact ⟨irr.ne_zero, irr.not_isUnit, c, (split_iff irr.ne_zero irr.not_isUnit).mp c⟩
  · have irr := irreducible_of_norm hp h
    exact ⟨irr.ne_zero, irr.not_isUnit, (irreducible_iff' irr.not_isUnit).mp irr⟩

end Arche.Developments.WhenIIsAdmitted.Claim3
