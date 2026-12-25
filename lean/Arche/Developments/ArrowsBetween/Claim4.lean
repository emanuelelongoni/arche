import Arche.Developments.ArrowsBetween.Claim1
import Arche.Developments.ArrowsBetween.Claim2
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.ArrowsBetween.Claim4

/-!
Certificate for the claim `m4` of `dev.top.nearness.preorders.arrows-between-points`, stated in
"Where the arrows fall silent". `Spec t x y` says that every open set that contains `x` contains `y`
(in the text `x ≤ y`), `InterClosed t` that every intersection of open sets is open, `usual` is the
usual topology of the real line, and `⊥` is the topology in which every set is open.
-/

open Set Topology Arche.Lessons.First.W4Topology.Preorders Claim1 Claim2

/-- The topology of multiples on `1, 2, 3, …`: a set is open if with each number it contains all
its multiples. -/
@[instance_reducible]
def multiples : TopologicalSpace ℕ+ := upTop fun m n => m ∣ n

theorem isOpen_multiples (U : Set ℕ+) :
    IsOpen[multiples] U ↔ ∀ m ∈ U, ∀ n, m ∣ n → n ∈ U :=
  ⟨fun h m hm n hn => h m n hm hn, fun h m n hm hn => h m hm n hn⟩

theorem multiples_interClosed : InterClosed multiples := upTop_interClosed _

theorem spec_multiples (m n : ℕ+) : Spec multiples m n ↔ m ∣ n :=
  iff_of_eq (congrFun (congrFun
    (spec_upTop (r := fun m n : ℕ+ => m ∣ n) ⟨dvd_refl, fun _ _ _ => dvd_trans⟩) m) n)

theorem smallest_multiples (m : ℕ+) : IsSmallestOpen multiples m {n | m ∣ n} := by
  have h : smallest multiples m = {n | m ∣ n} := by
    ext n
    exact (mem_smallest _ _ _).trans (spec_multiples m n)
  exact h ▸ smallest_isLeast multiples_interClosed m

theorem continuous_multiples_iff (f : ℕ+ → ℕ+) :
    Continuous[multiples, multiples] f ↔ ∀ m n, m ∣ n → f m ∣ f n := by
  simp only [← spec_multiples]
  exact ⟨monotone_of_continuous _ _, continuous_of_monotone multiples_interClosed⟩

theorem dvd_twelve (m : ℕ+) : m ∣ 12 ↔ m ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ+) := by
  simp only [mem_insert_iff, mem_singleton_iff, ← PNat.coe_inj, PNat.dvd_iff]
  change (m : ℕ) ∣ 12 ↔ (m : ℕ) = 1 ∨ (m : ℕ) = 2 ∨ (m : ℕ) = 3 ∨ (m : ℕ) = 4 ∨ (m : ℕ) = 6 ∨
    (m : ℕ) = 12
  generalize (m : ℕ) = k
  constructor
  · intro h
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases k <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The claim `m4`. -/
theorem certificate :
    -- on the real line both relations are equality, and `{0}` is open only in the second topology
    (∀ x y : ℝ, (Spec usual x y ↔ x = y) ∧ (Spec ⊥ x y ↔ x = y)) ∧
    (∀ U : Set ℝ, IsOpen[⊥] U) ∧ ¬ IsOpen[usual] ({0} : Set ℝ) ∧
    -- the intersection of all usual open sets around `x` is `{x}`, and this is never open
    (∀ x : ℝ, smallest usual x = {x} ∧ ¬ IsOpen[usual] ({x} : Set ℝ)) ∧
    -- on any set, topologies in which all intersections are open correspond to preorders
    (∀ X : Type*, ∃ e : {r : X → X → Prop // IsPre r} ≃ {t : TopologicalSpace X // InterClosed t},
      (∀ r U, IsOpen[(e r).1] U ↔ IsUp r.1 U) ∧ ∀ t, (e.symm t).1 = Spec t.1) ∧
    -- the topology of multiples
    (∀ U : Set ℕ+, IsOpen[multiples] U ↔ ∀ m ∈ U, ∀ n, m ∣ n → n ∈ U) ∧
    InterClosed multiples ∧
    (∀ m n : ℕ+, Spec multiples m n ↔ m ∣ n) ∧
    IsSmallestOpen multiples 6 {n | 6 ∣ n} ∧
    (∀ f : ℕ+ → ℕ+, Continuous[multiples, multiples] f ↔ ∀ m n, m ∣ n → f m ∣ f n) ∧
    (∀ m n : ℕ+, m ∈ @closure ℕ+ multiples {n} ↔ m ∣ n) ∧
    {m : ℕ+ | ConvergesTo multiples (fun _ => 12) m} = {1, 2, 3, 4, 6, 12} := by
  refine ⟨fun x y => ⟨usual_spec x y, discrete_spec x y⟩, fun _ => trivial, not_isOpen_zero,
    fun x => ⟨?_, ?_⟩,
    fun X => ⟨preorderEquiv X, fun _ _ => Iff.rfl, fun _ => rfl⟩, isOpen_multiples,
    multiples_interClosed, spec_multiples, smallest_multiples 6, continuous_multiples_iff,
    fun m n => (spec_iff_mem_closure _ m n).symm.trans (spec_multiples m n), ?_⟩
  · ext y
    exact (mem_smallest usual x y).trans ((usual_spec x y).trans eq_comm)
  · exact not_isOpen_singleton x
  · ext m
    exact ((constant_iff _ m 12).trans (spec_multiples m 12)).trans (dvd_twelve m)

end Arche.Developments.ArrowsBetween.Claim4
