import Arche.Lessons.First.W2Laws.Derivation
import Arche.Lessons.First.W2Laws.Preserved
import Arche.Lessons.First.W2Laws.Values
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim5
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation (Derives sound complete)
open Arche.Lessons.First.W2Laws.Values (occ)

/-!
Certificate for the claim `m5` of `dev.alg.closure.models-laws.two-lists`, the problem "Two elements know all
semilattices". A semilattice is a set with an operation that is associative and commutative and satisfies
`xx = x`; it may be empty.
-/

universe u x

/-- One symbol with two places. -/
def sig : Signature := ⟨Unit, fun _ => 2⟩

/-- A set with one operation, as an algebra. -/
def algOf {S : Type u} (m : S → S → S) : Alg.{0, u} sig where
  carrier := S
  op _ a := m (a (0 : Fin 2)) (a (1 : Fin 2))

/-- The three laws of a semilattice. -/
structure IsSemilattice {S : Type u} (m : S → S → S) : Prop where
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  comm : ∀ x y, m x y = m y x
  idem : ∀ x, m x x = x

/-- The semilattice `{0, 1}` in which `xy` is the smaller of the two numbers. -/
def M : Alg.{0, 0} sig := algOf (min : Fin 2 → Fin 2 → Fin 2)

/-- The product of two terms. -/
def mul {X : Type x} (t t' : Term sig X) : Term sig X := .app (σ := sig) () ![t, t']

/-- The three laws as identities in the variables `x₀, x₁, …`. -/
def semiLaws : Set (Term sig ℕ × Term sig ℕ) :=
  {(mul (mul (.var 0) (.var 1)) (.var 2), mul (.var 0) (mul (.var 1) (.var 2))),
    (mul (.var 0) (.var 1), mul (.var 1) (.var 0)), (mul (.var 0) (.var 0), .var 0)}

theorem value_mul {X : Type x} {S : Type u} (m : S → S → S) (a : X → S) (t t' : Term sig X) :
    value (A := algOf m) a (mul t t') = m (value (A := algOf m) a t) (value (A := algOf m) a t') := rfl

theorem M_semilattice : IsSemilattice (min : Fin 2 → Fin 2 → Fin 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The smaller of two answers is `1` exactly if both are. -/
theorem one_iff_both {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (e : r ↔ p ∧ q) :
    (if r then (1 : Fin 2) else 0) = min (if p then (1 : Fin 2) else 0) (if q then (1 : Fin 2) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [e, hp, hq]

section
variable {S : Type u} {m : S → S → S} (h : IsSemilattice m)
include h

/-- `xys = s` exactly if `xs = s` and `ys = s`. -/
theorem absorb_iff (s x y : S) : m (m x y) s = s ↔ m x s = s ∧ m y s = s := by
  constructor
  · intro e
    have hx : m x s = s := by
      calc m x s = m x (m (m x y) s) := by rw [e]
        _ = m (m x y) s := by rw [← h.assoc, ← h.assoc, h.idem]
        _ = s := e
    exact ⟨hx, by rwa [h.comm x y, h.assoc, hx] at e⟩
  · rintro ⟨hx, hy⟩
    rw [h.assoc, hy, hx]

/-- The elements `s` with `ts = s` know `t`. -/
theorem eq_of_absorb {x y : S} (e : ∀ s, m x s = s ↔ m y s = s) : x = y := by
  have h1 : m y x = x := (e x).mp (h.idem x)
  have h2 : m x y = y := (e y).mpr (h.idem y)
  rw [← h1, h.comm, h2]

/-- `ts = s` holds for the value of a term exactly if it holds for the values of all its letters. -/
theorem absorb_value {X : Type x} (a : X → S) (s : S) (t : Term sig X) :
    m (value (A := algOf m) a t) s = s ↔ ∀ z ∈ occ t, m (a z) s = s := by
  induction t with
  | var z => simp [occ, value]
  | app c t ih =>
    refine (absorb_iff h s _ _).trans ((and_congr (ih (0 : Fin 2)) (ih (1 : Fin 2))).trans ?_)
    constructor
    · rintro ⟨h0, h1⟩ z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ i : Fin 2, ∀ z ∈ occ (t i), m (a z) s = s) i z hi
    · exact fun H => ⟨fun z hz => H z (Set.mem_iUnion.mpr ⟨(0 : Fin 2), hz⟩),
        fun z hz => H z (Set.mem_iUnion.mpr ⟨(1 : Fin 2), hz⟩)⟩

/-- So the value depends only on which letters occur. -/
theorem holds_of_occ {X : Type x} {t t' : Term sig X} (e : occ t = occ t') : Holds (algOf m) t t' :=
  fun a => eq_of_absorb h fun s =>
    (absorb_value h a s t).trans (e ▸ (absorb_value h a s t').symm)

open Classical in
/-- The map `h_s`, with the value `1` if `xs = s` and `0` otherwise. -/
noncomputable def test (s : S) : Hom (algOf m) M where
  toFun x := if m x s = s then (1 : Fin 2) else (0 : Fin 2)
  map_op _ a := one_iff_both (absorb_iff h s (a (0 : Fin 2)) (a (1 : Fin 2)))

theorem test_eq_one (s x : S) : test h s x = (1 : Fin 2) ↔ m x s = s := by
  classical
  change (if m x s = s then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with e <;> simp [e]

/-- All the `h_s` together are an injective homomorphism to a product of copies of `{0, 1}`. -/
noncomputable def tests : Hom (algOf m) (prod fun _ : S => M) :=
  ⟨fun x s => test h s x, fun c a => funext fun s => (test h s).map_op c a⟩

theorem tests_injective : Function.Injective (tests h) := fun x y e =>
  eq_of_absorb h fun s => (test_eq_one h s x).symm.trans
    ((Eq.congr_left (congrFun e s)).trans (test_eq_one h s y))
end

/-- An injective homomorphism is an isomorphism onto its image. -/
theorem iso_range {A : Alg.{0, u} sig} {B : Alg.{0, x} sig} (f : Hom A B) (hf : Function.Injective f) :
    Isomorphic A f.range.alg :=
  ⟨⟨fun a => ⟨f a, a, rfl⟩, fun c a => Subtype.ext (f.map_op c a)⟩,
    fun _ _ e => hf (congrArg Subtype.val e), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- An identity holds in `{0, 1}` exactly if the same letters occur on both sides: put `0` for one letter and
`1` for all others. -/
theorem holds_M_iff {X : Type x} (t t' : Term sig X) : Holds M t t' ↔ occ t = occ t' := by
  classical
  refine ⟨fun H => ?_, holds_of_occ M_semilattice⟩
  have key (z : X) (t : Term sig X) :
      value (A := M) (fun y => if y = z then (0 : Fin 2) else (1 : Fin 2)) t = (1 : Fin 2) ↔
        z ∉ occ t := by
    have : ∀ v : Fin 2, v = 1 ↔ min v 1 = 1 := by decide
    refine (this _).trans ((absorb_value M_semilattice _ 1 t).trans ⟨fun h hz => ?_, fun h y hy => ?_⟩)
    · simpa using h z hz
    · have : y ≠ z := fun e => h (e ▸ hy)
      simp [this]
  ext z
  rw [← not_iff_not, ← key, ← key, H]

/-- The models of the three identities are the semilattices. -/
theorem semilattice_of_model {A : Alg.{0, u} sig} (h : ∀ p ∈ semiLaws, Holds A p.1 p.2) :
    ∃ (S : Type u) (m : S → S → S), IsSemilattice m ∧ A = algOf m := by
  let m (p q : A) : A := A.op () ![p, q]
  have e : A = algOf m := congrArg (Alg.mk A.carrier) (funext fun c => funext fun a =>
    congrArg (A.op ()) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
  rw [e] at h
  simp only [semiLaws, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
  refine ⟨A, m, ⟨fun x y z => ?_, fun x y => ?_, fun x => h.2.2 fun _ => x⟩, e⟩
  · exact h.1 fun i => if i = 0 then x else if i = 1 then y else z
  · exact h.2.1 fun i => if i = 0 then x else y

theorem model_of_semilattice {S : Type u} {m : S → S → S} (h : IsSemilattice m) :
    ∀ p ∈ semiLaws, Holds (algOf m) p.1 p.2 := by
  rintro _ (rfl | rfl | rfl) a
  · exact h.assoc _ _ _
  · exact h.comm _ _
  · exact h.idem _

/-! ### The divisors of `12` -/

/-- The divisors of `12`. -/
abbrev Div12 : Type := {d : Fin 13 // d.1 ∣ 12}

/-- Their greatest common divisor. -/
def gcd12 (d d' : Div12) : Div12 :=
  ⟨⟨Nat.gcd d.1 d'.1, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide)
    ((Nat.gcd_dvd_left _ _).trans d.2))⟩, (Nat.gcd_dvd_left _ _).trans d.2⟩

theorem gcd12_semilattice : IsSemilattice gcd12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The answer to the question "does `k` divide `d`?". A number divides `gcd(d, d')` exactly when it divides
both. -/
def divides (k : ℕ) : Hom (algOf gcd12) M where
  toFun d := if k ∣ d.1.1 then (1 : Fin 2) else (0 : Fin 2)
  map_op _ a := one_iff_both (Nat.dvd_gcd_iff (k := k) (m := (a (0 : Fin 2)).1.1) (n := (a (1 : Fin 2)).1.1))

/-- The three answers for `2`, `4` and `3`. -/
def answers : Hom (algOf gcd12) (prod fun _ : Fin 3 => M) :=
  ⟨fun d i => divides (![2, 4, 3] i) d, fun c a => funext fun i => (divides (![2, 4, 3] i)).map_op c a⟩

theorem answers_injective : Function.Injective answers := by
  have : ∀ d d' : Div12, (∀ i : Fin 3, (if ![2, 4, 3] i ∣ d.1.1 then (1 : Fin 2) else 0) =
      if ![2, 4, 3] i ∣ d'.1.1 then (1 : Fin 2) else 0) → d = d' := by decide
  exact fun d d' e => this d d' fun i => congrFun e i

/-- The claim `m5`. -/
theorem certificate :
    -- an identity holds in `{0, 1}` with the minimum exactly if the same letters occur on both sides, and then
    -- it holds in every semilattice
    (IsSemilattice (min : Fin 2 → Fin 2 → Fin 2) ∧
      ∀ (X : Type x) (t t' : Term sig X), (Holds M t t' ↔ occ t = occ t') ∧
        (Holds M t t' → ∀ (S : Type u) (m : S → S → S), IsSemilattice m → Holds (algOf m) t t')) ∧
    -- it can be derived from the three laws
    (∀ t t' : Term sig ℕ, Holds M t t' ↔ Derives semiLaws t t') ∧
    -- every semilattice `S` is isomorphic to a subalgebra of a product of copies of `{0, 1}`, one copy for each
    -- `s` in `S`, by the homomorphisms `h_s` with `h_s(x) = 1` exactly if `xs = s`
    (∀ (S : Type u) (m : S → S → S), IsSemilattice m →
      ∃ f : Hom (algOf m) (prod fun _ : S => M), (∀ x s : S, f x s = (1 : Fin 2) ↔ m x s = s) ∧
        Function.Injective f ∧ ∃ U : Subalg (prod fun _ : S => M), Isomorphic (algOf m) U.alg) ∧
    -- the six divisors of `12` with the greatest common divisor are a semilattice; the answers to "does `2`
    -- divide `d`? does `4`? does `3`?" embed it into a product of three copies
    (IsSemilattice gcd12 ∧ (∀ d d' : Div12, (gcd12 d d').1.1 = Nat.gcd d.1 d'.1) ∧
      Nat.card Div12 = 6 ∧
      ∃ f : Hom (algOf gcd12) (prod fun _ : Fin 3 => M), Function.Injective f ∧
        ∀ (d : Div12) (i : Fin 3), f d i = (1 : Fin 2) ↔ ![2, 4, 3] i ∣ d.1.1) ∧
    -- and there is no embedding into a product of two copies, which has only four elements
    (Nat.card (Fin 2 → Fin 2) = 4 ∧
      ¬ ∃ f : Hom (algOf gcd12) (prod fun _ : Fin 2 => M), Function.Injective f) := by
  have six : Nat.card Div12 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have four : Nat.card (Fin 2 → Fin 2) = 4 := by simp
  refine ⟨⟨M_semilattice, fun X t t' => ⟨holds_M_iff t t', fun H S m h =>
      holds_of_occ h ((holds_M_iff t t').mp H)⟩⟩, fun t t' => ⟨fun H => complete fun A hA => ?_, fun H =>
      sound H fun p q => model_of_semilattice M_semilattice (p, q)⟩, fun S m h => ⟨tests h, fun x s =>
      test_eq_one h s x, tests_injective h, _, iso_range _ (tests_injective h)⟩,
    ⟨gcd12_semilattice, fun _ _ => rfl, six, answers, answers_injective, fun d i => ?_⟩, four, ?_⟩
  · obtain ⟨S, m, h, rfl⟩ := semilattice_of_model fun p hp => hA p.1 p.2 hp
    exact holds_of_occ h ((holds_M_iff t t').mp H)
  · change (if ![2, 4, 3] i ∣ d.1.1 then (1 : Fin 2) else 0) = 1 ↔ _
    split_ifs with e <;> simp [e]
  · rintro ⟨f, hf⟩
    have : Nat.card Div12 ≤ Nat.card (Fin 2 → Fin 2) :=
      Nat.card_le_card_of_injective (f.toFun : Div12 → Fin 2 → Fin 2) hf
    omega

end Arche.Developments.TwoLists.Claim5
