import Arche.Lessons.Astra.NtClassOneTheLastOne1.FullOrder
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Lattice
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Elliptic
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Construction
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Eleven
import Arche.Lessons.Astra.NtClassOneTheLastOne1.ExampleOrder

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.FourthPower
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair IntermediateField Arche.Lessons.Astra.NtClassOneTheLastOne1.FullOrder

/-- j of the maximal order in the basis (ω,1). -/
def J (p : ℕ) (h : PrimeData p) := TauCeti.ModularForm.j (tau p h)

/-- Both the degree and the fourth root are asserted in the real field ℚ(t). -/
def Claim (p : ℕ) (h : PrimeData p) : Prop :=
  ∃ n : ℤ, J p h = (n:ℂ) ∧
    ∃ t : ℝ, (t-16)^3 = (n:ℝ)*t ∧ 0 < t ∧ t < 1 ∧
      (∀ y : ℝ, (y-16)^3 = (n:ℝ)*y → y = t) ∧
      Module.finrank ℚ ℚ⟮t⟯ = 3 ∧ ∃ w ∈ ℚ⟮t⟯, w^4 = t

theorem general (p : ℕ) (h : PrimeData p) (hc : ClassOne p h) : Claim p h := by
  let _ := (order_pid_iff h).mp hc
  obtain ⟨n,hj⟩ := Lattice.whole h
  obtain ⟨L,c,s,ng,nk,hi,hf⟩ := Lattice.normalized_lattice h hj
  refine ⟨n,hj,Construction.solve h (Elliptic.laws L) s ng nk hi (Cusp.bound h hj) ?_⟩
  intro σ hω
  exact ⟨(hf σ).1,Torsion.scalar h s (Representation.rational_multiples L)
    L.exists_weierstrassP_eq (hf σ).1 (hf σ).2 hω⟩

/-- The numerical example also tests the class number hypothesis.
The indicated enclosures imply the roundings to four decimal places. -/
def Illustration : Prop :=
  ClassOne 11 ThreeCosets.hp ∧ J 11 ThreeCosets.hp = -32768 ∧
    ∃ t w : ℝ, (t-16)^3 = -32768*t ∧
      0.12215 < t ∧ t < 0.12225 ∧ 0.59119 < w ∧ w < 0.59120 ∧
      w^3+2*w^2+12*w-8 = 0 ∧ w^4 = t ∧ w = (t^2+224*t+8448)/14336 ∧ w ∈ ℚ⟮t⟯

theorem illustration : Illustration := by
  refine ⟨(order_pid_iff ThreeCosets.hp).mpr ExampleOrder.principal,?_,Eleven.example_root⟩
  let h := ThreeCosets.hp
  let L := (tau 11 h).periodPair
  rw [J,← Lattice.j_lattice]
  apply Eleven.example_j (Lattice.standard h) (Elliptic.laws L)
    (fun z hz => L.deriv_derivWeierstrassP hz)
  intro he
  rw [Lattice.j_lattice] at he
  have hh := Cusp.bound (n := 0) h (by simpa using he)
  norm_num at hh

/-- nt.class-one.fourth-power.proof, including both parts and the example. -/
theorem certificate :
    (∀ p : ℕ, ∀ h : PrimeData p, ClassOne p h → Claim p h) ∧ Illustration :=
  ⟨general,illustration⟩

/-- The full revised statement of nt.class-one.fourth-power, including
the comparison with 2 and the numerical illustration at 11. -/
theorem certificate_with_comparison :
    (∀ p : ℕ, ∀ h : PrimeData p, ClassOne p h → Claim p h) ∧
    (∀ q : ℚ, q ^ 4 ≠ 2) ∧
    (∃ w : ℝ, w ^ 4 = 2 ∧ w ∉ ℚ⟮(2 : ℝ)⟯) ∧
    Illustration := by
  have noRat (q : ℚ) : q ^ 4 ≠ 2 := by
    intro he
    apply Cubic.no_prime_square Nat.prime_two (q ^ 2)
    rw [← pow_mul, show 2 * 2 = 4 by decide, he]
    norm_num
  have fourth : (√(√(2 : ℝ))) ^ 4 = 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  refine ⟨certificate.1, noRat, ⟨_, fourth, ?_⟩, certificate.2⟩
  intro hw
  have hfield : ℚ⟮(2 : ℝ)⟯ = ⊥ :=
    adjoin_simple_eq_bot_iff.mpr (ofNat_mem _ 2)
  rw [hfield] at hw
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hw
  change (q : ℝ) = _ at hq
  rw [← hq] at fourth
  exact noRat q (by exact_mod_cast fourth)
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.FourthPower

