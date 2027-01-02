import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair

variable {p : ℕ} {L : PeriodPair} {c : ℂ}

/-- For cO the multipliers include every element of O. -/
theorem multiply (s : Scaled p c L) {x z : ℂ} (hx : x ∈ ints p) (hz : z ∈ L.lattice) :
    x*z ∈ L.lattice := by
  obtain ⟨y,hy,rfl⟩ := (s.lattice z).mp hz
  exact (s.lattice _).mpr ⟨x*y, (ints p).mul_mem hx hy, by ring⟩

lemma all_multiply (h : PrimeData p) (hω : ∀ l ∈ L.lattice, om p*l ∈ L.lattice)
    {x z : ℂ} (hx : x ∈ ints p) (hz : z ∈ L.lattice) : x*z ∈ L.lattice := by
  obtain ⟨a,b,rfl⟩ := (coeffs h).mp hx
  rw [add_mul, mul_assoc, ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact add_mem (L.lattice.smul_mem a hz) (L.lattice.smul_mem b (hω _ hz))

/-- If ω acts on Λ, use its second column to scale Λ into the order. -/
lemma scale_into (h : PrimeData p) (hω : ∀ l ∈ L.lattice, om p*l ∈ L.lattice) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ L.lattice, ∃ x ∈ ints p, z = c*x := by
  have hn : L.ω₂ ≠ 0 := by
    intro he
    exact L.ω₂_div_two_notMem_lattice (by simp [he])
  obtain ⟨m,n,he⟩ := mem_lattice.mp (hω _ L.ω₂_mem_lattice)
  have hm : (m:ℂ) ≠ 0 := by
    intro h0
    rw [h0,zero_mul,zero_add] at he
    have him : (om p).im ≠ 0 := (tau p h).im_pos.ne'
    exact him (by rw [← mul_right_cancel₀ hn he];simp)
  refine ⟨L.ω₂/m,div_ne_zero hn hm,?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := mem_lattice.mp hz
  refine ⟨(b*m-a*n : ℤ) + (a:ℂ)*om p, (coeffs h).mpr ⟨_,_,rfl⟩, ?_⟩
  push_cast
  field_simp
  linear_combination (a:ℂ) * he

/-- Class number one makes every such lattice homothetic to O.
After the preceding scaling its inverse image is an ordinary ideal. -/
theorem principal (h : PrimeData p) [IsPrincipalIdealRing (ints p)]
    (hω : ∀ l ∈ L.lattice, om p*l ∈ L.lattice) : ∃ c, Scaled p c L := by
  obtain ⟨c,hc,small⟩ := scale_into h hω
  let I : Ideal (ints p) :=
    { carrier := {x | c * (x : ℂ) ∈ L.lattice}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c * ((x+y : ints p) : ℂ) ∈ L.lattice
        rw [Subring.coe_add, mul_add]
        exact add_mem hx hy
      smul_mem' := by
        intro x y hy
        change c * ((x*y : ints p) : ℂ) ∈ L.lattice
        rw [Subring.coe_mul, mul_left_comm]
        exact all_multiply h hω x.property hy }
  let d := Submodule.IsPrincipal.generator I
  have hd : c * (d : ℂ) ∈ L.lattice := Submodule.IsPrincipal.generator_mem I
  have he (z : ℂ) : z ∈ L.lattice ↔ ∃ x ∈ ints p, z = c*d*x := by
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := small _ hz
      have hm : (⟨x,hx⟩ : ints p) ∈ I := hz
      obtain ⟨y,hey⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hm
      have hx' : x = (d:ℂ) * (y:ℂ) := congrArg Subtype.val hey
      exact ⟨y,y.property, by rw [hx', mul_assoc]⟩
    · rintro ⟨x,hx,rfl⟩
      rw [mul_comm]
      exact all_multiply h hω hx hd
  refine ⟨_,?_,he⟩
  intro h0
  obtain ⟨x,_,e⟩ := (he L.ω₂).mp L.ω₂_mem_lattice
  exact L.ω₂_div_two_notMem_lattice (by simp [e,h0])
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders

