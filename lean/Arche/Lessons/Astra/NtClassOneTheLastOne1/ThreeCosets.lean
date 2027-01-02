import Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.ThreeCosets
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders

/- The numerical example uses a degree-three self-map. We first partition
O into ωO shifted by -1, 0, and 1, and separate the absolutely
convergent sum defining g₂ accordingly. -/

theorem hp : PrimeData 11 := ⟨by decide,by decide,by decide⟩
local notation "ω" => om 11

lemma quad11 : ω^2 = ω-3 := by simpa using om_sq hp

lemma nonzero : ω ≠ 0 := by
  intro he; have hh := quad11; norm_num [he] at hh

lemma disc : 3*ω⁻¹ = 1-ω := by
  apply mul_right_cancel₀ nonzero
  rw [mul_assoc,inv_mul_cancel₀ nonzero,mul_one]
  linear_combination quad11

variable {L : PeriodPair} (s : Scaled 11 1 L)

include s in
lemma coeff (x : ℂ) : x ∈ L.lattice ↔ ∃ m n : ℤ, x = m + n * ω := by
  rw [s.lattice,← coeffs hp]
  simp

include s in
lemma multiple {x : ℂ} {a : ℤ} (hx : x ∈ L.lattice) (ha : ω*x = (a:ℂ)) :
    ∃ n : ℤ, a = -3*n := by
  obtain ⟨m,n,rfl⟩ := (coeff s _).mp hx
  have he := independent (a := -3*n-a) (b := m+n) hp (by
    push_cast; linear_combination ha - (n:ℂ)*quad11)
  exact ⟨n,by omega⟩

include s in
lemma kernel : ω⁻¹ ∉ L.lattice ∧ 2*ω⁻¹ ∉ L.lattice ∧ 3*ω⁻¹ ∈ L.lattice := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · obtain ⟨n,hn⟩ := multiple (a := 1) s h (by simp [nonzero])
    omega
  · obtain ⟨n,hn⟩ := multiple (a := 2) s h (by push_cast;field_simp [nonzero])
    omega
  · rw [disc]
    exact (coeff s _).mpr ⟨1,-1,by push_cast;ring⟩

def res (i : Fin 3) : ℤ := (i.val:ℤ)-1

def pack (s : Scaled 11 1 L) (p : Fin 3 × L.lattice) : L.lattice :=
  ⟨ω*p.2.val-res p.1, by
    refine sub_mem (multiply s (om_mem _) p.2.property) ?_
    exact (coeff s _).mpr ⟨res p.1,0,by simp⟩⟩

include s in
lemma bijective : Function.Bijective (pack s) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh : ω*x.val - (res i:ℂ) = ω*y.val - (res j:ℂ) := congrArg Subtype.val he
    obtain ⟨n,hn⟩ := multiple (a := res i-res j) s (sub_mem x.property y.property)
      (by push_cast;linear_combination hh)
    unfold res at hn
    have e : i = j := by ext;omega
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ nonzero (sub_left_inj.mp hh)))
  · intro l
    obtain ⟨a,b,he⟩ := (coeff s _).mp l.property
    let i : Fin 3 := ⟨((1-a)%3).toNat,by omega⟩
    let n := (1-a)/3
    have hi : a = -3*n - res i := by unfold res i n;dsimp;omega
    let x : ℂ := ↑(b-n) + (n:ℂ)*ω
    have hx : x ∈ L.lattice := (coeff s _).mpr ⟨b-n,n,rfl⟩
    refine ⟨(i,⟨x,hx⟩),Subtype.ext ?_⟩
    change ω * x - (res i:ℂ) = l.val
    rw [he,hi]
    unfold x
    push_cast
    linear_combination (n:ℂ)*quad11

include s in
theorem split_sum : ω^4*L.G 4 = L.sumInvPow (-ω⁻¹) 4 + L.G 4 + L.sumInvPow ω⁻¹ 4 := by
  have h0 := L.hasSum_sumInvPow 0 (show 2 < 4 by decide)
  rw [L.sumInvPow_zero] at h0
  let e := Equiv.ofBijective (pack s) (bijective s)
  have he : HasSum (fun p : Fin 3 × L.lattice =>
      (((p.2:ℂ) - (res p.1:ℂ)*ω⁻¹)^4)⁻¹) (ω^4 * L.G 4) := by
    have h := (e.hasSum_iff.mpr h0).mul_left (ω^4)
    refine h.congr_fun ?_
    intro p
    symm
    change ω^4 * (((ω*(p.2:ℂ) - res p.1) - 0)^4)⁻¹ = _
    rw [sub_zero,show ω*(p.2:ℂ) - res p.1 = ω*((p.2:ℂ) - res p.1*ω⁻¹)
        by field_simp [nonzero],mul_pow, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ nonzero),one_mul]
  rw [← he.tsum_eq, he.summable.tsum_prod, tsum_fintype]
  change ∑ i : Fin 3, L.sumInvPow ((res i:ℂ)*ω⁻¹) 4 = _
  rw [Fin.sum_univ_three]
  norm_num [res,L.sumInvPow_zero]
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.ThreeCosets

