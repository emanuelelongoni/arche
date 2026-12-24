import Mathlib
open Classical PeriodPair Filter Set
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.HalfPeriod
variable (L : PeriodPair)
local notation "η" => (L.ω₁ / 2)
local notation "P" => ℘[L]

def quotient (z : ℂ) := dslope (dslope ℘[L] (L.ω₁/2)) (L.ω₁/2) (z + L.ω₁/2)

lemma cancel (z : ℂ) (hz : z ≠ 0) :
    quotient L z = (P (z+η) - P η) / z^2 := by
  have hn : z+η ≠ η := by simpa
  have hd : ℘'[L] η = 0 := by
    have e := L.derivWeierstrassP_add_coe (-η) ⟨_, L.ω₁_mem_lattice⟩
    change ℘'[L] (-η + L.ω₁) = _ at e
    rw [show -η + L.ω₁ = η by ring, L.derivWeierstrassP_neg] at e
    linear_combination e / 2
  rw [quotient, dslope_of_ne _ hn, slope_def_field, dslope_same,
    L.deriv_weierstrassP, hd, dslope_of_ne _ hn, slope_def_field]
  simp [sq, div_div]

def product (z : ℂ) :=
  if z ∈ L.lattice ∨ z + L.ω₁/2 ∈ L.lattice then quotient L 0
  else (℘[L] z - ℘[L] (L.ω₁/2)) * (℘[L] (z + L.ω₁/2) - ℘[L] (L.ω₁/2))

lemma shift (z : ℂ) : product L (z+η) = product L z := by
  have e : z + L.ω₁ ∈ L.lattice ↔ z ∈ L.lattice :=
    L.lattice.add_mem_iff_left L.ω₁_mem_lattice
  unfold product
  simp only [show z+η+η = z+L.ω₁ by ring, e, or_comm,
    show P (z+L.ω₁) = P z from L.weierstrassP_add_coe z ⟨_, L.ω₁_mem_lattice⟩, mul_comm]

lemma periodic (z w : ℂ) (hw : w ∈ L.lattice) : product L (z+w) = product L z := by
  have e (x : ℂ) : x+w ∈ L.lattice ↔ x ∈ L.lattice := L.lattice.add_mem_iff_left hw
  have p (x : ℂ) : P (x+w) = P x := L.weierstrassP_add_coe x ⟨w, hw⟩
  unfold product
  rw [add_right_comm z w, e, e, p, p]

set_option maxHeartbeats 600000
lemma removable : DifferentiableAt ℂ (product L) 0 := by
  have h : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 η :=
    L.isClosed_lattice.isOpen_compl.mem_nhds L.ω₁_div_two_notMem_lattice
  have q := (Complex.differentiableOn_dslope h).mpr
    ((Complex.differentiableOn_dslope h).mpr L.differentiableOn_weierstrassP)
  have dq : DifferentiableAt ℂ (quotient L) 0 :=
    (q.differentiableAt (show (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (0+η) by simpa using h)).comp (f := fun x => x+η)
      0 ((differentiableAt_id (𝕜 := ℂ) (x := (0 : ℂ))).add_const η)
  have d := (((L.analyticAt_weierstrassPExcept 0).differentiableAt.sub_const (P η)).mul
    (((differentiableAt_id (𝕜 := ℂ) (x := (0 : ℂ))).pow 2).mul dq)).add dq
  apply d.congr_of_eventuallyEq
  have ht : Tendsto (fun z : ℂ => z+η) (𝓝 0) (𝓝 η) := by
    simpa using (continuousAt_id.add_const η : ContinuousAt (fun z : ℂ => z+η) 0).tendsto
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0, ht h] with z hz he
  change product L z = (L.weierstrassPExcept 0 z - P η) * (z^2 * quotient L z) + quotient L z
  by_cases hn : z = 0
  · simp [hn, product]
  have nz : z ∉ L.lattice := fun m => hz ⟨m, hn⟩
  have hp := L.weierstrassPExcept_add 0 z
  simp only [Submodule.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at hp
  change z+η ∉ L.lattice at he
  rw [product, ite_eq_right (not_or.mpr ⟨nz, he⟩), cancel L z hn, ← hp]
  field_simp
  ring

lemma entire : Differentiable ℂ (product L) := by
  have atPole (w : ℂ) (hw : w ∈ L.lattice) : DifferentiableAt ℂ (product L) w := by
    have d : DifferentiableAt ℂ (product L) (w-w) := by simpa using removable L
    apply (d.comp (f := fun x => x-w) w ((differentiableAt_id (𝕜 := ℂ) (x := (w : ℂ))).sub_const w)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by simpa using periodic L (x-w) w hw
  intro z
  by_cases hz : z ∈ L.lattice
  · exact atPole z hz
  by_cases he : z+η ∈ L.lattice
  · apply ((atPole _ he).comp z ((differentiableAt_id (𝕜 := ℂ) (x := (z : ℂ))).add_const η)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => (shift L x).symm
  have d := ((L.analyticOnNhd_weierstrassP z hz).differentiableAt.sub_const (P η)).mul
    (((L.analyticOnNhd_weierstrassP _ he).differentiableAt.comp z
      ((differentiableAt_id (𝕜 := ℂ) (x := (z : ℂ))).add_const η)).sub_const (P η))
  apply d.congr_of_eventuallyEq
  have o := L.isClosed_lattice.isOpen_compl
  filter_upwards [o.mem_nhds hz, (continuousAt_id.add_const η).preimage_mem_nhds
    (o.mem_nhds he)] with x hx hy
  exact ite_eq_right (not_or.mpr ⟨hx, hy⟩)

/-- x.ana.elliptic.half-period.solution on the common regular locus. -/
theorem identity (z : ℂ) (hz : z ∉ L.lattice) (he : z+η ∉ L.lattice) :
    (P z - P η)*(P (z+η)-P η) =
    (P η - P (L.ω₂/2))*(P η - P ((L.ω₁+L.ω₂)/2)) := by
  have bounded := (IsZLattice.isCompact_range_of_periodic L.lattice (product L)
    (entire L).continuous (periodic L)).isBounded
  have eq := (entire L).apply_eq_apply_of_bounded bounded z (L.ω₂/2)
  have hn : L.ω₂/2 + η ∉ L.lattice := by
    rw [show L.ω₂/2 + η = ((1/2 : ℚ) : ℂ)*L.ω₁ + ((1/2 : ℚ) : ℂ)*L.ω₂ by push_cast; ring]
    rw [L.mul_ω₁_add_mul_ω₂_mem_lattice]
    norm_num
  unfold product at eq
  rw [ite_eq_right (not_or.mpr ⟨hz,he⟩), ite_eq_right (not_or.mpr ⟨L.ω₂_div_two_notMem_lattice,hn⟩),
    show L.ω₂/2+η = (L.ω₁+L.ω₂)/2 by ring] at eq
  rw [eq]
  ring
end Arche.Lessons.Elliptic.HalfPeriod
