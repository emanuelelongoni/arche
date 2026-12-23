import Arche.Lessons.RiemannSurfaces.HyperellipticGenus
import Arche.Lessons.RiemannSurfaces.EgSphereTorus
import Arche.Lessons.RiemannSurfaces.Canonical
import Arche.Lessons.Elliptic.Equation
import Arche.Lessons.Elliptic.Weierstrass

/-! The sphere is a surface of `y ^ 2 = x`, and each torus is a surface of
`y ^ 2 = 4 x ^ 3 - g₂ x - g₃`. -/

namespace Arche.Lessons.RiemannSurfaces.HyperellipticTorus
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel AlgebraicKummer
  HyperellipticGenus EgSphereTorus RiemannHurwitzCount
open scoped Manifold ContDiff PeriodPair
set_option linter.unusedSectionVars false

lemma good_X : Good (X : ℂ[X]) := by
  constructor <;> simp

theorem sphere : ∃ x y : OnePoint ℂ → OnePoint ℂ, Model (kum 2 X) x y := by
  obtain ⟨x, hx, nx, qx, -⟩ := Sphere.exists_map (X ^ 2) (one_ne_zero (α := ℂ[X]))
  obtain ⟨y, hy, ny, qy, -⟩ := Sphere.exists_map X (one_ne_zero (α := ℂ[X]))
  have ex (z : ℂ) : x z = ((z ^ 2 : ℂ) : OnePoint ℂ) := by simpa using qx.2 z (by simp)
  have ey (z : ℂ) : y z = (z : OnePoint ℂ) := by simpa using qy.2 z (by simp)
  have sp (p) (hp : p ∉ ({OnePoint.infty} : Set (OnePoint ℂ))) : ∃ z : ℂ, p = z := by
    obtain ⟨z, h⟩ := OnePoint.ne_infty_iff_exists.mp hp; exact ⟨z, h.symm⟩
  refine ⟨x, y, mk_model hx nx hy ny (finite_singleton OnePoint.infty) (fun p hp => ?_)
    (fun p hp => ?_) ?_ ?_⟩
  · obtain ⟨z, rfl⟩ := sp p hp; rw [ex, ey]; simp
  · obtain ⟨z, rfl⟩ := sp p hp; rw [ex, ey, kum_eval]; simp
  · intro p hp q hq e
    obtain ⟨z, rfl⟩ := sp p hp; obtain ⟨w, rfl⟩ := sp q hq
    simp only [ey, toC_coe, Prod.mk.injEq] at e
    rw [e.2]
  · convert finite_empty
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨a, b⟩ ⟨hc, hn⟩
    refine hn ⟨(b : OnePoint ℂ), by simp, ?_⟩
    have hc : (kum 2 X).evalEval a b = 0 := hc
    rw [kum_eval, eval_X, sub_eq_zero] at hc
    simp [ex, ey, hc]

variable (L : PeriodPair)

/-- The cubic of the lattice. -/
def cubic : ℂ[X] := C 4 * X ^ 3 - C L.g₂ * X - C L.g₃

lemma cubic_eval (z : ℂ) : (cubic L).eval z = 4 * z ^ 3 - L.g₂ * z - L.g₃ := by simp [cubic]

lemma cubic_degree : (cubic L).natDegree = 3 := by unfold cubic; compute_degree!

instance : CompactSpace (Tor L.lattice) := inferInstance

/-- A periodic function on the torus. -/
def down (f : ℂ → ℂ) (p : Tor L.lattice) : ℂ := f (Function.surjInv proj_surj p)

variable {L} {f : ℂ → ℂ} (per : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z)
include per

lemma down_proj (z : ℂ) : down L f (proj L.lattice z) = f z := by
  have := proj_eq.mp (Function.surjInv_eq (proj_surj (Λ := L.lattice)) (proj L.lattice z)).symm
  have := per z _ this
  rwa [add_sub_cancel] at this

lemma down_chart (p : Tor L.lattice) : (fun z => down L f ((chartAt ℂ p).symm z)) = f := by
  rw [Canonical.chart_symm]; exact funext (down_proj per)

lemma down_mero (hf : Meromorphic f) : Mero (down L f) := fun p => by
  rw [MeroAt, down_chart per]; exact hf _

lemma down_holo {z : ℂ} (h : AnalyticAt ℂ f z) : HoloAt (down L f) (proj L.lattice z) := by
  refine holoAt_of_plane ?_
  rw [show down L f ∘ proj L.lattice = f from funext (down_proj per)]
  exact h.contDiffAt.contMDiffAt

omit per
variable (L)

/-- The function `℘` as a map from the torus to the sphere: it has the degree `2` and takes the
value of a half period only there. -/
theorem weierstrass : ∃ U V : Tor L.lattice → OnePoint ℂ, Holo U ∧ (∃ p, U p ≠ OnePoint.infty) ∧
    Holo V ∧ (∃ p, V p ≠ OnePoint.infty) ∧ (∀ z ∉ L.lattice, U (proj L.lattice z) = ℘[L] z) ∧
    (∀ z ∉ L.lattice, V (proj L.lattice z) = ℘'[L] z) ∧ (¬ ∃ q, ∀ p, U p = q) ∧ IsDegree U 2 ∧
    ∀ η, η ∉ L.lattice → η + η ∈ L.lattice → ram U (proj L.lattice η) = 2 := by
  have p1 : ∀ z, ∀ l ∈ L.lattice, ℘[L] (z + l) = ℘[L] z := fun z l hl =>
    L.weierstrassP_add_coe z ⟨l, hl⟩
  have p2 : ∀ z, ∀ l ∈ L.lattice, ℘'[L] (z + l) = ℘'[L] z := fun z l hl =>
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  obtain ⟨U, hU, nU, near, iU, eU⟩ := fill (down_mero p1 L.meromorphic_weierstrassP)
  obtain ⟨V, hV, nV, -, eV⟩ := fill' (down_mero p2 L.meromorphic_derivWeierstrassP)
  have eU (z) (hz : z ∉ L.lattice) : U (proj L.lattice z) = ℘[L] z := by
    rw [eU _ (down_holo p1 (L.analyticOnNhd_weierstrassP z hz)), down_proj p1]
  have eV (z) (hz : z ∉ L.lattice) : V (proj L.lattice z) = ℘'[L] z := by
    rw [eV _ (down_holo p2 (L.analyticOnNhd_derivWeierstrassP z hz)), down_proj p2]
  have o0 : ord (down L ℘[L]) (proj L.lattice 0) = (-2 : ℤ) := by
    rw [ord, down_chart p1]
    refine L.order_weierstrassP _ ?_
    have : proj L.lattice (chartAt ℂ (proj L.lattice 0) (proj L.lattice 0)) = proj L.lattice 0 := by
      rw [← Canonical.chart_symm (proj L.lattice 0)]
      exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    simpa using proj_eq.mp this.symm
  have inf (p) : U p = OnePoint.infty ↔ p = proj L.lattice 0 := by
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := proj_surj p
      by_cases hz : z ∈ L.lattice
      · exact proj_eq.mpr (by simpa using hz)
      · rw [eU z hz] at h; exact absurd h (by simp)
    · rintro rfl
      rw [iU, o0]; exact_mod_cast (by norm_num : (-2 : ℤ) < 0)
  have nc : ¬ ∃ q, ∀ p, U p = q := by
    rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := nU
    exact hp ((hq p).trans ((hq _).symm.trans ((inf _).mpr rfl)))
  have r0 : ram U (proj L.lattice 0) = 2 := by
    have := ord_infty (hU (proj L.lattice 0)) ((inf _).mpr rfl) (ram_pos hU nc _).ne'
    rw [ord_congr (near _), o0] at this
    have : (-2 : ℤ) = -(ram U (proj L.lattice 0) : ℤ) := by exact_mod_cast this
    omega
  have hd : IsDegree U 2 := by
    obtain ⟨-, -, d, -, hd⟩ := stepTwo hU nc
    have s := (hd OnePoint.infty).2
    rw [show U ⁻¹' {OnePoint.infty} = {proj L.lattice 0} from Set.ext inf, finsum_mem_singleton, r0] at s
    exact s ▸ hd
  refine ⟨U, V, hU, nU, hV, nV, eU, eV, nc, hd, fun η h1 h2 => ?_⟩
  have le : ram U (proj L.lattice η) ≤ 2 := by
    obtain ⟨fi, s⟩ := hd (U (proj L.lattice η))
    rw [finsum_mem_eq_finite_toFinset_sum _ fi] at s
    rw [← s]
    exact Finset.single_le_sum (f := fun p => ram U p) (fun _ _ => Nat.zero_le _)
      (fi.mem_toFinset.mpr rfl)
  have pos := ram_pos hU nc (proj L.lattice η)
  by_contra hne
  -- `℘(η + t) = ℘(η - t)`
  obtain ⟨W, hW, iW⟩ := local_inj hU (p := proj L.lattice η) (by omega)
  have c1 : Tendsto (fun t : ℂ => proj L.lattice (η + t)) (𝓝 0) (𝓝 (proj L.lattice η)) :=
    ((proj_cont.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp))
  have c2 : Tendsto (fun t : ℂ => proj L.lattice (η - t)) (𝓝 0) (𝓝 (proj L.lattice η)) :=
    ((proj_cont.comp (continuous_const.sub continuous_id)).tendsto' 0 _ (by simp))
  have c3 : ∀ᶠ t : ℂ in 𝓝 0, η + t ∉ L.lattice :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using h1))
  obtain ⟨δ, δ0, hδ⟩ := gap L.lattice
  have c4 : ∀ᶠ t : ℂ in 𝓝 0, ‖t + t‖ < δ :=
    ((continuous_id.add continuous_id).norm.tendsto' (0 : ℂ) 0 (by simp)).eventually (gt_mem_nhds δ0)
  have := punctured (X := ℂ) 0
  obtain ⟨t, ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, t0⟩ := ((((c1.eventually hW).and (c2.eventually hW)).and
    c3).and c4).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin |>.exists
  have m5 : η - t ∉ L.lattice := fun h => m3 (by
    have := L.lattice.sub_mem h2 h; rwa [show η + η - (η - t) = η + t by ring] at this)
  have e : ℘[L] (η + t) = ℘[L] (η - t) := by
    rw [← L.weierstrassP_neg (η - t), ← p1 (-(η - t)) _ h2]
    congr 1; ring
  have := iW m1 m2 (by rw [eU _ m3, eU _ m5, e])
  have := L.lattice.neg_mem (proj_eq.mp this)
  rw [show -(η - t - (η + t)) = t + t by ring] at this
  exact t0 (by simpa using hδ _ this m4)

end
end Arche.Lessons.RiemannSurfaces.HyperellipticTorus
