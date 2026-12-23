import Arche.Lessons.Elliptic.Shared

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.AdditionLine

open Shared
variable (L : PeriodPair)

def slope (u v : ℂ) := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
def const (u v : ℂ) := ℘'[L] u - slope L u v * ℘[L] u
def line (A B z : ℂ) := ℘'[L] z - A * ℘[L] z - B

/-- As `u ± v` are not in the lattice, the two first coordinates are different. -/
lemma distinct {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) : ℘[L] u ≠ ℘[L] v :=
  fun h => (sameP L hu hv h).elim hm hp

/-- The two prescribed zeros. -/
lemma through {u v : ℂ} (h : ℘[L] u ≠ ℘[L] v) :
    line L (slope L u v) (const L u v) u = 0 ∧ line L (slope L u v) (const L u v) v = 0 := by
  unfold line const slope
  constructor
  · ring
  · have hn := sub_ne_zero.mpr h
    field_simp
    ring

/-- ana.elliptic.addition.proof-by-a-line, step 1. The zeros of `℘' - A℘ - B` in the
parallelogram, repeated according to their orders, are the representatives of `u`, `v`
and `-u-v`. -/
theorem thirdPoint {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) :
    zeros L (line L (slope L u v) (const L u v)) = {rep L u, rep L v, rep L (-u-v)} ∧
      line L (slope L u v) (const L u v) (-u-v) = 0 := by
  obtain ⟨fu, fv⟩ := through L (distinct L hu hv hp hm)
  have hf : PoleAt L (line L (slope L u v) (const L u v)) 3 := poleLine L _ _
  obtain ⟨t, hz, -, ft, ht, hs⟩ := hf.three hu hv hm fu fv
  have e : rep L t = rep L (-u-v) := by
    rw [rep_eq_iff]
    convert hs using 1
    ring
  refine ⟨by rw [hz, ← e, ht], ?_⟩
  rw [← rep_val hf.ell.periodic, ← e, ht, ft]

/-- The three values lie on the cubic, since `℘' = A℘ + B` at a zero. -/
lemma onCubic {A B z : ℂ} (hz : z ∉ L.lattice) (h : line L A B z = 0) :
    (A * ℘[L] z + B)^2 = 4 * ℘[L] z ^3 - L.g₂ * ℘[L] z - L.g₃ := by
  rw [← L.derivWeierstrassP_sq z hz]
  congr 1
  unfold line at h
  linear_combination -h

lemma divided (A B x y : ℂ) (h : x ≠ y)
    (hx : (A*x+B)^2 = 4*x^3-L.g₂*x-L.g₃)
    (hy : (A*y+B)^2 = 4*y^3-L.g₂*y-L.g₃) :
    4*(x^2+x*y+y^2)-L.g₂-A^2*(x+y)-2*A*B = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(4*(x^2+x*y+y^2)-L.g₂-A^2*(x+y)-2*A*B) = 0 by
    linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr h)

/-- ana.elliptic.addition.proof-by-a-line, step 2, Viète's calculation for any three
distinct abscissae of intersections with the cubic. -/
theorem sumRoots (A B x y z : ℂ) (h : x ≠ y) (i : x ≠ z) (j : y ≠ z)
    (hx : (A*x+B)^2 = 4*x^3-L.g₂*x-L.g₃)
    (hy : (A*y+B)^2 = 4*y^3-L.g₂*y-L.g₃)
    (hz : (A*z+B)^2 = 4*z^3-L.g₂*z-L.g₃) :
    z = 1/4*A^2-x-y := by
  have p := divided L A B x y h hx hy
  have q := divided L A B x z i hx hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-z)*(z-(1/4*A^2-x-y)) = 0 by
    linear_combination p/4 - q/4)).resolve_left (sub_ne_zero.mpr j)

/-- ana.elliptic.addition.proof-by-a-line, step 2 away from the exceptional parameters. -/
theorem generic {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice)
    (h₁ : 2*u + v ∉ L.lattice) (h₂ : u + 2*v ∉ L.lattice) :
    ℘[L] (u+v) = 1/4 * slope L u v ^ 2 - ℘[L] u - ℘[L] v := by
  have hd := distinct L hu hv hp hm
  obtain ⟨fu, fv⟩ := through L hd
  have fw := (thirdPoint L hu hv hp hm).2
  have hw : -u-v ∉ L.lattice := fun h => hp (by simpa [add_comm] using L.lattice.neg_mem h)
  -- `℘ w = ℘ u` would make `w` equivalent to `u` or to `-u`.
  have huw : ℘[L] u ≠ ℘[L] (-u-v) := fun h => by
    rcases sameP L hu hw h with h | h
    · exact h₁ (by convert h using 1; ring)
    · exact hv (by convert L.lattice.neg_mem h using 1; ring)
  have hvw : ℘[L] v ≠ ℘[L] (-u-v) := fun h => by
    rcases sameP L hv hw h with h | h
    · exact h₂ (by convert h using 1; ring)
    · exact hu (by convert L.lattice.neg_mem h using 1; ring)
  have := sumRoots L _ _ _ _ _ hd huw hvw (onCubic L hu fu) (onCubic L hv fv) (onCubic L hw fw)
  rwa [show -u-v = -(u+v) by ring, L.weierstrassP_neg] at this

lemma isolated (a z : ℂ) (k : ℂ) (hk : k ≠ 0) : ∀ᶠ u in 𝓝[≠] z, k * u + a ∉ L.lattice := by
  have ht : Tendsto (fun u => k * u + a) (𝓝[≠] z) (𝓝[≠] (k * z + a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun u : ℂ => k * u + a).tendsto z).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa [hk] using hu
  exact ht.eventually (awayFrom L _)

/-- ana.elliptic.addition.proof-by-a-line. The addition formula. The parameters `u` with
`2u+v` or `u+2v` in the lattice are isolated, and both sides are continuous in `u` there. -/
theorem addition (u v : ℂ) (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) :
    ℘[L] (u+v) = 1/4 * ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 - ℘[L] u - ℘[L] v := by
  have cp {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
    (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have cd : ContinuousAt ℘'[L] u := (L.analyticOnNhd_derivWeierstrassP u hu).continuousAt
  have left : ContinuousAt (fun x => ℘[L] (x+v)) u :=
    (cp hp).comp (f := fun x => x+v) (by fun_prop)
  have right : ContinuousAt (fun x => 1/4 * slope L x v ^ 2 - ℘[L] x - ℘[L] v) u := by
    have cu := cp hu
    have hs : ContinuousAt (fun x => slope L x v) u :=
      (cd.sub continuousAt_const).div (cu.sub continuousAt_const)
        (sub_ne_zero.mpr (distinct L hu hv hp hm))
    exact ((continuousAt_const.mul (hs.pow 2)).sub cu).sub continuousAt_const
  have near : (fun x => ℘[L] (x+v)) =ᶠ[𝓝[≠] u]
      fun x => 1/4 * slope L x v ^ 2 - ℘[L] x - ℘[L] v := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (stayOut L hu),
      isolated L v u 1 one_ne_zero, isolated L (-v) u 1 one_ne_zero,
      isolated L v u 2 two_ne_zero, isolated L (2*v) u 1 one_ne_zero] with x h0 h1 h2 h3 h4
    rw [one_mul] at h1 h2 h4
    exact generic L h0 hv h1 (by rwa [sub_eq_add_neg]) h3 h4
  exact tendsto_nhds_unique (left.tendsto.mono_left nhdsWithin_le_nhds)
    ((right.tendsto.mono_left nhdsWithin_le_nhds).congr' near.symm)

end Arche.Lessons.Elliptic.AdditionLine
