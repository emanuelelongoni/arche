import Arche.Lessons.LatticePolytopes.Ehrhart

open Module Set Polynomial Topology Filter
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Reciprocity
open Shared HalfOpen Ehrhart

section Interior
variable {n N : ℕ} {v : Fin N → Fin n → ℝ}

/-- Relative interior points, described by neighbourhoods in the surrounding space. -/
lemma mem_relint {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ intrinsicInterior ℝ X ↔
      x ∈ affineSpan ℝ X ∧ ∀ᶠ y in 𝓝 x, y ∈ affineSpan ℝ X → y ∈ X := by
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    have := mem_interior_iff_mem_nhds.mp hy
    rw [nhds_subtype_eq_comap, mem_comap] at this
    obtain ⟨U, hU, hs⟩ := this
    filter_upwards [hU] with z hz hza
    exact hs (show ((⟨z, hza⟩ : affineSpan ℝ X) : Fin n → ℝ) ∈ U from hz)
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    rw [nhds_subtype_eq_comap]
    exact mem_comap.mpr ⟨_, h, fun y hy => hy y.2⟩

/-- Step 1: interior points of the cone at the height `t` are relative interior points of `tP`. -/
lemma interior_iff (hN : 0 < N) {t : ℝ} (h0 : 0 < t) (z : Vs v) (hz : ht v z = t) :
    z ∈ interior (cone (lift v)) ↔
      z.1.1 ∈ intrinsicInterior ℝ (t • convexHull ℝ (range v)) := by
  have hz : z.1.2 = t := hz
  rw [mem_relint, mem_interior_iff_mem_nhds]
  constructor
  · intro h
    refine ⟨(mem_aff hN h0 _).mpr (by rw [← hz]; exact z.2), ?_⟩
    -- the map `x ↦ (x, t)` is continuous on the affine span
    rw [nhds_subtype_eq_comap, mem_comap] at h
    obtain ⟨U, hU, hs⟩ := h
    have ct : ContinuousAt (fun x : Fin n → ℝ => (x, t)) z.1.1 := by fun_prop
    have : U ∈ 𝓝 ((fun x : Fin n → ℝ => (x, t)) z.1.1) := by
      simpa only [← hz, Prod.mk.eta] using hU
    filter_upwards [ct this] with x hx hxa
    have hxV := (mem_aff hN h0 x).mp hxa
    exact (mem_cone_iff hN h0.le ⟨(x, t), hxV⟩ rfl).mp
      (hs (show ((⟨(x, t), hxV⟩ : Vs v) : (Fin n → ℝ) × ℝ) ∈ U from hx))
  · rintro ⟨-, h⟩
    -- the map `(x, s) ↦ (t / s) x` is continuous for `s > 0`
    have ct : ContinuousAt (fun u : Vs v => (t / u.1.2) • u.1.1) z := by
      have : z.1.2 ≠ 0 := by rw [hz]; exact h0.ne'
      fun_prop (disch := assumption)
    have e : (t / z.1.2) • z.1.1 = z.1.1 := by rw [hz, div_self h0.ne', one_smul]
    have c2 : ContinuousAt (fun u : Vs v => u.1.2) z := by fun_prop
    have p : ∀ᶠ u : Vs v in 𝓝 z, 0 < u.1.2 :=
      continuousAt_const.eventually_lt c2 (by rw [hz]; exact h0)
    have q := ct.eventually (p := fun y => y ∈ affineSpan ℝ (t • convexHull ℝ (range v)) →
      y ∈ t • convexHull ℝ (range v)) (by beta_reduce; rw [e]; exact h)
    filter_upwards [p, q] with u hu hq
    have mem : ((t / u.1.2) • u.1.1, t) ∈ Vs v := by
      have := (Vs v).smul_mem (t / u.1.2) u.2
      have e2 : (t / u.1.2) • (u : (Fin n → ℝ) × ℝ) = ((t / u.1.2) • u.1.1, t) :=
        Prod.ext rfl (div_mul_cancel₀ t hu.ne')
      rwa [e2] at this
    have := hq ((mem_aff hN h0 _).mpr mem)
    rw [mem_cone_iff hN hu.le u rfl]
    have := smul_mem_smul_set (a := u.1.2 / t) this
    rw [smul_smul, smul_smul, div_mul_div_cancel₀ h0.ne', div_self hu.ne', one_smul,
      div_mul_cancel₀ _ h0.ne'] at this
    exact this

lemma pdim_smul {t : ℝ} (ht : t ≠ 0) (P : Set (Fin n → ℝ)) : pdim (t • P) = pdim P := by
  rw [pdim, pdim, direction_affineSpan, direction_affineSpan, vectorSpan_smul ht]

/-- Step 1: the lattice points in the relative interior of `tP` are the lattice points in the
interior of the cone at the height `t`. -/
lemma Linner_eq (hN : 0 < N) {t : ℕ} (ht1 : 1 ≤ t) : Linner (convexHull ℝ (range v)) t =
    {z | z ∈ interior (cone (lift v)) ∧ z ∈ Λ v ∧ ht v z = t}.ncard := by
  have h0 : (0:ℝ) < t := by exact_mod_cast ht1
  exact pts_eq _ _ (fun x hx => (mem_aff hN h0 x).mp (mem_relint.mp hx).1)
    fun z hz => interior_iff hN h0 z hz

end Interior

section Reflect
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {w : Fin N → V}
  {Λ : Submodule ℤ V} {h : V →ₗ[ℝ] ℝ}

/-- Step 2: the point reflection turns one box into the box with the opposite walls. -/
lemma reflect_mem (st : Setting w Λ h) {I : Finset (Fin N)} (hI : IsBase w I)
    {A A' : Finset (Fin N)} (hA : ∀ i ∈ I, i ∈ A' ↔ i ∉ A) {p : V} (hp : p ∈ box w Λ I A) :
    ∑ i ∈ I, w i - p ∈ box w Λ I A' := by
  refine ⟨Λ.sub_mem (Submodule.sum_mem _ fun i _ => st.mem i) hp.1, fun i hi => ?_⟩
  have e : crd w I (∑ i ∈ I, w i - p) i = 1 - crd w I p i := by
    rw [map_sub, Pi.sub_apply, crd_eq hI (fun _ => 1) (by simp) hi]
  rw [e]
  constructor
  · intro h
    have := (hp.2 i hi).2 ((hA i hi).mp h)
    exact ⟨by linarith, by linarith⟩
  · intro h
    have := (hp.2 i hi).1 (by by_contra hn; exact h ((hA i hi).mpr hn))
    exact ⟨by linarith, by linarith⟩

lemma reflect_height (st : Setting w Λ h) (I : Finset (Fin N)) {p : V} (hp : p ∈ Λ) :
    ⌊h (∑ i ∈ I, w i - p)⌋ = I.card - ⌊h p⌋ := by
  have : h (∑ i ∈ I, w i - p) = ((I.card - ⌊h p⌋ : ℤ) : ℝ) := by
    push_cast
    rw [floor_height st hp, map_sub, map_sum]
    simp [st.one]
  rw [this, Int.floor_intCast]

/-- Step 2: a sum over the opposite box, written as a sum over the box. -/
lemma sum_reflect (st : Setting w Λ h) {I : Finset (Fin N)} (hI : IsBase w I)
    {A A' : Finset (Fin N)} (hA : ∀ i ∈ I, i ∈ A' ↔ i ∉ A) (f : ℤ → ℚ) :
    ∑ p ∈ boxF w Λ I A', f ⌊h p⌋ = ∑ p ∈ boxF w Λ I A, f (I.card - ⌊h p⌋) := by
  symm
  refine Finset.sum_nbij' (fun p => ∑ i ∈ I, w i - p) (fun p => ∑ i ∈ I, w i - p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact (mem_boxF st hI A').mpr (reflect_mem st hI hA ((mem_boxF st hI A).mp hp))
  · intro p hp
    exact (mem_boxF st hI A).mpr (reflect_mem st hI (fun i hi => by rw [hA i hi, not_not])
      ((mem_boxF st hI A').mp hp))
  · intro p _; exact sub_sub_cancel _ _
  · intro p _; exact sub_sub_cancel _ _
  · intro p hp
    rw [reflect_height st I ((mem_boxF st hI A).mp hp).1]

end Reflect

/-- geo.lattice-polytopes.reciprocity.proof. -/
theorem reciprocity {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) (t : ℕ)
    (ht1 : 1 ≤ t) : (Linner P t : ℚ) = (-1) ^ pdim P * (ehr P).eval (-(t : ℚ)) := by
  classical
  obtain ⟨N, v, hN, hv, rfl⟩ := hP.exists_fin
  set P := convexHull ℝ (range v) with hPdef
  set d := pdim P with hd
  have st := setting hv
  obtain ⟨⟨⟨y, hy, hg⟩, -⟩, B, hB, hall⟩ := halfOpen (w := lift v) (ht v) st.one (gen v)
    (by rw [finrank_Vs hN]; omega)
  obtain ⟨hC, hdj, hCi, hdji, hpos⟩ := hall y hy hg
  have hcard : ∀ I ∈ B, I.card = d + 1 := fun I hI => card_base hN (hB I hI)
  -- the formula of Ehrhart's theorem as an equation between polynomials
  have hpoly : ehr P = ∑ I ∈ B, ∑ p ∈ boxF (lift v) (Λ v) I (neg (lift v) I y),
      binPoly d (d - ⌊ht v p⌋) := by
    refine ehr_eq fun t => ?_
    rw [L_sum hN hv hB hC hdj hpos t]
    simp only [eval_finsetSum, eval_binPoly]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun p _ => by
      rw [show (t : ℚ) + (d - ⌊ht v p⌋) = t - ⌊ht v p⌋ + d by ring]
  -- the count in the interior
  have hin : (Linner P t : ℚ) = ∑ I ∈ B, ∑ p ∈ boxF (lift v) (Λ v) I (pos (lift v) I y),
      bin ((t : ℚ) - ⌊ht v p⌋ + d) d := by
    rw [Linner_eq hN ht1]
    refine count_cells st _ B _ hCi hdji hB (fun I _ => pos_subset I y) hcard t
      fun I hI p hp => ?_
    have := height_le st (hB I hI) hp
    rw [hcard I hI] at this
    push_cast at this
    omega
  rw [hin, hpoly]
  simp only [eval_finsetSum, eval_binPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [sum_reflect st (hB I hI) (A := neg (lift v) I y) (A' := pos (lift v) I y)
    (fun i hi => by simp [pos, neg, hi]) (fun m => bin ((t : ℚ) - m + d) d)]
  refine Finset.sum_congr rfl fun p _ => ?_
  -- Step 3: `bin (-s) d = (-1)^d bin (s + d - 1) d` for `s = t + h(p) - d`
  have := bin_neg ((t : ℚ) + ⌊ht v p⌋ - d) d
  rw [show -(t : ℚ) + (d - ⌊ht v p⌋) = -((t : ℚ) + ⌊ht v p⌋ - d) by ring, this, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, hcard I hI]
  congr 1
  push_cast; ring

end Arche.Lessons.LatticePolytopes.Reciprocity
