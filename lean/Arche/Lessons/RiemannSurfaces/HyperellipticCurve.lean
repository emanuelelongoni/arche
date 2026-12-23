import Arche.Lessons.RiemannSurfaces.HyperellipticGenus
import Arche.Lessons.RiemannSurfaces.AlgebraicLift
import Mathlib.Analysis.Complex.BranchLogRoot

/-! For odd degree the surface of `y ^ 2 = P(x)` is homeomorphic to the curve in `ℂ × ℂ` with one
point at infinity, and the homeomorphism type of the curve depends only on the degree. -/

namespace Arche.Lessons.RiemannSurfaces.HyperellipticCurve
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel AlgebraicKummer
  HyperellipticGenus
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- The curve `y ^ 2 = P(x)` with one point at infinity. -/
def curve (P : ℂ[X]) : Set (OnePoint (ℂ × ℂ)) :=
  insert OnePoint.infty ((↑) '' {c : ℂ × ℂ | c.2 ^ 2 = P.eval c.1})

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x y : X → OnePoint ℂ} {P : ℂ[X]}

lemma no_three {f : X → OnePoint ℂ} (hf : IsDegree f 2) (r0 : ∀ p, ram f p ≠ 0) {a b c : X}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h1 : f a = f c) (h2 : f b = f c) : False := by
  classical
  obtain ⟨fi, s⟩ := hf (f c)
  rw [finsum_mem_eq_finite_toFinset_sum _ fi] at s
  have sub : ({a, b, c} : Finset X) ⊆ fi.toFinset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    rcases hp with rfl | rfl | rfl
    exacts [h1, h2, rfl]
  have := Finset.sum_le_sum_of_subset (f := fun p => ram f p) sub
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton] at this
  have := r0 a; have := r0 b; have := r0 c
  omega

section
variable (h : Good P) (M : Model (kum 2 P) x y)
include h M

/-- The exchange of the sheets. -/
lemma sheets : ∃ σ : X → X, x ∘ σ = x ∧
    ∀ p, x p ≠ OnePoint.infty → toC (y (σ p)) = -toC (y p) := by
  obtain ⟨nc, -⟩ := stepOne h M
  have mv : Mero fun p => -toC (y p) := fun p => MeromorphicAt.fun_neg (mero_toC M.hy p)
  obtain ⟨V, hV, nV, fV, eV⟩ := fill' mv
  obtain ⟨A, B, fA, -, fin, -⟩ := M.bij
  obtain ⟨σ, -, -, e1, e2⟩ := AlgebraicLift.lift M nc M.hx hV nc (fA.union fV) fun p hp => by
    rw [mem_union, not_or] at hp
    have hv : V p = (-toC (y p) : ℂ) := not_not.mp hp.2
    refine ⟨(fin p hp.1).1, by rw [hv]; simp, ?_⟩
    rw [hv, toC_coe, kum_eval, neg_sq, equation M (fin p hp.1).1 (fin p hp.1).2, sub_self]
  refine ⟨σ, e1, fun p hp => ?_⟩
  have : HoloAt (fun p => -toC (y p)) p :=
    ContMDiffAt.neg (zeroPart (M.hy p) (finite_y M two_ne_zero hp))
  rw [show y (σ p) = V p from congrFun e2 p, eV p this, toC_coe]

open Classical in
/-- The map to the curve. -/
def toCurve (x y : X → OnePoint ℂ) (p : X) : OnePoint (ℂ × ℂ) :=
  if x p = OnePoint.infty then OnePoint.infty else ((toC (x p), toC (y p)) : ℂ × ℂ)

lemma toCurve_cont : Continuous (toCurve x y) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : x p = OnePoint.infty
  · rw [ContinuousAt, toCurve, ite_eq_left hp, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, cK⟩
    have cK' := cK.image continuous_fst
    have : ∀ᶠ q in 𝓝 p, x q ∈ (((↑) : ℂ → OnePoint ℂ) '' (Prod.fst '' K))ᶜ :=
      M.hx.continuous.continuousAt.eventually
        ((OnePoint.isOpen_compl_image_coe.mpr ⟨cK'.isClosed, cK'⟩).mem_nhds (by rw [hp]; simp))
    filter_upwards [this] with q hq
    by_cases hq' : x q = OnePoint.infty
    · exact .inr (ite_eq_left hq')
    · refine .inl ⟨(toC (x q), toC (y q)), fun hK => hq ⟨toC (x q), ⟨_, hK, rfl⟩, coe_toC hq'⟩, ?_⟩
      exact (ite_eq_right hq').symm
  · have ev : ∀ᶠ q in 𝓝 p, x q ≠ OnePoint.infty :=
      M.hx.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hp)
    have c : ContinuousAt (fun q => (((toC (x q), toC (y q)) : ℂ × ℂ) : OnePoint (ℂ × ℂ))) p :=
      OnePoint.continuous_coe.continuousAt.comp ((zeroPart (M.hx p) hp).continuousAt.prodMk
        (zeroPart (M.hy p) (finite_y M two_ne_zero hp)).continuousAt)
    exact c.congr (ev.mono fun q hq => (ite_eq_right hq).symm)

theorem toCurve_inj (od : Odd P.natDegree) : Function.Injective (toCurve x y) := by
  obtain ⟨nc, hd, one, inf, -⟩ := stepOne h M
  have r0 p : ram x p ≠ 0 := (ram_pos M.hx nc p).ne'
  have same {q : OnePoint ℂ} (hs : ∃ p, x ⁻¹' {q} = {p} ∧ ram x p = 2) {p p' : X} (h1 : x p = q)
      (h2 : x p' = q) : p = p' := by
    obtain ⟨c, e, -⟩ := hs
    have a : p ∈ x ⁻¹' {q} := h1
    have b : p' ∈ x ⁻¹' {q} := h2
    rw [e] at a b
    exact a.trans b.symm
  intro p q e
  unfold toCurve at e
  by_cases hp : x p = OnePoint.infty <;> by_cases hq : x q = OnePoint.infty
  · exact same (inf od) hp hq
  · rw [ite_eq_left hp, ite_eq_right hq] at e; exact absurd e (OnePoint.infty_ne_coe _)
  · rw [ite_eq_right hp, ite_eq_left hq] at e; exact absurd e (OnePoint.coe_ne_infty _)
  rw [ite_eq_right hp, ite_eq_right hq, OnePoint.coe_eq_coe, Prod.mk.injEq] at e
  have ex : x p = x q := by rw [← coe_toC hp, e.1, coe_toC hq]
  by_cases h0 : P.eval (toC (x p)) = 0
  · exact same (one _ h0) (coe_toC hp).symm (ex.symm.trans (coe_toC hp).symm)
  by_contra ne
  obtain ⟨σ, s1, s2⟩ := sheets h M
  have y0 : toC (y p) ≠ 0 := fun h' => h0 (by
    rw [← equation M hp (finite_y M two_ne_zero hp), h', zero_pow two_ne_zero])
  have sne {r : X} (hr : toC (y r) = toC (y p)) : r ≠ σ p := fun h' => by
    rw [h', s2 p hp] at hr
    exact y0 (CharZero.eq_neg_self_iff.mp hr.symm)
  exact no_three hd r0 ne (sne rfl) (sne e.2.symm) (congrFun s1 p).symm
    (ex.symm.trans (congrFun s1 p).symm)

lemma toCurve_range (od : Odd P.natDegree) : range (toCurve x y) = curve P := by
  obtain ⟨nc, hd, -, inf, -⟩ := stepOne h M
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : x p = OnePoint.infty
    · exact .inl (ite_eq_left hp)
    · have e : (toC (y p)) ^ 2 = P.eval (toC (x p)) :=
        equation M hp (finite_y M two_ne_zero hp)
      have t : toCurve x y p = (((toC (x p), toC (y p)) : ℂ × ℂ) : OnePoint (ℂ × ℂ)) :=
        ite_eq_right hp
      rw [t]
      exact .inr (mem_image_of_mem _ e)
  · rintro (rfl | ⟨⟨a, b⟩, hc, rfl⟩)
    · obtain ⟨p, hp, -⟩ := inf od
      have : p ∈ x ⁻¹' {OnePoint.infty} := by rw [hp]; rfl
      exact ⟨p, ite_eq_left this⟩
    · obtain ⟨-, sur, -⟩ := stepTwo M.hx nc
      obtain ⟨p, hp⟩ := sur a
      obtain ⟨σ, s1, s2⟩ := sheets h M
      have pi : x p ≠ OnePoint.infty := by rw [hp]; simp
      have si : x (σ p) = x p := congrFun s1 p
      have hc : b ^ 2 = P.eval a := hc
      have e := equation M pi (finite_y M two_ne_zero pi)
      rw [hp, toC_coe, ← hc] at e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
      · exact ⟨p, by rw [toCurve, ite_eq_right pi, e, hp, toC_coe]⟩
      · refine ⟨σ p, ?_⟩
        rw [toCurve, ite_eq_right (si ▸ pi), s2 p pi, si, e, hp, toC_coe, neg_neg]

/-- For odd degree the surface is homeomorphic to the curve with one point at infinity. -/
theorem homeo (od : Odd P.natDegree) : Nonempty (X ≃ₜ curve P) :=
  ⟨((toCurve_cont h M).isClosedEmbedding (toCurve_inj h M od)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (toCurve_range h M od))⟩

end

/-! ### The curve depends only on the degree -/

/-- The product of the linear factors. -/
lemma Good.eval {P : ℂ[X]} (h : Good P) (z : ℂ) :
    P.eval z = P.leadingCoeff * ∏ a : P.roots.toFinset, (z - a) := by
  classical
  have c1 := Multiset.toFinset_card_le P.roots
  have c2 := P.card_roots'
  have nd : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by have := h.2; omega)
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (by have := h.2; omega)
  have := congrArg (Polynomial.eval z) e
  rw [← this, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 1
  rw [Finset.prod_coe_sort _ (fun a => z - a), Finset.prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr nd]
  simp

theorem curves {P P' : ℂ[X]} (h : Good P) (h' : Good P') (e : P.natDegree = P'.natDegree) :
    Nonempty (curve P ≃ₜ curve P') := by
  classical
  let ι := P.roots.toFinset
  let f : ι ≃ P'.roots.toFinset := Fintype.equivOfCardEq (by simp [ι, h.2, h'.2, e])
  obtain ⟨φ, near, -⟩ := RiemannHurwitzMove.move (a := fun i : ι => (i : ℂ))
    (b := fun i => (f i : ℂ)) Subtype.val_injective (Subtype.val_injective.comp f.injective)
  have φa (i : ι) : φ i = f i := by rw [(near i).self_of_nhds]; ring
  -- the quotients of the linear factors
  let q : ι → ℂ → ℂ := fun i z => if z = i then 1 else (φ z - f i) / (z - i)
  have q1 (i : ι) (z) : φ z - f i = q i z * (z - i) := by
    by_cases hz : z = i
    · simp [q, hz, φa]
    · simp only [q, ite_eq_right hz]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]
  have q0 (i : ι) (z) : q i z ≠ 0 := by
    by_cases hz : z = i
    · simp [q, hz]
    · simp only [q, ite_eq_right hz]
      refine div_ne_zero (sub_ne_zero.mpr fun e => hz ?_) (sub_ne_zero.mpr hz)
      exact φ.injective (e.trans (φa i).symm)
  have cq (i : ι) : Continuous (q i) := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z = i
    · have : ∀ᶠ w in 𝓝 z, q i w = 1 := by
        rw [hz]
        filter_upwards [near i] with w hw
        by_cases hw' : w = i
        · simp [q, hw']
        · simp only [q, ite_eq_right hw', hw]
          rw [show w + ((f i : ℂ) - i) - f i = w - i by ring, div_self (sub_ne_zero.mpr hw')]
      exact continuousAt_const.congr (this.mono fun _ h => h.symm)
    · have : ∀ᶠ w : ℂ in 𝓝 z, w ≠ i := isOpen_ne.mem_nhds hz
      refine ContinuousAt.congr (f := fun w => (φ w - f i) / (w - i)) ?_
        (this.mono fun w hw => (ite_eq_right hw).symm)
      exact (φ.continuous.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz)
  let g : ℂ → ℂ := fun z => P'.leadingCoeff / P.leadingCoeff * ∏ i, q i z
  have l0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h.ne
  have g0 z : g z ≠ 0 := mul_ne_zero (div_ne_zero (leadingCoeff_ne_zero.mpr h'.ne) l0)
    (Finset.prod_ne_zero_iff.mpr fun i _ => q0 i z)
  have eg z : P'.eval (φ z) = g z * P.eval z := by
    rw [Good.eval h', Good.eval h, ← Equiv.prod_comp f]
    simp only [q1, Finset.prod_mul_distrib, g]
    field_simp
    rfl
  -- a continuous square root
  have sc : IsSimplyConnected (univ : Set ℂ) := by
    have := (Homeomorph.Set.univ ℂ).contractibleSpace
    exact (inferInstance : SimplyConnectedSpace (univ : Set ℂ))
  obtain ⟨ρ, cρ, hρ⟩ := Complex.exists_continuousOn_pow_eq (X := ℂ) (U := univ) (g := g) (n := 2)
    sc isOpen_univ
    (continuous_const.mul (continuous_finsetProd _ fun i _ => cq i)).continuousOn
    (by rintro ⟨z, -, hz⟩; exact g0 z hz) two_ne_zero
  have cρ : Continuous ρ := continuousOn_univ.mp cρ
  have ρ0 z : ρ z ≠ 0 := fun e => g0 z (by rw [← hρ, e, zero_pow two_ne_zero])
  let H : ℂ × ℂ ≃ₜ ℂ × ℂ :=
    { toFun := fun c => (φ c.1, ρ c.1 * c.2)
      invFun := fun c => (φ.symm c.1, (ρ (φ.symm c.1))⁻¹ * c.2)
      left_inv := fun c => by simp [ρ0]
      right_inv := fun c => by simp [ρ0]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have := (cρ.comp φ.symm.continuous).inv₀ fun z => ρ0 _
        exact (φ.symm.continuous.comp continuous_fst).prodMk
          ((this.comp continuous_fst).mul continuous_snd) }
  have mem (c : ℂ × ℂ) : (H c).2 ^ 2 = P'.eval (H c).1 ↔ c.2 ^ 2 = P.eval c.1 := by
    change (ρ c.1 * c.2) ^ 2 = P'.eval (φ c.1) ↔ _
    rw [mul_pow, hρ, eg]
    exact mul_right_inj' (g0 _)
  refine ⟨Homeomorph.subtype H.onePointCongr fun c => ?_⟩
  induction c using OnePoint.rec with
  | infty => exact ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  | coe c =>
    have aux (P : ℂ[X]) (c : ℂ × ℂ) : (c : OnePoint (ℂ × ℂ)) ∈ curve P ↔ c.2 ^ 2 = P.eval c.1 := by
      simp [curve]
    exact (aux P c).trans ((mem c).symm.trans (aux P' (H c)).symm)

end
end Arche.Lessons.RiemannSurfaces.HyperellipticCurve
