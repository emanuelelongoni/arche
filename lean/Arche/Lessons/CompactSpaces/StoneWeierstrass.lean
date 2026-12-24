import Mathlib

namespace Arche.Lessons.CompactSpaces.StoneWeierstrass
open Set ContinuousMap Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
noncomputable section

private lemma lattice (A : Subalgebra ℝ C(X,ℝ)) :
    let B := A.topologicalClosure
    (∀ f ∈ B, ∀ g ∈ B, f ⊔ g ∈ B) ∧ (∀ f ∈ B, ∀ g ∈ B, f ⊓ g ∈ B) := by
  let B := A.topologicalClosure
  have ab (f : C(X,ℝ)) (hf : f ∈ B) : |f| ∈ B := by
    let p : C(Icc (-‖f‖) ‖f‖,ℝ) := ⟨fun t => |t.val|, continuous_subtypeVal.abs⟩
    have h : p.comp f.attachBound ∈ B.topologicalClosure :=
      comp_attachBound_mem_closure B ⟨f,hf⟩ p
    change |f| ∈ closure (closure (A : Set C(X,ℝ))) at h
    rwa [closure_closure] at h
  constructor
  · intro f hf g hg
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact B.smul_mem (B.add_mem (B.add_mem hf hg) (ab _ (B.sub_mem hg hf))) _
  intro f hf g hg
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
  exact B.smul_mem (B.sub_mem (B.add_mem hf hg) (ab _ (B.sub_mem hg hf))) _

omit [CompactSpace X] in
private lemma interpolate (A : Subalgebra ℝ C(X,ℝ))
    (sep : ∀ x y : X, x ≠ y → ∃ k ∈ A, k x ≠ k y) (f : X → ℝ) (x y : X) :
    ∃ h ∈ A, h x = f x ∧ h y = f y := by
  by_cases e : x = y
  · subst y
    exact ⟨const X (f x), A.algebraMap_mem _, rfl, rfl⟩
  obtain ⟨k,hk,ne⟩ := sep x y e
  let d := (f y - f x)/(k y - k x)
  refine ⟨const X (f x) + const X d * (k - const X (k x)),
    A.add_mem (A.algebraMap_mem _) (A.mul_mem (A.algebraMap_mem _)
      (A.sub_mem hk (A.algebraMap_mem _))), by simp, ?_⟩
  simp only [ContinuousMap.add_apply, const_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply, d,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  ring

/-- top.compact.stone-weierstrass.proof (a). Finite maxima followed by a finite minimum. -/
theorem realApprox (A : Subalgebra ℝ C(X,ℝ))
    (sep : ∀ x y : X, x ≠ y → ∃ k ∈ A, k x ≠ k y) (f : C(X,ℝ)) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ A, ∀ x, |f x - g x| ≤ ε := by
  classical
  by_cases ne : Nonempty X
  swap
  · exact ⟨0,A.zero_mem,fun x => (ne ⟨x⟩).elim⟩
  let B := A.topologicalClosure
  obtain ⟨mx,mn⟩ := lattice A
  have dense : f ∈ closure (B : Set C(X,ℝ)) := by
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    have lower (x : X) : ∃ g ∈ B, g x = f x ∧ ∀ z, f z - δ < g z := by
      choose h ha hx hy using interpolate A sep f x
      let U (y : X) := {z | f z - δ < h y z}
      have nh (y : X) : U y ∈ 𝓝 y := (isOpen_lt (f.continuous.sub continuous_const)
        (h y).continuous).mem_nhds (show f y - δ < h y y by rw [hy]; linarith)
      obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover U nh
      have sn : s.Nonempty := Set.nonempty_of_union_eq_top_of_nonempty _ _ ne hs
      refine ⟨s.sup' sn h, Finset.sup'_mem _ mx _ _ _ (fun y _ => A.le_topologicalClosure (ha y)),
        by simp [hx], fun z => ?_⟩
      simp only [ContinuousMap.sup'_apply, Finset.lt_sup'_iff]
      exact Set.exists_set_mem_of_union_eq_top _ _ hs z
    choose g hg eq gt using lower
    let V (x : X) := {z | g x z < f z + δ}
    have nh (x : X) : V x ∈ 𝓝 x := (isOpen_lt (g x).continuous
      (f.continuous.add continuous_const)).mem_nhds (show g x x < f x + δ by rw [eq]; linarith)
    obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover V nh
    have sn : s.Nonempty := Set.nonempty_of_union_eq_top_of_nonempty _ _ ne hs
    refine ⟨s.inf' sn g, Finset.inf'_mem _ mn _ _ _ (fun x _ => hg x), ?_⟩
    rw [dist_comm, ContinuousMap.dist_lt_iff hd]
    intro z
    rw [Real.dist_eq, abs_lt, neg_lt_sub_iff_lt_add, sub_lt_iff_lt_add]
    simp only [ContinuousMap.inf'_apply, Finset.inf'_lt_iff]
    constructor
    · have h : f z - δ < s.inf' sn (fun x => g x z) :=
        by simp only [Finset.lt_inf'_iff]; exact fun x _ => gt x z
      linarith
    rw [add_comm δ]
    exact Set.exists_set_mem_of_union_eq_top _ _ hs z
  change f ∈ closure (closure (A : Set C(X,ℝ))) at dense
  rw [closure_closure] at dense
  obtain ⟨g,hg,d⟩ := Metric.mem_closure_iff.mp dense ε p
  exact ⟨g,hg,fun x => by simpa [Real.dist_eq] using ((ContinuousMap.dist_lt_iff p).mp d x).le⟩

open Complex
private def liftR (u : C(X,ℝ)) : C(X,ℂ) := ⟨fun x => u x, continuous_ofReal.comp u.continuous⟩
private def rp (u : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (u x).re, continuous_re.comp u.continuous⟩
private def ip (u : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (u x).im, continuous_im.comp u.continuous⟩

/-- top.compact.stone-weierstrass.proof (b). Separate and approximate real and imaginary parts. -/
theorem complexApprox (A : Subalgebra ℂ C(X,ℂ)) (conj : ∀ k ∈ A, star k ∈ A)
    (sep : ∀ x y : X, x ≠ y → ∃ k ∈ A, k x ≠ k y) (f : C(X,ℂ)) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ A, ∀ x, ‖f x - g x‖ ≤ ε := by
  let B : Subalgebra ℝ C(X,ℝ) := {
    carrier := {u | liftR u ∈ A}
    algebraMap_mem' := fun r => A.algebraMap_mem (r : ℂ)
    add_mem' := by
      intro u v hu hv
      change liftR (u+v) ∈ A
      rw [show liftR (u+v) = liftR u + liftR v by ext x; simp [liftR]]
      exact A.add_mem hu hv
    mul_mem' := by
      intro u v hu hv
      change liftR (u*v) ∈ A
      rw [show liftR (u*v) = liftR u * liftR v by ext x; simp [liftR]]
      exact A.mul_mem hu hv }
  have separates (x y : X) (ne : x ≠ y) : ∃ k ∈ B, k x ≠ k y := by
    obtain ⟨k,hk,d⟩ := sep x y ne
    by_cases h : (k x).re = (k y).re
    · refine ⟨ip k, ?_, fun e => d (Complex.ext h e)⟩
      change liftR (ip k) ∈ A
      rw [show liftR (ip k) = const X (-I/2) * (k - star k) by
        ext t; apply Complex.ext <;> simp [liftR, ip, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring]
      exact A.mul_mem (A.algebraMap_mem _) (A.sub_mem hk (conj k hk))
    refine ⟨rp k, ?_, h⟩
    change liftR (rp k) ∈ A
    rw [show liftR (rp k) = const X (1/2 : ℂ) * (k + star k) by
      ext t; apply Complex.ext <;> simp [liftR, rp]; ring]
    exact A.mul_mem (A.algebraMap_mem _) (A.add_mem hk (conj k hk))
  obtain ⟨u,hu,eu⟩ := realApprox B separates (rp f) (half_pos p)
  obtain ⟨v,hv,ev⟩ := realApprox B separates (ip f) (half_pos p)
  refine ⟨liftR u + const X I * liftR v, A.add_mem hu (A.mul_mem (A.algebraMap_mem _) hv), fun x => ?_⟩
  apply (norm_le_abs_re_add_abs_im _).trans
  simpa [liftR, rp, ip] using (add_le_add (eu x) (ev x)).trans (le_of_eq (add_halves ε))
/-- top.compact.stone-weierstrass.proof. Uniform approximation in both scalar fields. -/
theorem approximation :
    (∀ A : Subalgebra ℝ C(X,ℝ), (∀ x y : X, x ≠ y → ∃ k ∈ A, k x ≠ k y) →
      ∀ f : C(X,ℝ), ∀ ε : ℝ, 0 < ε → ∃ g ∈ A, ∀ x, |f x - g x| ≤ ε) ∧
    (∀ A : Subalgebra ℂ C(X,ℂ), (∀ k ∈ A, star k ∈ A) →
      (∀ x y : X, x ≠ y → ∃ k ∈ A, k x ≠ k y) →
      ∀ f : C(X,ℂ), ∀ ε : ℝ, 0 < ε → ∃ g ∈ A, ∀ x, ‖f x - g x‖ ≤ ε) :=
  ⟨fun A h f _ p => realApprox A h f p, fun A c h f _ p => complexApprox A c h f p⟩
end
end Arche.Lessons.CompactSpaces.StoneWeierstrass
