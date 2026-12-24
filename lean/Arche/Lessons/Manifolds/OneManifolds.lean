import Arche.Lessons.Manifolds.UnitCurves
import Arche.Lessons.Approximation.Kronecker
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Deriv

/-! The connected manifolds of dimension one without boundary: a line or a circle. Step 1 is in
`UnitLength`, steps 2 and 3 are in `UnitCurves`, steps 4 and 5 are here. -/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.OneManifolds
open UnitLength UnitCurves

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {L : Len M I} {γ δ : ℝ → M} {J J' D : Set ℝ}

section
variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-! ### Step 4: the path without return -/

/-- An open interval is the image of the line under a diffeomorphism. -/
theorem line_onto (o : IsOpen J) (p : J.OrdConnected) (n : J.Nonempty) :
    ∃ φ : ℝ → ℝ, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ ∧ Function.Injective φ ∧ range φ = J := by
  have mk (φ φ' : ℝ → ℝ) (h : ContDiff ℝ ∞ φ) (d : ∀ x, HasDerivAt φ (φ' x) x)
      (h' : ∀ x, 0 < φ' x) (r : range φ = J) : ∃ φ : ℝ → ℝ,
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ ∧ Function.Injective φ ∧ range φ = J :=
    ⟨φ, TauCeti.isLocalDiffeomorph_of_deriv_ne_zero h (by simp) fun x => by
      rw [(d x).deriv]; exact (h' x).ne',
      (strictMono_of_deriv_pos fun x => by rw [(d x).deriv]; exact h' x).injective, r⟩
  have mem {x : ℝ} (h₁ : ∃ a ∈ J, a ≤ x) (h₂ : ∃ b ∈ J, x ≤ b) : x ∈ J := by
    obtain ⟨a, ha, h⟩ := h₁
    obtain ⟨b, hb, h'⟩ := h₂
    exact p.out ha hb ⟨h, h'⟩
  have low (hb : BddBelow J) {x : ℝ} (hx : x ∈ J) : sInf J < x := by
    obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds hx)
    have := csInf_le hb (hs (⟨by linarith [hlu.1], by linarith [hlu.1, hlu.2]⟩ :
      (l + x) / 2 ∈ Ioo l u))
    linarith [hlu.1]
  have up (ha : BddAbove J) {x : ℝ} (hx : x ∈ J) : x < sSup J := by
    obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds hx)
    have := le_csSup ha (hs (⟨by linarith [hlu.1, hlu.2], by linarith [hlu.2]⟩ :
      (x + u) / 2 ∈ Ioo l u))
    linarith [hlu.2]
  have low' {x : ℝ} (hx : sInf J < x) : ∃ a ∈ J, a ≤ x := by
    obtain ⟨a, h, h'⟩ := exists_lt_of_csInf_lt n hx
    exact ⟨a, h, h'.le⟩
  have up' {x : ℝ} (hx : x < sSup J) : ∃ b ∈ J, x ≤ b := by
    obtain ⟨a, h, h'⟩ := exists_lt_of_lt_csSup n hx
    exact ⟨a, h, h'.le⟩
  have free (hb : ¬ BddBelow J) (x : ℝ) : ∃ a ∈ J, a ≤ x := by
    obtain ⟨a, h, h'⟩ := not_bddBelow_iff.mp hb x
    exact ⟨a, h, h'.le⟩
  have free' (ha : ¬ BddAbove J) (x : ℝ) : ∃ b ∈ J, x ≤ b := by
    obtain ⟨a, h, h'⟩ := not_bddAbove_iff.mp ha x
    exact ⟨a, h, h'.le⟩
  by_cases hb : BddBelow J <;> by_cases ha : BddAbove J
  · have e : J = Ioo (sInf J) (sSup J) := ext fun x =>
      ⟨fun hx => ⟨low hb hx, up ha hx⟩, fun hx => mem (low' hx.1) (up' hx.2)⟩
    obtain ⟨x₀, hx₀⟩ := n
    have pos : 0 < sSup J - sInf J := by linarith [low hb hx₀, up ha hx₀]
    refine mk (fun x => sInf J + (sSup J - sInf J) * Real.sigmoid x) _
      (contDiff_const.add (contDiff_const.mul (contDiff_sigmoid.of_le le_top)))
      (fun x => ((Real.hasDerivAt_sigmoid x).const_mul _).const_add _)
      (fun x => mul_pos pos (mul_pos (Real.sigmoid_pos x) (by linarith [Real.sigmoid_lt_one x]))) ?_
    refine Eq.trans (Eq.symm (ext fun x => ?_)) e.symm
    refine ⟨fun hx => ?_, ?_⟩
    · have : (x - sInf J) / (sSup J - sInf J) ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos (by linarith [hx.1]) pos, (div_lt_one pos).mpr (by linarith [hx.2])⟩
      rw [← Real.range_sigmoid] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by simp only [hy]; field_simp; ring⟩
    · rintro ⟨y, rfl⟩
      have h0 := mul_pos pos (Real.sigmoid_pos y)
      have h1 := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one y) pos
      exact ⟨by linarith, by linarith⟩
  · refine mk (fun x => sInf J + Real.exp x) _ (contDiff_const.add Real.contDiff_exp)
      (fun x => (Real.hasDerivAt_exp x).const_add _) Real.exp_pos ?_
    ext x
    refine ⟨?_, fun hx => ⟨Real.log (x - sInf J), ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact mem (low' (by linarith [Real.exp_pos y])) (free' ha _)
    · simp only [Real.exp_log (sub_pos.mpr (low hb hx))]; ring
  · refine mk (fun x => sSup J - Real.exp (-x)) (fun x => Real.exp (-x))
      (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))
      (fun x => by simpa using ((hasDerivAt_neg x).exp).const_sub (sSup J))
      (fun x => Real.exp_pos _) ?_
    ext x
    refine ⟨?_, fun hx => ⟨-Real.log (sSup J - x), ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact mem (free hb _) (up' (by linarith [Real.exp_pos (-y)]))
    · simp only [neg_neg, Real.exp_log (sub_pos.mpr (up ha hx))]; ring
  · refine mk id (fun _ => 1) contDiff_id hasDerivAt_id (fun _ => one_pos) ?_
    rw [range_id]
    exact (eq_univ_of_forall fun x => mem (free hb x) (free' ha x)).symm

/-- A longest unit curve without return is a diffeomorphism from an open interval, so the manifold
is a line. -/
theorem line_of_injOn [T2Space M] [PreconnectedSpace M] (h : Longest L γ J) (i : InjOn γ J) :
    Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, ℝ)⟯ ℝ) := by
  obtain ⟨φ, lφ, iφ, rφ⟩ := line_onto h.isOpen h.interval h.nonempty
  have mem (x : ℝ) : φ x ∈ J := rφ ▸ mem_range_self x
  have loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ (γ ∘ φ) := fun x =>
    (lφ x).comp (hg := localDiffeo h.isOpen h.unit (mem x))
  refine ⟨(loc.diffeomorphOfBijective ⟨fun x y e => iφ (i (mem x) (mem y) e), fun q => ?_⟩).symm⟩
  obtain ⟨t, ht, rfl⟩ : q ∈ γ '' J := h.surjective ▸ mem_univ q
  obtain ⟨x, rfl⟩ := rφ.symm ▸ ht
  exact ⟨x, rfl⟩

/-! ### Step 5: the path with return -/

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Two tangent vectors of length one at the same point are equal or opposite. -/
theorem eq_or_opposite (L : Len M I) : ∀ p q : TangentBundle I M, p.1 = q.1 →
    L.len p.1 p.2 = 1 → L.len q.1 q.2 = 1 → p = q ∨ p = ⟨q.1, (-1 : ℝ) • q.2⟩ := by
  rintro ⟨x, v⟩ ⟨y, w⟩ (rfl : x = y) hv hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    have := L.len_smul x 0 (0 : TangentSpace I x)
    rw [zero_smul, abs_zero, zero_mul] at this
    exact zero_ne_one (this.symm.trans hw)
  obtain ⟨a, rfl⟩ := L.multiple hw0 v
  have : |a| = 1 := by
    have := (L.len_smul x a w).symm.trans hv
    rwa [show L.len x w = 1 from hw, mul_one] at this
  rcases eq_or_eq_neg_of_abs_eq this with rfl | rfl
  · exact .inl (by rw [one_smul])
  · exact .inr rfl

theorem affine_interval (p : J.OrdConnected) (s c : ℝ) :
    ((fun u => s * u + c) ⁻¹' J).OrdConnected := by
  have e : (fun u => s * u + c) ⁻¹' J = (AffineMap.lineMap c (s + c) : ℝ →ᵃ[ℝ] ℝ) ⁻¹' J := by
    ext u; simp [AffineMap.lineMap_apply, mul_comm]
  exact e ▸ (p.convex.affine_preimage _).ordConnected

/-- If a longest unit curve returns after the time `b - a`, it is defined on `ℝ` and `b - a` is
a period. -/
theorem period [T2Space M] (h : Longest L γ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ab : a < b)
    (e : γ a = γ b) : J = univ ∧ Function.Periodic γ (b - a) := by
  have oA (s c : ℝ) : IsOpen ((fun u => s * u + c) ⁻¹' J) := h.isOpen.preimage (by fun_prop)
  have jb : jet I γ b = jet I γ a := by
    refine (eq_or_opposite L (jet I γ b) (jet I γ a) e.symm (h.unit.speed b hb) (h.unit.speed a ha)).resolve_right
      fun opp => ?_
    have r := h.unit.affine h.isOpen (.inr rfl) (a + b)
    have ea : -1 * a + (a + b) = b := by ring
    have eb : -1 * b + (a + b) = a := by ring
    have mb : b ∈ (fun u => -1 * u + (a + b)) ⁻¹' J := by rw [mem_preimage, eb]; exact ha
    have ma : a ∈ (fun u => -1 * u + (a + b)) ⁻¹' J := by rw [mem_preimage, ea]; exact hb
    have jr := jet_smul (I := I) (γ := γ) (-1) (a + b) b (by rw [eb]; exact h.unit.diffAt h.isOpen ha)
    rw [eb] at jr
    have ic := h.interval.inter (affine_interval h.interval (-1) (a + b))
    have al := UnitCurves.unique (h.isOpen.inter (oA _ _)) ic.isPreconnected
      (h.unit.mono inter_subset_left) (r.mono inter_subset_right) ⟨hb, mb⟩ (opp.trans jr.symm)
    have hm : (a + b) / 2 ∈ J ∩ (fun u => -1 * u + (a + b)) ⁻¹' J :=
      ic.out ⟨ha, ma⟩ ⟨hb, mb⟩ ⟨by linarith, by linarith⟩
    have em : -1 * ((a + b) / 2) + (a + b) = (a + b) / 2 := by ring
    have jm := jet_smul (I := I) (γ := γ) (-1) (a + b) ((a + b) / 2)
      (by rw [em]; exact h.unit.diffAt h.isOpen hm.1)
    rw [em] at jm
    have key : ∀ p : TangentBundle I M, p = ⟨p.1, (-1 : ℝ) • p.2⟩ → L.len p.1 p.2 ≠ 1 := by
      rintro ⟨x, v⟩ hp h1
      have hv : v = (-1 : ℝ) • v := eq_of_heq (Bundle.TotalSpace.mk.inj hp).2
      have h2 : (2 : ℝ) • v = 0 := by
        rw [two_smul]; nth_rewrite 1 [hv]; rw [neg_smul, one_smul, neg_add_cancel]
      have := L.len_smul x 2 v
      rw [h2, show L.len x v = 1 from h1, ← zero_smul ℝ v, L.len_smul] at this
      norm_num at this
    exact key _ ((al hm).trans jm) (h.unit.speed _ hm.1)
  -- translation of the time by `c` with `γ(x + c) = γ(x)` together with the derivatives
  have shift {c x : ℝ} (hx : x ∈ J) (hxc : x + c ∈ J) (j : jet I γ (x + c) = jet I γ x) :
      ∀ u, u + c ∈ J → u ∈ J ∧ γ u = γ (u + c) := by
    have js := jet_smul (I := I) (γ := γ) 1 c x (by rw [one_mul]; exact h.unit.diffAt h.isOpen hxc)
    rw [one_smul, one_mul] at js
    obtain ⟨sub, ag⟩ := h.absorb (oA 1 c) (affine_interval h.interval 1 c)
      (h.unit.affine h.isOpen (.inl rfl) c) hx (by rw [mem_preimage, one_mul]; exact hxc)
      (j.symm.trans js.symm)
    intro u hu
    have hu' : u ∈ (fun u => 1 * u + c) ⁻¹' J := by rw [mem_preimage, one_mul]; exact hu
    exact ⟨sub hu', by simpa using ag hu'⟩
  have ab' : a + (b - a) = b := by ring
  have ba' : b + -(b - a) = a := by ring
  have s1 := shift ha (ab'.symm ▸ hb) (ab'.symm ▸ jb)
  have s2 := shift hb (ba'.symm ▸ ha) (ba'.symm ▸ jb.symm)
  have pn : ∀ n : ℕ, a + n * (b - a) ∈ J ∧ a - n * (b - a) ∈ J := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      refine ⟨(s2 _ ?_).1, (s1 _ ?_).1⟩
      · convert ih.1 using 1; push_cast; ring
      · convert ih.2 using 1; push_cast; ring
  have full : J = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (|x - a| / (b - a))
    rw [div_le_iff₀ (sub_pos.mpr ab)] at hn
    have := abs_le.mp hn
    exact h.interval.out (pn n).2 (pn n).1 ⟨by linarith, by linarith⟩
  exact ⟨full, fun u => ((s1 u (full ▸ mem_univ _)).2).symm⟩

theorem circle_of_return [T2Space M] [PreconnectedSpace M] (h : Longest L γ J)
    (i : ¬ InjOn γ J) : Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, ℝ)⟯ AddCircle (1:ℝ)) := by
  have two : ∃ a b, a ∈ J ∧ b ∈ J ∧ a < b ∧ γ a = γ b := by
    simp only [InjOn, not_forall] at i
    obtain ⟨a, ha, b, hb, e, n⟩ := i
    rcases lt_or_gt_of_ne n with l | l
    · exact ⟨a, b, ha, hb, l, e⟩
    · exact ⟨b, a, hb, ha, l, e.symm⟩
  obtain ⟨a, b, ha, hb, ab, e⟩ := two
  obtain ⟨rfl, pab⟩ := period h ha hb ab e
  -- the subgroup of the periods
  let Θ : AddSubgroup ℝ :=
    { carrier := {p | Function.Periodic γ p}
      zero_mem' := fun x => by simp
      add_mem' := fun hp hq => hp.add_period hq
      neg_mem' := fun hp => hp.neg }
  have loc (t : ℝ) := localDiffeo h.isOpen h.unit (mem_univ t)
  have : ∃ κ : ℝ, 0 < κ ∧ ∀ g : ℝ, g ∈ Θ ↔ ∃ k : ℤ, g = k * κ := by
    rcases Approximation.Kronecker.line Θ with ⟨κ, hκ, hk⟩ | dense
    · refine ⟨κ, lt_of_le_of_ne hκ fun z => ?_, hk⟩
      obtain ⟨k, hk'⟩ := (hk (b - a)).mp pab
      rw [← z, mul_zero] at hk'
      linarith
    · obtain ⟨Φ, h0, eΦ⟩ := loc 0
      obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds h0)
      obtain ⟨g, hg, g0, gε⟩ := dense 0 ε he
      have hg' : g ∈ Φ.source := hε (by simpa [abs_of_pos g0] using gε)
      have : γ g = γ 0 := by simpa using hg 0
      rw [eΦ hg', eΦ h0] at this
      exact absurd (Φ.injOn hg' h0 this) g0.ne'
  obtain ⟨κ, pos, hk⟩ := this
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let ψ : ℝ → M := fun t => γ (κ * t)
  have lψ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ ψ := fun t =>
    ((TauCeti.isLocalDiffeomorph_of_deriv_ne_zero (𝕂 := ℝ) (g := fun t => κ * t) (n := ∞)
      (by fun_prop) (by simp) fun x => by simpa using pos.ne') t).comp (hg := loc (κ * t))
  have sψ : Function.Surjective ψ := fun q => by
    obtain ⟨t, -, rfl⟩ : q ∈ γ '' univ := h.surjective ▸ mem_univ q
    exact ⟨t / κ, congrArg γ (mul_div_cancel₀ t pos.ne')⟩
  have eq (x y : ℝ) : ψ x = ψ y ↔ (x : AddCircle (1:ℝ)) = y := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro exy
      have key : κ * y - κ * x ∈ Θ := by
        rcases lt_trichotomy (κ * x) (κ * y) with l | l | l
        · exact (period h (mem_univ _) (mem_univ _) l exy).2
        · rw [l, sub_self]; exact Θ.zero_mem
        · rw [← neg_sub]
          exact Θ.neg_mem (period h (mem_univ _) (mem_univ _) l exy.symm).2
      obtain ⟨k, hk'⟩ := (hk _).mp key
      refine ⟨k, mul_left_cancel₀ pos.ne' ?_⟩
      simp only [zsmul_eq_mul]
      linear_combination -hk'
    · rintro ⟨k, hk'⟩
      have := ((hk _).mpr ⟨k, rfl⟩ : (k * κ : ℝ) ∈ Θ) (κ * x)
      refine this.symm.trans (congrArg γ ?_)
      simp only [zsmul_eq_mul] at hk'
      linear_combination κ * hk'
  let F : AddCircle (1:ℝ) → M := Function.Periodic.lift (f := ψ) (c := 1) fun x =>
    ((eq _ _).mpr (by simp))
  have hF (x : ℝ) : F x = ψ x := rfl
  have bF : Function.Bijective F := by
    refine ⟨fun x y => ?_, fun q => ?_⟩
    · induction x using QuotientAddGroup.induction_on
      induction y using QuotientAddGroup.induction_on
      exact fun exy => (eq _ _).mp exy
    · obtain ⟨t, rfl⟩ := sψ q
      exact ⟨t, rfl⟩
  let Eq := Equiv.ofBijective F bF
  refine ⟨Diffeomorph.symm { toEquiv := Eq, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · exact ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff QuotientAddGroup.mk_surjective
      le_rfl).mp lψ.contMDiff
  · refine (lψ.contMDiff_comp_iff sψ le_rfl).mp ?_
    refine (AddCircle.contMDiff_coe 1 ∞).congr fun t => ?_
    exact Eq.symm_apply_eq.mpr (hF t).symm

end

/-- geo.manifolds.one-manifolds.proof. -/
theorem classification [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] (hE : Module.finrank ℝ E = 1) :
    (¬ CompactSpace M → Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, ℝ)⟯ ℝ)) ∧
      (CompactSpace M → Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, ℝ)⟯ AddCircle (1:ℝ))) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L⟩ := Len.exist (I := I) (M := M) hE
  obtain ⟨γ, J, h⟩ := exists_longest L
  by_cases i : InjOn γ J
  · obtain ⟨Φ⟩ := line_of_injOn h i
    refine ⟨fun _ => ⟨Φ⟩, fun c => ?_⟩
    have := Φ.toHomeomorph.compactSpace
    exact absurd ‹CompactSpace ℝ› (not_compactSpace_iff.mpr inferInstance)
  · obtain ⟨Φ⟩ := circle_of_return h i
    have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    exact ⟨fun c => absurd Φ.symm.toHomeomorph.compactSpace c, fun _ => ⟨Φ⟩⟩

end Arche.Lessons.Manifolds.OneManifolds
