import TauCeti.AlgebraicTopology.FundamentalGroup.PlaneMinusPoints
import TauCeti.GroupTheory.FreeGroup.CSA
import Arche.Developments.Treatises.Loops2

/-!
Certificates for the treatise "Loops and coverings", fifth part: any number of nails, anywhere on the
wall, and a real cord round them.
-/

namespace Arche.Developments.Treatises.Loops5

open Complex Topology Set Loops2 Metric

/-- In a group such as a free group with two letters, normal subgroups that are not trivial have an
element in common that is not trivial: put commutators into one another, as in the word
`w c w̄ c̄`. -/
theorem common {G ι : Type*} [Group G] (hG : Group.IsCSA G) (ab : ¬ IsMulCommutative G)
    (K : ι → Subgroup G) [∀ i, (K i).Normal] (t : Finset ι) (hK : ∀ i ∈ t, ∃ g ∈ K i, g ≠ 1) :
    ∃ g : G, g ≠ 1 ∧ ∀ i ∈ t, g ∈ K i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    by_contra! h
    have h (g : G) : g = 1 := by
      by_contra k
      obtain ⟨i, hi, -⟩ := h g k
      simp at hi
    exact ab ⟨⟨fun a b => by rw [h a, h b]⟩⟩
  | insert i t _ ih =>
    obtain ⟨u, hu, hut⟩ := ih fun j hj => hK j (Finset.mem_insert_of_mem hj)
    obtain ⟨k, hk, k1⟩ := hK i (Finset.mem_insert_self i t)
    obtain ⟨f, hf⟩ := hG.exists_not_commute_conj ab hu k1
    have conj (j) (hj : j ∈ t) : f⁻¹ * u * f ∈ K j := by
      simpa using (inferInstance : (K j).Normal).conj_mem u (hut j hj) f⁻¹
    refine ⟨(f⁻¹ * u * f) * k * (f⁻¹ * u * f)⁻¹ * k⁻¹, fun e => hf ?_, fun j hj => ?_⟩
    · exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact mul_mem ((inferInstance : (K j).Normal).conj_mem k hk _) (inv_mem hk)
      · have := (inferInstance : (K j).Normal).conj_mem _ (inv_mem (conj j hj)) k
        rw [mul_assoc, mul_assoc]
        exact mul_mem (conj j hj) (by simpa [mul_assoc] using this)

variable {s : Set ℂ}

/-- The wall after the nail `p` has been pulled out. -/
theorem fewer (s : Set ℂ) (p : ℂ) : s \ {p} ⊆ s := sdiff_subset

/-- Round one nail `p` there is a cord, beginning and ending at any point `z` of the wall, that cannot
be pulled free, but comes free when `p` is pulled out. -/
theorem round_one (hs : s.Finite) {p : ℂ} (hp : p ∈ s) (z : Wall s) :
    ∃ γ : Path z z, ¬ γ.Homotopic (.refl z) ∧
      (γ.map (pull (fewer s p)).continuous).Homotopic (.refl _) := by
  -- a disc about `p` without other nails
  obtain ⟨r, hr, hd⟩ : ∃ r > 0, closedBall p r ⊆ (s \ {p})ᶜ :=
    nhds_basis_closedBall.mem_iff.mp
      ((hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have dist_exp (t : ℝ) : ‖(r : ℂ) * exp (2 * Real.pi * I * t)‖ = r := by
    simp [norm_exp, abs_of_pos hr]
  have disc (t : ℝ) : p + r * exp (2 * Real.pi * I * t) ∈ closedBall p r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, dist_exp]
  have off (t : ℝ) : p + r * exp (2 * Real.pi * I * t) ∉ s := fun h =>
    hd (disc t) ⟨h, fun e => by simp [hr', exp_ne_zero] at e⟩
  let c : Wall s := ⟨p + r, by simpa using off 0⟩
  let C : Path c c :=
    { toFun := fun t => ⟨p + r * exp (2 * Real.pi * I * (t : ℝ)), off t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [c])
      target' := Subtype.ext (by simp [c]) }
  have conn : IsPathConnected sᶜ :=
    hs.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have : PathConnectedSpace (Wall s) := isPathConnected_iff_pathConnectedSpace.mp conn
  let α : Path z c := PathConnectedSpace.somePath z c
  -- with only the nail `p` left, the circle goes round once
  have once : ¬ C.Homotopic (.refl c) := by
    intro h
    let f := pull (singleton_subset_iff.mpr hp)
    have h := (turns_homotopic _ _).mp (h.map f)
    have a : turns (C.map f.continuous) = 1 := by
      refine turns_eq _ ⟨fun t => log r + 2 * Real.pi * I * (t : ℝ), by fun_prop⟩
        (fun t => Subtype.ext ?_) 1 (by simp)
      change p + exp (log r + 2 * Real.pi * I * (t : ℝ)) = p + r * exp (2 * Real.pi * I * (t : ℝ))
      rw [exp_add, exp_log hr']
    have b : turns ((Path.refl c).map f.continuous) = 0 := turns_refl
    omega
  -- without the nail `p`, the circle shrinks in the disc
  have free : (C.map (pull (fewer s p)).continuous).Homotopic (.refl _) := by
    have := ((convex_closedBall p r).starConvex (mem_closedBall_self hr.le)).contractibleSpace
      ⟨p, mem_closedBall_self hr.le⟩
    let into : C(closedBall p r, Wall (s \ {p})) := ⟨fun x => ⟨x.1, hd x.2⟩, by fun_prop⟩
    let c' : closedBall p r := ⟨p + r, by simpa using disc 0⟩
    let C' : Path c' c' :=
      { toFun := fun t => ⟨p + r * exp (2 * Real.pi * I * (t : ℝ)), disc t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [c'])
        target' := Subtype.ext (by simp [c']) }
    exact (SimplyConnectedSpace.paths_homotopic C' (.refl c')).map into
  refine ⟨(α.trans C).trans α.symm, fun h => once ?_, ?_⟩
  · have h := Path.Homotopic.Quotient.eq.mpr h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h
    have h := congrArg (fun q => ((Path.Homotopic.Quotient.mk α).symm.trans q).trans (.mk α)) h
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h
    exact Path.Homotopic.Quotient.eq.mp h
  · have h := Path.Homotopic.Quotient.eq.mpr free
    refine Path.Homotopic.Quotient.eq.mp ?_
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, h, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl]

/-- "In this way any number of nails can be served. {nails}"

Put any finite number of nails, at least one, at any places `s` of the wall, and take any point `z`
that is not a nail. There is a cord that begins and ends at `z`, that cannot be pulled free while all
nails are there, and that comes free when any one of them is pulled out. -/
theorem nails_anywhere (hs : s.Finite) (ne : s.Nonempty) (z : Wall s) :
    ∃ γ : Path z z, ¬ γ.Homotopic (.refl z) ∧
      ∀ p ∈ s, (γ.map (pull (fewer s p)).continuous).Homotopic (.refl _) := by
  obtain ⟨p₀, hp₀⟩ := ne
  by_cases one : ∀ p ∈ s, p = p₀
  · obtain ⟨γ, h, k⟩ := round_one hs hp₀ z
    exact ⟨γ, h, fun p hp => by obtain rfl := one p hp; exact k⟩
  push Not at one
  obtain ⟨p₁, hp₁, h01⟩ := one
  obtain ⟨e⟩ := TauCeti.nonempty_fundamentalGroup_compl_mulEquiv_freeGroup hs z
  have : IsFreeGroup (FundamentalGroup (Wall s) z) := IsFreeGroup.ofMulEquiv e.symm
  have ab : ¬ IsMulCommutative (FundamentalGroup (Wall s) z) := by
    intro h
    have : IsMulCommutative (FreeGroup s) := ⟨⟨fun a b => by
      apply e.symm.injective
      rw [map_mul, map_mul, h.1.1]⟩⟩
    have := FreeGroup.isMulCommutative_iff_subsingleton.mp this
    exact h01 (congrArg Subtype.val (Subsingleton.elim (⟨p₁, hp₁⟩ : s) ⟨p₀, hp₀⟩))
  let K (p : ℂ) : Subgroup (FundamentalGroup (Wall s) z) :=
    (FundamentalGroup.map (pull (fewer s p)) z).ker
  have mem (p : ℂ) (γ : Path z z) : FundamentalGroup.fromPath (.mk γ) ∈ K p ↔
      (γ.map (pull (fewer s p)).continuous).Homotopic (.refl _) := by
    rw [← Path.Homotopic.Quotient.eq]
    constructor
    · intro h
      exact congrArg FundamentalGroup.toPath (MonoidHom.mem_ker.mp h)
    · intro h
      exact MonoidHom.mem_ker.mpr (congrArg FundamentalGroup.fromPath h)
  have one (γ : Path z z) : FundamentalGroup.fromPath (.mk γ) = 1 ↔ γ.Homotopic (.refl z) := by
    rw [← Path.Homotopic.Quotient.eq]
    constructor
    · intro h
      exact congrArg FundamentalGroup.toPath h
    · intro h
      exact congrArg FundamentalGroup.fromPath h
  obtain ⟨g, g1, hg⟩ := common (IsFreeGroup.isCSA) ab K hs.toFinset fun p hp => by
    obtain ⟨γ, h, k⟩ := round_one hs (hs.mem_toFinset.mp hp) z
    exact ⟨_, (mem p γ).mpr k, (one γ).not.mpr h⟩
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have eq : FundamentalGroup.fromPath (.mk γ) = g := congrArg FundamentalGroup.fromPath hγ
  exact ⟨γ, (one γ).not.mp (eq ▸ g1), fun p hp =>
    (mem p γ).mp (eq ▸ hg p (hs.mem_toFinset.mpr hp))⟩

end Arche.Developments.Treatises.Loops5
