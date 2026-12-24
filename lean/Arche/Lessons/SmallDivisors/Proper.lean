import Mathlib
import Arche.Lessons.ComplexAnalysis.Rouche
import Arche.Lessons.Conformal.Injective

open Set Metric Filter Topology Function
open Arche.Lessons.ComplexAnalysis.Argument Arche.Lessons.ComplexAnalysis.Rouche
noncomputable section
namespace Arche.Lessons.SmallDivisors.Proper

variable {W : Set ℂ} {Ψ : ℂ → ℂ} {ρ : ℝ} {w : ℂ}

/-- The set of the solutions of `Ψ u = w` is compact. -/
lemma fibreCompact (d : DifferentiableOn ℂ Ψ W) (K : IsCompact {u ∈ W | ‖Ψ u‖ ≤ ‖w‖}) :
    IsCompact {u ∈ W | Ψ u = w} := by
  have c : ContinuousOn Ψ {u ∈ W | ‖Ψ u‖ ≤ ‖w‖} := d.continuousOn.mono fun _ h => h.1
  refine K.of_isClosed_subset ?_ (fun u h => ⟨h.1, by rw [h.2]⟩)
  convert c.preimage_isClosed_of_isClosed K.isClosed (isClosed_singleton (x := w)) using 1
  ext u
  exact ⟨fun h => ⟨⟨h.1, by rw [h.2]⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- Step 1. Each solution has a finite order: the solutions with a disc of solutions around them
form a set that is open and compact. -/
lemma finiteOrder (o : IsOpen W) (d : DifferentiableOn ℂ Ψ W)
    (K : IsCompact {u ∈ W | ‖Ψ u‖ ≤ ‖w‖}) {u : ℂ} (hu : u ∈ W) (e : Ψ u = w) :
    ∀ᶠ z in 𝓝[≠] u, Ψ z - w ≠ 0 := by
  let F := {u ∈ W | Ψ u = w}
  have cF : IsCompact F := fibreCompact d K
  have an : AnalyticOnNhd ℂ (fun u => Ψ u - w) W :=
    (d.sub (differentiableOn_const w)).analyticOnNhd o
  have dich (x) (hx : x ∈ F) : x ∈ interior F ∨ ∀ᶠ z in 𝓝[≠] x, Ψ z - w ≠ 0 := by
    refine (an x hx.1).eventually_eq_zero_or_eventually_ne_zero.imp_left fun h => ?_
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h, o.mem_nhds hx.1] with z hz hW
    exact ⟨hW, sub_eq_zero.mp hz⟩
  have cl : IsClosed (interior F) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra no
    have hF : x ∈ F := cF.isClosed.closure_subset_iff.mpr interior_subset hx
    have iso := eventually_nhdsWithin_iff.mp ((dich x hF).resolve_left no)
    obtain ⟨z, hz, hi⟩ := mem_closure_iff_nhds.mp hx _ iso
    exact hz (fun h => no (h ▸ hi)) (sub_eq_zero.mpr (interior_subset hi).2)
  have empty : interior F = ∅ := by
    refine (isClopen_iff.mp ⟨cl, isOpen_interior⟩).resolve_right fun h => ?_
    exact noncompact_univ ℂ (by
      rw [← h]; exact cF.of_isClosed_subset cl interior_subset)
  exact (dich u ⟨hu, e⟩).resolve_left (by simp [empty])

/-- Step 1. There are finitely many solutions. -/
lemma finiteFibre (o : IsOpen W) (d : DifferentiableOn ℂ Ψ W)
    (K : IsCompact {u ∈ W | ‖Ψ u‖ ≤ ‖w‖}) : (zeros (fun u => Ψ u - w) W).Finite := by
  by_contra h
  obtain ⟨a, ha, hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (fibreCompact d K) (fun _ hz => ⟨hz.1, sub_eq_zero.mp hz.2⟩)
  obtain ⟨z, hz, n⟩ := ((accPt_iff_frequently_nhdsNE.mp hp).and_eventually
    (finiteOrder o d K ha.1 ha.2)).exists
  exact n hz.2

lemma positiveOrder (o : IsOpen W) (d : DifferentiableOn ℂ Ψ W)
    (K : IsCompact {u ∈ W | ‖Ψ u‖ ≤ ‖w‖}) {u : ℂ} (hu : u ∈ W) (e : Ψ u = w) :
    1 ≤ analyticOrderNatAt (fun u => Ψ u - w) u := by
  have an : AnalyticAt ℂ (fun u => Ψ u - w) u :=
    (d.sub (differentiableOn_const w)).analyticOnNhd o u hu
  have nt : analyticOrderAt (fun u => Ψ u - w) u ≠ ⊤ := fun h => by
    obtain ⟨z, a, b⟩ := ((finiteOrder o d K hu e).and
      (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h))).exists
    exact a b
  have nz : analyticOrderAt (fun u => Ψ u - w) u ≠ 0 := fun h =>
    (analyticOrderAt_eq_zero.mp h).elim (fun h => h an) (fun h => h (sub_eq_zero.mpr e))
  rw [← Nat.cast_analyticOrderNatAt nt] at nz
  exact Nat.one_le_iff_ne_zero.mpr fun h => nz (by simp [h])

/-- The number of zeros is the sum of the numbers in disjoint discs that contain all zeros. -/
lemma splitCount {g : ℂ → ℂ} {r : ℝ} (S : Finset ℂ) (fin : (zeros g W).Finite)
    (sub : ∀ u ∈ S, closedBall u r ⊆ W)
    (dis : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (closedBall u r) (closedBall v r))
    (cover : ∀ z ∈ W, g z = 0 → ∃ u ∈ S, z ∈ closedBall u r) :
    count g W = ∑ u ∈ S, count g (closedBall u r) := by
  classical
  have f (u) (hu : u ∈ S) : (zeros g (closedBall u r)).Finite :=
    fin.subset fun z hz => ⟨sub u hu hz.1, hz.2⟩
  let Z := fun u => if h : (zeros g (closedBall u r)).Finite then h.toFinset else ∅
  have memZ (u) (hu : u ∈ S) (z) : z ∈ Z u ↔ z ∈ closedBall u r ∧ g z = 0 := by
    simp only [Z, dite_eq_left (f u hu), Set.Finite.mem_toFinset]; rfl
  have e : fin.toFinset = S.biUnion Z := by
    ext z
    rw [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hz
      obtain ⟨u, hu, h⟩ := cover z hz.1 hz.2
      exact ⟨u, hu, (memZ u hu z).mpr ⟨h, hz.2⟩⟩
    · rintro ⟨u, hu, h⟩
      have := (memZ u hu z).mp h
      exact ⟨sub u hu this.1, this.2⟩
  rw [count, dite_eq_left fin, e, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [count, Z, dite_eq_left (f u hu)]
  · intro u hu v hv ne
    refine Finset.disjoint_left.mpr fun z h k => ?_
    exact Set.disjoint_left.mp (dis u hu v hv ne) ((memZ u hu z).mp h).1 ((memZ v hv z).mp k).1

/-- Step 2. The number of the solutions, counted with their orders, is locally constant. -/
lemma locallyConstant (o : IsOpen W) (d : DifferentiableOn ℂ Ψ W)
    (K : ∀ s < ρ, IsCompact {u ∈ W | ‖Ψ u‖ ≤ s}) (hw : ‖w‖ < ρ) :
    ∀ᶠ v in 𝓝 w, count (fun u => Ψ u - v) W = count (fun u => Ψ u - w) W := by
  obtain ⟨s, hs, hsρ⟩ := exists_between hw
  have fin := finiteFibre o d (K _ hw)
  let S := fin.toFinset
  have memS (u) : u ∈ S ↔ u ∈ W ∧ Ψ u - w = 0 := fin.mem_toFinset
  obtain ⟨r, r0, sub, sep⟩ : ∃ r > 0, (∀ u ∈ S, closedBall u r ⊆ W) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r + r < dist u v := by
    have a : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ S, closedBall u r ⊆ W := by
      rw [Finset.eventually_all]
      intro u hu
      obtain ⟨ε, he, h⟩ := Metric.isOpen_iff.mp o u ((memS u).mp hu).1
      filter_upwards [Ioo_mem_nhdsGT he] with r hr
      exact (closedBall_subset_ball hr.2).trans h
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r + r < dist u v := by
      rw [Finset.eventually_all]
      intro u _
      rw [Finset.eventually_all]
      intro v _
      by_cases h : u = v
      · simp [h]
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr h))] with r hr _
        linarith [hr.2]
    obtain ⟨r, h, k, l⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and (a.and b)).exists
    exact ⟨r, h, k, l⟩
  have cC : IsCompact ({u ∈ W | ‖Ψ u‖ ≤ s} \ ⋃ u ∈ S, ball u r) :=
    (K s hsρ).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  have inW : ({u ∈ W | ‖Ψ u‖ ≤ s} \ ⋃ u ∈ S, ball u r) ⊆ W := fun _ h => h.1.1
  have cd : ContinuousOn (fun u => ‖Ψ u - w‖) ({u ∈ W | ‖Ψ u‖ ≤ s} \ ⋃ u ∈ S, ball u r) :=
    ((d.continuousOn.mono inW).sub continuousOn_const).norm
  obtain ⟨η₀, h0, hη₀⟩ := cC.exists_forall_le' (a := 0) cd (by
      intro u hu
      refine norm_pos_iff.mpr fun h => hu.2 ?_
      exact mem_biUnion ((memS u).mpr ⟨hu.1.1, h⟩) (mem_ball_self r0))
  let η := min η₀ (s - ‖w‖)
  have ηpos : 0 < η := lt_min h0 (sub_pos.mpr hs)
  have far (u) (hu : u ∈ W) (no : ∀ a ∈ S, u ∉ ball a r) : η ≤ ‖Ψ u - w‖ := by
    by_cases h : ‖Ψ u‖ ≤ s
    · exact (min_le_left _ _).trans (hη₀ u ⟨⟨hu, h⟩, by simpa using no⟩)
    · exact (min_le_right _ _).trans (by linarith [norm_sub_norm_le (Ψ u) w])
  have dis : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (closedBall u r) (closedBall v r) :=
    fun u hu v hv ne => closedBall_disjoint_closedBall (sep u hu v hv ne)
  filter_upwards [ball_mem_nhds w ηpos, isOpen_ball.mem_nhds
    (show w ∈ ball (0 : ℂ) ρ by simpa using hw)] with v hv hvρ
  have lt : ‖w - v‖ < η := by rw [← dist_eq_norm, dist_comm]; exact hv
  have fv := finiteFibre (w := v) o d (K _ (by simpa using hvρ))
  rw [splitCount S fv sub dis, splitCount S fin sub dis]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have an (c : ℂ) : AnalyticOnNhd ℂ (fun u => Ψ u - c) (closedBall a r) :=
      ((d.sub (differentiableOn_const c)).analyticOnNhd o).mono (sub a ha)
    have R := rouche (f := fun u => Ψ u - w) (g := fun _ => w - v) r0.le (an w)
      (fun _ _ => analyticAt_const) (by
        intro z hz
        refine lt.trans_le (far z (sub a ha (sphere_subset_closedBall hz)) fun b hb hz' => ?_)
        by_cases e : a = b
        · subst e; exact (mem_ball.mp hz').ne hz
        · exact Set.disjoint_left.mp (dis a ha b hb e) (sphere_subset_closedBall hz)
            (ball_subset_closedBall hz'))
    rw [R]
    congr 1
    ext z
    ring
  · intro z hz e
    exact ⟨z, (memS z).mpr ⟨hz, e⟩, mem_closedBall_self r0.le⟩
  · intro z hz e
    by_contra! no
    have := far z hz fun a ha h => no a ha (ball_subset_closedBall h)
    rw [sub_eq_zero.mp e, norm_sub_rev] at this
    exact lt.not_ge this

/-- ana.conformal.proper.proof. The number of the solutions is locally constant on the disc, and
it is `1` for the value `0`. The inverse is written `invFunOn Ψ W`. -/
theorem proper (hρ : 0 < ρ) (o : IsOpen W) (d : DifferentiableOn ℂ Ψ W)
    (m : MapsTo Ψ W (ball 0 ρ)) (K : ∀ s < ρ, IsCompact {u ∈ W | ‖Ψ u‖ ≤ s})
    {a : ℂ} (ha : a ∈ W) (only : ∀ u ∈ W, Ψ u = 0 ↔ u = a) (simple : analyticOrderAt Ψ a = 1) :
    BijOn Ψ W (ball 0 ρ) ∧ DifferentiableOn ℂ (invFunOn Ψ W) (ball 0 ρ) ∧ IsConnected W := by
  classical
  let N := fun w => count (fun u => Ψ u - w) W
  have cont : ContinuousOn N (ball 0 ρ) := fun w hw => by
    have h := locallyConstant (w := w) o d K (by simpa using hw)
    exact (continuousAt_const.congr (h.mono fun _ e => e.symm)).continuousWithinAt
  have zero : N 0 = 1 := by
    have e : zeros (fun u => Ψ u - 0) W = {a} := by
      ext u
      simp only [zeros, sub_zero, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h => (only u h.1).mp h.2, fun h => h ▸ ⟨ha, (only a ha).mpr rfl⟩⟩
    have f : (zeros (fun u => Ψ u - 0) W).Finite := e ▸ finite_singleton a
    simp only [N, count, dite_eq_left f]
    have : f.toFinset = {a} := by ext u; rw [Set.Finite.mem_toFinset, e]; simp
    rw [this, Finset.sum_singleton]
    simp [analyticOrderNatAt, simple]
  have one (w) (hw : w ∈ ball (0 : ℂ) ρ) : N w = 1 :=
    ((convex_ball (0 : ℂ) ρ).isPreconnected.constant cont hw (mem_ball_self hρ)).trans zero
  have K' (w) (hw : w ∈ ball (0 : ℂ) ρ) := K ‖w‖ (by simpa using hw)
  have formula (w) (hw : w ∈ ball (0 : ℂ) ρ) :
      ∑ u ∈ (finiteFibre o d (K' w hw)).toFinset, analyticOrderNatAt (fun u => Ψ u - w) u = 1 := by
    have := one w hw
    simpa only [N, count, dite_eq_left (finiteFibre o d (K' w hw))] using this
  have inj : InjOn Ψ W := by
    intro x hx y hy e
    by_contra ne
    have hw := m hx
    have sub : ({x, y} : Finset ℂ) ⊆ (finiteFibre o d (K' _ hw)).toFinset := by
      intro z hz
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hx, sub_self _⟩
      · rw [Finset.mem_singleton.mp hz]; exact ⟨hy, sub_eq_zero.mpr e.symm⟩
    have two := Finset.sum_le_sum_of_subset (f := fun u => analyticOrderNatAt (fun u => Ψ u - Ψ x) u) sub
    rw [formula _ hw, Finset.sum_pair ne] at two
    have := positiveOrder o d (K' _ hw) hx rfl
    have := positiveOrder o d (K' _ hw) hy e.symm
    omega
  have sur : SurjOn Ψ W (ball 0 ρ) := by
    intro w hw
    obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [formula w hw]; exact one_ne_zero)
    have h := (Set.Finite.mem_toFinset _).mp hu
    exact ⟨u, h.1, sub_eq_zero.mp h.2⟩
  have b : BijOn Ψ W (ball 0 ρ) := ⟨m, inj, sur⟩
  have hol := (Arche.Lessons.Conformal.Injective.injective o d inj).2.2
  rw [b.image_eq] at hol
  refine ⟨b, hol, ?_⟩
  have im : invFunOn Ψ W '' ball 0 ρ = W := by
    rw [← b.image_eq]; exact inj.invFunOn_image Subset.rfl
  rw [← im]
  exact ((convex_ball (0 : ℂ) ρ).isConnected ⟨0, mem_ball_self hρ⟩).image _ hol.continuousOn

end Arche.Lessons.SmallDivisors.Proper
