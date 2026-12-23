import Arche.Lessons.RiemannSurfaces.MonodromyPlace

/-! Step 1 of `geo.riemann-surfaces.monodromy.proof`: the fundamental group of the sphere without
the points `s 0, …, s k`. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyStandard
noncomputable section
open Set Topology Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesDisc Arche.Lessons.RiemannSurfaces.PuncturesSheets
  FundamentalGroup Path.Homotopic.Quotient MonodromyTwo MonodromyFree MonodromyPlane MonodromyLoops
  MonodromyPlace
open scoped unitInterval
set_option linter.unusedSectionVars false

variable {k : ℕ} {s : Fin (k + 1) → Sph}

/-- The class `g` is conjugate to a small loop around `s i`: a path from `b` to a point near `s i`,
once around `s i` on a circle of a chart, and the same path backwards. -/
def Around (s : Fin (k + 1) → Sph) (i : Fin (k + 1)) {b : ↥(range s)ᶜ}
    (g : FundamentalGroup ↥(range s)ᶜ b) : Prop :=
  ∃ (c : _) (hc : IsDisc (range s) (s i) c) (u : DS)
    (α : Path.Homotopic.Quotient b (pt hc (mem_range_self i) u)),
    g = fromPath ((α.trans (mk (small hc (mem_range_self i) u))).trans α.symm)

/-- Generators as in step 1 of the proof: `γ i` runs around `s i`, the product is `1`, and all but
the last are free generators. -/
structure Standard (s : Fin (k + 1) → Sph) (b : ↥(range s)ᶜ)
    (γ : Fin (k + 1) → FundamentalGroup ↥(range s)ᶜ b) : Prop where
  around : ∀ i, Around s i (γ i)
  prod : (List.ofFn γ).prod = 1
  free : Function.Bijective (FreeGroup.lift fun i : Fin k => γ i.castSucc)

/-- An isomorphism of groups keeps the last two properties. -/
lemma transfer {G H : Type*} [Group G] [Group H] (Φ : G →* H) (hΦ : Function.Bijective Φ)
    {g : Fin (k + 1) → G} (h1 : (List.ofFn g).prod = 1)
    (h2 : Function.Bijective (FreeGroup.lift fun i : Fin k => g i.castSucc)) :
    (List.ofFn fun i => Φ (g i)).prod = 1 ∧
      Function.Bijective (FreeGroup.lift fun i : Fin k => Φ (g i.castSucc)) := by
  constructor
  · rw [show (List.ofFn fun i => Φ (g i)) = (List.ofFn g).map Φ by rw [List.map_ofFn]; rfl,
      ← map_list_prod, h1, map_one]
  · have : FreeGroup.lift (fun i : Fin k => Φ (g i.castSucc)) =
        Φ.comp (FreeGroup.lift fun i : Fin k => g i.castSucc) := by ext i; simp
    rw [this]
    exact hΦ.comp h2

/-- Another base point. -/
lemma moveBase {b b' : ↥(range s)ᶜ} (p : Path b b')
    {γ : Fin (k + 1) → FundamentalGroup ↥(range s)ᶜ b} (h : Standard s b γ) :
    ∃ γ', Standard s b' γ' := by
  let Φ := fundamentalGroupMulEquivOfPath p
  have t := transfer Φ.toMonoidHom Φ.bijective h.prod h.free
  refine ⟨fun i => Φ (γ i), fun i => ?_, t.1, t.2⟩
  obtain ⟨c, hc, u, α, e⟩ := h.around i
  refine ⟨c, hc, u, (mk p.symm).trans α, ?_⟩
  rw [e]
  change fromPath ((mk p).symm.trans (Path.Homotopic.Quotient.trans _ (mk p))) = _
  have key {x : ↥(range s)ᶜ} (A : Path.Homotopic.Quotient b x) (L : Path.Homotopic.Quotient x x) :
      (mk p).symm.trans (((A.trans L).trans A.symm).trans (mk p)) =
        (((mk p.symm).trans A).trans L).trans ((mk p.symm).trans A).symm := by
    have : ((mk p.symm).trans A).symm = A.symm.trans (mk p) := by
      obtain ⟨A⟩ := A
      exact congrArg Path.Homotopic.Quotient.mk (by simp)
    rw [this]
    simp only [trans_assoc, mk_symm]
  exact congrArg fromPath (key α _)

/-- Step 1: for each base point there are loops `γ 0, …, γ k` around the points with the product `1`,
and the first `k` generate the fundamental group freely. -/
theorem exists_standard (hs : Function.Injective s) (b : ↥(range s)ᶜ) :
    ∃ γ, Standard s b γ := by
  obtain ⟨Θ, near, far⟩ := place s hs
  let u : Pl k := ⟨Complex.I, fun i h => by simpa using (eq_point h).2⟩
  let v : Pl k := ⟨-Complex.I, fun i h => by simpa using (eq_point h).2⟩
  have hu : u ∈ cut k 1 := fun i _ => by simp [u]
  have hv : v ∈ cut k (-1) := fun i _ => by simp [v]
  choose e he using fun j => cross_exists (strips (k := k)) j hu hv
  let F : C(Pl k, ↥(range s)ᶜ) := ⟨Θ, Θ.continuous⟩
  let g : Fin (k + 1) → FundamentalGroup (Pl k) u :=
    Fin.snoc (α := fun _ => FundamentalGroup (Pl k) u) (turnLoop e)
      (fromPath ((e 0).trans (e (Fin.last k)).symm))
  have g1 (i : Fin k) : g i.castSucc = turnLoop e i := by simp [g]
  have g2 : g (Fin.last k) = fromPath ((e 0).trans (e (Fin.last k)).symm) := by simp [g]
  have p1 : (List.ofFn g).prod = 1 := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, g2]
    simp only [g1]
    rw [prod_loops]
    refine congrArg fromPath ?_
    change ((e _).trans (e _).symm).trans ((e _).trans (e _).symm) = _
    rw [trans_assoc, ← trans_assoc (Path.Homotopic.Quotient.symm _), symm_trans, refl_trans, trans_symm]; rfl
  have p2 : Function.Bijective (FreeGroup.lift fun i : Fin k => g i.castSucc) := by
    simp only [g1]; exact free strips he hu hv
  have t := transfer (FundamentalGroup.map F u) (map_bijective Θ u) p1 p2
  have std : Standard s (F u) fun i => FundamentalGroup.map F u (g i) := by
    refine ⟨fun i => ?_, t.1, t.2⟩
    induction i using Fin.lastCases with
    | cast i =>
      obtain ⟨c, hc, ρ, h0, h1, d, hd⟩ := near i
      obtain ⟨x, δ, A, hδ, hA⟩ := small_circle hu hv he i h0 h1
      obtain ⟨α, hα⟩ := carry F δ A (small hc (mem_range_self _) d) fun t => hd _ _ (hδ t)
      refine ⟨c, hc, d, α, ?_⟩
      rw [hα, hA, g1]; rfl
    | last =>
      obtain ⟨c, hc, ρ, h0, h1, d, hd⟩ := far
      obtain ⟨x, δ, A, hδ, hA⟩ := large_circle hu hv he h0 h1
      obtain ⟨α, hα⟩ := carry F δ A (small hc (mem_range_self _) d) fun t => hd _ _ (hδ t)
      refine ⟨c, hc, d, α, ?_⟩
      rw [hα, hA, g2]; rfl
  have : PathConnectedSpace (Pl k) := by
    have c := (finite_range fun i : Fin k => -(i : ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    have e : {z : ℂ | ∀ i : Fin k, z ≠ -(i : ℂ)} = (range fun i : Fin k => -(i : ℂ))ᶜ := by
      ext z; simp [eq_comm]
    rw [← e] at c
    exact isPathConnected_iff_pathConnectedSpace.mp c
  have : PathConnectedSpace ↥(range s)ᶜ := Θ.surjective.pathConnectedSpace Θ.continuous
  exact moveBase (PathConnectedSpace.somePath _ _) std

end
end Arche.Lessons.RiemannSurfaces.MonodromyStandard
