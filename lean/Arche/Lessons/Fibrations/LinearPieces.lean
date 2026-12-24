import Arche.Lessons.Fibrations.GeneralPoint

/-! Step 1 of top.fibrations.pi-n.proof: each map of a cube to the sphere is homotopic to a family
of finitely many linear pieces, followed by the projection from `e`. -/

namespace Arche.Lessons.Fibrations.LinearPieces
open Set Topology Shared Boundary Normalise AffineApproximation Pieces GeneralPoint Sequence
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- A vector field of a direction `v` and a height `z`: where `z ≥ 0` it has the direction of `e`. -/
def bend (v : V n) (z : ℝ) : V n × ℝ := (max (-z) 0 • v, ‖v‖ + z)

lemma bend_ne {v : V n} {z : ℝ} (h : v = 0 → z ≠ 0) : bend v z ≠ 0 := by
  intro h0
  have h1 : max (-z) 0 • v = 0 := congrArg Prod.fst h0
  have h2 : ‖v‖ + z = 0 := congrArg Prod.snd h0
  have hv : v = 0 := by
    rcases smul_eq_zero.1 h1 with h1 | h1
    · have := max_eq_right_iff.1 h1
      exact norm_le_zero_iff.1 (by linarith)
    · exact h1
  exact h hv (by simpa [hv] using h2)

lemma bend_up (v : V n) {z : ℝ} (hz : 0 < z) : (bend v z).1 = 0 ∧ 0 < (bend v z).2 := by
  constructor
  · change max (-z) 0 • v = 0
    rw [max_eq_right (by linarith), zero_smul]
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) hz

lemma bend_continuous {Y : Type*} [TopologicalSpace Y] {v : Y → V n} {z : Y → ℝ}
    (hv : Continuous v) (hz : Continuous z) : Continuous fun y => bend (v y) (z y) := by
  unfold bend
  fun_prop

lemma real_injective : Function.Injective (real : (Fin n → I) → _) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

variable {e : Std n} (J : Frame e)

/-- A map of a cube given by vectors. -/
def ofVec (H : (Fin n → I) → V n × ℝ) (cH : Continuous H) (h : ∀ x, H x ≠ 0)
    (bd : ∀ x ∈ Cube.boundary (Fin n), (H x).1 = 0 ∧ 0 < (H x).2) : Ω^ (Fin n) (Std n) e :=
  ⟨⟨fun x => dir J (H x), nor_continuous e (J.1.continuous.comp cH)
    fun x hx => h x ((map_eq_zero_iff _ J.1.injective).1 hx)⟩, fun x hx => by
      obtain ⟨h1, h2⟩ := bd x hx
      have h3 : H x = (0, (H x).2) := Prod.ext h1 rfl
      exact (congrArg (dir J) h3).trans (dir_up J h2)⟩

/-- The vectors `(v, z)` can be replaced by `bend v z`. -/
lemma straight {v : (Fin n → I) → V n} {z : (Fin n → I) → ℝ} (cv : Continuous v)
    (cz : Continuous z) (h0 : ∀ x, v x = 0 → z x ≠ 0)
    (hb : ∀ x ∈ Cube.boundary (Fin n), v x = 0 ∧ 0 < z x) (h : ∀ x, bend (v x) (z x) ≠ 0)
    (bd : ∀ x ∈ Cube.boundary (Fin n), (bend (v x) (z x)).1 = 0 ∧ 0 < (bend (v x) (z x)).2)
    (f : Ω^ (Fin n) (Std n) e) (hf : ∀ x, f x = dir J (v x, z x)) :
    cl f = cl (ofVec J _ (bend_continuous cv cz) h bd) := by
  refine through J (fun y => (1 - (y.1 : ℝ)) • (v y.2, z y.2) + (y.1 : ℝ) • bend (v y.2) (z y.2))
    ?_ ?_ ?_ ?_ ?_
  · exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      ((cv.prodMk cz).comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).smul
        ((bend_continuous cv cz).comp continuous_snd))
  · rintro ⟨t, x⟩ h1
    have e1 : (1 - (t : ℝ)) • v x + (t : ℝ) • max (-z x) 0 • v x = 0 := congrArg Prod.fst h1
    have e2 : (1 - (t : ℝ)) * z x + (t : ℝ) * (‖v x‖ + z x) = 0 := congrArg Prod.snd h1
    rw [smul_smul, ← add_smul] at e1
    have t0 := t.2.1
    have t1 := t.2.2
    have h3 := mul_nonneg t0 (le_max_right (-z x) 0)
    rcases smul_eq_zero.1 e1 with h2 | h2
    · have h4 : (t : ℝ) = 1 := by linarith
      change (1 - (t : ℝ)) • (v x, z x) + (t : ℝ) • bend (v x) (z x) = 0 at h1
      rw [h4, sub_self, zero_smul, one_smul, zero_add] at h1
      exact h x h1
    · rw [h2, norm_zero] at e2
      exact h0 x h2 (by linarith)
  · intro t x hx
    obtain ⟨h1, h2⟩ := hb x hx
    constructor
    · change (1 - (t : ℝ)) • v x + (t : ℝ) • max (-z x) 0 • v x = 0
      simp [h1]
    · change 0 < (1 - (t : ℝ)) * z x + (t : ℝ) * (‖v x‖ + z x)
      rw [h1, norm_zero]
      linarith
  · intro x
    rw [hf]
    simp
  · intro x
    change dir J _ = dir J _
    simp

/-- The vectors `G(x)` can be replaced by `bend`, in the coordinates that belong to `q`. -/
lemma bent {G : (Fin n → I) → V n × ℝ} (cG : Continuous G) (G0 : ∀ x, G x ≠ 0)
    (Gb : ∀ x ∈ Cube.boundary (Fin n), G x = (0, 1)) (q : V n)
    (h : ∀ x, bend (part q (G x)) (G x).2 ≠ 0)
    (bd : ∀ x ∈ Cube.boundary (Fin n), (bend (part q (G x)) (G x).2).1 = 0 ∧
      0 < (bend (part q (G x)) (G x).2).2) (cb : Continuous fun x => bend (part q (G x)) (G x).2)
    (f : Ω^ (Fin n) (Std n) e) (hf : ∀ x, f x = dir J (G x)) :
    cl f = cl (ofVec J _ cb h bd) := by
  have c1 : Continuous fun x => (G x).1 := cG.fst
  have c2 : Continuous fun x => (G x).2 := cG.snd
  have ne (x) (h1 : (G x).1 = 0) (h2 : (G x).2 = 0) : False := G0 x (Prod.ext h1 h2)
  have pos (x) (hx : x ∈ Cube.boundary (Fin n)) : 0 < (G x).2 := by
    rw [Gb x hx]
    exact one_pos
  refine (straight J c1 c2 ne (fun x hx => ⟨by rw [Gb x hx], pos x hx⟩)
    (fun x => bend_ne (ne x)) (fun x hx => bend_up _ (pos x hx)) f hf).trans
    (through J (fun z => bend ((G z.2).1 + (z.1 : ℝ) • (G z.2).2 • q) (G z.2).2) ?_ ?_ ?_ ?_ ?_)
  · refine bend_continuous ?_ (c2.comp continuous_snd)
    exact (c1.comp continuous_snd).add ((continuous_subtypeVal.comp continuous_fst).smul
      ((c2.comp continuous_snd).smul continuous_const))
  · rintro ⟨t, x⟩
    refine bend_ne fun h1 h2 => ne x ?_ h2
    rw [h2, zero_smul, smul_zero, add_zero] at h1
    exact h1
  · exact fun t x hx => bend_up _ (pos x hx)
  · intro x
    change dir J (bend (G x).1 _) = dir J (bend ((G x).1 + (0 : ℝ) • _) _)
    rw [zero_smul, add_zero]
  · intro x
    change dir J (bend ((G x).1 + (G x).2 • q) _) = dir J (bend ((G x).1 + (1 : ℝ) • _) _)
    rw [one_smul]

/-- The map `bend a z` is homotopic to a family of pieces, if each piece is a multiple of `a` and the
pieces belong to the zeros of `a` with `z < 0`. -/
lemma compare {ι : Type*} {a : (Fin n → I) → V n} {z : (Fin n → I) → ℝ} (ca : Continuous a)
    (cz : Continuous z) (h : ∀ x, bend (a x) (z x) ≠ 0)
    (bd : ∀ x ∈ Cube.boundary (Fin n), (bend (a x) (z x)).1 = 0 ∧ 0 < (bend (a x) (z x)).2)
    {s : Finset ι} {b : ι → (Fin n → I) → V n} (hb : Ok s b) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ i ∈ s, ∀ x, ‖b i x‖ < 1 → b i x = c • a x)
    (h2 : ∀ i ∈ s, ∀ x, b i x = 0 → z x < 0)
    (h3 : ∀ x, a x = 0 → z x < 0 → ∃ i ∈ s, b i x = 0) :
    cl (ofVec J _ (bend_continuous ca cz) h bd) = cl (loop J hb) := by
  refine through J (fun y => (1 - (y.1 : ℝ)) • bend (a y.2) (z y.2) +
    (y.1 : ℝ) • vec s fun i => b i y.2) ?_ ?_ ?_ ?_ ?_
  · exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        ((bend_continuous ca cz).comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).smul
            ((vec_continuous s hb.cont).comp continuous_snd))
  · rintro ⟨t, x⟩ h0
    have t0 := t.2.1
    have t1 := t.2.2
    by_cases act : ∃ i ∈ s, ‖b i x‖ < 1
    · obtain ⟨i, hi, hi1⟩ := act
      have hv := vec_one (hb.alone x) hi hi1
      have hw : 0 < wt (b i x) := by rw [wt_pos hi1]; linarith
      change (1 - (t : ℝ)) • bend (a x) (z x) + (t : ℝ) • vec s (fun i => b i x) = 0 at h0
      rw [hv] at h0
      have e1 : (1 - (t : ℝ)) • max (-z x) 0 • a x + (t : ℝ) • (2 * wt (b i x)) • b i x = 0 :=
        congrArg Prod.fst h0
      have e2 : (1 - (t : ℝ)) * (‖a x‖ + z x) + (t : ℝ) * (1 - 2 * wt (b i x)) = 0 :=
        congrArg Prod.snd h0
      by_cases ha : a x = 0
      · have hb0 : b i x = 0 := by rw [h1 i hi x hi1, ha, smul_zero]
        have hz := h2 i hi x hb0
        rw [ha, wt_pos hi1, hb0, norm_zero] at e2
        rcases t1.eq_or_lt with ht | ht
        · rw [ht] at e2
          norm_num at e2
        · have := mul_pos (sub_pos.2 ht) (neg_pos.2 hz)
          linarith
      · rw [h1 i hi x hi1, smul_smul, smul_smul, smul_smul, ← add_smul] at e1
        rw [← h1 i hi x hi1] at e1
        have e3 := (smul_eq_zero.1 e1).resolve_right ha
        have p1 := mul_nonneg (sub_nonneg.2 t1) (le_max_right (-z x) 0)
        have p2 : 0 ≤ (t : ℝ) * (2 * wt (b i x) * c) := by positivity
        have ht : (t : ℝ) = 0 := by
          have : (t : ℝ) * (2 * wt (b i x) * c) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right (by positivity)
        rw [ht, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact h x h0
    · push Not at act
      change (1 - (t : ℝ)) • bend (a x) (z x) + (t : ℝ) • vec s (fun i => b i x) = 0 at h0
      rw [vec_none act] at h0
      have e1 : (1 - (t : ℝ)) • max (-z x) 0 • a x + (t : ℝ) • (0 : V n) = 0 :=
        congrArg Prod.fst h0
      have e2 : (1 - (t : ℝ)) * (‖a x‖ + z x) + (t : ℝ) * 1 = 0 := congrArg Prod.snd h0
      by_cases hz : z x < 0
      · have ha : a x ≠ 0 := fun ha => by
          obtain ⟨i, hi, h4⟩ := h3 x ha hz
          have := act i hi
          rw [h4, norm_zero] at this
          norm_num at this
        rw [smul_zero, add_zero, max_eq_left (by linarith), smul_smul] at e1
        rcases mul_eq_zero.1 ((smul_eq_zero.1 e1).resolve_right ha) with h5 | h5
        · rw [h5] at e2
          linarith
        · linarith
      · push Not at hz
        have p := mul_nonneg (sub_nonneg.2 t1) (add_nonneg (norm_nonneg (a x)) hz)
        have ht : (t : ℝ) = 0 := by linarith
        rw [ht, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact h x h0
  · intro t x hx
    obtain ⟨h4, h5⟩ := bd x hx
    rw [vec_none (hb.off x hx)]
    constructor
    · change (1 - (t : ℝ)) • (bend (a x) (z x)).1 + (t : ℝ) • (0 : V n) = 0
      rw [h4, smul_zero, smul_zero, add_zero]
    · change 0 < (1 - (t : ℝ)) * (bend (a x) (z x)).2 + (t : ℝ) * 1
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]
        linarith
      · have := mul_nonneg (sub_nonneg.2 t.2.2) h5.le
        linarith
  · intro x
    change dir J _ = dir J _
    simp
  · intro x
    change dir J _ = dir J _
    simp

/-- Step 1. Every map of a cube is homotopic to a family of finitely many pieces, and each piece is
a linear isomorphism, followed by the projection. -/
theorem linearPieces (f : Ω^ (Fin n) (Std n) e) :
    ∃ (s : Finset (Fin n → I)) (B : (Fin n → I) → (Fin n → ℝ) →L[ℝ] V n),
      (∀ p ∈ s, Function.Injective (B p) ∧ p ∉ Cube.boundary (Fin n)) ∧
      ∃ h : Ok s fun p x => B p (real x - real p), cl f = cl (loop J h) := by
  classical
  obtain ⟨𝒯, g, ag, g0, bd, f', hf', hom⟩ := LowSpheres.linearise f
  let G : (Fin n → I) → V n × ℝ := fun x => J.1.symm (g x)
  have cG : Continuous G := J.1.symm.continuous.comp g.continuous
  have G0 (x) : G x ≠ 0 := fun h => g0 x ((map_eq_zero_iff _ J.1.symm.injective).1 h)
  have Gb (x) (hx : x ∈ Cube.boundary (Fin n)) : G x = (0, 1) := by
    exact (congrArg J.1.symm ((bd x hx).trans J.2.symm)).trans (J.1.symm_apply_apply _)
  have aG : AffineOn 𝒯 G := fun i => by
    obtain ⟨b, L, h⟩ := ag i
    refine ⟨J.1.symm b, J.1.symm.toLinearMap ∘ₗ L, fun x hx => ?_⟩
    change J.1.symm (g x) = _
    rw [h x hx, map_add]
    rfl
  obtain ⟨q, hq⟩ := general aG G0
  -- the coordinates that belong to `q`
  let a : (Fin n → I) → V n := fun x => part q (G x)
  have ca : Continuous a := (part q).continuous_of_finiteDimensional.comp cG
  have a0 (x) (h : a x = 0) : (G x).2 ≠ 0 := fun h2 => G0 x (by
    rw [part_zero h, h2, neg_zero, zero_smul])
  choose idx hidx using fun x : Fin n → I => 𝒯.cover x
  have loc (x) : ∃ B : (Fin n → ℝ) →L[ℝ] V n, a x = 0 → Function.Injective B ∧
      𝒯.T (idx x) ∈ 𝓝 (real x) ∧ ∀ y, real y ∈ 𝒯.T (idx x) → a y = B (real y - real x) := by
    by_cases h : a x = 0
    · obtain ⟨h1, B, h2, h3⟩ := hq (idx x) x (hidx x) h
      exact ⟨B.toContinuousLinearMap, fun _ => ⟨h2, h1, h3⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose B hB using loc
  -- the inverse images of the general point
  have fin : {x | a x = 0 ∧ (G x).2 < 0}.Finite := by
    have := 𝒯.finι
    refine Finite.of_injOn (t := univ) (f := idx) (fun _ _ => mem_univ _) ?_ finite_univ
    intro x hx y hy h
    obtain ⟨h1, -, h2⟩ := hB x hx.1
    have := h2 y (h ▸ hidx y)
    rw [hy.1] at this
    exact real_injective (sub_eq_zero.1 (h1 (this.symm.trans (map_zero _).symm))).symm
  let s := fin.toFinset
  have hs {x} : x ∈ s ↔ a x = 0 ∧ (G x).2 < 0 := fin.mem_toFinset
  have sb (p) (hp : p ∈ s) : p ∉ Cube.boundary (Fin n) := fun h => by
    have := (hs.1 hp).2
    rw [Gb p h] at this
    norm_num at this
  have cr : Continuous (real : (Fin n → I) → _) := by unfold real; fun_prop
  have z0 {p x} (hp : p ∈ s) (h : B p (real x - real p) = 0) : x = p :=
    real_injective (sub_eq_zero.1 ((hB p (hs.1 hp).1).1 (h.trans (map_zero _).symm)))
  obtain ⟨c, hc, far⟩ := large s (b := fun p x => B p (real x - real p))
    (fun p => by fun_prop) (fun p => Cube.boundary (Fin n) ∪ (real ⁻¹' interior (𝒯.T (idx p)))ᶜ)
    (fun p => (isClosed_boundary _).union (isOpen_interior.preimage cr).isClosed_compl)
    (fun y i hi j hj h1 h2 => (z0 hi h1).symm.trans (z0 hj h2)) fun p hp y hy h => by
      rw [z0 hp h] at hy
      rcases hy with hy | hy
      · exact sb p hp hy
      · exact hy (mem_interior_iff_mem_nhds.2 (hB p (hs.1 hp).1).2.1)
  obtain ⟨alone, off⟩ := far c le_rfl
  have c0 : 0 < c := by linarith
  have ok : Ok s fun p x => (c • B p) (real x - real p) :=
    ⟨fun p => by fun_prop, alone, fun x hx p hp => off p hp x (.inl hx)⟩
  have scaled {p x} (h : (c • B p) (real x - real p) = 0) : B p (real x - real p) = 0 :=
    (smul_eq_zero.1 h).resolve_left c0.ne'
  refine ⟨s, fun p => c • B p, fun p hp => ⟨fun v w h =>
    (hB p (hs.1 hp).1).1 (smul_right_injective _ c0.ne' h), sb p hp⟩, ok, ?_⟩
  have cz : Continuous fun x => (G x).2 := cG.snd
  have ne (x) : bend (a x) (G x).2 ≠ 0 := bend_ne (a0 x)
  have bb (x) (hx : x ∈ Cube.boundary (Fin n)) := bend_up (a x)
    (show 0 < (G x).2 by rw [Gb x hx]; exact one_pos)
  have h1 : cl f = cl f' := cl_eq.2 hom
  have h2 := bent J cG G0 Gb q ne bb (bend_continuous ca cz) f' fun x => by
    rw [hf']
    exact congrArg (nor e) (J.1.apply_symm_apply (g x)).symm
  refine h1.trans (h2.trans (compare J ca cz ne bb ok c0 (fun p hp x hx => ?_)
    (fun p hp x hx => ?_) fun x h1 h2 => ⟨x, hs.2 ⟨h1, h2⟩, by rw [sub_self, map_zero]⟩))
  · change c • B p (real x - real p) = c • a x
    have : real x ∈ 𝒯.T (idx p) := by
      by_contra h
      exact (off p hp x (.inr fun h' => h (interior_subset h'))).not_gt hx
    rw [(hB p (hs.1 hp).1).2.2 x this]
  · rw [z0 hp (scaled hx)]
    exact (hs.1 hp).2

end
end Arche.Lessons.Fibrations.LinearPieces
