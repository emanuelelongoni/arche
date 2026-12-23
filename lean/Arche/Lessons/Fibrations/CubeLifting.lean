import Arche.Lessons.Fibrations.SmallCubes

/-! top.fibrations.bundles.proof, Step 2: work through the small intervals of time, and for each
of them through the faces of the small cubes, one dimension after the other. -/

namespace Arche.Lessons.Fibrations.CubeLifting
open Set Topology Shared SmallCubes
open scoped unitInterval
noncomputable section

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {N : Type*} [Fintype N] {m : ℕ} [NeZero m]

/-- Where the lift is known when the time `j/m` and the faces of dimension less than `d` for the
next interval of time are done. -/
def known (N : Type*) (m j d : ℕ) : Set ((N → I) × I) :=
  box N ∪ {z | m * (z.2 : ℝ) ≤ j} ∪ {z | m * (z.2 : ℝ) ≤ j + 1} ∩ Prod.fst ⁻¹' skeleton N m d

lemma isClosed_known (j d : ℕ) : IsClosed (known N m j d) :=
  ((isClosed_box N).union (isClosed_le (by fun_prop) (by fun_prop))).union
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_skeleton d).preimage continuous_fst))

omit [Fintype N] in
/-- Step 1 for the product of a face `P` and an interval of time: the lift is known on
`P × {j/m} ∪ ∂P × [j/m, (j+1)/m]`. -/
lemma oneFace {p : E → B} (H : C((N → I) × I, B)) {G : (N → I) × I → E} {j d : ℕ} (hj : j < m)
    (cG : ContinuousOn G (known N m j d)) (pG : ∀ z ∈ known N m j d, p (G z) = H z)
    {f : Finset N × (N → Fin m)} (hf : Inner d f)
    {U : Set B} (h : ↥(p ⁻¹' U) ≃ₜ ↥U × F) (hh : ∀ x, ((h x).1 : B) = p x)
    (hU : ∀ z ∈ face f ×ˢ slab m j, H z ∈ U) :
    ∃ L : (N → I) × I → E, ContinuousOn L (face f ×ˢ slab m j) ∧
      (∀ z ∈ face f ×ˢ slab m j, p (L z) = H z) ∧
      ∀ z ∈ face f ×ˢ slab m j, z ∈ known N m j d → L z = G z := by
  have mp := m_pos (m := m)
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  let Φ : (f.1 → I) × I → (N → I) × I := fun w => (inside f w.1, pt m (j + (w.2 : ℝ)))
  let Ψ : (N → I) × I → (f.1 → I) × I := fun z =>
    (outside f z.1, projIcc 0 1 zero_le_one (m * (z.2 : ℝ) - j))
  have cΦ : Continuous Φ := ((inside_continuous f).comp continuous_fst).prodMk
    (pt_continuous.comp (by fun_prop))
  have cΨ : Continuous Ψ := ((outside_continuous f).comp continuous_fst).prodMk
    (continuous_projIcc.comp (by fun_prop))
  have tv (s : I) : (m : ℝ) * (pt m (j + (s : ℝ)) : ℝ) = j + s :=
    pt_val (add_nonneg (Nat.cast_nonneg _) s.2.1) (by linarith [s.2.2])
  have mΦ (w) : Φ w ∈ face f ×ˢ slab m j := by
    refine ⟨inside_mem f w.1, ?_⟩
    change (j : ℝ) ≤ m * (pt m (j + (w.2 : ℝ)) : ℝ) ∧ m * (pt m (j + (w.2 : ℝ)) : ℝ) ≤ j + 1
    rw [tv]
    constructor <;> linarith [w.2.2.1, w.2.2.2]
  have bΦ (w) (hw : w ∈ box f.1) : Φ w ∈ known N m j d := by
    rcases hw with hw | hw
    · refine Or.inl (Or.inr ?_)
      change (m : ℝ) * (pt m (j + (w.2 : ℝ)) : ℝ) ≤ j
      rw [tv, hw]
      simp
    · exact Or.inr ⟨(mΦ w).2.2, inside_border hf hw⟩
  have back (z) (hz : z ∈ face f ×ˢ slab m j) : Φ (Ψ z) = z := by
    refine Prod.ext (inside_outside hz.1) ?_
    change pt m (j + (projIcc (0:ℝ) 1 zero_le_one (m * (z.2 : ℝ) - j) : ℝ)) = z.2
    rw [projIcc_of_mem zero_le_one ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩]
    change projIcc _ _ _ _ = _
    rw [add_sub_cancel, mul_div_cancel_left₀ _ mp.ne', projIcc_val]
  obtain ⟨L, pL, eL⟩ := CubeRetraction.oneCube h hh (H.comp ⟨Φ, cΦ⟩) (fun w => hU _ (mΦ w))
    ⟨(box f.1).domRestrict (G ∘ Φ), (cG.comp cΦ.continuousOn bΦ).domRestrict⟩
    (fun w => pG _ (bΦ w w.2))
  refine ⟨L ∘ Ψ, (L.continuous.comp cΨ).continuousOn, fun z hz => ?_, fun z hz hk => ?_⟩
  · exact (pL (Ψ z)).trans (congrArg H (back z hz))
  · have zero (hs : (m : ℝ) * (z.2 : ℝ) ≤ j) : Ψ z ∈ box f.1 :=
      Or.inl (projIcc_of_le_left zero_le_one (by linarith))
    have side (hs : z.1 ∈ skeleton N m d) : Ψ z ∈ box f.1 := Or.inr (outside_border hf hz.1 hs)
    have hb : Ψ z ∈ box f.1 := by
      rcases hk with ((h0 | hb) | ht) | hs
      · exact zero (by rw [h0]; simp)
      · exact side (Or.inl hb)
      · exact zero ht
      · exact side hs.2
    exact (eL ⟨_, hb⟩).trans (congrArg G (back z hz))

/-- A lift of `H` over the part `known N m j d`, which continues `g`. -/
def Done (p : E → B) (H : C((N → I) × I, B)) (g : C(box N, E)) (m j d : ℕ) : Prop :=
  ∃ G : (N → I) × I → E, ContinuousOn G (known N m j d) ∧
    (∀ z ∈ known N m j d, p (G z) = H z) ∧ ∀ z : box N, G z = g z

/-- All faces of dimension `d` are done at once, since two of them meet in smaller faces. -/
lemma nextDimension {p : E → B} {H : C((N → I) × I, B)} {g : C(box N, E)}
    (small : ∀ (f : Finset N × (N → Fin m)) (j : ℕ), ∃ (U : Set B) (h : ↥(p ⁻¹' U) ≃ₜ ↥U × F),
      (∀ x, ((h x).1 : B) = p x) ∧ ∀ z ∈ face f ×ˢ slab m j, H z ∈ U)
    {j d : ℕ} (hj : j < m) (h : Done p H g m j d) : Done p H g m j (d + 1) := by
  classical
  obtain ⟨G, cG, pG, eG⟩ := h
  have ex (f : {f : Finset N × (N → Fin m) // Inner d f}) :
      ∃ L : (N → I) × I → E, ContinuousOn L (face f.1 ×ˢ slab m j) ∧
        (∀ z ∈ face f.1 ×ˢ slab m j, p (L z) = H z) ∧
        ∀ z ∈ face f.1 ×ˢ slab m j, z ∈ known N m j d → L z = G z := by
    obtain ⟨U, h, hh, hU⟩ := small f.1 j
    exact oneFace H hj cG pG f.2 h hh hU
  choose L cL pL eL using ex
  let G' : (N → I) × I → E := fun z =>
    if h : ∃ f : {f : Finset N × (N → Fin m) // Inner d f},
      z ∈ face f.1 ×ˢ slab m j ∧ z ∉ known N m j d then L (Classical.choose h) z else G z
  have eK : EqOn G' G (known N m j d) := fun z hz =>
    dite_eq_right fun ⟨_, h⟩ => h.2 hz
  have eF (f : {f : Finset N × (N → Fin m) // Inner d f}) :
      EqOn G' (L f) (face f.1 ×ˢ slab m j) := by
    intro z hz
    by_cases hk : z ∈ known N m j d
    · rw [eK hk, eL f z hz hk]
    · have h : ∃ f : {f : Finset N × (N → Fin m) // Inner d f},
        z ∈ face f.1 ×ˢ slab m j ∧ z ∉ known N m j d := ⟨f, hz, hk⟩
      have : Classical.choose h = f := Subtype.ext (face_unique (Classical.choose h).2 f.2
        (Classical.choose_spec h).1.1 hz.1 fun hs => hk (Or.inr ⟨hz.2.2, hs⟩))
      exact (dite_eq_left h).trans (by rw [this])
  have cover : known N m j (d + 1) ⊆ known N m j d ∪
      ⋃ f : {f : Finset N × (N → Fin m) // Inner d f}, face f.1 ×ˢ slab m j := by
    intro z hz
    by_cases hk : z ∈ known N m j d
    · exact Or.inl hk
    · right
      rcases hz with hz | hz
      · exact (hk (Or.inl hz)).elim
      · obtain ⟨f, hf, hx⟩ := exists_face hz.2 fun hs => hk (Or.inr ⟨hz.1, hs⟩)
        refine mem_iUnion.2 ⟨⟨f, hf⟩, hx, ?_, hz.1⟩
        by_contra ht
        exact hk (Or.inl (Or.inr (not_le.1 ht).le))
  refine ⟨G', ?_, fun z hz => ?_, fun z => ?_⟩
  · refine ContinuousOn.mono ?_ cover
    refine (cG.congr eK).union_of_isClosed ?_ (isClosed_known j d)
      (isClosed_iUnion_of_finite fun f => (isClosed_face _).prod (isClosed_slab j))
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun f => (isClosed_face _).prod (isClosed_slab j)) fun f => (cL f).congr (eF f)
  · rcases cover hz with hz | hz
    · rw [eK hz, pG z hz]
    · obtain ⟨f, hf⟩ := mem_iUnion.1 hz
      rw [eF f hf, pL f z hf]
  · rw [eK (Or.inl (Or.inl z.2)), eG]

/-- Step 2. Every locally trivial map lifts cubes of all dimensions, relative to the box. -/
theorem lift {p : E → B} (hp : LocallyTrivial F p) : LiftsCube N p := by
  classical
  intro H g hg
  -- The cubes are so small that each of them is mapped into one chart.
  choose U oU mU h hh using hp.chart
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ((N → I) × I)))
    (c := fun b : B => H ⁻¹' U b) isCompact_univ
    (fun b => (oU b).preimage H.continuous) (fun z _ => mem_iUnion.2 ⟨H z, mU _⟩)
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt δ0
  let m := m' + 1
  have mp := m_pos (m := m)
  have hm : 1 / (m : ℝ) < δ := by simpa [m] using hm'
  have near {c : ℝ} {s t : I} (hs : c ≤ m * (s : ℝ) ∧ m * (s : ℝ) ≤ c + 1)
      (ht : c ≤ m * (t : ℝ) ∧ m * (t : ℝ) ≤ c + 1) : dist s t ≤ 1 / m := by
    have : |(m : ℝ) * ((s : ℝ) - t)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀' mp]
    rwa [abs_mul, abs_of_pos mp] at this
  have small (f : Finset N × (N → Fin m)) (j : ℕ) :
      ∃ (V : Set B) (h : ↥(p ⁻¹' V) ≃ₜ ↥V × F), (∀ x, ((h x).1 : B) = p x) ∧
        ∀ z ∈ face f ×ˢ slab m j, H z ∈ V := by
    have b (z) (hz : z ∈ face f ×ˢ slab m j) (i) :
        ((f.2 i : ℕ) : ℝ) ≤ m * (z.1 i : ℝ) ∧ m * (z.1 i : ℝ) ≤ (f.2 i : ℕ) + 1 := by
      by_cases hi : i ∈ f.1
      · exact hz.1.1 i hi
      · rw [hz.1.2 i hi]
        constructor <;> linarith
    by_cases ne : (face f ×ˢ slab m j).Nonempty
    · obtain ⟨z₀, h₀⟩ := ne
      obtain ⟨c, hc⟩ := hδ z₀ trivial
      refine ⟨U c, h c, hh c, fun z hz => hc (lt_of_le_of_lt (max_le ?_ ?_) hm)⟩
      · exact (dist_pi_le_iff (by positivity)).2 fun i => near (b z hz i) (b z₀ h₀ i)
      · exact near hz.2 h₀.2
    · exact ⟨_, h (H (fun _ => 0, 0)), hh _, fun z hz => (ne ⟨z, hz⟩).elim⟩
  have start : Done p H g m 0 0 := by
    have e0 : ((fun _ => 0, 0) : (N → I) × I) ∈ box N := Or.inl rfl
    let G : (N → I) × I → E := fun z => if h : z ∈ box N then g ⟨z, h⟩ else g ⟨_, e0⟩
    have eG (z : box N) : G z = g z := dite_eq_left z.2
    have sub : known N m 0 0 ⊆ box N := by
      rintro z ((hz | hz) | hz)
      · exact hz
      · left
        apply Subtype.ext
        have : (m : ℝ) * (z.2 : ℝ) ≤ 0 := by simpa using hz
        exact le_antisymm (by by_contra h; exact absurd (mul_pos mp (not_le.1 h)) this.not_gt)
          z.2.2.1
      · rcases hz.2 with h | ⟨S, h, _⟩
        · exact Or.inr h
        · omega
    refine ⟨G, ContinuousOn.mono ?_ sub, fun z hz => ?_, eG⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr fun z => (eG z).symm
    · rw [eG ⟨z, sub hz⟩, hg]
  have run (j : ℕ) (hj : j ≤ m) : Done p H g m j 0 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have all (d : ℕ) : Done p H g m j d := by
        induction d with
        | zero => exact ih (by omega)
        | succ d hd => exact nextDimension small (by omega) hd
      obtain ⟨G, cG, pG, eG⟩ := all (Fintype.card N + 1)
      have sub : known N m (j + 1) 0 ⊆ known N m j (Fintype.card N + 1) := by
        rintro z ((hz | hz) | hz)
        · exact Or.inl (Or.inl hz)
        · refine Or.inr ⟨by simpa using hz, Or.inr ⟨Finset.univ, by simp, fun i hi => ?_⟩⟩
          exact (hi (Finset.mem_univ i)).elim
        · rcases hz.2 with h | ⟨S, h, _⟩
          · exact Or.inl (Or.inl (Or.inr h))
          · omega
      exact ⟨G, cG.mono sub, fun z hz => pG z (sub hz), eG⟩
  obtain ⟨G, cG, pG, eG⟩ := run m le_rfl
  have all (z) : z ∈ known N m m 0 :=
    Or.inl (Or.inr (mul_le_of_le_one_right mp.le z.2.2.2))
  exact ⟨⟨G, continuousOn_univ.1 (cG.mono fun z _ => all z)⟩, fun z => pG z (all z), eG⟩

/-- A line over a point is locally trivial. -/
lemma line : LocallyTrivial ℝ (fun _ : ℝ => ()) where
  continuous := continuous_const
  chart b := ⟨univ, isOpen_univ, trivial,
    { toFun := fun x => (⟨(), trivial⟩, x)
      invFun := fun y => ⟨y.2, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

/-- top.fibrations.bundles.proof. For a locally trivial `p` with any fibre and any `n ≥ 0`, a
lift of `H : I^n × I → B` that is given on `J = I^n × {0} ∪ ∂I^n × I` can be extended to the
cube. For every `n` there are a locally trivial map and two different extensions of one lift. -/
theorem bundles.{u, v, w} :
    (∀ (E : Type u) (B : Type v) (F : Type w) [TopologicalSpace E] [TopologicalSpace B]
      [TopologicalSpace F] (p : E → B), LocallyTrivial F p → ∀ (n : ℕ)
      (H : C((Fin n → I) × I, B)) (g : C(box (Fin n), E)), (∀ z, p (g z) = H z) →
        ∃ G : C((Fin n → I) × I, E), (∀ z, p (G z) = H z) ∧ ∀ z : box (Fin n), G z = g z) ∧
    ∀ n : ℕ, ∃ p : ℝ → Unit, LocallyTrivial ℝ p ∧ ∃ G₀ G₁ : C((Fin n → I) × I, ℝ),
      (∀ z, p (G₀ z) = p (G₁ z)) ∧ (∀ z ∈ box (Fin n), G₀ z = G₁ z) ∧ G₀ ≠ G₁ := by
  refine ⟨fun E B F _ _ _ p hp n => lift hp, fun n => ⟨_, line, 0,
    ⟨fun z => z.2 * ∏ i, ((z.1 i : ℝ) * (1 - z.1 i)), by fun_prop⟩, fun _ => rfl, ?_, ?_⟩⟩
  · rintro z (h | ⟨i, h⟩)
    · simp [h]
    · refine (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)).symm
      rcases h with h | h <;> simp [h]
  · intro h
    have := DFunLike.congr_fun h (fun _ => ⟨1 / 2, by norm_num⟩, 1)
    simp only [zero_apply, ContinuousMap.coe_mk, Icc.coe_one, one_mul] at this
    exact (Finset.prod_ne_zero_iff.2 fun i _ => by norm_num) this.symm

end
end Arche.Lessons.Fibrations.CubeLifting
