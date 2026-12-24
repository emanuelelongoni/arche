import Arche.Lessons.RiemannSurfaces.PuncturesSurface

/-!
Certificate of `geo.riemann-surfaces.punctures.proof`: a finite covering of a compact Riemann
surface without finitely many points extends in exactly one way to a ramified map.
-/

namespace Arche.Lessons.RiemannSurfaces.Punctures
noncomputable section
open Set Topology Metric FundamentalGroup Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesDisc Arche.Lessons.RiemannSurfaces.PuncturesChart
  Arche.Lessons.RiemannSurfaces.PuncturesSheets Arche.Lessons.RiemannSurfaces.PuncturesGlue
  Arche.Lessons.RiemannSurfaces.PuncturesUnique Arche.Lessons.RiemannSurfaces.PuncturesSurface
open scoped Manifold ContDiff unitInterval
universe u v w

variable {Y : Type u} {E : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace E]
  {S : Set Y} {p : E → ↥Sᶜ}

/-- The permutation of the fibre over the point with the coordinate `b` that the loop
`t ↦ b * exp (2πit)` around `s`, read in the chart `c`, causes. -/
def turnPerm (hp : IsCoveringMap p) {s : Y} {c : OpenPartialHomeomorph Y ℂ} (hc : IsDisc S s c)
    (hs : s ∈ S) (b : DS) : Equiv.Perm (p ⁻¹' {pt hc hs b}) :=
  hp.monodromyPerm _ (fromPath (.mk (small hc hs b)))

/-- The points of `X` over `s` correspond to the cycles of the permutation that the small loop
causes; the ramification index is the length of the cycle, and the cycle lies near the point,
that is, in the same component of the preimage of the disc. -/
def CyclesOver (hp : IsCoveringMap p) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ι : E → X) (f : X → Y) {s : Y} {c : OpenPartialHomeomorph Y ℂ} (hc : IsDisc S s c)
    (hs : s ∈ S) : Prop :=
  ∀ b : DS, ∃ B : Quotient (Equiv.Perm.SameCycle.setoid (turnPerm hp hc hs b)) ≃ ↥(f ⁻¹' {s}),
    ∀ e : p ⁻¹' {pt hc hs b},
      ram f (B ⟦e⟧).1 = {e' | (turnPerm hp hc hs b).SameCycle e e'}.ncard ∧
      ι e.1 ∈ connectedComponentIn (f ⁻¹' c.source) (B ⟦e⟧).1

section Build
set_option linter.unusedSectionVars false
variable [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] {c : Y → OpenPartialHomeomorph Y ℂ}
  {hc : ∀ s ∈ S, IsDisc S s (c s)} (D : Pieces p hc)

/-- Part (c) for the glued surface and the discs used to build it. -/
lemma cycles (hp : IsCoveringMap p) (hS : IsClosed S) [ChartedSpace ℂ D.X]
    (h : ∀ j, ram D.f (new j) = D.n j) {s : Y} (hs : s ∈ S) :
    CyclesOver hp (old : E → D.X) D.f (hc s hs) hs := by
  intro b
  let cl : p ⁻¹' {pt (hc s hs) hs b} → ZerothHomotopy (Above p (c s)) := fun e =>
    ⟦(fib (hc s hs) hs b e).1⟧
  have key e e' : (turnPerm hp (hc s hs) hs b).SameCycle e e' ↔ cl e = cl e' :=
    (same_iff (hc s hs) hp hs b e e').trans
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  let B₀ : Quotient (Equiv.Perm.SameCycle.setoid (turnPerm hp (hc s hs) hs b)) →
      ↥(D.f ⁻¹' {s}) :=
    Quotient.lift (fun e => ⟨new ⟨⟨s, hs⟩, cl e⟩, rfl⟩) fun e e' he => by
      simp only [(key e e').mp he]
  have bij : Function.Bijective B₀ := by
    constructor
    · rintro ⟨e⟩ ⟨e'⟩ h
      refine Quotient.sound ((key e e').mpr ?_)
      have := new_inj (congrArg Subtype.val h)
      simpa using this
    · rintro ⟨x, hx⟩
      have hx' : D.f x = s := hx
      obtain ⟨j, rfl⟩ := (D.f_mem x).mp (hx' ▸ hs)
      obtain ⟨⟨t, ht⟩, C⟩ := j
      obtain rfl : t = s := hx'
      obtain ⟨e, he⟩ := Pieces.exists_fibre D ⟨⟨t, ht⟩, C⟩ b
      exact ⟨⟦e⟧, Subtype.ext (congrArg new (Sigma.ext rfl (heq_of_eq he)))⟩
  refine ⟨Equiv.ofBijective B₀ bij, fun e => ?_⟩
  let j : Missing p c := ⟨⟨s, hs⟩, cl e⟩
  have val0 : (Equiv.ofBijective B₀ bij ⟦e⟧).1 = new j := rfl
  rw [val0]
  constructor
  · rw [h, ← card_pw (D.n j) (D.pos j) b]
    refine ncard_congr (fun u hu => (fib (hc s hs) hs b).symm
      ⟨D.F j u, (congrFun (D.comp j) u).trans hu⟩) ?_ ?_ ?_
    · intro u hu
      refine (key _ _).mpr ?_
      have := (D.image j _).mp ⟨u, rfl⟩
      simp only [cl, Equiv.apply_symm_apply]
      exact this.symm
    · intro u v hu hv huv
      have := (fib (hc s hs) hs b).symm.injective huv
      exact (D.emb j).injective (congrArg Subtype.val this)
    · intro e' he'
      obtain ⟨u, hu⟩ := (D.image j (fib (hc s hs) hs b e').1).mpr ((key _ _).mp he').symm
      refine ⟨u, ?_, ?_⟩
      · refine (congrFun (D.comp j) u).symm.trans ?_
        simp only [Function.comp, hu]
        exact (fib (hc s hs) hs b e').2
      · rw [Equiv.symm_apply_eq]
        exact Subtype.ext hu
  · have pre : IsPreconnected (range (disc D.G j)) := by
      have : PreconnectedSpace Disc := Subtype.preconnectedSpace
        (s := {z : ℂ | ‖z‖ < 1}) (by
          have := (convex_ball (0 : ℂ) 1).isPreconnected
          rwa [ball_zero_eq] at this)
      exact isPreconnected_range (disc_emb (D.G_emb hp hS) j).continuous
    refine pre.subset_connectedComponentIn ⟨⟨0, by simp⟩, disc_zero _ _ rfl⟩ ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact (D.coord_disc j z).1
    · obtain ⟨u, hu⟩ := (D.image j (fib (hc s hs) hs b e).1).mpr rfl
      exact ⟨inc u, (disc_inc j u).trans (congrArg old (congrArg Subtype.val hu))⟩

/-- Step 2: the glued space is a compact Riemann surface with parts (a) and (c). -/
theorem build [CompactSpace Y] (hS : S.Finite) [ConnectedSpace E] (hp : IsCoveringMap p)
    (fin : ∀ y, Finite (p ⁻¹' {y})) (hc : ∀ s ∈ S, IsDisc S s (c s)) :
    ∃ (X : Type (max u v)) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X)
      (_ : IsManifold 𝓘(ℂ) ω X) (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X)
      (ι : E → X) (f : X → Y), Filled p ι f ∧ range ι = f ⁻¹' Sᶜ ∧ (∀ e, ram f (ι e) = 1) ∧
      ∀ s (hs : s ∈ S), CyclesOver hp ι f (hc s hs) hs := by
  obtain ⟨D⟩ := exists_pieces hp fin hc
  have : T2Space E := ⟨fun e e' ne => by
    by_cases h : p e = p e'
    · exact hp.isSeparatedMap e e' h ne
    · obtain ⟨U, V, hU, hV, a, b, d⟩ := t2_separation h
      exact ⟨_, _, hU.preimage hp.continuous, hV.preimage hp.continuous, a, b, d.preimage p⟩⟩
  have cS := hS.isClosed
  obtain ⟨C, M, holo, ch⟩ := exists_structure D.f (by
    rintro (e | j)
    · obtain ⟨ψ, c', h⟩ := D.pow_old hp cS e
      exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, D.pow_new hp cS j⟩) (D.continuous_f hp)
  have t2 : T2Space D.X := D.t2 hp cS
  have cf := D.cofinite hS fin
  have fil : Filled p (old : E → D.X) D.f :=
    ⟨old_emb (D.G_emb hp cS), cf, holo, D.f_old⟩
  have conn : ConnectedSpace D.X := 
    { toPreconnectedSpace := (dense cf).preconnectedSpace fil.emb.continuous
      toNonempty := (inferInstance : Nonempty E).map old }
  refine ⟨D.X, inferInstance, C, M, t2, conn, D.compact hp hS fin, old, D.f, fil, ?_, ?_, ?_⟩
  · ext x
    rw [mem_preimage, mem_compl_iff, D.f_mem]
    rcases x with e | j
    · exact ⟨fun _ ⟨j, h⟩ => old_ne_new e j h, fun _ => ⟨e, rfl⟩⟩
    · exact ⟨fun ⟨e, h⟩ => absurd h (old_ne_new e j), fun h => absurd ⟨j, rfl⟩ h⟩
  · intro e
    obtain ⟨ψ, c', h⟩ := D.pow_old hp cS e
    exact (ch _ _ _ _ h).2
  · exact fun s hs => cycles D hp cS (fun j => (ch _ _ _ _ (D.pow_new hp cS j)).2) hs
end Build

/-- The sum of the lengths of the cycles over `s` is the number of the sheets. -/
lemma sum_cycles {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : E → X} {f : X → Y}
    {hp : IsCoveringMap p} (fin : ∀ y, Finite (p ⁻¹' {y})) {s : Y}
    {c : OpenPartialHomeomorph Y ℂ} {hc : IsDisc S s c} {hs : s ∈ S}
    (h : CyclesOver hp ι f hc hs) (b : DS) :
    (f ⁻¹' {s}).Finite ∧ ∑ᶠ x ∈ f ⁻¹' {s}, ram f x = Nat.card (p ⁻¹' {pt hc hs b}) := by
  classical
  obtain ⟨B, hB⟩ := h b
  have := fin (pt hc hs b)
  have : Finite ↥(f ⁻¹' {s}) := Finite.of_equiv _ B
  refine ⟨this, ?_⟩
  have := Fintype.ofFinite ↥(f ⁻¹' {s})
  have := Fintype.ofFinite (p ⁻¹' {pt hc hs b})
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := fun e => B ⟦e⟧) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨⟨e⟩, rfl⟩ := B.surjective x
  refine (hB e).1.trans ?_
  rw [← ncard_coe_finset]
  congr 1
  ext e'
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => congrArg B (Quotient.sound h.symm),
    fun h => (Quotient.exact (B.injective h)).symm⟩

/-- geo.riemann-surfaces.punctures.proof, all parts. Let `Y` be a compact Riemann surface, `S`
finite and `p : E → Y \ S` a connected covering with `d` sheets.

(a) There are a compact Riemann surface `X`, an open embedding `ι` of `E` onto the complement
of a finite set and a holomorphic `f : X → Y` with `f ∘ ι = p`, and `f` has the degree `d`.

(b) For every other such `X', ι', f'` exactly one isomorphism `X → X'` is the identity on `E`,
and it carries `f` to `f'`.

(c) For every chart `c` at `s ∈ S` onto the unit disc without other points of `S`, and each
base point in the punctured disc, the points over `s` correspond to the cycles of the loop, with
the ramification index as the length. -/
theorem punctures [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    (hS : S.Finite) [ConnectedSpace E] (hp : IsCoveringMap p) (d : ℕ)
    (fin : ∀ y, Finite (p ⁻¹' {y})) (card : ∀ y, Nat.card (p ⁻¹' {y}) = d) :
    ∃ (X : Type (max u v)) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X)
      (_ : IsManifold 𝓘(ℂ) ω X) (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X)
      (ι : E → X) (f : X → Y),
      (Filled p ι f ∧ IsDegree f d) ∧
      (∀ (X' : Type w) [TopologicalSpace X'] [ChartedSpace ℂ X'] [IsManifold 𝓘(ℂ) ω X']
        [T2Space X'] [ConnectedSpace X'] [CompactSpace X'] (ι' : E → X') (f' : X' → Y),
        Filled p ι' f' →
          (∃! φ : X ≃ₜ X', Holo φ ∧ Holo φ.symm ∧ ∀ e, φ (ι e) = ι' e) ∧
          ∀ φ : X ≃ₜ X', (∀ e, φ (ι e) = ι' e) → f' ∘ φ = f) ∧
      (∀ s (hs : s ∈ S), (∃ c, IsDisc S s c) ∧
        ∀ c (hc : IsDisc S s c), CyclesOver hp ι f hc hs) := by
  classical
  choose c₀ hc₀ using fun s : Y => exists_disc hS s
  obtain ⟨X, _, _, _, _, _, _, ι, f, fil, rg, one, cyc⟩ :=
    build hS hp fin (c := c₀) (fun s _ => hc₀ s)
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, f, ⟨fil, ?_⟩, ?_, ?_⟩
  · intro y
    refine ⟨fil.fibre fin y, ?_⟩
    by_cases hy : y ∈ S
    · obtain ⟨b⟩ : Nonempty DS := inferInstance
      rw [(sum_cycles fin (cyc y hy) b).2, card]
    · have im : f ⁻¹' {y} = ι '' (p ⁻¹' {⟨y, hy⟩}) := by
        ext x
        constructor
        · intro hx
          have hx' : f x = y := hx
          obtain ⟨e, rfl⟩ : x ∈ range ι := by rw [rg, mem_preimage, hx']; exact hy
          exact ⟨e, Subtype.ext ((fil.agrees e).symm.trans hx'), rfl⟩
        · rintro ⟨e, he, rfl⟩
          exact (fil.agrees e).trans (congrArg Subtype.val he)
      rw [finsum_mem_congr rfl (g := fun _ => 1) (by
        rw [im]; rintro _ ⟨e, -, rfl⟩; exact one e),
        finsum_mem_eq_finite_toFinset_sum _ (fil.fibre fin y), Finset.sum_const, smul_eq_mul, mul_one,
        ← ncard_eq_toFinset_card _ (fil.fibre fin y), im, ncard_image_of_injective _ fil.emb.injective, ← Nat.card_coe_set_eq, card]
  · intro X' _ _ _ _ _ _ ι' f' fil'
    exact unique fin fil fil'
  · refine fun s hs => ⟨⟨_, hc₀ s⟩, fun c hc => ?_⟩
    have hc' : ∀ t ∈ S, IsDisc S t (Function.update c₀ s c t) := by
      intro t _
      by_cases h : t = s
      · subst h; simpa using hc
      · simpa [h] using hc₀ t
    obtain ⟨X', _, _, _, _, _, _, ι', f', fil', -, -, cyc'⟩ := build hS hp fin hc'
    have cy := cyc' s hs
    obtain ⟨⟨φ, ⟨h1, h2, h3⟩, -⟩, h4⟩ := unique fin fil' fil
    obtain rfl := h4 φ h3
    have cy' : CyclesOver hp ι' (f ∘ φ) hc hs := by
      convert cy; simp
    intro b
    obtain ⟨B, hB⟩ := cy' b
    let Φ : ↥((f ∘ φ) ⁻¹' {s}) ≃ ↥(f ⁻¹' {s}) := φ.toEquiv.subtypeEquiv fun x => Iff.rfl
    refine ⟨B.trans Φ, fun e => ⟨?_, ?_⟩⟩
    · rw [← (hB e).1, ram_comp (fil.holo _) (h1 _), ram_iso φ h1 h2, mul_one]
      rfl
    · have := mem_image_of_mem φ (hB e).2
      rw [h3] at this
      have im := φ.image_connectedComponentIn (s := (f ∘ φ) ⁻¹' c.source) (x := (B ⟦e⟧).1) (by
        have : (f ∘ φ) (B ⟦e⟧).1 = s := (B ⟦e⟧).2
        rw [mem_preimage, this]; exact hc.mem)
      rw [im] at this
      have e1 : φ '' ((f ∘ φ) ⁻¹' c.source) = f ⁻¹' c.source := by
        rw [preimage_comp, image_preimage_eq _ φ.surjective]
      rw [e1] at this
      exact this

end
end Arche.Lessons.RiemannSurfaces.Punctures
