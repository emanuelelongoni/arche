import Arche.Lessons.Coverings.Classification
import Arche.Developments.Treatises.Loops4

/-!
Certificates for the treatise "Loops and coverings", sixth part: storeys as spaces. The permutations
of the storeys in `Loops.lean` come from true coverings of the wall with two nails, and every covering
gives such permutations.
-/

namespace Arche.Developments.Treatises.Loops6

open Complex Topology Set Loops Loops2 Loops4 Equiv
open Arche.Lessons.Coverings

/-- `p` is a covering of the wall with two nails whose storeys over the ring are named by `S`, and in
which one comes out as the permutations `σ` say: whoever follows the cord of any word `w` on the
covering, from the storey `x`, ends on the storey `walk σ w x`. -/
def Builds {E : Type*} [TopologicalSpace E] (p : E → Both) {S : Type*} (σ : Fin 2 → Perm S) : Prop :=
  IsCoveringMap p ∧ ∃ storey : S ≃ {e : E // p e = ring},
    ∀ (w : Word (Fin 2)) (x : S) (Γ : C(unitInterval, E)),
      (∀ t, p (Γ t) = cord w t) → Γ 0 = storey x → Γ 1 = storey (walk σ w x)

/-- One can walk from every storey to every other. -/
def Joined {S : Type*} (σ : Fin 2 → Perm S) : Prop := ∀ x y, ∃ w, walk σ w x = y

instance : LocallyPathConnectedSpace Both := by
  have : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  exact this.locallyPathConnectedSpace

theorem connected_wall : IsPathConnected (({0, 1} : Set ℂ)ᶜ) :=
  (Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

instance : PathConnectedSpace Both := isPathConnected_iff_pathConnectedSpace.mp connected_wall

/-- Small loops on the wall can be pulled together. -/
theorem small : Classification.Semi Both := by
  intro y
  have o : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.mp o y y.2
  have sc : IsSimplyConnected (Metric.ball (y : ℂ) r) := by
    have := ((convex_ball (y : ℂ) r).starConvex (Metric.mem_ball_self hr)).contractibleSpace
      ⟨_, Metric.mem_ball_self hr⟩
    exact (inferInstance : SimplyConnectedSpace (Metric.ball (y : ℂ) r))
  refine ⟨Subtype.val ⁻¹' Metric.ball (y : ℂ) r,
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr), ?_⟩
  intro z γ h
  have m (t) : (γ t : ℂ) ∈ Metric.ball (y : ℂ) r := h (mem_range_self t)
  exact unique sc (fun _ k => hd k) γ (.refl z) m fun _ => by simpa using m 0

/-- A path on a covering, above the path `γ` on the wall. -/
theorem lift_end {E : Type*} [TopologicalSpace E] {p : E → Both} (hp : IsCoveringMap p)
    {γ : Path ring ring} (e : p ⁻¹' {ring}) (Γ : C(unitInterval, E)) (h : ∀ t, p (Γ t) = γ t)
    (h0 : Γ 0 = e) : Γ 1 = hp.monodromyPerm ring (FundamentalGroup.fromPath (.mk γ)) e :=
  (hp.monodromy_eq_apply_one (funext h) h0).symm

theorem class_trans (γ δ : Path ring ring) :
    FundamentalGroup.fromPath (.mk (γ.trans δ)) =
      FundamentalGroup.fromPath (.mk δ) * FundamentalGroup.fromPath (.mk γ) := rfl

theorem class_symm (γ : Path ring ring) : FundamentalGroup.fromPath (.mk γ.symm) =
    (FundamentalGroup.fromPath (.mk γ))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← class_trans]
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr ⟨(Path.Homotopy.reflTransSymm γ).symm⟩)

/-- A homomorphism from the fundamental group to the permutations of the storeys that is right on the
two letters is right on every word. -/
theorem follows {S : Type*} (ρ : FundamentalGroup Both ring →* Perm S) (σ : Fin 2 → Perm S)
    (h : ∀ i, ρ (FundamentalGroup.fromPath (.mk (Loops2.round i))) = σ i) (w : Word (Fin 2)) (x : S) :
    ρ (FundamentalGroup.fromPath (.mk (cord w))) x = walk σ w x := by
  induction w generalizing x with
  | nil => exact congrArg (· x) ρ.map_one
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l
    · rw [cord, class_trans, map_mul, Perm.mul_apply, ih, class_symm, map_inv, h]
      rfl
    · rw [cord, class_trans, map_mul, Perm.mul_apply, ih, h]
      rfl

/-- "Any two permutations of `n` storeys, one for each line, build a covering of the wall with its two
nails": here for permutations with which one can walk from every storey to every other, and then the
covering is in one piece. The number of storeys may also be infinite. -/
theorem build {S : Type*} [Nonempty S] (σ : Fin 2 → Perm S) (hσ : Joined σ) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both), PathConnectedSpace E ∧ Builds p σ := by
  let ⟨o⟩ := ‹Nonempty S›
  let c (γ : Path ring ring) : FundamentalGroup Both ring := FundamentalGroup.fromPath (.mk γ)
  let toF : FundamentalGroup Both ring →* FreeGroup (Fin 2) :=
    { toFun := fun g => (Quotient.lift name (fun γ δ h => (name_eq γ δ).mpr h)
        (FundamentalGroup.toPath g))⁻¹
      map_one' := by
        change (name (.refl ring))⁻¹ = 1
        rw [name_refl, inv_one]
      map_mul' := by
        rintro ⟨⟨γ⟩⟩ ⟨⟨δ⟩⟩
        change (name (δ.trans γ))⁻¹ = (name γ)⁻¹ * (name δ)⁻¹
        rw [name_trans, mul_inv_rev] }
  let ρ : FundamentalGroup Both ring →* Perm S := (FreeGroup.lift fun i => (σ i)⁻¹).comp toF
  have ρ_letter (i) : ρ (c (Loops2.round i)) = σ i := by
    change FreeGroup.lift _ (name (Loops2.round i))⁻¹ = _
    rw [name_round, map_inv, FreeGroup.lift_apply_of, inv_inv]
  have ρ_word := follows ρ σ ρ_letter
  let H : Subgroup (FundamentalGroup Both ring) := (MulAction.stabilizer (Perm S) o).comap ρ
  have memH (g) : g ∈ H ↔ ρ g o = o := Iff.rfl
  obtain ⟨E, _, pc, p, hp, e, he, -⟩ := Classification.realize H small
  have fix (g) : hp.monodromyPerm ring g e = e ↔ ρ g o = o := by
    rw [← Classification.fixed, he, memH]
  have same (g k) : hp.monodromyPerm ring g e = hp.monodromyPerm ring k e ↔ ρ g o = ρ k o := by
    have := fix (k⁻¹ * g)
    simpa only [map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq] using this
  choose w hw using hσ o
  let f (x : S) : p ⁻¹' {ring} := hp.monodromyPerm ring (c (cord (w x))) e
  have key (g) : f (ρ g o) = hp.monodromyPerm ring g e := by
    refine (same _ _).mpr ?_
    rw [ρ_word, hw]
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have := (same _ _).mp h
      rwa [ρ_word, ρ_word, hw, hw] at this
    · intro d
      obtain ⟨g, rfl⟩ := Classification.transit hp e d
      exact ⟨_, key g⟩
  refine ⟨E, _, p, pc, hp, .ofBijective f bij, fun v x Γ h h0 => ?_⟩
  rw [lift_end hp (f x) Γ h h0]
  refine congrArg Subtype.val ?_
  change hp.monodromyPerm ring (c (cord v)) (f x) = f (walk σ v x)
  have hx : x = ρ (c (cord (w x))) o := by rw [ρ_word, hw]
  rw [← ρ_word]
  conv_lhs => rw [hx, key, ← Perm.mul_apply, ← map_mul]
  conv_rhs => rw [hx, ← Perm.mul_apply, ← map_mul, key]

/-- "And every covering with `n` storeys arises in this way." Name the points over the ring in any
way by the elements of `S`; then there are two permutations of `S` that say where the path above any
cord ends. There is only one such pair. The covering need not be in one piece. -/
theorem arises {E : Type*} [TopologicalSpace E] {p : E → Both} (hp : IsCoveringMap p) {S : Type*}
    (storey : S ≃ {e : E // p e = ring}) :
    ∃! σ : Fin 2 → Perm S, ∀ (w : Word (Fin 2)) (x : S) (Γ : C(unitInterval, E)),
      (∀ t, p (Γ t) = cord w t) → Γ 0 = storey x → Γ 1 = storey (walk σ w x) := by
  let n : S ≃ p ⁻¹' {ring} := storey
  let ρ : FundamentalGroup Both ring →* Perm S :=
    n.symm.permCongrHom.toMonoidHom.comp (hp.monodromyPerm ring)
  have hρ (g x) : n (ρ g x) = hp.monodromyPerm ring g (n x) := by
    change n (n.symm (hp.monodromyPerm ring g (n.symm.symm x))) = _
    rw [n.apply_symm_apply]
    rfl
  refine ⟨fun i => ρ (FundamentalGroup.fromPath (.mk (Loops2.round i))), ?_, ?_⟩
  · intro w x Γ h h0
    rw [lift_end hp (n x) Γ h h0, ← hρ, follows ρ _ (fun _ => rfl)]
    rfl
  · intro τ hτ
    funext i
    ext x : 1
    have start : cord [(i, true)] 0 = p (n x) := by rw [Path.source]; exact (n x).2.symm
    let Γ := hp.liftPath (cord [(i, true)]).toContinuousMap (n x) start
    have up (t) : p (Γ t) = cord [(i, true)] t := congrFun (hp.liftPath_lifts _ _ start) t
    have h0 : Γ 0 = n x := hp.liftPath_zero ..
    have a := hτ [(i, true)] x Γ up h0
    have b := lift_end hp (n x) Γ up h0
    rw [← hρ, follows ρ _ (fun _ => rfl)] at b
    exact storey.injective (Subtype.ext (a.symm.trans b))

/-- "This is a covering with three points above every point of the wall except the nails [...]. Begin on
storey 1 and follow `a b ā b̄` [...]. It ends on storey 2. A cord that could be pulled free would lift to
a path that comes home to storey 1. *So the picture hangs.* {hang} And no covering with two storeys
could have shown it."

There is a covering of the wall in one piece, with three points over the ring, in which the lines change
the storeys as the text says. On it the path above the cord of `a b ā b̄` that begins on the first storey
ends on the second. On every covering with two storeys over the ring, the paths above this cord close.
(The storeys `1, 2, 3` of the text are `0, 1, 2`.) -/
theorem three_sheets :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both), PathConnectedSpace E ∧ IsCoveringMap p ∧
      ∃ storey : Fin 3 ≃ {e : E // p e = ring},
        (∀ (w : Word (Fin 2)) (x : Fin 3) (Γ : C(unitInterval, E)), (∀ t, p (Γ t) = cord w t) →
          Γ 0 = storey x → Γ 1 = storey (walk threeStoreys w x)) ∧
        ∀ Γ : C(unitInterval, E), (∀ t, p (Γ t) = cord puzzle t) → Γ 0 = storey 0 →
          Γ 1 = storey 1 ∧ Γ 1 ≠ Γ 0) ∧
      ∀ (E : Type) [TopologicalSpace E] (p : E → Both), IsCoveringMap p →
        Nat.card {e : E // p e = ring} = 2 →
          ∀ Γ : C(unitInterval, E), (∀ t, p (Γ t) = cord puzzle t) → Γ 1 = Γ 0 := by
  constructor
  · obtain ⟨E, _, p, pc, hp, storey, h⟩ := build threeStoreys (by
      have : ∀ x y : Fin 3, ∃ w ∈ [[], [(0, true)], [(1, true)], [(0, true), (1, true)],
          [(1, true), (0, true)]], walk threeStoreys w x = y := by decide
      exact fun x y => (this x y).imp fun _ h => h.2)
    refine ⟨E, _, p, pc, hp, storey, h, fun Γ up h0 => ?_⟩
    have h1 := h puzzle 0 Γ up h0
    rw [show walk threeStoreys puzzle 0 = 1 by decide] at h1
    refine ⟨h1, fun e => ?_⟩
    rw [h1, h0] at e
    exact absurd (storey.injective (Subtype.ext e)) (by decide)
  · intro E _ p hp two Γ up
    let storey : Fin 2 ≃ {e : E // p e = ring} :=
      ((Nat.equivFinOfCardPos (by omega)).trans (finCongr two)).symm
    obtain ⟨σ, hσ, -⟩ := arises hp storey
    have start : p (Γ 0) = ring := (up 0).trans (cord puzzle).source
    have h0 : Γ 0 = storey (storey.symm ⟨Γ 0, start⟩) := by rw [storey.apply_symm_apply]
    have := hσ puzzle _ Γ up h0
    rw [hang.2.2.2 σ] at this
    exact this.trans h0.symm

/-- "Every word that does not cancel keeps the picture on the wall. {everyword}", for the covering as a
space: a word of `L` letters, no letter next to its opposite, has a covering of the wall in one piece
with `L + 1` storeys on which the path above its cord leads from storey `0` to storey `L`. -/
theorem everyword_covering (w : Word (Fin 2)) (red : FreeGroup.IsReduced w) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both), PathConnectedSpace E ∧ IsCoveringMap p ∧
      ∃ storey : Fin (w.length + 1) ≃ {e : E // p e = ring},
        ∀ Γ : C(unitInterval, E), (∀ t, p (Γ t) = cord w t) → Γ 0 = storey 0 →
          Γ 1 = storey (Fin.last _) := by
  obtain ⟨σ, all, last⟩ := everyword w red
  have joined : Joined σ := by
    intro x y
    refine ⟨bar (w.take x) ++ w.take y, ?_⟩
    have home : walk σ (bar (w.take x)) x = 0 := by
      have h : walk σ (w.take x ++ bar (w.take x)) 0 = 0 := walk_cancels σ (by
        rw [cancels_iff_mk, bar_eq, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]) _
      rwa [walk_append, all x] at h
    rw [walk_append, home, all y]
  obtain ⟨E, _, p, pc, hp, storey, h⟩ := build σ joined
  exact ⟨E, _, p, pc, hp, storey, fun Γ up h0 => by rw [h w 0 Γ up h0, last]⟩

/-- The loops of the wall that close when they are lifted to the covering `p` from the marked point `e`,
as a set of paths. -/
def Closes {E : Type*} [TopologicalSpace E] (p : E → Both) (e : E) (γ : Path ring ring) : Prop :=
  ∃ Γ : Path e e, ∀ t, p (Γ t) = γ t

theorem closes_iff {E : Type*} [TopologicalSpace E] {p : E → Both} (hp : IsCoveringMap p)
    (e : p ⁻¹' {ring}) (γ : Path ring ring) :
    Closes p e γ ↔ FundamentalGroup.fromPath (.mk γ) ∈ Classification.induced hp e := by
  rw [Classification.fixed]
  constructor
  · rintro ⟨Γ, h⟩
    refine Subtype.ext ?_
    rw [← lift_end hp e Γ.toContinuousMap h Γ.source]
    exact Γ.target
  · intro h
    have start : γ 0 = p e := γ.source.trans e.2.symm
    have up (t) := congrFun (hp.liftPath_lifts γ.toContinuousMap e start) t
    have a := lift_end hp e (hp.liftPath γ.toContinuousMap e start) up (hp.liftPath_zero ..)
    rw [h] at a
    exact ⟨⟨hp.liftPath γ.toContinuousMap e start, hp.liftPath_zero .., a⟩, up⟩

/-- "The loops that close when they are lifted from there form a subgroup `H` of the free group [...].
Conversely every subgroup of `F` comes from a covering, unique up to renaming [...]. **Connected
coverings with a marked point, and subgroups, are the same thing seen twice.**"

For every subgroup `H` of the free group there is a covering of the wall in one piece with a marked
point `e` over the ring, on which exactly the loops with their word in `H` close. If two coverings in
one piece with marked points have the same closing loops, there is exactly one homeomorphism between
them that respects the wall below and the marked points; and conversely. -/
theorem seen_twice :
    (∀ H : Subgroup (FreeGroup (Fin 2)), ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both) (e : E),
      PathConnectedSpace E ∧ IsCoveringMap p ∧ p e = ring ∧
        ∀ w : Word (Fin 2), Closes p e (cord w) ↔ FreeGroup.mk w ∈ H) ∧
      ∀ (E D : Type) [TopologicalSpace E] [TopologicalSpace D] [PathConnectedSpace E]
        [PathConnectedSpace D] (p : E → Both) (r : D → Both) (e : E) (d : D), IsCoveringMap p →
        IsCoveringMap r → p e = ring → r d = ring →
          ((∀ γ, Closes p e γ ↔ Closes r d γ) ↔ ∃! F : E ≃ₜ D, r ∘ F = p ∧ F e = d) := by
  constructor
  · intro H
    let toF : FundamentalGroup Both ring →* FreeGroup (Fin 2) :=
      { toFun := fun g => (Quotient.lift name (fun γ δ h => (name_eq γ δ).mpr h)
          (FundamentalGroup.toPath g))⁻¹
        map_one' := by
          change (name (.refl ring))⁻¹ = 1
          rw [name_refl, inv_one]
        map_mul' := by
          rintro ⟨⟨γ⟩⟩ ⟨⟨δ⟩⟩
          change (name (δ.trans γ))⁻¹ = (name γ)⁻¹ * (name δ)⁻¹
          rw [name_trans, mul_inv_rev] }
    obtain ⟨E, _, pc, p, hp, e, he, -⟩ := Classification.realize (H.comap toF) small
    refine ⟨E, _, p, e.1, pc, hp, e.2, fun w => ?_⟩
    rw [closes_iff hp e, he, Subgroup.mem_comap]
    change (name (cord w))⁻¹ ∈ H ↔ _
    rw [name_cord, inv_mem_iff]
  · intro E D _ _ _ _ p r e d hp hr he hd
    constructor
    · intro same
      have lE := Classification.localSpace hp
      have lD := Classification.localSpace hr
      have le {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a : A → Both} {b : B → Both}
          (ha : IsCoveringMap a) (hb : IsCoveringMap b) {x : A} {y : B} (hx : a x = ring)
          (hy : b y = ring) (h : ∀ γ, Closes a x γ → Closes b y γ) :
          (FundamentalGroup.map (⟨a, ha.continuous⟩ : C(A, Both)) x).range ≤
            (FundamentalGroup.mapOfEq (⟨b, hb.continuous⟩ : C(B, Both)) (hy.trans hx.symm)).range := by
        rintro _ ⟨⟨⟨Γ⟩⟩, rfl⟩
        obtain ⟨Δ, hΔ⟩ := h ((Γ.map ha.continuous).cast hx.symm hx.symm) ⟨Γ, fun _ => rfl⟩
        refine ⟨FundamentalGroup.fromPath (.mk Δ), ?_⟩
        rw [FundamentalGroup.mapOfEq_apply]
        refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
        ext1; funext t
        exact hΔ t
      obtain ⟨F, ⟨F0, hF⟩, uF⟩ := hr.existsUnique_continuousMap_lifts_of_range_le
        (f := ⟨p, hp.continuous⟩) (hd.trans he.symm) (le hp hr he hd fun γ => (same γ).mp)
      obtain ⟨G, ⟨G0, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
        (f := ⟨r, hr.continuous⟩) (he.trans hd.symm) (le hr hp hd he fun γ => (same γ).mpr)
      have GF : G ∘ F = id := hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
        (by rw [← Function.comp_assoc, hG]; exact hF) e (by simp [F0, G0])
      have FG : F ∘ G = id := hr.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
        (by rw [← Function.comp_assoc, hF]; exact hG) d (by simp [F0, G0])
      refine ⟨⟨⟨F, G, congrFun GF, congrFun FG⟩, F.continuous, G.continuous⟩, ⟨hF, F0⟩, ?_⟩
      rintro K ⟨hK, K0⟩
      ext x
      exact DFunLike.congr_fun (uF ⟨K, K.continuous⟩ ⟨K0, hK⟩) x
    · rintro ⟨F, ⟨hF, F0⟩, -⟩ γ
      constructor
      · rintro ⟨Γ, h⟩
        exact ⟨(Γ.map F.continuous).cast F0.symm F0.symm, fun t => (congrFun hF (Γ t)).trans (h t)⟩
      · rintro ⟨Γ, h⟩
        have F1 : e = F.symm d := (F.symm_apply_eq.mpr F0.symm).symm
        refine ⟨(Γ.map F.symm.continuous).cast F1 F1, fun t => ?_⟩
        rw [← h t, ← hF]
        exact congrArg r (F.apply_symm_apply (Γ t))

end Arche.Developments.Treatises.Loops6
