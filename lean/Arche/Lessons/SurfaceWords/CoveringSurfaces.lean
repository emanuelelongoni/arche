import Arche.Lessons.SurfaceWords.CoveringLifts
import Arche.Lessons.SurfaceWords.DoubleCover
import Arche.Lessons.SurfaceWords.ModelList
import Arche.Lessons.SurfaceWords.Triangulated
import Arche.Lessons.SurfaceWords.Recognise
import Arche.Lessons.Coverings.Classification
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Coverings.Sheets

/-! top.surfaces.coverings.proof: the theorem. Step 1 is in CoveringLifts.lean, the covering of Step 3 is in
DoubleCover.lean. Here are Step 2 and the use of the classification. The triangulations of the surfaces
`S_h` and `N_k`, which the text does not mention, come from ModelList.lean. -/

open Set Topology
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.Complexes
open Arche.Lessons.SurfaceWords.Plans Arche.Lessons.SurfaceWords.Realisation
open Arche.Lessons.SurfaceWords.NormalForm Arche.Lessons.SurfaceWords.SurfaceList
open Arche.Lessons.SurfaceWords.Classification (Both)
namespace Arche.Lessons.SurfaceWords.CoveringSurfaces
noncomputable section

/-! ### The classification for complexes -/

/-- The characteristic and the orientability of a complex depend only on its space. -/
lemma invariants {V V' : Type*} [DecidableEq V] [Fintype V] [DecidableEq V'] [Fintype V'] {K : Finset (Finset V)}
    {K' : Finset (Finset V')} (s : IsSurface K) (s' : IsSurface K') (e : Real K ≃ₜ Real K') :
    Complexes.chi K = Complexes.chi K' ∧ (Orientable K ↔ Orientable K') := by
  obtain ⟨W, hW, ⟨f⟩, h1, h2⟩ := Triangulated.triangulated s
  obtain ⟨W', hW', ⟨f'⟩, h1', h2'⟩ := Triangulated.triangulated s'
  have := Homology.invariant hW hW' (f.symm.trans (e.trans f'))
  rw [h1, h1', h2, h2']; exact this

/-- The place of a complex in the list of surfaces. -/
lemma place {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)} (s : IsSurface K) :
    (Orientable K → ∀ g : ℕ, Complexes.chi K = 2 - 2 * g → Nonempty (Real K ≃ₜ Surface (S g))) ∧
    (¬ Orientable K → ∀ k : ℕ, Complexes.chi K = 2 - k → Nonempty (Real K ≃ₜ Surface (crosscaps k))) := by
  obtain ⟨W, hW, ⟨f⟩, h1, h2⟩ := Triangulated.triangulated s
  have d := Recognise.determined hW
  constructor
  · intro o g hg
    obtain ⟨g', ⟨e⟩, h⟩ := d.1 (h2.mp o)
    obtain rfl : g' = g := by omega
    exact ⟨f.trans e⟩
  · intro o k hk
    obtain ⟨k', -, ⟨e⟩, h⟩ := d.2 fun b => o (h2.mpr b)
    obtain rfl : k' = k := by omega
    exact ⟨f.trans e⟩

/-- The value of `g` for the surface `S_g`. -/
lemma genus_eq {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)} (s : IsSurface K) {g : ℕ}
    (e : Real K ≃ₜ Surface (S g)) : Complexes.chi K = 2 - 2 * g := by
  obtain ⟨W, hW, ⟨f⟩, h1, -⟩ := Triangulated.triangulated s
  rw [h1, (Homology.invariant hW (isWord_S g) (f.symm.trans e)).1]
  exact (values_S g).1

/-- The surfaces `S_h` with `h ≥ 1` are spaces of complexes. -/
lemma complex_S {h : ℕ} (hh : 1 ≤ h) : ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (K : Finset (Finset V)),
    IsSurface K ∧ Orientable K ∧ Complexes.chi K = 2 - 2 * h ∧ Nonempty (Surface (S h) ≃ₜ Real K) := by
  obtain ⟨V, i, j, K, s, o, c⟩ := ModelList.exists_orientable hh
  obtain ⟨e⟩ := (place s).1 o h c
  exact ⟨V, i, j, K, s, o, c, ⟨e.symm⟩⟩

/-- The surfaces `N_k` with `k ≥ 1` are spaces of complexes. -/
lemma complex_N {k : ℕ} (hk : 1 ≤ k) : ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (K : Finset (Finset V)),
    IsSurface K ∧ ¬ Orientable K ∧ Complexes.chi K = 2 - k ∧ Nonempty (Surface (crosscaps k) ≃ₜ Real K) := by
  obtain ⟨V, i, j, K, s, o, c⟩ := ModelList.exists_nonorientable hk
  obtain ⟨e⟩ := (place s).2 o k c
  exact ⟨V, i, j, K, s, o, c, ⟨e.symm⟩⟩

/-! ### Step 1 -/

/-- `p` is a covering with `d` sheets. -/
def Covers {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) (d : ℕ) : Prop :=
  IsCoveringMap p ∧ ∀ x, Nat.card (p ⁻¹' {x}) = d

lemma Covers.comp {E E' X X' : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E'] [TopologicalSpace X']
    {p : E → X} {d : ℕ} (h : Covers p d) (e : E' ≃ₜ E) (f : X ≃ₜ X') : Covers (f ∘ p ∘ e) d := by
  refine ⟨(h.1.comp_homeomorph e).homeomorph_comp f, fun x => ?_⟩
  rw [← h.2 (f.symm x)]
  refine Nat.card_congr ⟨fun z => ⟨e z, ?_⟩, fun z => ⟨e.symm z, ?_⟩, fun z => by simp, fun z => by simp⟩
  · have : f (p (e z)) = x := z.2
    exact f.injective (this.trans (f.apply_symm_apply x).symm)
  · have : p z = f.symm x := z.2
    change f (p (e (e.symm z))) = x
    rw [e.apply_symm_apply, this, f.apply_symm_apply]

universe u w
/-- Part (a). -/
theorem part_a {V : Type u} [DecidableEq V] [Fintype V] {K : Finset (Finset V)} (s : IsSurface K) {X : Type*}
    [TopologicalSpace X] (e : X ≃ₜ Real K) {E : Type w} [TopologicalSpace E] [ConnectedSpace E] {p : E → X} {d : ℕ}
    (hd : 0 < d) (hp : Covers p d) :
    ∃ (V' : Type (max u w)) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')), IsSurface L ∧
      Nonempty (E ≃ₜ Real L) ∧ Complexes.chi L = d * Complexes.chi K ∧ (Orientable K → Orientable L) := by
  have h := hp.comp (Homeomorph.refl E) e
  exact CoveringLifts.triangulated_covering s h.1 hd h.2

/-! ### Step 2 -/

instance (W : Word ℕ) : LocallyPathConnectedSpace (Surface W) := by
  have : LocallyPathConnectedSpace Disc := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  infer_instance

/-- A point has a neighbourhood in which all loops are trivial. -/
lemma semi {W : Word ℕ} (hW : IsWord W) : Coverings.Classification.Semi (Surface W) := by
  intro x
  obtain ⟨U, oU, hx, ⟨e⟩⟩ := (SurfacePoints.closed_surface hW).2.2.2 x
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace U := e.toHomotopyEquiv.contractibleSpace
  refine ⟨U, oU.mem_nhds hx, fun {y} γ hγ => ?_⟩
  have hy : y ∈ U := hγ ⟨0, γ.source⟩
  let γ' : Path (⟨y, hy⟩ : U) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (SimplyConnectedSpace.paths_homotopic γ' (.refl _)).map ⟨Subtype.val, continuous_subtypeVal⟩

/-- For `h ≥ 1` the group of `S_h` has a surjective homomorphism to `ℤ/d`. -/
lemma onto_cyclic {h : ℕ} (hh : 1 ≤ h) (d : ℕ) (x : Surface (S h)) :
    ∃ φ : FundamentalGroup (Surface (S h)) x →* Multiplicative (ZMod d), Function.Surjective φ := by
  obtain ⟨m, hm, ⟨e⟩⟩ := (Homology.homology (isWord_S h) x).1 (values_S h).2
  rw [(values_S h).1] at hm
  have hm : 0 < m := by omega
  let c : Multiplicative (Fin m → ℤ) →* Multiplicative (ZMod d) :=
    AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod d)).comp (Pi.evalAddMonoidHom _ ⟨0, hm⟩))
  have h1 : Function.Surjective (e.toMonoidHom.comp Group.Abelianization.of) :=
    e.surjective.comp (QuotientGroup.mk'_surjective _)
  have h2 : Function.Surjective c := fun z => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    exact ⟨Multiplicative.ofAdd fun _ => n, congrArg Multiplicative.ofAdd hn⟩
  exact ⟨c.comp (e.toMonoidHom.comp Group.Abelianization.of), h2.comp h1⟩

/-- For `h ≥ 1` the surface `S_h` has a connected covering with `d` sheets. -/
lemma exists_covering {h : ℕ} (hh : 1 ≤ h) {d : ℕ} (hd : 1 ≤ d) : ∃ (E : Type) (_ : TopologicalSpace E),
    ConnectedSpace E ∧ ∃ p : E → Surface (S h), Covers p d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨x⟩ : Nonempty (Surface (S h)) := inferInstance
  obtain ⟨φ, hφ⟩ := onto_cyclic hh d x
  obtain ⟨E, i, pc, p, hp, e, ind, -⟩ := Coverings.Classification.realize (x := x) φ.ker (semi (isWord_S h))
  refine ⟨E, i, inferInstance, p, hp, fun y => ?_⟩
  obtain ⟨f⟩ := Coverings.Sheets.sheets hp y x
  rw [Nat.card_congr f]
  obtain ⟨e, rfl⟩ := e
  refine (Coverings.FibreAction.cosets hp e).2.trans ?_
  -- the group of the covering is the kernel of `φ`, and its index is `d`
  have k : (FundamentalGroup.map (Coverings.FibreAction.proj hp) e).range = φ.ker := by
    rw [← ind]
    congr 1
    ext g
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [k, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top]
  exact Nat.card_zmod d

/-- Part (b). -/
theorem part_b {h d g : ℕ} (hh : 1 ≤ h) (hd : 1 ≤ d) :
    (∃ p : Surface (S g) → Surface (S h), Covers p d) ↔ (g : ℤ) - 1 = d * (h - 1) := by
  obtain ⟨V, _, _, K, s, o, c, ⟨e⟩⟩ := complex_S hh
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨V', _, _, L, sL, ⟨f⟩, cL, -⟩ := part_a s e hd hp
    have := genus_eq sL f.symm
    rw [cL, c] at this
    linarith
  · intro eq
    obtain ⟨E, _, _, p, hp⟩ := exists_covering hh hd
    obtain ⟨V', _, _, L, sL, ⟨f⟩, cL, oL⟩ := part_a s e hd hp
    obtain ⟨k⟩ := (place sL).1 (oL o) g (by rw [cL, c]; linarith)
    exact ⟨_, hp.comp (k.symm.trans f.symm) (Homeomorph.refl _)⟩

/-! ### Step 3 -/

/-- Part (c). -/
theorem part_c {k : ℕ} (hk : 1 ≤ k) : ∃ p : Surface (S (k - 1)) → Surface (crosscaps k), Covers p 2 := by
  obtain ⟨V, _, _, K, s, o, c, ⟨e⟩⟩ := complex_N hk
  obtain ⟨V', _, _, L, sL, oL, cL, P, hP⟩ := DoubleCover.double s o
  obtain ⟨f⟩ := (place sL).1 oL (k - 1) (by rw [cL, c]; push_cast [Nat.cast_sub hk]; ring)
  exact ⟨_, Covers.comp hP f.symm e.symm⟩

/-- top.surfaces.coverings.proof. (a) If `X` is homeomorphic to `|K|` for a complex `K` as in (b) of
top.surfaces.words, a connected covering `E` of `X` with `d` sheets is homeomorphic to `|L|` for a complex `L` of the
same kind, and for each such `L` one has `χ(L) = d χ(K)`, and `L` is orientable if `K` is. (b) For `h ≥ 1` and
`d ≥ 1` the surface `S_g` is a covering of `S_h` with `d` sheets if and only if `g - 1 = d(h - 1)`. (c) For
`k ≥ 1` the surface `S_{k-1}` is a covering of `N_k` with two sheets. -/
theorem coverings :
    (∀ {V : Type u} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}, IsSurface K →
      ∀ {X : Type*} [TopologicalSpace X], (X ≃ₜ Real K) → ∀ {E : Type w} [TopologicalSpace E] [ConnectedSpace E]
        {p : E → X} {d : ℕ}, 0 < d → Covers p d →
        (∃ (V' : Type (max u w)) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')),
          IsSurface L ∧ Nonempty (E ≃ₜ Real L)) ∧
        ∀ {V' : Type*} [DecidableEq V'] [Fintype V'] {L : Finset (Finset V')}, IsSurface L → (E ≃ₜ Real L) →
          Complexes.chi L = d * Complexes.chi K ∧ (Orientable K → Orientable L)) ∧
    (∀ h ≥ 1, ∀ d ≥ 1, ∀ g : ℕ,
      (∃ p : Surface (S g) → Surface (S h), Covers p d) ↔ (g : ℤ) - 1 = d * (h - 1)) ∧
    ∀ k ≥ 1, ∃ p : Surface (S (k - 1)) → Surface (crosscaps k), Covers p 2 := by
  refine ⟨@fun _ _ _ _ s _ _ e _ _ _ _ _ hd hp => ?_, fun h hh d hd g => part_b hh hd, fun k hk => part_c hk⟩
  obtain ⟨V', _, _, L, sL, ⟨f⟩, c, o⟩ := part_a s e hd hp
  refine ⟨⟨V', _, _, L, sL, ⟨f⟩⟩, @fun _ _ _ _ s' f' => ?_⟩
  have i := invariants s' sL (f'.symm.trans f)
  exact ⟨i.1.trans c, fun k => i.2.mpr (o k)⟩

end
end Arche.Lessons.SurfaceWords.CoveringSurfaces
