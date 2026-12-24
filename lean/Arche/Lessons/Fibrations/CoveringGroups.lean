import Arche.Lessons.Fibrations.Sequence
import Arche.Lessons.Coverings.Examples
import Arche.Lessons.Coverings.Sheets

/-! top.fibrations.coverings.proof: coverings change only the first homotopy group. -/

namespace Arche.Lessons.Fibrations.CoveringGroups
open Set Topology Shared Boundary Sequence
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {n : ℕ} {e : E}

/-- Over a connected base a covering is locally trivial, with a discrete fibre, because all
fibres have the same number of points. -/
theorem trivialOverConnected [ConnectedSpace B] (hp : IsCoveringMap p) (b : B) :
    LocallyTrivial ↥(p ⁻¹' {b}) p where
  continuous := hp.continuous
  chart x := by
    obtain ⟨hd, U, hx, ho, _, H, hH⟩ := hp x
    have hb := (hp b).1
    obtain ⟨k⟩ := Coverings.Sheets.sheets hp x b
    exact ⟨U, ho, hx, H.trans ((Homeomorph.refl _).prodCongr k.toHomeomorphOfDiscrete), hH⟩

/-- The image of a cube is path connected. So one may replace the base by the path component of
one of its points, and needs only the sheets over it. -/
theorem lifts (hp : IsCoveringMap p) : LiftsCubes p := by
  refine ⟨hp.continuous, fun n H g hg => ?_⟩
  let o : (Fin n → I) × I := (fun _ => 0, 0)
  let P : Set B := pathComponent (H o)
  have mem (z) : H z ∈ P := by
    exact ⟨{ toFun := fun t => H (fun i => t * z.1 i, t * z.2)
             continuous_toFun := by fun_prop
             source' := by simp [o]
             target' := by simp }⟩
  have : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  let p' : ↥(p ⁻¹' P) → P := P.restrictPreimage p
  have hp' : IsCoveringMap p' := hp.restrictPreimage P
  let g' : C(box (Fin n), ↥(p ⁻¹' P)) :=
    ⟨fun z => ⟨g z, by rw [mem_preimage, hg]; exact mem _⟩, by fun_prop⟩
  obtain ⟨G, pG, eG⟩ := CubeLifting.lift (N := Fin n) (trivialOverConnected hp' ⟨H o, mem o⟩)
    ⟨fun z => ⟨H z, mem z⟩, by fun_prop⟩ g' fun z => Subtype.ext (hg z)
  exact ⟨⟨fun z => G z, by fun_prop⟩, fun z => congrArg Subtype.val (pG z),
    fun z => congrArg Subtype.val (eG z)⟩

/-- A cube of positive dimension cannot move in a discrete space. -/
theorem discrete {F : Type*} [TopologicalSpace F] [DiscreteTopology F] (x : F) :
    Subsingleton (π_ (n + 1) F x) := by
  have h (f : Ω^ (Fin (n + 1)) F x) : f = GenLoop.const := by
    refine GenLoop.ext _ _ fun t => ?_
    exact (f.1.continuous.isConst_of_preconnectedSpace t fun _ => 0).trans
      (GenLoop.boundary f (fun _ => 0) ⟨0, Or.inl rfl⟩)
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | h f g => rw [h f, h g]

/-- Step 1. Both ends of `π_n(F) → π_n(E) → π_n(B) → π_{n-1}(F)` are trivial for `n ≥ 2`, and
the left end is trivial for `n = 1`. -/
theorem groups (hp : IsCoveringMap p) (e : E) :
    (∀ n, Function.Injective (proj hp.continuous e (n + 1))) ∧
      ∀ n, Function.Bijective (proj hp.continuous e (n + 2)) := by
  have hl := lifts hp
  have : DiscreteTopology (Fibre p e) := (hp (p e)).1
  have inj (n) : Function.Injective (proj hp.continuous e (n + 1)) := by
    have := discrete (n := n) (pt p e)
    refine (injective_iff_map_eq_one (HomotopyGroup.mapHom ⟨p, hp.continuous⟩ rfl)).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact_total hl x).1 hx
    rw [Subsingleton.elim y 1]
    exact HomotopyGroup.map_one _ _
  refine ⟨inj, fun n => ⟨inj _, fun y => ?_⟩⟩
  have := discrete (n := n) (pt p e)
  exact (exact_base hl y).1 (Subsingleton.elim _ _)

/-- The isomorphism `p_*` for the dimensions from two on. -/
def iso (hp : IsCoveringMap p) (e : E) (n : ℕ) : π_ (n + 2) E e ≃* π_ (n + 2) B (p e) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom ⟨p, hp.continuous⟩ rfl) ((groups hp e).2 n)

/-- The space `ℝ^m` can be contracted to each of its points. -/
theorem flat (m : ℕ) (x : Fin m → ℝ) : Subsingleton (π_ n (Fin m → ℝ) x) := by
  have h (f : Ω^ (Fin n) (Fin m → ℝ) x) : cl f = cl GenLoop.const := by
    refine cl_eq.2 ⟨⟨⟨⟨fun z => (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • x, by fun_prop⟩,
      fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
    · simp
    · simp
    · change (1 - (s : ℝ)) • f t + (s : ℝ) • x = f t
      rw [GenLoop.boundary f _ ht, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | h f g => exact (h f).trans (h g).symm

/-- The higher groups of the torus, with the circle as the real numbers modulo one. -/
theorem torus (m : ℕ) (y : Fin m → AddCircle (1 : ℝ)) (n : ℕ) :
    Subsingleton (π_ (n + 2) (Fin m → AddCircle (1 : ℝ)) y) := by
  have c := (Coverings.Examples.torusCharts (n := m))
  obtain ⟨x, rfl⟩ := c.surjective y
  have := flat (n := n + 2) m x
  exact (iso (Coverings.Examples.torus x).1 x n).symm.toEquiv.subsingleton

/-- The same for the circle of complex numbers of length one. -/
theorem torusCircle (m : ℕ) (y : Fin m → Circle) (n : ℕ) :
    Subsingleton (π_ (n + 2) (Fin m → Circle) y) := by
  let h : (Fin m → AddCircle (1 : ℝ)) ≃ₜ (Fin m → Circle) :=
    Homeomorph.piCongrRight fun _ => AddCircle.homeomorphCircle one_ne_zero
  have := torus m (h.symm y) n
  refine ⟨fun a b => ?_⟩
  have k := HomotopyGroup.map_map_of_comp_eq_id (N := Fin (n + 2)) (x := y)
    ⟨h, h.continuous⟩ ⟨h.symm, h.symm.continuous⟩ rfl (h.apply_symm_apply y)
    (ContinuousMap.ext h.apply_symm_apply)
  rw [← k a, ← k b]
  exact congrArg _ (Subsingleton.elim _ _)

/-- top.fibrations.coverings.proof. For a covering `p` and `n ≥ 2` the homomorphism `p_*` on `π_n`
is an isomorphism, and for `n = 1` it is injective. The groups `π_n` of the torus `(S¹)^m`
vanish for `n ≥ 2`, and the antipodal covering gives isomorphisms of the groups `π_n` of `S^m`
and of the projective space of dimension `m ≥ 1`. -/
theorem coverings.{u, v} :
    (∀ (E : Type u) (B : Type v) [TopologicalSpace E] [TopologicalSpace B] (p : E → B)
      (hp : IsCoveringMap p) (e : E),
      (∀ (n : ℕ) (x y : π_ (n + 1) E e), HomotopyGroup.map ⟨p, hp.continuous⟩ rfl (x * y) =
        (HomotopyGroup.map ⟨p, hp.continuous⟩ rfl x : π_ (n + 1) B (p e)) *
          HomotopyGroup.map ⟨p, hp.continuous⟩ rfl y) ∧
      (∀ n : ℕ, 2 ≤ n → Function.Bijective
        (HomotopyGroup.map ⟨p, hp.continuous⟩ rfl : π_ n E e → π_ n B (p e))) ∧
      Function.Injective (HomotopyGroup.map ⟨p, hp.continuous⟩ rfl : π_ 1 E e → π_ 1 B (p e))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 2 ≤ n → ∀ y : Fin m → Circle,
      Subsingleton (π_ n (Fin m → Circle) y)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (n : ℕ) (y : Coverings.Examples.RP m),
      ∃ x : Coverings.Examples.Sphere.S (m + 1), Coverings.Examples.antipodal m x = y ∧
        Nonempty (π_ (n + 2) (Coverings.Examples.RP m) y ≃*
          π_ (n + 2) (Coverings.Examples.Sphere.S (m + 1)) x) := by
  refine ⟨fun E B _ _ p hp e => ⟨fun n => HomotopyGroup.map_mul _ _, fun n hn => ?_,
    (groups hp e).1 0⟩, fun m _ n hn y => ?_, fun m _ n y => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (groups hp e).2 n
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact torusCircle m y n
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨x, rfl, ⟨(iso (Coverings.Examples.projective (Quotient.mk _ x)).1 x n).symm⟩⟩

end
end Arche.Lessons.Fibrations.CoveringGroups
