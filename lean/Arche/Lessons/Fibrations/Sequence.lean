import Arche.Lessons.Fibrations.Boundary

/-! top.fibrations.sequence.proof: the long exact sequence of the homotopy groups. -/

namespace Arche.Lessons.Fibrations.Sequence
open Set Topology Shared Boundary
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {n : ℕ} {e : E}

/-- The map `i_* : π_n(F, e) → π_n(E, e)` of the inclusion of the fibre. -/
def incl (p : E → B) (e : E) (n : ℕ) : π_ n (Fibre p e) (pt p e) → π_ n E e :=
  HomotopyGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl

/-- The map `p_* : π_n(E, e) → π_n(B, b)`. -/
def proj (hp : Continuous p) (e : E) (n : ℕ) : π_ n E e → π_ n B (p e) :=
  HomotopyGroup.map ⟨p, hp⟩ rfl

/-- The trivial element, the class of the constant map. In dimension `0` it is the marked
component, and in dimension `n ≥ 1` the neutral element. -/
def triv (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) : π_ n X x := cl GenLoop.const

lemma triv_succ (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) : triv (n + 1) X x = 1 := rfl

lemma cl_eq {X : Type*} [TopologicalSpace X] {x : X} {f g : Ω^ (Fin n) X x} :
    cl f = cl g ↔ GenLoop.Homotopic f g := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Step 2, exactness at `π_n(E, e)`: lift a homotopy from `p ∘ f` to the constant map with `f` at
the beginning and `e` on `∂I^n × I`. -/
theorem exact_total (hp : LiftsCubes p) (x : π_ n E e) :
    proj hp.continuous e n x = triv n B (p e) ↔ x ∈ range (incl p e n) := by
  constructor
  · induction x using Quotient.inductionOn with
    | h f => ?_
    intro h
    obtain ⟨H⟩ := cl_eq.1 h
    let K : C((Fin n → I) × I, B) := ⟨fun z => H (z.2, z.1), by fun_prop⟩
    have H0 (t) : H (0, t) = p (f t) := H.apply_zero t
    have Hb (s) (t) (ht : t ∈ Cube.boundary (Fin n)) : H (s, t) = p e := by
      rw [H.eq_fst s ht]
      exact congrArg p (GenLoop.boundary f _ ht)
    let g : (Fin n → I) × I → E := fun z => if z.2 = 0 then f z.1 else e
    have cg : ContinuousOn g (box (Fin n)) :=
      glue (isClosed_eq continuous_snd continuous_const)
        ((isClosed_boundary _).preimage continuous_fst)
        (a := fun z => f z.1) (b := fun _ => e) (by fun_prop) continuousOn_const
        (fun z hz => ite_eq_left hz) fun z hz => by
          simp only [g, GenLoop.boundary f _ hz, ite_self]
    obtain ⟨G, pG, eG⟩ := (hp.lifts n).on K cg fun z hz => by
      change p (if z.2 = 0 then f z.1 else e) = H (z.2, z.1)
      split
      · rename_i h0
        rw [h0, H0]
      · exact (Hb _ _ (hz.resolve_left ‹_›)).symm
    have Gb (s) (t) (ht : t ∈ Cube.boundary (Fin n)) : G (t, s) = e := by
      rw [eG _ (Or.inr ht)]
      simp only [g, GenLoop.boundary f _ ht, ite_self]
    let k : Ω^ (Fin n) (Fibre p e) (pt p e) :=
      ⟨⟨fun t => ⟨G (t, 1), (pG _).trans (H.apply_one t)⟩, by fun_prop⟩,
        fun t ht => Subtype.ext (Gb 1 t ht)⟩
    refine ⟨cl k, (cl_eq.2 ⟨⟨⟨⟨fun z => G (z.2, z.1), by fun_prop⟩, fun t => ?_, fun t => rfl⟩,
      fun s t ht => ?_⟩⟩).symm⟩
    · exact (eG _ (Or.inl rfl)).trans (ite_eq_left rfl)
    · exact (Gb s t ht).trans (GenLoop.boundary f _ ht).symm
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | h k => ?_
    exact congrArg cl (GenLoop.ext _ _ fun t => (k t).2)

/-- Step 3, exactness at `π_{n+1}(B, b)`: if the last face of a lift can be contracted in the
fibre, put this homotopy on top of the lift. -/
theorem exact_base (hp : LiftsCubes p) (y : π_ (n + 1) B (p e)) :
    boundary hp e n y = triv n (Fibre p e) (pt p e) ↔ y ∈ range (proj hp.continuous e (n + 1)) := by
  constructor
  · induction y using Quotient.inductionOn with
    | h f => ?_
    intro h
    obtain ⟨L, hL⟩ := exists_lift hp f
    obtain ⟨G⟩ := cl_eq.1 ((boundary_mk hp hL).symm.trans h)
    have G0 (t) : (G (0, t) : E) = L (t, 1) := congrArg Subtype.val (G.apply_zero t)
    have G1 (t) : (G (1, t) : E) = e := congrArg Subtype.val (G.apply_one t)
    have Gb (s) (t) (ht : t ∈ Cube.boundary (Fin n)) : (G (s, t) : E) = e := by
      rw [G.eq_fst s ht]
      exact hL.box _ (Or.inr ht)
    let c (r : ℝ) : I := projIcc 0 1 zero_le_one r
    have cc : Continuous c := continuous_projIcc
    let M : (Fin n → I) × I → E := fun z =>
      if (z.2 : ℝ) ≤ 1 / 2 then L (z.1, c (2 * z.2)) else G (c (2 * z.2 - 1), z.1)
    have cM : Continuous M := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
      intro z hz
      rw [hz, show c (2 * (1 / 2)) = 1 by simp [c], show c (2 * (1 / 2) - 1) = 0 by simp [c], G0]
    have bM (z) (hz : z ∈ box (Fin n) ∨ z.2 = 1) : M z = e := by
      change (if _ then _ else _) = _
      rcases hz with (h | h) | h
      · rw [ite_eq_left (by rw [h]; norm_num), h]
        exact hL.box _ (Or.inl (by simp [c]))
      · rw [hL.box (z.1, c (2 * z.2)) (Or.inr h), Gb _ _ h, ite_self]
      · rw [ite_eq_right (by rw [h]; norm_num), h,
          show c (2 * ((1 : I) : ℝ) - 1) = 1 by simp [c]; norm_num]
        exact G1 _
    let m : Ω^ (Fin (n + 1)) E e :=
      ⟨⟨fun y => M (split y), by fun_prop⟩, fun y hy => bM _ ((border_iff y).1 hy)⟩
    refine ⟨cl m, ?_⟩
    have k : proj hp.continuous e (n + 1) (cl m) =
        cl (GenLoop.transAt (Fin.last n) f GenLoop.const) := by
      refine congrArg cl (GenLoop.ext _ _ fun y => ?_)
      rw [trans_apply]
      change p (if ((y (Fin.last n) : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      split
      · rw [hL.above]
        congr 1
        change join (Fin.init y, _) = _
        conv_rhs => rw [← Fin.snoc_init_self y]
        rw [Fin.update_snoc_last, Fin.snoc_last]
        rfl
      · exact (G _).2
    rw [k, ← cl_mul, ← cl_one, one_mul]
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h g => ?_
    let f : Ω^ (Fin (n + 1)) B (p e) := GenLoop.map ⟨p, hp.continuous⟩ rfl g
    have hL : IsLift f ⟨fun z => g (join z), by fun_prop⟩ :=
      ⟨fun z => rfl, fun z hz => GenLoop.boundary g _ (join_border (Or.inl hz))⟩
    refine (boundary_mk hp hL).trans (congrArg cl (GenLoop.ext _ _ fun t => Subtype.ext ?_))
    exact GenLoop.boundary g _ (join_border (Or.inr rfl))

/-- Step 4, exactness at `π_n(F, e)`: a lift is a homotopy in `E` from the constant map to its last
face, and each such homotopy is a lift. -/
theorem exact_fibre (hp : LiftsCubes p) (z : π_ n (Fibre p e) (pt p e)) :
    incl p e n z = triv n E e ↔ z ∈ range (boundary hp e n) := by
  constructor
  · induction z using Quotient.inductionOn with
    | h g => ?_
    intro h
    obtain ⟨G⟩ := (cl_eq.1 h).symm
    have G0 (t) : G (0, t) = e := G.apply_zero t
    have G1 (t) : G (1, t) = g t := G.apply_one t
    have Gb (s) (t) (ht : t ∈ Cube.boundary (Fin n)) : G (s, t) = e := G.eq_fst s ht
    let L : C((Fin n → I) × I, E) := ⟨fun z => G (z.2, z.1), by fun_prop⟩
    have bL (z) (hz : z ∈ box (Fin n)) : L z = e := by
      rcases hz with hz | hz
      · change G (z.2, z.1) = e
        rw [hz, G0]
      · exact Gb _ _ hz
    let f : Ω^ (Fin (n + 1)) B (p e) :=
      ⟨⟨fun y => p (L (split y)), hp.continuous.comp (by fun_prop)⟩, fun y hy => by
        change p (L (split y)) = p e
        rcases (border_iff y).1 hy with h | h
        · rw [bL _ h]
        · change p (G ((split y).2, _)) = _
          rw [h, G1]
          exact (g _).2⟩
    have hL : IsLift f L := ⟨fun z => by change _ = p (L (split (join z))); rw [split_join], bL⟩
    exact ⟨cl f, (boundary_mk hp hL).trans
      (congrArg cl (GenLoop.ext _ _ fun t => Subtype.ext (G1 t)))⟩
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | h f => ?_
    obtain ⟨L, hL⟩ := exists_lift hp f
    refine (congrArg (incl p e n) (boundary_mk hp hL)).trans (cl_eq.2 (GenLoop.Homotopic.symm ?_))
    exact ⟨⟨⟨⟨fun z => L (z.2, z.1), by fun_prop⟩, fun t => hL.box _ (Or.inl rfl), fun t => rfl⟩,
      fun s t ht => hL.box _ (Or.inr ht)⟩⟩

/-- top.fibrations.sequence.proof. For a locally trivial `p : E → B` and `e` in `E` there are maps
`∂ : π_{n+1}(B, p(e)) → π_n(F, e)` for `n ≥ 0`, where `F` is the fibre through `e`, such that the
sequence of the maps `i_*`, `p_*` and `∂` is exact at `π_n(E)` and `π_n(B)` for `n ≥ 1` and at
`π_n(F)` for `n ≥ 0`: the elements that go to the trivial element are those that come from the
left. For `n ≥ 2` the map `∂` on `π_n(B)` is a homomorphism. The class `∂[f]` is that of the last
face of any lift of `f` that sends the other faces to `e`. -/
theorem sequence {F : Type*} [TopologicalSpace F] (hp : LocallyTrivial F p) (e : E) :
    ∃ d : ∀ n, π_ (n + 1) B (p e) → π_ n (Fibre p e) (pt p e),
      (∀ n (x : π_ (n + 1) E e), proj hp.continuous e (n + 1) x = 1 ↔
        x ∈ range (incl p e (n + 1))) ∧
      (∀ n (y : π_ (n + 1) B (p e)), d n y = triv n (Fibre p e) (pt p e) ↔
        y ∈ range (proj hp.continuous e (n + 1))) ∧
      (∀ n (z : π_ n (Fibre p e) (pt p e)), incl p e n z = triv n E e ↔ z ∈ range (d n)) ∧
      (∀ n (x y : π_ (n + 2) B (p e)), d (n + 1) (x * y) = d (n + 1) x * d (n + 1) y) ∧
      ∀ n (f : Ω^ (Fin (n + 1)) B (p e)) (L : C((Fin n → I) × I, E)) (h : IsLift f L),
        d n (cl f) = cl h.face :=
  have hp' := LiftsCubes.of hp
  ⟨boundary hp' e, fun _ => exact_total hp', fun _ => exact_base hp', fun _ => exact_fibre hp',
    fun _ => boundary_mul hp', fun _ _ _ => boundary_mk hp'⟩

end
end Arche.Lessons.Fibrations.Sequence
