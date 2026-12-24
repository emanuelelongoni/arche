import Arche.Lessons.Fibrations.CubeLifting
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-! Step 1 of top.fibrations.sequence.proof: lift a cube of the base so that all faces but the
last one go to `e`, and look at the last face. -/

namespace Arche.Lessons.Fibrations.Boundary
open Set Topology Shared
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {n : ℕ}

/-- What the sequence needs of `p`: maps of cubes of all dimensions can be lifted relative to the
box. Locally trivial maps have this property by top.fibrations.bundles. -/
structure LiftsCubes (p : E → B) : Prop where
  continuous : Continuous p
  lifts : ∀ n, LiftsCube (Fin n) p

lemma LiftsCubes.of {F : Type*} [TopologicalSpace F] (hp : LocallyTrivial F p) : LiftsCubes p :=
  ⟨hp.continuous, fun _ => CubeLifting.lift hp⟩

/-- `I^n × I` as `I^(n+1)`: the time is the last coordinate. -/
def join (z : (Fin n → I) × I) : Fin (n + 1) → I := Fin.snoc z.1 z.2

/-- `I^(n+1)` as `I^n × I`. -/
def split (y : Fin (n + 1) → I) : (Fin n → I) × I := (Fin.init y, y (Fin.last n))

@[simp] lemma split_join (z : (Fin n → I) × I) : split (join z) = z :=
  Prod.ext (by simp [split, join]) (by simp [split, join])

@[simp] lemma join_split (y : Fin (n + 1) → I) : join (split y) = y := Fin.snoc_init_self y

@[fun_prop] lemma join_continuous : Continuous (join : (Fin n → I) × I → Fin (n + 1) → I) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [join] using continuous_snd
  · simp only [join, Fin.snoc_castSucc]
    fun_prop

@[fun_prop] lemma split_continuous : Continuous (split : (Fin (n + 1) → I) → (Fin n → I) × I) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)

/-- The border of `I^(n+1)` is the box and the last face. -/
lemma border_iff (y : Fin (n + 1) → I) :
    y ∈ Cube.boundary (Fin (n + 1)) ↔ split y ∈ box (Fin n) ∨ (split y).2 = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun h => h.imp Or.inl id
    · exact fun h => Or.inl (Or.inr ⟨i, h⟩)
  · rintro ((h | ⟨i, h⟩) | h)
    · exact ⟨Fin.last n, Or.inl h⟩
    · exact ⟨i.castSucc, h⟩
    · exact ⟨Fin.last n, Or.inr h⟩

lemma join_border {z : (Fin n → I) × I} (h : z ∈ box (Fin n) ∨ z.2 = 1) :
    join z ∈ Cube.boundary (Fin (n + 1)) := (border_iff _).2 (by rwa [split_join])

/-- The fibre of `p` through `e`. -/
abbrev Fibre (p : E → B) (e : E) := ↥(p ⁻¹' {p e})

/-- The point `e` in its fibre. -/
abbrev pt (p : E → B) (e : E) : Fibre p e := ⟨e, rfl⟩

/-- The class of a map of a cube that sends the border to the base point. -/
abbrev cl {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ} (f : Ω^ (Fin n) X x) : π_ n X x := ⟦f⟧

lemma cl_mul {X : Type*} [TopologicalSpace X] {x : X} (i : Fin (n + 1))
    (f g : Ω^ (Fin (n + 1)) X x) : cl f * cl g = cl (GenLoop.transAt i g f) :=
  HomotopyGroup.mul_spec

lemma cl_one {X : Type*} [TopologicalSpace X] {x : X} :
    (1 : π_ (n + 1) X x) = cl GenLoop.const := rfl

variable {e : E}

/-- `L` is a lift of the cube `f`, which sends the box to `e`. -/
structure IsLift (f : Ω^ (Fin (n + 1)) B (p e)) (L : C((Fin n → I) × I, E)) : Prop where
  above : ∀ z, p (L z) = f (join z)
  box : ∀ z ∈ box (Fin n), L z = e

/-- The last face of a lift is a cube in the fibre. -/
def IsLift.face {f : Ω^ (Fin (n + 1)) B (p e)} {L : C((Fin n → I) × I, E)} (h : IsLift f L) :
    Ω^ (Fin n) (Fibre p e) (pt p e) :=
  ⟨⟨fun t => ⟨L (t, 1), (h.above _).trans (GenLoop.boundary f _ (join_border (Or.inr rfl)))⟩,
    by fun_prop⟩, fun _ ht => Subtype.ext (h.box _ (Or.inr ht))⟩

lemma IsLift.face_val {f : Ω^ (Fin (n + 1)) B (p e)} {L : C((Fin n → I) × I, E)}
    (h : IsLift f L) (t) : (h.face t : E) = L (t, 1) := rfl

/-- A lift exists, since the constant map `e` lifts `f` on the box. -/
lemma exists_lift (hp : LiftsCubes p) (f : Ω^ (Fin (n + 1)) B (p e)) : ∃ L, IsLift f L := by
  obtain ⟨L, h, k⟩ := (hp.lifts n).on (f.1.comp ⟨join, join_continuous⟩) (g := fun _ => e)
    continuousOn_const fun z hz => (GenLoop.boundary f _ (join_border (Or.inl hz))).symm
  exact ⟨L, h, k⟩

/-- Lifts of homotopic cubes have homotopic last faces. On `I^n × I × I` a lift of the homotopy
is given on all faces but one. Here the parameter `u` of the homotopy is the last coordinate of
the cube `I^(n+1)`, and the time is `s`. -/
lemma face_homotopic (hp : LiftsCubes p) {f₀ f₁ : Ω^ (Fin (n + 1)) B (p e)}
    {L₀ L₁ : C((Fin n → I) × I, E)} (h₀ : IsLift f₀ L₀) (h₁ : IsLift f₁ L₁)
    (h : GenLoop.Homotopic f₀ f₁) : GenLoop.Homotopic h₀.face h₁.face := by
  classical
  obtain ⟨H⟩ := h
  -- The point `(t, s)` of a point `((t, u), s)`.
  let q : (Fin (n + 1) → I) × I → (Fin n → I) × I := fun z => ((split z.1).1, z.2)
  let u : (Fin (n + 1) → I) × I → I := fun z => (split z.1).2
  have cq : Continuous q := by fun_prop
  have cu : Continuous u := by fun_prop
  let K : C((Fin (n + 1) → I) × I, B) := ⟨fun z => H (u z, join (q z)), by fun_prop⟩
  let g : (Fin (n + 1) → I) × I → E := fun z =>
    if u z = 0 then L₀ (q z) else if u z = 1 then L₁ (q z) else e
  have g₀ : EqOn g (L₀ ∘ q) {z | u z = 0} := fun z hz => ite_eq_left hz
  have g₁ : EqOn g (L₁ ∘ q) {z | u z = 1} := fun z hz => by
    have hz : u z = 1 := hz
    simp [g, hz]
  have g₂ : EqOn g (fun _ => e) (q ⁻¹' box (Fin n)) := fun z hz => by
    simp only [g, h₀.box _ hz, h₁.box _ hz, ite_self]
  have cover : box (Fin (n + 1)) ⊆ {z | u z = 0} ∪ {z | u z = 1} ∪ q ⁻¹' box (Fin n) := by
    rintro z (hz | hz)
    · exact Or.inr (Or.inl hz)
    · rcases (border_iff _).1 hz with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
  have cg : ContinuousOn g (box (Fin (n + 1))) := by
    have a : IsClosed {z | u z = 0} := isClosed_eq cu continuous_const
    have b : IsClosed {z | u z = 1} := isClosed_eq cu continuous_const
    refine ContinuousOn.mono ?_ cover
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr g₂) (a.union b)
      ((isClosed_box _).preimage cq)
    exact glue a b (L₀.continuous.comp cq).continuousOn (L₁.continuous.comp cq).continuousOn g₀ g₁
  have pg : ∀ z ∈ box (Fin (n + 1)), p (g z) = K z := by
    intro z hz
    change _ = H (u z, join (q z))
    rcases cover hz with (h | h) | h
    · rw [g₀ h, show u z = 0 from h, H.apply_zero]
      exact h₀.above _
    · rw [g₁ h, show u z = 1 from h, H.apply_one]
      exact h₁.above _
    · have := join_border (Or.inl h)
      rw [g₂ h, H.eq_fst _ this]
      exact (GenLoop.boundary f₀ _ this).symm
  obtain ⟨G, pG, eG⟩ := (hp.lifts (n + 1)).on K cg pg
  have mem (w : I) (t : Fin n → I) (h : w = 0 ∨ w = 1 ∨ t ∈ Cube.boundary (Fin n)) :
      ((join (t, w), 1) : (Fin (n + 1) → I) × I) ∈ box (Fin (n + 1)) :=
    Or.inr (join_border (by
      rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)))
  have uv (w : I) (t : Fin n → I) : u (join (t, w), 1) = w := by simp [u]
  have qv (w : I) (t : Fin n → I) : q (join (t, w), 1) = (t, 1) := by simp [q]
  refine ⟨⟨⟨⟨fun z => ⟨G (join (z.2, z.1), 1), ?_⟩, ?_⟩, fun t => ?_, fun t => ?_⟩,
    fun w t ht => ?_⟩⟩
  · have b : join (z.2, (1 : I)) ∈ Cube.boundary (Fin (n + 1)) := join_border (Or.inr rfl)
    change p _ = p e
    rw [pG]
    change H (u _, join (q _)) = _
    rw [uv, qv, H.eq_fst _ b]
    exact GenLoop.boundary f₀ _ b
  · fun_prop
  · apply Subtype.ext
    change G (join (t, 0), 1) = L₀ (t, 1)
    rw [eG _ (mem 0 t (Or.inl rfl)), g₀ (uv 0 t), Function.comp_apply, qv]
  · apply Subtype.ext
    change G (join (t, 1), 1) = L₁ (t, 1)
    rw [eG _ (mem 1 t (Or.inr (Or.inl rfl))), g₁ (uv 1 t), Function.comp_apply, qv]
  · apply Subtype.ext
    change G (join (t, w), 1) = L₀ (t, 1)
    have k : q (join (t, w), 1) ∈ box (Fin n) := by rw [qv]; exact Or.inr ht
    rw [eG _ (mem w t (Or.inr (Or.inr ht))), g₂ k, h₀.box _ (Or.inr ht)]

/-- The map `∂ : π_{n+1}(B, b) → π_n(F, e)`. -/
def boundary (hp : LiftsCubes p) (e : E) (n : ℕ) :
    π_ (n + 1) B (p e) → π_ n (Fibre p e) (pt p e) :=
  Quotient.lift (fun f => ⟦(exists_lift hp f).choose_spec.face⟧) fun _ _ h =>
    Quotient.sound (face_homotopic hp _ _ h)

/-- `∂[f]` is the class of the last face of any lift of `f` that sends the box to `e`. -/
theorem boundary_mk (hp : LiftsCubes p) {f : Ω^ (Fin (n + 1)) B (p e)}
    {L : C((Fin n → I) × I, E)} (h : IsLift f L) : boundary hp e n (cl f) = cl h.face :=
  Quotient.sound (face_homotopic hp _ h (.refl f))

lemma trans_apply {X : Type*} [TopologicalSpace X] {x : X} (f g : Ω^ (Fin (n + 1)) X x)
    (i : Fin (n + 1)) (t : Fin (n + 1) → I) : GenLoop.transAt i f g t =
      if (t i : ℝ) ≤ 1 / 2 then f (Function.update t i (projIcc 0 1 zero_le_one (2 * t i)))
      else g (Function.update t i (projIcc 0 1 zero_le_one (2 * t i - 1))) := rfl

/-- Lifts can be composed in the first coordinate if the dimension is at least two. -/
theorem boundary_mul (hp : LiftsCubes p) (x y : π_ (n + 2) B (p e)) :
    boundary hp e (n + 1) (x * y) = boundary hp e (n + 1) x * boundary hp e (n + 1) y := by
  induction x, y using Quotient.inductionOn₂ with
  | h f₀ f₁ => ?_
  obtain ⟨L₀, h₀⟩ := exists_lift hp f₀
  obtain ⟨L₁, h₁⟩ := exists_lift hp f₁
  let a (t : Fin (n + 1) → I) : Fin (n + 1) → I :=
    Function.update t 0 (projIcc 0 1 zero_le_one (2 * (t 0 : ℝ)))
  let c (t : Fin (n + 1) → I) : Fin (n + 1) → I :=
    Function.update t 0 (projIcc 0 1 zero_le_one (2 * (t 0 : ℝ) - 1))
  have ca : Continuous a :=
    continuous_id.update 0 (continuous_projIcc.comp (by fun_prop))
  have cc : Continuous c :=
    continuous_id.update 0 (continuous_projIcc.comp (by fun_prop))
  have a1 {t : Fin (n + 1) → I} (h : (t 0 : ℝ) = 1 / 2) : a t ∈ Cube.boundary (Fin (n + 1)) :=
    ⟨0, Or.inr (by simp [a, h])⟩
  have c1 {t : Fin (n + 1) → I} (h : (t 0 : ℝ) = 1 / 2) : c t ∈ Cube.boundary (Fin (n + 1)) :=
    ⟨0, Or.inl (by simp [c, h])⟩
  let L : C((Fin (n + 1) → I) × I, E) :=
    ⟨fun z => if (z.1 0 : ℝ) ≤ 1 / 2 then L₁ (a z.1, z.2) else L₀ (c z.1, z.2), by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
      intro z hz
      rw [h₁.box _ (Or.inr (a1 hz)), h₀.box _ (Or.inr (c1 hz))]⟩
  have hL : IsLift (GenLoop.transAt 0 f₁ f₀) L := by
    constructor
    · intro z
      have e0 : join z 0 = z.1 0 := by
        rw [← Fin.castSucc_zero]
        exact Fin.snoc_castSucc ..
      have e1 (v : I) : Function.update (join z) 0 v = join (Function.update z.1 0 v, z.2) := by
        rw [← Fin.castSucc_zero]
        exact (Fin.snoc_update ..).symm
      rw [trans_apply, e0, e1, e1]
      change p (if _ then _ else _) = _
      split
      · exact h₁.above _
      · exact h₀.above _
    · intro z hz
      change (if _ then _ else _) = e
      rcases hz with hz | ⟨i, hi⟩
      · rw [h₁.box (a z.1, z.2) (Or.inl hz), h₀.box (c z.1, z.2) (Or.inl hz), ite_self]
      · by_cases h0 : i = 0
        · subst h0
          rcases hi with hi | hi
          · rw [ite_eq_left (by rw [hi]; norm_num)]
            exact h₁.box _ (Or.inr ⟨0, Or.inl (by simp [a, hi])⟩)
          · rw [ite_eq_right (by rw [hi]; norm_num)]
            exact h₀.box _ (Or.inr ⟨0, Or.inr (by simp [c, hi]; norm_num)⟩)
        · rw [h₁.box (a z.1, z.2) (Or.inr ⟨i, by simpa [a, h0] using hi⟩),
            h₀.box (c z.1, z.2) (Or.inr ⟨i, by simpa [c, h0] using hi⟩), ite_self]
  change boundary hp e _ (cl f₀ * cl f₁) = boundary hp e _ (cl f₀) * boundary hp e _ (cl f₁)
  rw [cl_mul 0, boundary_mk hp hL, boundary_mk hp h₀, boundary_mk hp h₁, cl_mul 0]
  congr 1
  ext t
  rw [trans_apply, hL.face_val]
  change (if _ then _ else _) = _
  split <;> rfl

end
end Arche.Lessons.Fibrations.Boundary
