import Arche.Lessons.First.G1Affine.Determined

set_option autoImplicit false

/-!
The group of the bijective affine maps of an affine space. The definitions `IsAffine`,
`HasLinearPart` and `Independent` are those of `Frames.lean`. `GL(V)` is `V ≃ₗ[K] V`, whose
multiplication is the composition; `Equiv.Perm X` is the group of all bijections of `X`.
-/

namespace Arche.Lessons.First.G1Affine.Group

open Frames Determined

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- An affine map is bijective if and only if its linear part is. -/
theorem bijective_iff {f : X → X} {L : V →ₗ[K] V} (h : HasLinearPart f L) :
    Function.Bijective f ↔ Function.Bijective L := by
  obtain ⟨P⟩ : Nonempty X := inferInstance
  -- `f` after the bijection `v ↦ P + v` is the bijection `w ↦ f(P) + w` after `L`
  have h1 : f ∘ Equiv.vaddConst P = Equiv.vaddConst (f P) ∘ L := funext fun v => h P v
  rw [← (Equiv.vaddConst P).bijective.of_comp_iff f, h1,
    (Equiv.vaddConst (f P)).bijective.of_comp_iff']

theorem comp {f g : X → X} {L M : V →ₗ[K] V} (hf : HasLinearPart f L) (hg : HasLinearPart g M) :
    HasLinearPart (f ∘ g) (L ∘ₗ M) := fun P v => by
  rw [Function.comp_apply, hg P v, hf]
  rfl

/-- The linear part is determined by the map. -/
theorem linear_unique {f : X → X} {L M : V →ₗ[K] V} (hL : HasLinearPart f L)
    (hM : HasLinearPart f M) : L = M := by
  obtain ⟨P⟩ : Nonempty X := inferInstance
  exact LinearMap.ext fun v => vadd_right_cancel (f P) ((hL P v).symm.trans (hM P v))

/-- A bijective affine map has a bijective linear part `L`, and the inverse map has the linear part
`L⁻¹`, since `f⁻¹(f(P) + w) = P + L⁻¹(w)`. -/
theorem exists_equiv {f : Equiv.Perm X} (hf : IsAffine K f) :
    ∃ L : V ≃ₗ[K] V, HasLinearPart f (L : V →ₗ[K] V) ∧
      HasLinearPart (f⁻¹ : Equiv.Perm X) (L.symm : V →ₗ[K] V) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨LinearEquiv.ofBijective L ((bijective_iff hL).1 f.bijective), hL, fun Q w => ?_⟩
  obtain ⟨P, rfl⟩ := f.surjective Q
  rw [Equiv.Perm.inv_eq_iff_eq, show (f⁻¹ : Equiv.Perm X) (f P) = P from f.symm_apply_apply P, hL]
  congr 1
  exact ((LinearEquiv.ofBijective L _).apply_symm_apply w).symm

theorem id_linearPart : HasLinearPart (id : X → X) (LinearMap.id : V →ₗ[K] V) := fun _ _ => rfl

variable (K X) in
/-- `Aff(X)`, the set of the bijective affine maps `X → X`, is a group under composition: a subgroup
of the group of all bijections of `X`. -/
def Aff : Subgroup (Equiv.Perm X) where
  carrier := {f | IsAffine K f}
  one_mem' := ⟨LinearMap.id, id_linearPart⟩
  mul_mem' := fun ⟨L, hL⟩ ⟨M, hM⟩ => ⟨L ∘ₗ M, fun P v => comp hL hM P v⟩
  inv_mem' := fun hf => let ⟨L, _, h⟩ := exists_equiv hf; ⟨L.symm, h⟩

/-- The linear part of an element of `Aff(X)`, as an element of `GL(V)`. -/
noncomputable def linFun (f : Aff K X) : V ≃ₗ[K] V := (exists_equiv f.2).choose

theorem linFun_spec (f : Aff K X) : HasLinearPart f.1 (linFun f : V →ₗ[K] V) :=
  (exists_equiv f.2).choose_spec.1

theorem linFun_eq {f : Aff K X} {L : V ≃ₗ[K] V} (h : HasLinearPart f.1 (L : V →ₗ[K] V)) :
    linFun f = L :=
  LinearEquiv.toLinearMap_injective (linear_unique (linFun_spec f) h)

variable (K X) in
/-- Sending each map to its linear part is a homomorphism `Aff(X) → GL(V)`. -/
noncomputable def lin : Aff K X →* (V ≃ₗ[K] V) where
  toFun := linFun
  map_one' := linFun_eq id_linearPart
  map_mul' f g := linFun_eq fun P v => comp (linFun_spec f) (linFun_spec g) P v

theorem lin_spec (f : Aff K X) (P : X) (v : V) : f.1 (v +ᵥ P) = lin K X f v +ᵥ f.1 P :=
  linFun_spec f P v

theorem lin_eq {f : Aff K X} {L : V ≃ₗ[K] V} (h : HasLinearPart f.1 (L : V →ₗ[K] V)) :
    lin K X f = L := linFun_eq h

variable (K) in
/-- The translation `t_v : P ↦ P + v`. -/
def trans (v : V) : Aff K X :=
  ⟨Equiv.constVAdd X v, LinearMap.id, fun P w => vadd_comm v w P⟩

theorem trans_apply (v : V) (P : X) : (trans K v : Aff K X).1 P = v +ᵥ P := rfl

/-- The map `O + v ↦ O + L(v)`. -/
def around (O : X) (L : V ≃ₗ[K] V) : Aff K X :=
  ⟨((Equiv.vaddConst O).symm.trans L.toEquiv).trans (Equiv.vaddConst O), L,
    hasLinearPart_of_point O fun v => by simp⟩

theorem around_apply (O : X) (L : V ≃ₗ[K] V) (v : V) : (around O L).1 (v +ᵥ O) = L v +ᵥ O := by
  simp [around]

theorem around_self (O : X) (L : V ≃ₗ[K] V) : (around O L).1 O = O := by
  simpa using around_apply O L 0

theorem lin_around (O : X) (L : V ≃ₗ[K] V) : lin K X (around O L) = L :=
  lin_eq (hasLinearPart_of_point O fun v => by
    rw [around_apply, around_self]; rfl)

/-- An element of `Aff(X)` is known from its linear part and the image of one point. -/
theorem aff_ext {f g : Aff K X} (O : X) (h : lin K X f = lin K X g) (hO : f.1 O = g.1 O) :
    f = g := by
  refine Subtype.ext (Equiv.ext fun P => ?_)
  rw [← vsub_vadd P O, lin_spec, lin_spec, h, hO]

variable (K) in
/-- The maps in `Aff(X)` that fix the point `O` form a subgroup. -/
def fixing (O : X) : Subgroup (Aff K X) where
  carrier := {h | h.1 O = O}
  one_mem' := rfl
  mul_mem' := fun {f _} hf hg => (congrArg f.1 hg).trans hf
  inv_mem' := fun {f} hf => (Equiv.Perm.inv_eq_iff_eq (f := f.1)).2 (Eq.symm hf)

/-- An element of `Aff(X)` sends independent points to independent points. -/
theorem independent_image (f : Aff K X) {n : ℕ} {P : Fin (n + 1) → X} (hP : Independent K P) :
    Independent K fun i => f.1 (P i) := by
  have h := hP.map' (lin K X f : V →ₗ[K] V) (LinearEquiv.ker _)
  have e : (fun i : Fin n => (f.1 (P i.succ) -ᵥ f.1 (P 0) : V)) =
      (lin K X f : V →ₗ[K] V) ∘ fun i : Fin n => (P i.succ -ᵥ P 0 : V) := by
    funext i
    rw [← eq_vadd_iff_vsub_eq]
    simpa using lin_spec f (P 0) (P i.succ -ᵥ P 0)
  unfold Independent
  rw [e]
  exact h

variable (K X) in
/-- The ordered frames of `X`: the lists of `n + 1` independent points, where `n` is the dimension.
(Used only for spaces of finite dimension.) -/
def OrderedFrame : Type _ := {P : Fin (Module.finrank K V + 1) → X // Independent K P}

/-- `Aff(X)` acts on the ordered frames, point by point. -/
instance : MulAction (Aff K X) (OrderedFrame K X) where
  smul f F := ⟨fun i => f.1 (F.1 i), independent_image f F.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_apply (f : Aff K X) (F : OrderedFrame K X) (i : Fin (Module.finrank K V + 1)) :
    (f • F).1 i = f.1 (F.1 i) := rfl

end

/-- **geo.affine.group.proof.** `Aff K X` is the group of the bijective affine maps of `X`, `lin` is
the homomorphism that sends each of them to its linear part (`lin_spec`), `trans K v` is `t_v`. -/
theorem affine_group (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- (a) an affine map is bijective iff its linear part is; `Aff(X)` consists of the bijective
    -- affine maps, and its operations are the composition and the inverse map
    (∀ (f : X → X) (L : V →ₗ[K] V), HasLinearPart f L →
      (Function.Bijective f ↔ Function.Bijective L)) ∧
    ((∀ f : X → X, (∃ g : Aff K X, ⇑g.1 = f) ↔ IsAffine K f ∧ Function.Bijective f) ∧
      (∀ (f g : Aff K X) (P : X), (f * g).1 P = f.1 (g.1 P)) ∧
      ∀ (f : Aff K X) (P : X), (f⁻¹).1 (f.1 P) = P ∧ f.1 ((f⁻¹).1 P) = P) ∧
    -- (b) `lin f` is the linear part of `f`, `lin` is surjective, its kernel consists of the
    -- translations, and `f t_v f⁻¹ = t_{L(v)}`
    ((∀ f : Aff K X, HasLinearPart f.1 (lin K X f : V →ₗ[K] V)) ∧
      Function.Surjective (lin K X) ∧
      ((lin K X).ker : Set (Aff K X)) = Set.range (trans K) ∧
      ∀ (f : Aff K X) (v : V), f * trans K v * f⁻¹ = trans K (lin K X f v)) ∧
    -- (c) the maps that fix `O` are a subgroup, and `lin` maps it isomorphically to `GL(V)`; every
    -- `f` is `t_v h` for exactly one `v` and one `h` that fixes `O`
    (∀ O : X, (∀ h : Aff K X, h ∈ fixing K O ↔ h.1 O = O) ∧
      Function.Bijective ((lin K X).comp (fixing K O).subtype) ∧
      ∀ f : Aff K X, ∃! p : V × Aff K X, p.2.1 O = O ∧ f = trans K p.1 * p.2) ∧
    -- (d) in finite dimension exactly one `f` sends one given ordered frame to another; so the
    -- ordered frames form a torsor: there is one, and the action is free and transitive
    (Module.Finite K V →
      (∀ F G : OrderedFrame K X, ∃! f : Aff K X, ∀ i, f.1 (F.1 i) = G.1 i) ∧
      Nonempty (OrderedFrame K X) ∧ MulAction.IsPretransitive (Aff K X) (OrderedFrame K X) ∧
      ∀ (f : Aff K X) (F : OrderedFrame K X), f • F = F → f = 1) ∧
    -- the remark: the maps that fix `O + c` are the maps `t_c h t_{-c}` with `h(O) = O`
    (∀ (O : X) (c : V) (f : Aff K X), f.1 (c +ᵥ O) = c +ᵥ O ↔
      ∃ h : Aff K X, h.1 O = O ∧ f = trans K c * h * trans K (-c)) := by
  refine ⟨fun f L h => bijective_iff h, ⟨fun f => ?_, fun _ _ _ => rfl, fun f P =>
    ⟨f.1.symm_apply_apply P, f.1.apply_symm_apply P⟩⟩, ⟨linFun_spec, ?_, ?_, ?_⟩, fun O =>
    ⟨fun _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩, fun hfin => ?_, ?_⟩
  · constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.2, g.1.bijective⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Equiv.ofBijective f h2, h1⟩, rfl⟩
  · -- `lin` is surjective
    obtain ⟨O⟩ : Nonempty X := inferInstance
    exact fun L => ⟨around O L, lin_around O L⟩
  · -- the kernel
    ext f
    constructor
    · intro hf
      have hf : lin K X f = 1 := hf
      obtain ⟨O⟩ : Nonempty X := inferInstance
      refine ⟨f.1 O -ᵥ O, Subtype.ext (Equiv.ext fun P => ?_)⟩
      -- `f(O + v) = O + c + v` with `c = f(O) - O`
      rw [trans_apply, ← vsub_vadd P O, lin_spec, hf, vadd_comm, vsub_vadd]
      rfl
    · rintro ⟨c, rfl⟩
      exact lin_eq fun P w => vadd_comm c w P
  · -- `f(t_v(P)) = t_{L(v)}(f(P))`
    intro f v
    rw [mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (Equiv.ext fun P => lin_spec f P v)
  · rintro ⟨g, hg⟩ ⟨h, hh⟩ e
    exact Subtype.ext (aff_ext O e (Eq.trans hg (Eq.symm hh)))
  · exact fun L => ⟨⟨around O L, around_self O L⟩, lin_around O L⟩
  · intro f
    refine ⟨(f.1 O -ᵥ O, (trans K (f.1 O -ᵥ O))⁻¹ * f), ⟨?_, by simp⟩, ?_⟩
    · change (trans K (f.1 O -ᵥ O) : Aff K X).1⁻¹ (f.1 O) = O
      rw [Equiv.Perm.inv_eq_iff_eq, trans_apply, vsub_vadd]
    · rintro ⟨v, h⟩ ⟨hO, rfl⟩
      have hv : (trans K v * h : Aff K X).1 O = v +ᵥ O := congrArg (v +ᵥ ·) hO
      simp only [hv, vadd_vsub, inv_mul_cancel_left]
  · -- the frames
    have hd : HasDim K V (Module.finrank K V) := ⟨hfin, rfl⟩
    have key : ∀ F G : OrderedFrame K X, ∃! f : Aff K X, ∀ i, f.1 (F.1 i) = G.1 i := by
      intro F G
      obtain ⟨⟨f, ⟨hf, hfG⟩, hu⟩, hb⟩ := determined hd F.2 G.1
      have hbij := (hb f hf hfG).2.2.2 ⟨G.2, hd⟩
      exact ⟨⟨Equiv.ofBijective f hbij, hf⟩, hfG, fun g hg =>
        Subtype.ext (DFunLike.coe_injective (hu g.1 ⟨g.2, hg⟩))⟩
    refine ⟨key, ?_, ⟨fun F G => ?_⟩, fun f F h => ?_⟩
    · obtain ⟨O⟩ : Nonempty X := inferInstance
      refine ⟨⟨Fin.cons O fun i => Module.finBasis K V i +ᵥ O, ?_⟩⟩
      simpa [Independent] using (Module.finBasis K V).linearIndependent
    · obtain ⟨f, hf, -⟩ := key F G
      exact ⟨f, Subtype.ext (funext hf)⟩
    · exact (key F F).unique (fun i => congrFun (congrArg Subtype.val h) i) fun _ => rfl
  · intro O c f
    have hneg : (trans K (-c) : Aff K X) = (trans K c)⁻¹ :=
      eq_inv_of_mul_eq_one_left (Subtype.ext (Equiv.ext fun P => neg_vadd_vadd c P))
    constructor
    · intro hf
      refine ⟨(trans K c)⁻¹ * f * trans K c, ?_, by rw [hneg]; group⟩
      change (trans K c : Aff K X).1⁻¹ (f.1 (c +ᵥ O)) = O
      rw [hf]
      exact (Equiv.Perm.inv_eq_iff_eq).2 rfl
    · rintro ⟨h, hO, rfl⟩
      change c +ᵥ h.1 (-c +ᵥ (c +ᵥ O)) = c +ᵥ O
      rw [neg_vadd_vadd, hO]

end Arche.Lessons.First.G1Affine.Group
