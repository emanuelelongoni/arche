import Arche.Lessons.Braids.LinkGroup

/-! # Equivalent diagrams and conjugates of generators

The certificate of `top.knots.group` gives isomorphisms for equivalent diagrams. Here the same
isomorphisms are followed on the generators: the generator of each arc goes to a conjugate of the
generator of an arc. This is the remark on Reidemeister's moves in `grp.braids.link-polynomial`. So
equivalent closed braids have groups `G_β` and `G_γ` with an isomorphism as in part (c) of that atom. -/

namespace Arche.Lessons.Braids.Meridians
open LinkGroupDef LinkGroup Knots.Diagram Knots.KnotGroup Knots.Colouring

variable {A B C : Type}

/-- The isomorphism and its inverse send each generator to a conjugate of a generator. -/
def Mer {D : Code A} {E : Code B} (f : PiD D ≃* PiD E) : Prop :=
  (∀ a, ∃ b, IsConj (gen E b) (f (gen D a))) ∧ ∀ b, ∃ a, IsConj (gen D a) (f.symm (gen E b))

lemma Mer.symm {D : Code A} {E : Code B} {f : PiD D ≃* PiD E} (h : Mer f) : Mer f.symm :=
  ⟨h.2, h.1⟩

lemma half {D : Code A} {E : Code B} {F : Code C} {f : PiD D →* PiD E} {g : PiD E →* PiD F}
    (h : ∀ a, ∃ b, IsConj (gen E b) (f (gen D a))) (k : ∀ a, ∃ b, IsConj (gen F b) (g (gen E a)))
    (a : A) : ∃ b, IsConj (gen F b) (g (f (gen D a))) := by
  obtain ⟨b, hb⟩ := h a
  obtain ⟨c, hc⟩ := k b
  exact ⟨c, hc.trans (g.map_isConj hb)⟩

lemma Mer.trans {D : Code A} {E : Code B} {F : Code C} {f : PiD D ≃* PiD E} {g : PiD E ≃* PiD F}
    (h : Mer f) (k : Mer g) : Mer (f.trans g) :=
  ⟨half (f := f.toMonoidHom) (g := g.toMonoidHom) h.1 k.1,
    half (f := g.symm.toMonoidHom) (g := f.symm.toMonoidHom) k.2 h.2⟩

/-- The generators of `D` are among the ones of `E`, the assignments that respect the relations
correspond by restriction, and each generator of `E` is a conjugate of one that comes from `D`. -/
lemma restrict {D : Code A} {E : Code B} (i : A → B)
    (e : ∀ (T : Type) [Group T], Sol (Knots.KnotGroup.act (G := T)) E ≃ Sol Knots.KnotGroup.act D)
    (proj : ∀ (T : Type) [Group T] (f : Sol (Knots.KnotGroup.act (G := T)) E),
      (e T f).val = f.val ∘ i)
    (con : ∀ b, ∃ a, IsConj (gen E (i a)) (gen E b)) :
    ∃ f : PiD D ≃* PiD E, Mer f := by
  have ok : Valid Knots.KnotGroup.act D (gen E ∘ i) := by
    have := (e (PiD E) ⟨gen E, generators E⟩).2
    rwa [proj] at this
  let u : PiD D →* PiD E := Knots.KnotGroup.lift (gen E ∘ i) ok
  have hu : ∀ a, u (gen D a) = gen E (i a) := fun a => lift_gen ..
  let s := (e (PiD D)).symm ⟨gen D, generators D⟩
  have hs : s.val ∘ i = gen D := by rw [← proj, Equiv.apply_symm_apply]
  let v : PiD E →* PiD D := Knots.KnotGroup.lift s.val s.2
  have hv : ∀ a, v (gen E (i a)) = gen D a := fun a => (lift_gen ..).trans (congrFun hs a)
  have uv : u.comp v = MonoidHom.id _ := by
    have h : (⟨u.comp v ∘ gen E, sound _⟩ : Sol Knots.KnotGroup.act E) = ⟨gen E, generators E⟩ := by
      apply (e _).injective
      apply Subtype.ext
      rw [proj, proj]
      funext a
      exact (congrArg u (hv a)).trans (hu a)
    exact PresentedGroup.ext fun b => congrFun (congrArg Subtype.val h) b
  let f : PiD D ≃* PiD E := u.toMulEquiv v
    (PresentedGroup.ext fun a => (congrArg v (hu a)).trans (hv a)) uv
  refine ⟨f, fun a => ⟨i a, ?_⟩, fun b => ?_⟩
  · change IsConj _ (u (gen D a)); rw [hu]
  · obtain ⟨a, ha⟩ := con b
    refine ⟨a, ?_⟩
    have := v.map_isConj ha
    rw [hv] at this
    exact this

lemma act_conj' {T : Type} [Group T] (s : Bool) (a b : T) : IsConj b (Knots.KnotGroup.act s a b) :=
  isConj_iff.2 ⟨if s then a else a⁻¹, rfl⟩

/-- The arc inside a disc is a conjugate of an arc on its border. -/
lemma inner_conj {T : Type} [Group T] (f : Option A → T) (d : Disc A)
    (h : f none = d.inner Knots.KnotGroup.act (f ∘ some)) (b : Option A) :
    ∃ a, IsConj (f (some a)) (f b) := by
  cases b with
  | some a => exact ⟨a, .refl _⟩
  | none =>
    rw [h]
    cases d with
    | two s x y z => exact ⟨y.label, act_conj' ..⟩
    | three side s t x y z v w => cases side <;> exact ⟨z.label, act_conj' ..⟩

/-- The isomorphisms of `top.knots.group` respect the conjugacy classes of the generators. -/
theorem of_chain {D : Code A} {E : Code B} (h : Chain D E) : ∃ f : PiD D ≃* PiD E, Mer f := by
  induction h with
  | localMoves h =>
    exact restrict id (fun _ _ => Equiv.subtypeEquivRight
      (fun f => (transport conjugation h f).symm)) (by intros; rfl) fun b => ⟨b, .refl _⟩
  | otherCurl s x z _ D =>
    exact restrict id (fun _ _ => (Equiv.subtypeEquivRight
      (other_one conjugation s x z D)).symm) (by intros; rfl) fun b => ⟨b, .refl _⟩
  | otherSlide s t x y z v w D =>
    have e (side : Bool) : ∃ f : PiD (.slide side s t x y z v w :: D) ≃*
        PiD (backward side s t x y z v w D), Mer f :=
      restrict some (fun _ _ => backEquiv conjugation side s t x y z v w D) (by intros; rfl)
        (inner_conj _ (.three side s t x y z v w) ((expanded ..).1
          ((backwards_iff conjugation side s t x y z v w D _).1 (generators _))).2)
    obtain ⟨g, hg⟩ : ∃ f : PiD (.slide true s t x y z v w :: D) ≃*
        PiD (.slide false s t x y z v w :: D), Mer f :=
      restrict id (fun _ _ => Equiv.subtypeEquivRight (fun f =>
        (transport conjugation (.rel _ _ (.disc (.three ..) D)) f).symm)) (by intros; rfl)
        fun b => ⟨b, .refl _⟩
    obtain ⟨f, hf⟩ := e true
    obtain ⟨k, hk⟩ := e false
    exact ⟨_, (hf.symm.trans hg).trans hk⟩
  | join => exact restrict id (fun _ _ => Equiv.subtypeEquivRight
      (fun _ => by simp [cons_valid, holds])) (by intros; rfl) fun b => ⟨b, .refl _⟩
  | curl => exact restrict id (fun _ _ => Equiv.subtypeEquivRight
      (fun _ => by rw [cons_valid, cons_valid]; rfl)) (by intros; rfl) fun b => ⟨b, .refl _⟩
  | expose d D =>
    exact restrict some (fun _ _ => (expose _ d D).symm) (by intros; rfl)
      (inner_conj _ d ((expanded ..).1 (generators _)).2)
  | split D x =>
    obtain ⟨f, hf⟩ := restrict (D := D.map (Patch.rename (collapse x.label)))
      (E := .straight ⟨none, x.component⟩ (x.rename some) :: D) some
      (fun _ _ => (subdivision _ D x).symm) (by intros; rfl) (fun b => by
        cases b with
        | some a => exact ⟨a, .refl _⟩
        | none =>
          have v := generators (.straight ⟨none, x.component⟩ (x.rename some) :: D)
          have : gen (.straight ⟨none, x.component⟩ (x.rename some) :: D) none =
            gen (.straight ⟨none, x.component⟩ (x.rename some) :: D) (some x.label) :=
              ((cons_valid ..).1 v).1
          exact ⟨x.label, by rw [this]⟩)
    exact ⟨_, hf.symm⟩
  | rename D e =>
    refine restrict e (fun T _ => Equiv.subtypeEquiv
      (Equiv.arrowCongr e.symm (Equiv.refl T)) ?_) (by intros; rfl)
      fun b => ⟨e.symm b, by rw [Equiv.apply_symm_apply]⟩
    intro f
    exact rename_valid ..
  | symm _ i => exact ⟨_, i.choose_spec.symm⟩
  | trans _ _ i j => exact ⟨_, i.choose_spec.trans j.choose_spec⟩

/-- If the closed braids of two words are equivalent diagrams, there is an isomorphism `G_β → G_γ`
that sends each `x_i` to a conjugate of some `x_j`. -/
theorem respects_of_chain {n n' m m' : ℕ} {w : Fin m → Fin (n - 1) × Bool}
    {w' : Fin m' → Fin (n' - 1) × Bool} {c : Piece m n → ℕ} {c' : Piece m' n' → ℕ}
    (h : Chain (closed c w) (closed c' w')) :
    ∃ f : G (Jones.braid w) ≃* G (Jones.braid w'), Respects f := by
  obtain ⟨g, hg, -⟩ := of_chain h
  refine ⟨((iso c w).symm.trans g).trans (iso c' w'), fun i => ?_⟩
  obtain ⟨a, ha⟩ := hg (0, i)
  obtain ⟨j, hj⟩ := iso_conj c' w' a
  refine ⟨j, ?_⟩
  have e : (iso c w).symm (x _ i) = (gen (closed c w) (0, i))⁻¹ := by
    rw [MulEquiv.symm_apply_eq, map_inv, iso_left, inv_inv]
  have k := hj.trans ((iso c' w').toMonoidHom.map_isConj ha)
  change IsConj _ (iso c' w' (g ((iso c w).symm (x _ i))))
  rw [e, map_inv, map_inv]
  obtain ⟨y, hy⟩ := isConj_iff.1 k
  refine isConj_iff.2 ⟨y, ?_⟩
  change _ = (((iso c' w').toMonoidHom) (g (gen (closed c w) (0, i))))⁻¹
  rw [← hy]; group

end Arche.Lessons.Braids.Meridians
