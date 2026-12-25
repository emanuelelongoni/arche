import Arche.Lessons.Actions.KernelQuotient
import Arche.Lessons.CertFour.LinBasics.Centre

namespace Arche.Lessons.CertFour.LinBasics.KernelOnLines

open Matrix Module MulAction Shared

variable {F : Type*} [Field F] {n : ℕ}

/-- The points of `P^{n-1}(F)`: the one-dimensional subspaces of `F^n`. -/
abbrev Points (F : Type*) [Field F] (n : ℕ) := Subspaces F n 1

/-- The point `⟨v⟩` spanned by a non-zero vector. -/
def point (v : Fin n → F) (hv : v ≠ 0) : Points F n := ⟨F ∙ v, finrank_span_singleton hv⟩

theorem image_ne_zero (g : GL (Fin n) F) {v : Fin n → F} (hv : v ≠ 0) : g.val *ᵥ v ≠ 0 :=
  fun h => hv (mulVec_injective g (h.trans (mulVec_zero _).symm))

/-- Every point is `⟨v⟩` for some `v`. -/
theorem exists_vector (L : Points F n) : ∃ v hv, L = point v hv := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.mp L.2
  refine ⟨v.1, fun z => hv (Subtype.ext z), Subtype.ext (le_antisymm ?_ ?_)⟩
  · intro w hw
    obtain ⟨c, hc⟩ := h ⟨w, hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr v.2

/-- `⟨gv⟩` depends only on `⟨v⟩`: `g(cv) = c(gv)` spans the same line. -/
theorem well_defined (g : GL (Fin n) F) {v w : Fin n → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : point v hv = point w hw) :
    point (g.val *ᵥ v) (image_ne_zero g hv) = point (g.val *ᵥ w) (image_ne_zero g hw) := by
  have mem : w ∈ F ∙ v := by
    rw [show (F ∙ v) = F ∙ w from congrArg Subtype.val h]
    exact Submodule.mem_span_singleton_self w
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp mem
  have hc : c ≠ 0 := by rintro rfl; exact hw (zero_smul F v)
  refine Subtype.ext ?_
  change (F ∙ g.val *ᵥ v) = F ∙ g.val *ᵥ (c • v)
  rw [mulVec_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- The rule of the action on points. -/
theorem smul_point (g : GL (Fin n) F) (v : Fin n → F) (hv : v ≠ 0) :
    g • point v hv = point (g.val *ᵥ v) (image_ne_zero g hv) := by
  refine Subtype.ext ?_
  change (F ∙ v).map g.val.mulVecLin = _
  rw [Submodule.map_span, Set.image_singleton]
  rfl

/-- `g` fixes every point exactly when it is scalar. -/
theorem fixes_iff (hn : 1 ≤ n) (g : GL (Fin n) F) :
    (∀ L : Points F n, g • L = L) ↔ ∃ a : Fˣ, g.val = a.val • 1 := by
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofBijective g.val.mulVecLin ⟨mulVec_injective g, fun v =>
      ⟨(g⁻¹).val *ᵥ v, by
        rw [mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mulVec]⟩⟩
  calc (∀ L : Points F n, g • L = L)
      ↔ ∀ L : Submodule F (Fin n → F), finrank F L = 1 → L.map e.toLinearMap = L :=
        ⟨fun h L hL => congrArg Subtype.val (h ⟨L, hL⟩), fun h L => Subtype.ext (h L.1 L.2)⟩
    _ ↔ ∃ a : Fˣ, ∀ v, e v = a.val • v := LinesFixed.lines hn e
    _ ↔ ∃ a : Fˣ, g.val = a.val • 1 := by
        refine exists_congr fun a => ⟨fun h => ?_, fun h v => ?_⟩
        · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
          change g.val *ᵥ v = (a.val • 1 : Matrix (Fin n) (Fin n) F) *ᵥ v
          rw [smul_mulVec, one_mulVec]
          exact h v
        · change g.val *ᵥ v = _
          rw [h, smul_mulVec, one_mulVec]

/-- The quotient by the kernel of an action acts, and only the identity acts trivially. -/
theorem descend {G X : Type*} [Group G] [MulAction G X] (K : Subgroup G) [K.Normal]
    (h : (toPermHom G X).ker = K) :
    ∃ f : G ⧸ K →* Equiv.Perm X, (∀ g : G, f g = toPermHom G X g) ∧ Function.Injective f := by
  subst h
  obtain ⟨f, rule, inj, _⟩ := Actions.KernelQuotient.direct G X
  exact ⟨f, rule, inj⟩

/-- grp.linear.kernel-on-lines.proof-eigenvectors-with-different-eigenvalues-add-badly.

For `n ≥ 1`: every point of `P^{n-1}(F)` is some `⟨v⟩`; `g · ⟨v⟩ = ⟨gv⟩` is an action of `GL_n(F)`;
`g` fixes every point exactly when it is scalar; the kernel of the action is `Z(GL_n(F))`; and
`PGL_n(F) = GL_n(F)/Z(GL_n(F))` acts faithfully on the points by `gZ · ⟨v⟩ = ⟨gv⟩`. -/
theorem kernel (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ L : Points F n, ∃ v hv, L = point v hv) ∧
    (∃ act : MulAction (GL (Fin n) F) (Points F n),
      (∀ g v hv, act.toSMul.smul g (point v hv) = point (g.val *ᵥ v) (image_ne_zero g hv)) ∧
      (∀ g, (∀ L, act.toSMul.smul g L = L) ↔ ∃ a : F, g.val = a • 1) ∧
      (@toPermHom (GL (Fin n) F) (Points F n) _ act).ker = Subgroup.center (GL (Fin n) F)) ∧
    ∃ act : MulAction (GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)) (Points F n),
      (∀ (g : GL (Fin n) F) v hv,
        act.toSMul.smul (g : GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)) (point v hv) =
          point (g.val *ᵥ v) (image_ne_zero g hv)) ∧
      ∀ q, (∀ L, act.toSMul.smul q L = L) → q = 1 := by
  have ker : (toPermHom (GL (Fin n) F) (Points F n)).ker = Subgroup.center (GL (Fin n) F) := by
    ext g
    rw [MonoidHom.mem_ker, (Centre.byTransvections F n hn).1.1 g, ← fixes_iff hn g]
    exact ⟨fun h L => DFunLike.congr_fun h L, fun h => Equiv.ext h⟩
  refine ⟨exists_vector, ⟨subspaceAction, smul_point, fun g => (fixes_iff hn g).trans ?_, ker⟩, ?_⟩
  · refine ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨Units.mk0 a ?_, h⟩⟩
    rintro rfl
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have ne := g.det_ne_zero
    rw [h, zero_smul, det_zero] at ne
    exact ne rfl
  · -- the quotient by the kernel acts faithfully
    obtain ⟨f, rule, inj⟩ := descend _ ker
    refine ⟨MulAction.compHom _ f, fun g v hv => ?_, fun q h => inj ?_⟩
    · exact (DFunLike.congr_fun (rule g) _).trans (smul_point g v hv)
    · rw [map_one]
      exact Equiv.ext h

end Arche.Lessons.CertFour.LinBasics.KernelOnLines
