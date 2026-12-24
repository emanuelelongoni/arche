import Arche.Lessons.LieAlgebras.Semisimple

namespace Arche.Lessons.LieRepresentations.Converse

open LieAlgebra LieModule Module
open Arche.Lessons.LieAlgebras.Semisimple (NoSolvable Split)
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

variable (L) in
/-- In every representation of finite dimension every invariant subspace has an invariant
complement. -/
def EverythingSplits : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (U : LieSubmodule ℂ L V), ∃ W : LieSubmodule ℂ L V, IsCompl U W

/-- The plane, in the universe of `L`. -/
abbrev Plane : Type u := ULift.{u} (ℂ × ℂ)

/-- The operator with `e₁ ↦ 0` and `e₂ ↦ e₁`. -/
def shift : End ℂ Plane.{u} where
  toFun v := ⟨(v.down.2, 0)⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

/-- The representation on the plane with `x e₁ = 0` and `x e₂ = l(x) e₁`. -/
def action (l : L →ₗ[ℂ] ℂ) (h : ∀ x y : L, l ⁅x, y⁆ = 0) : L →ₗ⁅ℂ⁆ End ℂ Plane.{u} :=
  { l.smulRight shift with
    map_lie' := fun {x y} => by
      change l ⁅x, y⁆ • shift = ⁅l x • shift, l y • shift⁆
      rw [h, zero_smul, LieRing.of_associative_ring_bracket, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_comm (l y), sub_self] }

/-- If every representation splits, a linear map that is zero on all brackets is zero. -/
lemma functional (H : EverythingSplits L) (l : L →ₗ[ℂ] ℂ) (h : ∀ x y : L, l ⁅x, y⁆ = 0) :
    l = 0 := by
  let _ : LieRingModule L Plane.{u} := LieRingModule.compLieHom _ (action l h)
  have : LieModule ℂ L Plane.{u} := LieModule.compLieHom _ (action l h)
  have act (x : L) (v : Plane.{u}) : ⁅x, v⁆ = ⟨(l x * v.down.2, 0)⟩ := by
    change l x • shift v = _
    ext <;> simp [shift]
  let U : LieSubmodule ℂ L Plane.{u} :=
    { carrier := {v | v.down.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {v w} hv hw => by
        change v.down.2 + w.down.2 = 0
        rw [show v.down.2 = 0 from hv, show w.down.2 = 0 from hw, add_zero]
      smul_mem' := fun c v hv => by
        change c * v.down.2 = 0
        rw [show v.down.2 = 0 from hv, mul_zero]
      lie_mem := fun {x v} _ => by
        change (⁅x, v⁆ : Plane.{u}).down.2 = 0
        rw [act] }
  obtain ⟨W, hW⟩ := H Plane.{u} U
  have m : (⟨(0, 1)⟩ : Plane.{u}) ∈ U ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨a, ha, v, hv, e⟩ := (LieSubmodule.mem_sup _ _ _).mp m
  have v2 : v.down.2 = 1 := by
    have t := congrArg (fun p : Plane.{u} => p.down.2) e
    change a.down.2 + v.down.2 = 1 at t
    rwa [show a.down.2 = 0 from ha, zero_add] at t
  ext x
  have hx : ⁅x, v⁆ ∈ U ⊓ W := ⟨by change (⁅x, v⁆ : Plane.{u}).down.2 = 0; rw [act], W.lie_mem hv⟩
  rw [hW.inf_eq_bot] at hx
  have z : ⁅x, v⁆ = 0 := hx
  rw [act, v2, mul_one] at z
  exact congrArg (fun p : Plane.{u} => p.down.1) z

/-- Step 1. The Lie algebra is spanned by its brackets. -/
lemma perfect (H : EverythingSplits L) : ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ = ⊤ := by
  by_contra ne
  have ne' : (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule < ⊤ :=
    lt_top_iff_ne_top.mpr fun e => ne (LieSubmodule.toSubmodule_injective e)
  obtain ⟨l, hl, le⟩ := Submodule.exists_le_ker_of_lt_top _ ne'
  exact hl (functional H l fun x y => le (LieSubmodule.lie_mem_lie
    (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)))

/-- Two complementary ideals commute. -/
lemma cross {I W : LieIdeal ℂ L} (h : I ⊓ W = ⊥) {a w : L} (ha : a ∈ I) (hw : w ∈ W) :
    ⁅w, a⁆ = 0 := by
  rw [← LieSubmodule.mem_bot (R := ℂ) (L := L), ← h]
  exact ⟨lie_mem_right ℂ L I w a ha, lie_mem_left ℂ L W w a hw⟩

/-- An ideal of a direct summand is an ideal of the whole algebra. -/
def lift (I W : LieIdeal ℂ L) (h : IsCompl I W) (J : LieIdeal ℂ I) : LieIdeal ℂ L where
  toSubmodule := J.toSubmodule.map I.toSubmodule.subtype
  lie_mem := by
    rintro x _ ⟨y, hy, rfl⟩
    have hx : x ∈ I ⊔ W := by rw [h.sup_eq_top]; trivial
    obtain ⟨a, ha, w, hw, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
    refine ⟨⁅(⟨a, ha⟩ : I), y⁆, J.lie_mem hy, ?_⟩
    change ⁅a, (y : L)⁆ = ⁅a + w, (y : L)⁆
    rw [add_lie, cross h.inf_eq_bot y.property hw, add_zero]

/-- Step 2. A minimal ideal with a complement is a simple Lie algebra if `L = [L,L]`. -/
lemma simple (hp : ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ = ⊤) (I W : LieIdeal ℂ L)
    (h : IsCompl I W) (hI : IsAtom I) : IsSimple ℂ I where
  eq_bot_or_eq_top J := by
    have le : lift I W h J ≤ I := by
      rintro _ ⟨y, -, rfl⟩
      exact y.property
    refine (hI.le_iff.mp le).imp (fun e => ?_) fun e => ?_
    · apply eq_bot_iff.mpr
      intro y hy
      have m : (y : L) ∈ lift I W h J := ⟨y, hy, rfl⟩
      rw [e] at m
      exact Subtype.ext m
    · apply eq_top_iff.mpr
      intro y _
      have m : (y : L) ∈ lift I W h J := by rw [e]; exact y.property
      obtain ⟨z, hz, ez⟩ := m
      exact (Subtype.ext ez : z = y) ▸ hz
  non_abelian ab := by
    -- All brackets lie in the complement.
    have le : (⊤ : LieIdeal ℂ L) ≤ W := by
      rw [← hp]
      refine (LieSubmodule.lie_le_iff _ _ _).mpr fun x _ y _ => ?_
      have hx : x ∈ I ⊔ W := by rw [h.sup_eq_top]; trivial
      have hy : y ∈ I ⊔ W := by rw [h.sup_eq_top]; trivial
      obtain ⟨a, ha, w, hw, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
      obtain ⟨b, hb, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hy
      have ab0 : ⁅a, b⁆ = 0 := congrArg Subtype.val (ab.trivial ⟨a, ha⟩ ⟨b, hb⟩)
      rw [add_lie, lie_add, ab0, zero_add]
      exact add_mem (lie_mem_right ℂ L W a v hv) (lie_mem_left ℂ L W w _ hw)
    apply hI.1
    rw [← h.inf_eq_bot, top_le_iff.mp le, inf_top_eq]

variable [FiniteDimensional ℂ L]

/-- Step 2. The induction on the dimension: every ideal is a direct sum of simple ideals. -/
lemma decompose (H : EverythingSplits L) (n : ℕ) :
    ∀ M : LieIdeal ℂ L, finrank ℂ M = n → Split M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hn
    by_cases h0 : M = ⊥
    · exact h0 ▸ .empty
    by_cases atom : IsAtom M
    · obtain ⟨W, hW⟩ := H L M
      exact .single M (simple (perfect H) M W hW atom)
    obtain ⟨U, lt, ne⟩ : ∃ U < M, U ≠ ⊥ := by
      by_contra h
      push Not at h
      exact atom ⟨h0, h⟩
    obtain ⟨W, hW⟩ := H L U
    have meet : Disjoint U (W ⊓ M) := hW.disjoint.mono_right inf_le_left
    have join : U ⊔ W ⊓ M = M := by
      rw [← sup_inf_assoc_of_le _ lt.le, hW.sup_eq_top, top_inf_eq]
    have lt' : W ⊓ M < M := by
      refine lt_of_le_of_ne inf_le_right fun e => ne ?_
      rw [e] at meet
      exact disjoint_self.mp (meet.mono_right lt.le)
    have d₁ := Submodule.finrank_lt_finrank_of_lt (s := U.toSubmodule) (t := M.toSubmodule) lt
    have d₂ := Submodule.finrank_lt_finrank_of_lt (s := (W ⊓ M).toSubmodule)
      (t := M.toSubmodule) lt'
    exact join ▸ .join U (W ⊓ M) meet (ih _ (hn ▸ d₁) U rfl) (ih _ (hn ▸ d₂) (W ⊓ M) rfl)

/-- ring.lie-representations.converse.proof. If all representations of finite dimension split,
the Lie algebra has no solvable ideal except zero. -/
theorem converse (H : EverythingSplits L) : NoSolvable L :=
  (Arche.Lessons.LieAlgebras.Semisimple.equivalence.out 1 3).mpr (decompose H _ ⊤ rfl)

end Arche.Lessons.LieRepresentations.Converse
