import Arche.Lessons.GroupProofs.FreeProducts1.Evaluate

/-! The free product of two groups: the universal property, the group `G ∗ H` of reduced sequences,
and the passage between two groups and a family with two members. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.TwoFactors

open Shared Diamond Evaluate

universe u v w x
variable (G : Type u) (H : Type v)

/-- The family with the two members `G` (at `true`) and `H` (at `false`), lifted to one universe. -/
def Fam : Bool → Type max u v
  | true => ULift.{v} G
  | false => ULift.{u} H

variable [Group G] [Group H]

instance : ∀ b, Group (Fam G H b)
  | true => inferInstanceAs (Group (ULift.{v} G))
  | false => inferInstanceAs (Group (ULift.{u} H))

/-- `G ∗ H`: the group of reduced sequences with letters from `G` and `H`. -/
abbrev FreeProd : Type max u v := Red (Fam G H)

variable {G H}

/-- A letter of `G`. -/
def letG (g : G) : Letter (Fam G H) := ⟨true, ULift.up g⟩

/-- A letter of `H`. -/
def letH (h : H) : Letter (Fam G H) := ⟨false, ULift.up h⟩

/-- The canonical map of `G` into `G ∗ H`. -/
noncomputable def inG : G →* FreeProd G H :=
  (iotaHom (G := Fam G H) true).comp (MulEquiv.ulift.{u, v} (α := G)).symm.toMonoidHom

/-- The canonical map of `H` into `G ∗ H`. -/
noncomputable def inH : H →* FreeProd G H :=
  (iotaHom (G := Fam G H) false).comp (MulEquiv.ulift.{v, u} (α := H)).symm.toMonoidHom

theorem inG_val {g : G} (h : g ≠ 1) : (inG g : FreeProd G H).1 = [letG g] :=
  iota_of_ne (G := Fam G H) (i := true) (g := ULift.up g) fun e => h (congrArg ULift.down e)

theorem inH_val {h : H} (hh : h ≠ 1) : (inH h : FreeProd G H).1 = [letH h] :=
  iota_of_ne (G := Fam G H) (i := false) (g := ULift.up h) fun e => hh (congrArg ULift.down e)

theorem letG_ne_one {g : G} : (letG g : Letter (Fam G H)).2 ≠ 1 ↔ g ≠ 1 :=
  not_congr ⟨fun e => congrArg ULift.down e, fun e => congrArg ULift.up e⟩

theorem letH_ne_one {h : H} : (letH h : Letter (Fam G H)).2 ≠ 1 ↔ h ≠ 1 :=
  not_congr ⟨fun e => congrArg ULift.down e, fun e => congrArg ULift.up e⟩

theorem inG_eq_rho (g : G) : (inG g : FreeProd G H) = rho [letG g] := iota_eq_rho _ _

theorem inH_eq_rho (h : H) : (inH h : FreeProd G H) = rho [letH h] := iota_eq_rho _ _

/-- The commutator of an element of `G` and an element of `H`, as a sequence of four terms. -/
theorem commutator_eq_rho (g : G) (h : H) :
    inG g * inH h * (inG g)⁻¹ * (inH h)⁻¹ = rho [letG g, letH h, letG g⁻¹, letH h⁻¹] := by
  rw [← map_inv, ← map_inv, inG_eq_rho, inG_eq_rho, inH_eq_rho, inH_eq_rho, ← rho_append,
    ← rho_append, ← rho_append]
  rfl

theorem isReduced_commutator {g : G} {h : H} (hg : g ≠ 1) (hh : h ≠ 1) :
    IsReduced [letG g, letH h, letG g⁻¹, letH h⁻¹] := by
  rw [isReduced_iff]
  simp only [List.forall_mem_cons, letG_ne_one, letH_ne_one]
  simp [hg, hh, letG, letH]

/-- The universal property of a free product of two groups, for test groups in the universe `x`. -/
def IsFreeProduct₂ {P : Type w} [Group P] (jG : G →* P) (jH : H →* P) : Prop :=
  ∀ (K : Type x) [Group K] (fG : G →* K) (fH : H →* K),
    ∃! F : P →* K, F.comp jG = fG ∧ F.comp jH = fH

/-- Two homomorphisms as a family. -/
def pair {P : Type w} [Group P] (jG : G →* P) (jH : H →* P) : ∀ b, Fam G H b →* P
  | true => jG.comp (MulEquiv.ulift.{u, v} (α := G)).toMonoidHom
  | false => jH.comp (MulEquiv.ulift.{v, u} (α := H)).toMonoidHom

section
variable {P : Type w} [Group P] {jG : G →* P} {jH : H →* P}

theorem comp_pair {K : Type x} [Group K] (F : P →* K) (f : ∀ b, Fam G H b →* K) :
    (∀ b, F.comp (pair jG jH b) = f b) ↔
      F.comp jG = (f true).comp (MulEquiv.ulift.{u, v} (α := G)).symm.toMonoidHom ∧
      F.comp jH = (f false).comp (MulEquiv.ulift.{v, u} (α := H)).symm.toMonoidHom := by
  constructor
  · intro h
    rw [← h true, ← h false]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩ (_ | _)
    · exact MonoidHom.ext fun z => DFunLike.congr_fun h₂ z.down
    · exact MonoidHom.ext fun z => DFunLike.congr_fun h₁ z.down

/-- The universal property for two groups is the one for the family with two members. -/
theorem isFreeProduct₂_iff :
    IsFreeProduct₂.{u, v, w, x} jG jH ↔ IsFreeProduct.{0, max u v, w, x} (pair jG jH) := by
  constructor
  · intro h K _ f
    simp only [comp_pair]
    exact h K _ _
  · intro h K _ fG fH
    have := h K (pair fG fH)
    simp only [comp_pair] at this
    exact this

theorem IsFreeProduct₂.lower (h : IsFreeProduct₂.{u, v, w, max x u v w} jG jH) :
    IsFreeProduct₂.{u, v, w, x} jG jH :=
  isFreeProduct₂_iff.2 (IsFreeProduct.lower.{0, max u v, w, x} (isFreeProduct₂_iff.1 h))

theorem IsFreeProduct₂.symm (h : IsFreeProduct₂.{u, v, w, x} jG jH) :
    IsFreeProduct₂.{v, u, w, x} jH jG := fun K _ fH fG => by
  simpa only [and_comm] using h K fG fH

/-- The isomorphism of `G ∗ H` with any free product. -/
noncomputable def iso₂ (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) : FreeProd G H ≃* P :=
  iso (isFreeProduct₂_iff.1 h)

theorem iso₂_inG (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) (g : G) :
    iso₂ h (inG g) = jG g := iso_iota (isFreeProduct₂_iff.1 h) true (ULift.up g)

theorem iso₂_inH (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) (g : H) :
    iso₂ h (inH g) = jH g := iso_iota (isFreeProduct₂_iff.1 h) false (ULift.up g)

/-- A free product of two groups is generated by the two images. -/
theorem generate₂ (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) :
    Subgroup.closure (Set.range jG ∪ Set.range jH) = ⊤ := by
  rw [eq_top_iff, ← generate (isFreeProduct₂_iff.1 h), Subgroup.closure_le]
  intro z hz
  obtain ⟨b, g, rfl⟩ := Set.mem_iUnion.1 hz
  cases b
  · exact Subgroup.subset_closure (.inr ⟨g.down, rfl⟩)
  · exact Subgroup.subset_closure (.inl ⟨g.down, rfl⟩)

end

theorem pair_in : pair (inG (G := G) (H := H)) inH = iotaHom := by
  funext b
  cases b <;> rfl

/-- `G ∗ H` is a free product of `G` and `H`. -/
theorem isFreeProduct₂_red : IsFreeProduct₂.{u, v, max u v, x} (inG (G := G) (H := H)) inH := by
  rw [isFreeProduct₂_iff, pair_in]
  exact isFreeProduct_red.{0, max u v, x}

/-- The terms of a sequence that come from `G`, in order. -/
def partG : Sequence (Fam G H) → List G
  | [] => []
  | ⟨true, g⟩ :: s => ULift.down g :: partG s
  | ⟨false, _⟩ :: s => partG s

/-- Evaluating with the identity of `G` and the trivial homomorphism of `H` multiplies the terms from
`G`. -/
theorem val_partG (s : Sequence (Fam G H)) :
    val (pair (MonoidHom.id G) (1 : H →* G)) s = (partG s).prod := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    obtain ⟨b, g⟩ := l
    have : val (pair (MonoidHom.id G) (1 : H →* G)) (⟨b, g⟩ :: s) =
        pair (MonoidHom.id G) (1 : H →* G) b g * val (pair (MonoidHom.id G) (1 : H →* G)) s := by
      simp [val]
    rw [this, ih]
    cases b
    · exact one_mul _
    · exact (List.prod_cons (a := ULift.down g) (l := partG s)).symm

/-- A homomorphism on `G ∗ H` that is the identity on `G` and trivial on `H` sends a reduced sequence
to the product, in order, of its terms from `G`. -/
theorem retraction_formula {r : FreeProd G H →* G} (h₁ : r.comp inG = MonoidHom.id G)
    (h₂ : r.comp inH = 1) (z : FreeProd G H) : r z = (partG z.1).prod := by
  have : r = eval (pair (MonoidHom.id G) (1 : H →* G)) := eval_unique _ fun b => by
    rw [← pair_in, (comp_pair r (pair (MonoidHom.id G) (1 : H →* G))).2 ⟨h₁, h₂⟩ b]
  rw [this, eval_apply, val_partG]

end Arche.Lessons.GroupProofs.FreeProducts1.TwoFactors
