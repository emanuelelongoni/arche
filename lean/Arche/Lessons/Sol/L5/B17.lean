import Mathlib

/-!
# Worked solutions: representations and Maschke's theorem, exercises 3 to 10
-/

namespace Arche.Lessons.Sol.L5.B17

open Equiv
open scoped commutatorElement

/-! ### `S₃` permuting coordinates -/

/-- `S₃` permuting the coordinates of `F³`: `σ · e_i = e_{σ i}`. -/
def permRep (F : Type*) [Field F] : Representation F (Perm (Fin 3)) (Fin 3 → F) where
  toFun σ := LinearMap.funLeft F F σ.symm
  map_one' := by
    apply LinearMap.ext; intro v; funext i; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro v; funext i; rfl

lemma permRep_apply {F : Type*} [Field F] (σ : Perm (Fin 3)) (v : Fin 3 → F) (i : Fin 3) :
    permRep F σ v i = v (σ.symm i) := rfl

/-- The line of constant vectors. -/
def lineL (F : Type*) [Field F] : Submodule F (Fin 3 → F) := Submodule.span F {![1, 1, 1]}

/-- The plane of vectors of coordinate sum zero. -/
def planeS (F : Type*) [Field F] : Submodule F (Fin 3 → F) where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply] at ha hb ⊢
    linear_combination ha + hb
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
    linear_combination c * ha

lemma mem_planeS {F : Type*} [Field F] (v : Fin 3 → F) : v ∈ planeS F ↔ v 0 + v 1 + v 2 = 0 :=
  Iff.rfl

lemma mem_lineL {F : Type*} [Field F] (v : Fin 3 → F) :
    v ∈ lineL F ↔ v 0 = v 1 ∧ v 1 = v 2 := by
  rw [lineL, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [h1, h2]

/-- Invariance of a subspace under a representation. -/
def Inv {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (U : Submodule F V) : Prop :=
  ∀ g, ∀ v ∈ U, ρ g v ∈ U

lemma inv_lineL (F : Type*) [Field F] : Inv (permRep F) (lineL F) := by
  intro g v hv
  rw [mem_lineL] at hv
  have : ∀ i, v i = v 0 := by
    intro i; fin_cases i
    · rfl
    · exact hv.1.symm
    · exact (hv.1.trans hv.2).symm
  rw [mem_lineL]
  simp only [permRep_apply]
  rw [this (g.symm 0), this (g.symm 1), this (g.symm 2)]
  exact ⟨rfl, rfl⟩

lemma inv_planeS (F : Type*) [Field F] : Inv (permRep F) (planeS F) := by
  intro g v hv
  rw [mem_planeS] at hv ⊢
  have h := Equiv.sum_comp g.symm v
  simp only [Fin.sum_univ_three] at h
  simp only [permRep_apply]
  rw [h, hv]

lemma planeS_le_of_not_le {F : Type*} [Field F] (U : Submodule F (Fin 3 → F))
    (hU : Inv (permRep F) U) (h : ¬ U ≤ lineL F) : planeS F ≤ U := by
  obtain ⟨v, hvU, hvL⟩ := SetLike.not_le_iff_exists.mp h
  rw [mem_lineL, not_and_or] at hvL
  have s01 : ∀ w ∈ U, (![w 1, w 0, w 2] : Fin 3 → F) ∈ U := by
    intro w hw
    have := hU (swap 0 1) w hw
    convert this using 1
    funext i; fin_cases i <;> simp [permRep_apply, swap_apply_def]
  have s12 : ∀ w ∈ U, (![w 0, w 2, w 1] : Fin 3 → F) ∈ U := by
    intro w hw
    have := hU (swap 1 2) w hw
    convert this using 1
    funext i; fin_cases i <;> simp [permRep_apply, swap_apply_def]
  have s02 : ∀ w ∈ U, (![w 2, w 1, w 0] : Fin 3 → F) ∈ U := by
    intro w hw
    have := hU (swap 0 2) w hw
    convert this using 1
    funext i; fin_cases i <;> simp [permRep_apply, swap_apply_def]
  have a_of_b : (![0, 1, -1] : Fin 3 → F) ∈ U → (![1, -1, 0] : Fin 3 → F) ∈ U := by
    intro hb
    have := U.neg_mem (s02 _ hb)
    convert this using 1
    funext i; fin_cases i <;> simp
  have b_of_a : (![1, -1, 0] : Fin 3 → F) ∈ U → (![0, 1, -1] : Fin 3 → F) ∈ U := by
    intro ha
    have := U.neg_mem (s02 _ ha)
    convert this using 1
    funext i; fin_cases i <;> simp
  have both : (![1, -1, 0] : Fin 3 → F) ∈ U ∧ (![0, 1, -1] : Fin 3 → F) ∈ U := by
    rcases hvL with h01 | h12
    · have hd : v 0 - v 1 ≠ 0 := sub_ne_zero.mpr h01
      have e : v - ![v 1, v 0, v 2] = (v 0 - v 1) • ![1, -1, 0] := by
        funext i; fin_cases i <;> simp
      have ha : (![1, -1, 0] : Fin 3 → F) ∈ U := by
        have := U.smul_mem (v 0 - v 1)⁻¹ (U.sub_mem hvU (s01 v hvU))
        rwa [e, smul_smul, inv_mul_cancel₀ hd, one_smul] at this
      exact ⟨ha, b_of_a ha⟩
    · have hd : v 1 - v 2 ≠ 0 := sub_ne_zero.mpr h12
      have e : v - ![v 0, v 2, v 1] = (v 1 - v 2) • ![0, 1, -1] := by
        funext i; fin_cases i <;> simp
      have hb : (![0, 1, -1] : Fin 3 → F) ∈ U := by
        have := U.smul_mem (v 1 - v 2)⁻¹ (U.sub_mem hvU (s12 v hvU))
        rwa [e, smul_smul, inv_mul_cancel₀ hd, one_smul] at this
      exact ⟨a_of_b hb, hb⟩
  intro s hs
  rw [mem_planeS] at hs
  have : s = s 0 • ![1, -1, 0] + (-(s 2)) • ![0, 1, -1] := by
    funext i; fin_cases i <;> simp
    linear_combination hs
  rw [this]
  exact U.add_mem (U.smul_mem _ both.1) (U.smul_mem _ both.2)

/-- The invariant subspaces are `0`, `L`, `S` and the whole space, over every field. -/
lemma classify {F : Type*} [Field F] (U : Submodule F (Fin 3 → F)) (hU : Inv (permRep F) U) :
    U = ⊥ ∨ U = lineL F ∨ U = planeS F ∨ U = ⊤ := by
  by_cases h : U ≤ lineL F
  · have : U = ⊥ ∨ U = lineL F := by
      by_cases h0 : U = ⊥
      · exact Or.inl h0
      · right
        obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp h0
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h hu)
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hu0 hc.symm
        refine le_antisymm h ?_
        rw [lineL, Submodule.span_singleton_le_iff_mem]
        have := U.smul_mem c⁻¹ hu
        rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    rcases this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · have hS := planeS_le_of_not_le U hU h
    by_cases h2 : U ≤ planeS F
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h2 hS)))
    · right; right; right
      obtain ⟨u, hu, huS⟩ := SetLike.not_le_iff_exists.mp h2
      rw [mem_planeS] at huS
      rw [eq_top_iff]
      intro x _
      set t := (x 0 + x 1 + x 2) / (u 0 + u 1 + u 2) with ht
      have hx : x - t • u ∈ planeS F := by
        rw [mem_planeS]
        have : t * (u 0 + u 1 + u 2) = x 0 + x 1 + x 2 := by
          rw [ht]; exact div_mul_cancel₀ _ huS
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -this
      have := U.add_mem (hS hx) (U.smul_mem t hu)
      rwa [sub_add_cancel] at this

lemma lineL_ne_bot (F : Type*) [Field F] : lineL F ≠ ⊥ := by
  intro h
  have : (![1, 1, 1] : Fin 3 → F) ∈ lineL F := Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_bot] at this
  have := congr_fun this 0
  simp at this

lemma planeS_ne_bot (F : Type*) [Field F] : planeS F ≠ ⊥ := by
  intro h
  have : (![1, -1, 0] : Fin 3 → F) ∈ planeS F := by rw [mem_planeS]; simp
  rw [h, Submodule.mem_bot] at this
  have := congr_fun this 0
  simp at this

lemma planeS_ne_top (F : Type*) [Field F] : planeS F ≠ ⊤ := by
  intro h
  have : (![1, 0, 0] : Fin 3 → F) ∈ planeS F := h ▸ Submodule.mem_top
  rw [mem_planeS] at this
  simp at this

/-- x.grp.extensions.representations-and-maschke.03.solution -/
theorem sol03 :
    Inv (permRep (ZMod 3)) (planeS (ZMod 3)) ∧
    (¬ ∃ U, Inv (permRep (ZMod 3)) U ∧ IsCompl (planeS (ZMod 3)) U) ∧
    Inv (permRep (ZMod 3)) (lineL (ZMod 3)) ∧
    (¬ ∃ U, Inv (permRep (ZMod 3)) U ∧ IsCompl (lineL (ZMod 3)) U) ∧
    (∀ U, Inv (permRep (ZMod 3)) U ↔
      U = ⊥ ∨ U = lineL (ZMod 3) ∨ U = planeS (ZMod 3) ∨ U = ⊤) ∧
    (⊥ < lineL (ZMod 3) ∧ lineL (ZMod 3) < planeS (ZMod 3) ∧ planeS (ZMod 3) < ⊤) ∧
    (Nat.card (Perm (Fin 3)) : ZMod 3) = 0 := by
  have hLS : lineL (ZMod 3) ≤ planeS (ZMod 3) := by
    rw [lineL, Submodule.span_singleton_le_iff_mem, mem_planeS]
    change (1 : ZMod 3) + 1 + 1 = 0
    decide
  have hne : lineL (ZMod 3) ≠ planeS (ZMod 3) := by
    intro h
    have : (![1, -1, 0] : Fin 3 → ZMod 3) ∈ lineL (ZMod 3) := by
      rw [h, mem_planeS]
      change (1 : ZMod 3) + -1 + 0 = 0
      decide
    rw [mem_lineL] at this
    have h1 : (1 : ZMod 3) = -1 := this.1
    exact absurd h1 (by decide)
  have hLtop : lineL (ZMod 3) ≠ ⊤ := fun h =>
    planeS_ne_top (ZMod 3) (top_le_iff.mp (h ▸ hLS))
  refine ⟨inv_planeS _, ?_, inv_lineL _, ?_, ?_,
    ⟨bot_lt_iff_ne_bot.mpr (lineL_ne_bot _), lt_of_le_of_ne hLS hne,
      lt_top_iff_ne_top.mpr (planeS_ne_top _)⟩, ?_⟩
  · rintro ⟨U, hU, hc⟩
    rcases classify U hU with rfl | rfl | rfl | rfl
    · exact planeS_ne_top _ (by simpa using hc.sup_eq_top)
    · exact lineL_ne_bot (ZMod 3) (by rw [← inf_eq_right.mpr hLS]; exact hc.inf_eq_bot)
    · exact planeS_ne_bot (ZMod 3) (by simpa using hc.inf_eq_bot)
    · exact planeS_ne_bot (ZMod 3) (by simpa using hc.inf_eq_bot)
  · rintro ⟨U, hU, hc⟩
    rcases classify U hU with rfl | rfl | rfl | rfl
    · exact hLtop (by simpa using hc.sup_eq_top)
    · exact lineL_ne_bot (ZMod 3) (by simpa using hc.inf_eq_bot)
    · exact lineL_ne_bot (ZMod 3) (by rw [← inf_eq_left.mpr hLS]; exact hc.inf_eq_bot)
    · exact lineL_ne_bot (ZMod 3) (by simpa using hc.inf_eq_bot)
  · intro U
    refine ⟨classify U, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · intro g v hv; rw [Submodule.mem_bot] at hv ⊢; simp [hv]
    · exact inv_lineL _
    · exact inv_planeS _
    · intro g v _; trivial
  · rw [Nat.card_perm, Nat.card_fin]; decide

/-! ### Summing over the group (used by exercises 4, 6, 8) -/

section Average

variable {F G V : Type*} [Field F] [Group G] [Fintype G] [AddCommGroup V] [Module F V]

/-- `σ = ∑ g, ρ g π₀ ρ g⁻¹`. -/
def sig (ρ : Representation F G V) (π : V →ₗ[F] V) : V →ₗ[F] V :=
  ∑ g, ρ g * π * ρ g⁻¹

lemma sig_apply (ρ : Representation F G V) (π : V →ₗ[F] V) (v : V) :
    sig ρ π v = ∑ g, ρ g (π (ρ g⁻¹ v)) := by
  simp [sig, LinearMap.sum_apply, Module.End.mul_apply]

lemma sig_comm (ρ : Representation F G V) (π : V →ₗ[F] V) (h : G) :
    ρ h * sig ρ π * ρ h⁻¹ = sig ρ π := by
  unfold sig
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_assoc]

lemma sig_commutes (ρ : Representation F G V) (π : V →ₗ[F] V) (h : G) (v : V) :
    sig ρ π (ρ h v) = ρ h (sig ρ π v) := by
  have e : ρ h * sig ρ π = sig ρ π * ρ h := by
    conv_rhs => rw [← sig_comm ρ π h]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  exact (LinearMap.congr_fun e v).symm

lemma sig_ker_inv (ρ : Representation F G V) (π : V →ₗ[F] V) :
    Inv ρ (LinearMap.ker (sig ρ π)) := by
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [sig_commutes, hv, map_zero]

lemma sig_mem (ρ : Representation F G V) (W : Submodule F V) (hW : Inv ρ W) (π : V →ₗ[F] V)
    (h1 : ∀ v, π v ∈ W) (v : V) : sig ρ π v ∈ W := by
  rw [sig_apply]
  exact W.sum_mem (fun g _ => hW g _ (h1 _))

lemma sig_on (ρ : Representation F G V) (W : Submodule F V) (hW : Inv ρ W) (π : V →ₗ[F] V)
    (h2 : ∀ w ∈ W, π w = w) (w : V) (hw : w ∈ W) : sig ρ π w = (Fintype.card G : F) • w := by
  rw [sig_apply]
  have : ∀ g, ρ g (π (ρ g⁻¹ w)) = w := by
    intro g
    rw [h2 _ (hW _ _ hw)]
    exact ρ.self_inv_apply g w
  rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

lemma isCompl_ker_sig (ρ : Representation F G V) (W : Submodule F V) (hW : Inv ρ W)
    (π : V →ₗ[F] V) (h1 : ∀ v, π v ∈ W) (h2 : ∀ w ∈ W, π w = w)
    (hc : (Fintype.card G : F) ≠ 0) : IsCompl W (LinearMap.ker (sig ρ π)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hk
    rw [LinearMap.mem_ker, sig_on ρ W hW π h2 w hw] at hk
    exact (smul_eq_zero.mp hk).resolve_left hc
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    set w := (Fintype.card G : F)⁻¹ • sig ρ π v with hw
    have hwW : w ∈ W := W.smul_mem _ (sig_mem ρ W hW π h1 v)
    have hk : v - w ∈ LinearMap.ker (sig ρ π) := by
      rw [LinearMap.mem_ker, map_sub, sig_on ρ W hW π h2 w hwW, hw, smul_smul,
        mul_inv_cancel₀ hc, one_smul, sub_self]
    exact Submodule.mem_sup.mpr ⟨w, hwW, v - w, hk, add_sub_cancel _ _⟩

end Average

lemma exists_proj {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (W : Submodule F V) :
    ∃ π : V →ₗ[F] V, (∀ v, π v ∈ W) ∧ ∀ w ∈ W, π w = w := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨W.subtype ∘ₗ f, fun v => (f v).2, fun w hw => ?_⟩
  have := LinearMap.congr_fun hf ⟨w, hw⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at this ⊢
  rw [this]

/-! ### Exercise 4 -/

/-- Invariance for a matrix representation. -/
def MInv {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) (W : Submodule ℂ (Fin 2 → ℂ)) : Prop :=
  ∀ g, ∀ v ∈ W, (ρ g).val.mulVec v ∈ W

def Reducible {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) : Prop :=
  ∃ W, MInv ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤

lemma reducible_of_commute {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ)
    (hc : ∀ g h, ρ g * ρ h = ρ h * ρ g) : Reducible ρ := by
  by_cases hs : ∀ g, ∃ c : ℂ, ∀ v, (ρ g).val.mulVec v = c • v
  · refine ⟨Submodule.span ℂ {![1, 0]}, ?_, ?_, ?_⟩
    · intro g v hv
      obtain ⟨c, hcg⟩ := hs g
      rw [hcg]; exact Submodule.smul_mem _ _ hv
    · rw [Ne, Submodule.span_singleton_eq_bot]
      intro h
      have := congr_fun h 0
      simp at this
    · intro h
      have : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} := h ▸ Submodule.mem_top
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp this
      have := congr_fun hc' 1
      simp at this
  · push Not at hs
    obtain ⟨g0, hg0⟩ := hs
    let f : Module.End ℂ (Fin 2 → ℂ) := Matrix.mulVecLin (ρ g0).val
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    refine ⟨f.eigenspace μ, ?_, hμ, ?_⟩
    · intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change (ρ g0).val.mulVec v = μ • v at hv
      change (ρ g0).val.mulVec ((ρ g).val.mulVec v) = μ • (ρ g).val.mulVec v
      have e : (ρ g0).val * (ρ g).val = (ρ g).val * (ρ g0).val :=
        congrArg Units.val (hc g0 g)
      rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    · intro htop
      obtain ⟨v, hv⟩ := hg0 μ
      apply hv
      have : v ∈ f.eigenspace μ := htop ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at this
      exact this

lemma commute_of_reducible {G : Type*} [Group G] [Finite G] (ρ : G →* GL (Fin 2) ℂ)
    (h : Reducible ρ) : ∀ g h, ρ g * ρ h = ρ h * ρ g := by
  haveI := Fintype.ofFinite G
  obtain ⟨W, hW, h0, h1⟩ := h
  let τ : Representation ℂ G (Fin 2 → ℂ) :=
    { toFun := fun g => Matrix.mulVecLin (ρ g).val
      map_one' := by
        apply LinearMap.ext; intro v
        simp
      map_mul' := fun a b => by
        apply LinearMap.ext; intro v
        simp [Module.End.mul_apply, Matrix.mulVec_mulVec] }
  have hτ : Inv τ W := hW
  obtain ⟨π, p1, p2⟩ := exists_proj W
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcomp := isCompl_ker_sig τ W hτ π p1 p2 hcard
  set U := LinearMap.ker (sig τ π) with hU
  have hUinv : Inv τ U := sig_ker_inv τ π
  have hdim := Submodule.finrank_add_eq_of_isCompl hcomp
  rw [Module.finrank_fin_fun] at hdim
  have hW0 : Module.finrank ℂ W ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
  have hU0 : Module.finrank ℂ U ≠ 0 := by
    intro hz
    have : U = ⊥ := Submodule.finrank_eq_zero.mp hz
    exact h1 (by simpa [this] using hcomp.sup_eq_top)
  have line : ∀ X : Submodule ℂ (Fin 2 → ℂ), Module.finrank ℂ X = 1 → Inv τ X →
      ∀ g k, ∀ x ∈ X, τ g (τ k x) = τ k (τ g x) := by
    intro X hX hXi g k x hx
    obtain ⟨b, hb0, hb⟩ := finrank_eq_one_iff'.mp hX
    have sc : ∀ g, ∃ c : ℂ, ∀ x ∈ X, τ g x = c • x := by
      intro g
      obtain ⟨c, hc⟩ := hb ⟨τ g b.1, hXi g _ b.2⟩
      refine ⟨c, fun x hx => ?_⟩
      obtain ⟨d, hd⟩ := hb ⟨x, hx⟩
      have hc' : c • b.1 = τ g b.1 := congrArg Subtype.val hc
      have hd' : d • b.1 = x := congrArg Subtype.val hd
      rw [← hd', map_smul, ← hc', smul_comm]
    obtain ⟨c, hc⟩ := sc g
    obtain ⟨d, hd⟩ := sc k
    rw [hd x hx, hc x hx, map_smul, map_smul, hc x hx, hd x hx, smul_comm]
  intro g k
  have key : τ g * τ k = τ k * τ g := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ W ⊔ U := by rw [hcomp.sup_eq_top]; trivial
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
    simp only [Module.End.mul_apply, map_add]
    rw [line W (by omega) hτ g k w hw, line U (by omega) hUinv g k u hu]
  apply Units.ext
  apply Matrix.toLin'.injective
  rw [Units.val_mul, Units.val_mul, Matrix.toLin'_mul, Matrix.toLin'_mul]
  exact key

/-- The group of matrices `(a b; 0 1)` with `a ≠ 0`. -/
def aff : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | g.val 1 0 = 0 ∧ g.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have row : ∀ j, (a⁻¹).val 1 j = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j := by
      intro j
      have := congrFun (congrFun a.mul_inv 1) j
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2] at this
      simpa using this
    exact ⟨by rw [row]; simp, by rw [row]; simp⟩

lemma mem_aff (g : GL (Fin 2) ℂ) : g ∈ aff ↔ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := Iff.rfl

/-- x.grp.extensions.representations-and-maschke.04.solution -/
theorem sol04 :
    (∀ (G : Type*) [Group G] [Finite G] (ρ : G →* GL (Fin 2) ℂ),
      Reducible ρ ↔ ∀ x ∈ ρ.range, ∀ y ∈ ρ.range, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] (ρ : G →* GL (Fin 2) ℂ),
      (∀ x ∈ ρ.range, ∀ y ∈ ρ.range, x * y = y * x) → Reducible ρ) ∧
    (Reducible aff.subtype ∧ ¬ ∀ x ∈ aff, ∀ y ∈ aff, x * y = y * x) := by
  have second : ∀ (G : Type _) [Group G] (ρ : G →* GL (Fin 2) ℂ),
      (∀ x ∈ ρ.range, ∀ y ∈ ρ.range, x * y = y * x) → Reducible ρ :=
    fun G _ ρ h => reducible_of_commute ρ (fun g k => h _ ⟨g, rfl⟩ _ ⟨k, rfl⟩)
  refine ⟨fun G _ _ ρ => ⟨fun h => ?_, second G ρ⟩,
    fun G _ ρ h => reducible_of_commute ρ (fun g k => h _ ⟨g, rfl⟩ _ ⟨k, rfl⟩), ?_, ?_⟩
  · rintro x ⟨g, rfl⟩ y ⟨k, rfl⟩
    exact commute_of_reducible ρ h g k
  · refine ⟨Submodule.span ℂ {![1, 0]}, ?_, ?_, ?_⟩
    · rintro ⟨g, hg⟩ v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [mem_aff] at hg
      refine Submodule.mem_span_singleton.mpr ⟨c * g.val 0 0, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg.1, mul_comm]
    · rw [Ne, Submodule.span_singleton_eq_bot]
      intro h
      have := congr_fun h 0
      simp at this
    · intro h
      have : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} := h ▸ Submodule.mem_top
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp this
      have := congr_fun hc' 1
      simp at this
  · intro h
    let a : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp [Matrix.det_fin_two])
    let b : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
    have ha : a ∈ aff := by rw [mem_aff]; exact ⟨rfl, rfl⟩
    have hb : b ∈ aff := by rw [mem_aff]; exact ⟨rfl, rfl⟩
    have := congrArg (fun x : GL (Fin 2) ℂ => x.val 0 1) (h a ha b hb)
    simp [a, b, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.mkOfDetNeZero] at this

/-! ### Exercise 5 -/

/-- x.grp.extensions.representations-and-maschke.05.solution -/
theorem sol05 :
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type*) [Group G] (V : Type*) [AddCommGroup V]
      [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Nontrivial V]
      (ρ : Representation (ZMod p) G V), Nat.card G = p ^ n →
      (∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v) ∧
      ((∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤) →
        Module.finrank (ZMod p) V = 1 ∧ ∀ g, ρ g = LinearMap.id)) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A], Nat.card (A →* ℂˣ) = Nat.card A) := by
  constructor
  · intro p n hp G _ V _ _ _ _ ρ hG
    haveI : Finite V := Module.finite_of_finite (ZMod p)
    haveI : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact pow_ne_zero _ hp.out.ne_zero)
    have fixed : ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
      letI : MulAction G V :=
        { smul := fun g v => ρ g v
          one_smul := fun v => by change ρ 1 v = v; simp
          mul_smul := fun a b v => by
            change ρ (a * b) v = ρ a (ρ b v)
            simp [Module.End.mul_apply] }
      have hmod := (IsPGroup.of_card hG).card_modEq_card_fixedPoints V
      have hV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      have hpos : 0 < Module.finrank (ZMod p) V := Module.finrank_pos
      have hdvd : p ∣ Nat.card (MulAction.fixedPoints G V) := by
        rw [← Nat.modEq_zero_iff_dvd]
        exact hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hV ▸ dvd_pow_self p hpos.ne'))
      have h0 : (0 : V) ∈ MulAction.fixedPoints G V := fun g => map_zero (ρ g)
      haveI : Nonempty (MulAction.fixedPoints G V) := ⟨⟨0, h0⟩⟩
      have h1 : 1 < Nat.card (MulAction.fixedPoints G V) :=
        lt_of_lt_of_le hp.out.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)
      haveI := Finite.one_lt_card_iff_nontrivial.mp h1
      obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (⟨0, h0⟩ : MulAction.fixedPoints G V)
      exact ⟨v, fun h => hne (Subtype.ext h), fun g => hv g⟩
    refine ⟨fixed, fun hirr => ?_⟩
    obtain ⟨v, hv0, hv⟩ := fixed
    have hinv : Inv ρ (Submodule.span (ZMod p) {v}) := by
      intro g x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv]; exact hx
    have htop : Submodule.span (ZMod p) {v} = ⊤ :=
      (hirr _ hinv).resolve_left (by rwa [Submodule.span_singleton_eq_bot])
    refine ⟨?_, fun g => ?_⟩
    · rw [← finrank_top, ← htop, finrank_span_singleton hv0]
    · apply LinearMap.ext
      intro x
      have hx : x ∈ Submodule.span (ZMod p) {v} := htop ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv]; rfl
  · intro A _ _
    exact Nat.card_congr
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some.toEquiv

/-! ### Exercise 6 -/

/-- x.grp.extensions.representations-and-maschke.06.solution -/
theorem sol06 :
    (∀ (F G V : Type*) [Field F] [Group G] [Fintype G] [AddCommGroup V] [Module F V]
      (ρ : Representation F G V), (Fintype.card G : F) ≠ 0 →
      let P : V →ₗ[F] V := (Fintype.card G : F)⁻¹ • ∑ g, ρ g
      (∀ h, ρ h * P = (Fintype.card G : F)⁻¹ • ∑ g, ρ (h * g)) ∧
      (∀ h, ρ h * P = P) ∧
      (∀ h v, ρ h (P v) = P v) ∧
      (∀ v, (∀ g, ρ g v = v) → P v = v) ∧
      (LinearMap.range P : Set V) = {v | ∀ g, ρ g v = v} ∧
      (∀ v, P (P v) = P v)) ∧
    (∀ (F : Type*) [Field F], (Fintype.card (Perm (Fin 3)) : F) ≠ 0 → ∀ v : Fin 3 → F,
      ((Fintype.card (Perm (Fin 3)) : F)⁻¹ • ∑ g, permRep F g) v
        = ((v 0 + v 1 + v 2) / 3) • ![1, 1, 1]) ∧
    (∃ h g : Perm (Fin 3), permRep ℚ h * permRep ℚ g ≠ permRep ℚ g * permRep ℚ h) ∧
    ((permRep ℚ).invariants ≠ ⊥ ∧ (permRep ℚ).invariants ≠ ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F G V _ _ _ _ _ ρ hc P
    have hB : ∀ h, ρ h * P = (Fintype.card G : F)⁻¹ • ∑ g, ρ (h * g) := by
      intro h
      simp only [P, mul_smul_comm, Finset.mul_sum, map_mul]
    have hE : ∀ h, ρ h * P = P := by
      intro h
      rw [hB h]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g)
    have hG : ∀ h v, ρ h (P v) = P v := fun h v => LinearMap.congr_fun (hE h) v
    have hA : ∀ v, (∀ g, ρ g v = v) → P v = v := by
      intro v hv
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hv, Finset.sum_const,
        Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine ⟨hB, hE, hG, hA, ?_, fun v => hA _ (fun g => hG g v)⟩
    ext v
    constructor
    · rintro ⟨u, rfl⟩ g; exact hG g u
    · intro hv; exact ⟨v, hA v hv⟩
  · intro F _ h6 v
    have hcard : Fintype.card (Perm (Fin 3)) = 6 := by decide
    rw [hcard] at h6
    have h62 : (6 : F) = 2 * 3 := by norm_num
    rw [Nat.cast_ofNat, h62] at h6
    have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h6
    have h3 : (3 : F) ≠ 0 := right_ne_zero_of_mul h6
    have huniv : (Finset.univ : Finset (Perm (Fin 3)))
        = {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by
      decide
    have hcard : Fintype.card (Perm (Fin 3)) = 6 := by decide
    have hsum : (∑ g, permRep F g) v = (2 * (v 0 + v 1 + v 2)) • ![1, 1, 1] := by
      rw [LinearMap.sum_apply]
      funext i
      rw [Finset.sum_apply]
      simp only [permRep_apply]
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have e1 : ∀ i : Fin 3, (1 : Perm (Fin 3)).symm i = i := fun _ => rfl
      have e2 : (swap (0:Fin 3) 1 * swap 1 2).symm 0 = 2 ∧ (swap (0:Fin 3) 1 * swap 1 2).symm 1 = 0
          ∧ (swap (0:Fin 3) 1 * swap 1 2).symm 2 = 1 := by decide
      have e3 : (swap (1:Fin 3) 2 * swap 0 1).symm 0 = 1 ∧ (swap (1:Fin 3) 2 * swap 0 1).symm 1 = 2
          ∧ (swap (1:Fin 3) 2 * swap 0 1).symm 2 = 0 := by decide
      fin_cases i <;>
        simp [e1, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2, swap_apply_def] <;> ring
    rw [LinearMap.smul_apply, hsum, hcard, smul_smul]
    congr 1
    push_cast
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; field_simp
  · refine ⟨swap 0 1, swap 1 2, fun h => ?_⟩
    have := congr_fun (LinearMap.congr_fun h ![1, 0, 0]) 2
    have e1 : (swap (1:Fin 3) 2).symm ((swap (0:Fin 3) 1).symm 2) = 1 := by decide
    have e2 : (swap (0:Fin 3) 1).symm ((swap (1:Fin 3) 2).symm 2) = 0 := by decide
    simp only [Module.End.mul_apply, permRep_apply, e1, e2] at this
    simp at this
  · intro h
    have : (![1, 1, 1] : Fin 3 → ℚ) ∈ (permRep ℚ).invariants := fun g =>
      by funext i; rw [permRep_apply]; generalize g.symm i = j; fin_cases i <;> fin_cases j <;> rfl
    rw [h, Submodule.mem_bot] at this
    have := congr_fun this 0
    simp at this
  · intro h
    have : (![1, 0, 0] : Fin 3 → ℚ) ∈ (permRep ℚ).invariants := h ▸ Submodule.mem_top
    have := congr_fun (this (swap 0 1)) 0
    rw [permRep_apply] at this
    simp [swap_apply_def] at this

/-! ### Exercise 7 -/

def shift : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.funLeft ℂ ℂ (fun j => j - 1)

noncomputable def vv : Fin 4 → (Fin 4 → ℂ) :=
  ![![1, 1, 1, 1], ![1, -Complex.I, -1, Complex.I], ![1, -1, 1, -1],
    ![1, Complex.I, -1, -Complex.I]]

lemma shift_vv (k : Fin 4) : shift (vv k) = Complex.I ^ (k : ℕ) • vv k := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  funext j
  change vv k (j - 1) = Complex.I ^ (k : ℕ) * vv k j
  have s0 : (0 : Fin 4) - 1 = 3 := by decide
  have s1 : (1 : Fin 4) - 1 = 0 := by decide
  have s2 : (2 : Fin 4) - 1 = 1 := by decide
  have s3 : (3 : Fin 4) - 1 = 2 := by decide
  fin_cases k <;> fin_cases j <;> simp [vv, s0, s1, s2, s3, h3, Complex.I_sq]

lemma vv_ne (k : Fin 4) : vv k ≠ 0 := by
  intro h
  have := congr_fun h 0
  fin_cases k <;> simp [vv] at this

lemma I_pow_inj : Function.Injective (fun k : Fin 4 => Complex.I ^ (k : ℕ)) := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have a : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have b : (1 : ℂ) ≠ -1 := fun h => by
    have := congrArg Complex.re h; norm_num at this
  have c : (1 : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  have d : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.im h
  have e : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h; norm_num at this
  have f : (-1 : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  intro x y h
  fin_cases x <;> fin_cases y <;>
    simp [h3, Complex.I_sq, a, b, c, d, e, f, a.symm, b.symm, c.symm, d.symm, e.symm, f.symm]
      at h ⊢

lemma vv_indep : LinearIndependent ℂ vv := by
  refine Module.End.eigenvectors_linearIndependent' (f := shift) _ I_pow_inj vv (fun k => ?_)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (shift_vv k), vv_ne k⟩

lemma vv_span : Submodule.span ℂ (Set.range vv) = ⊤ :=
  vv_indep.span_eq_top_of_card_eq_finrank (by simp)

lemma eigen_line (w : Fin 4 → ℂ) (hw : w ≠ 0) (μ : ℂ) (h : shift w = μ • w) :
    ∃ k, Submodule.span ℂ {w} = Submodule.span ℂ {vv k} := by
  have hm : w ∈ Submodule.span ℂ (Set.range vv) := vv_span ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have hz : ∑ k, (c k * (Complex.I ^ (k : ℕ) - μ)) • vv k = 0 := by
    have h1 : shift w = ∑ k, (c k * Complex.I ^ (k : ℕ)) • vv k := by
      rw [← hc, map_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [map_smul, shift_vv, smul_smul])
    have h2 : μ • w = ∑ k, (c k * μ) • vv k := by
      rw [← hc, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [smul_smul, mul_comm])
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, h, sub_self]
  have h0 := Fintype.linearIndependent_iff.mp vv_indep _ hz
  have : ∃ k, c k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw (by rw [← hc]; simp [hcon])
  obtain ⟨k, hk⟩ := this
  have hμ : Complex.I ^ (k : ℕ) = μ := sub_eq_zero.mp ((mul_eq_zero.mp (h0 k)).resolve_left hk)
  have other : ∀ j, j ≠ k → c j = 0 := by
    intro j hj
    refine (mul_eq_zero.mp (h0 j)).resolve_right (fun h' => hj ?_)
    exact I_pow_inj ((sub_eq_zero.mp h').trans hμ.symm)
  have : w = c k • vv k := by
    rw [← hc]
    exact Finset.sum_eq_single k (fun j _ hj => by simp [other j hj]) (by simp)
  refine ⟨k, ?_⟩
  rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hk)]

/-- x.grp.extensions.representations-and-maschke.07.solution -/
theorem sol07 :
    -- (a)
    (IsCompl (lineL ℂ) (planeS ℂ) ∧
      Inv (permRep ℂ) (lineL ℂ) ∧ Inv (permRep ℂ) (planeS ℂ) ∧
      Module.finrank ℂ (lineL ℂ) = 1 ∧ Module.finrank ℂ (planeS ℂ) = 2 ∧
      LinearIndependent ℂ (![![1, -1, 0], ![0, 1, -1]] : Fin 2 → Fin 3 → ℂ) ∧
      Submodule.span ℂ (Set.range (![![1, -1, 0], ![0, 1, -1]] : Fin 2 → Fin 3 → ℂ))
        = planeS ℂ ∧
      -- the irreducible invariant subspaces are exactly L and S
      (∀ U, (U ≠ ⊥ ∧ Inv (permRep ℂ) U ∧
          ∀ W ≤ U, Inv (permRep ℂ) W → W = ⊥ ∨ W = U) ↔ U = lineL ℂ ∨ U = planeS ℂ) ∧
      -- S is the only invariant complement of L
      (∀ U, Inv (permRep ℂ) U → IsCompl (lineL ℂ) U → U = planeS ℂ)) ∧
    -- (b)
    ((∀ j : Fin 4, shift (Pi.single j 1) = Pi.single (j + 1) 1) ∧
      (∀ k : Fin 4, shift (vv k) = Complex.I ^ (k : ℕ) • vv k) ∧
      LinearIndependent ℂ vv ∧ Submodule.span ℂ (Set.range vv) = ⊤ ∧
      (∀ k, Module.finrank ℂ (Submodule.span ℂ {vv k}) = 1) ∧
      (∀ U : Submodule ℂ (Fin 4 → ℂ), U ≠ ⊥ → (∀ x ∈ U, shift x ∈ U) →
        ∃ k, Submodule.span ℂ {vv k} ≤ U) ∧
      (∀ U : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ U = 1 → (∀ x ∈ U, shift x ∈ U) →
        ∃ k, U = Submodule.span ℂ {vv k})) := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have disj : lineL ℂ ⊓ planeS ℂ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hl, hs⟩ := Submodule.mem_inf.mp hx
    rw [mem_lineL] at hl
    rw [mem_planeS] at hs
    have x0 : x 0 = 0 := by
      have : 3 * x 0 = 0 := by linear_combination hs + 2 * hl.1 + hl.2
      exact (mul_eq_zero.mp this).resolve_left h3
    rw [Submodule.mem_bot]
    funext i; fin_cases i
    · exact x0
    · change x 1 = 0; rw [← hl.1, x0]
    · change x 2 = 0; rw [← hl.2, ← hl.1, x0]
  have hcomp : IsCompl (lineL ℂ) (planeS ℂ) := by
    refine ⟨disjoint_iff.mpr disj, codisjoint_iff.mpr ?_⟩
    rw [eq_top_iff]
    intro v _
    set m := (v 0 + v 1 + v 2) / 3 with hm
    refine Submodule.mem_sup.mpr ⟨m • ![1, 1, 1],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), v - m • ![1, 1, 1], ?_,
      add_sub_cancel _ _⟩
    rw [mem_planeS]
    simp [hm]; ring
  have vne : (![1, 1, 1] : Fin 3 → ℂ) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp at this
  have dL : Module.finrank ℂ (lineL ℂ) = 1 := finrank_span_singleton vne
  have dS : Module.finrank ℂ (planeS ℂ) = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [Module.finrank_fin_fun, dL] at this
    omega
  have indep : LinearIndependent ℂ (![![1, -1, 0], ![0, 1, -1]] : Fin 2 → Fin 3 → ℂ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have a := congr_fun hg 0
    have b := congr_fun hg 2
    simp [Fin.sum_univ_two] at a b
    fin_cases i <;> assumption
  have span2 : Submodule.span ℂ (Set.range (![![1, -1, 0], ![0, 1, -1]] : Fin 2 → Fin 3 → ℂ))
      = planeS ℂ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      change _ ∈ planeS ℂ
      rw [mem_planeS]; fin_cases i <;> simp
    · rw [finrank_span_eq_card indep, dS]; rfl
  have LS : lineL ℂ ≠ planeS ℂ := fun h => by
    rw [h] at dL
    omega
  have bot_of : ∀ W : Submodule ℂ (Fin 3 → ℂ), W ≤ lineL ℂ → W ≤ planeS ℂ → W = ⊥ := by
    intro W a b
    rw [eq_bot_iff, ← disj]
    exact le_inf a b
  have Stop : planeS ℂ ≠ ⊤ := planeS_ne_top ℂ
  have Ltop : lineL ℂ ≠ ⊤ := fun h => by
    rw [h, finrank_top, Module.finrank_fin_fun] at dL
    omega
  refine ⟨⟨hcomp, inv_lineL ℂ, inv_planeS ℂ, dL, dS, indep, span2, ?_, ?_⟩,
    ?_, shift_vv, vv_indep, vv_span, fun k => finrank_span_singleton (vv_ne k), ?_, ?_⟩
  · intro U
    constructor
    · rintro ⟨h0, hU, hirr⟩
      rcases classify U hU with rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hirr (lineL ℂ) le_top (inv_lineL ℂ) with h | h
        · exact absurd h (lineL_ne_bot ℂ)
        · exact absurd h Ltop
    · rintro (rfl | rfl)
      · refine ⟨lineL_ne_bot ℂ, inv_lineL ℂ, fun W hW hWi => ?_⟩
        rcases classify W hWi with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (bot_of _ hW le_rfl)
        · exact Or.inr (le_antisymm hW le_top)
      · refine ⟨planeS_ne_bot ℂ, inv_planeS ℂ, fun W hW hWi => ?_⟩
        rcases classify W hWi with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl (bot_of _ le_rfl hW)
        · exact Or.inr rfl
        · exact Or.inr (le_antisymm hW le_top)
  · intro U hU hc
    rcases classify U hU with rfl | rfl | rfl | rfl
    · exact absurd (by simpa using hc.sup_eq_top) Ltop
    · exact absurd (by simpa using hc.inf_eq_bot) (lineL_ne_bot ℂ)
    · rfl
    · exact absurd (by simpa using hc.inf_eq_bot) (lineL_ne_bot ℂ)
  · intro j
    funext i
    change (Pi.single j 1 : Fin 4 → ℂ) (i - 1) = (Pi.single (j + 1) 1 : Fin 4 → ℂ) i
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
  · intro U hU hinv
    haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (shift.restrict hinv)
    obtain ⟨⟨w, hwU⟩, hw⟩ := hμ.exists_hasEigenvector
    have hw0 : w ≠ 0 := fun h => hw.2 (Subtype.ext h)
    have hwμ : shift w = μ • w := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw.1)
    obtain ⟨k, hk⟩ := eigen_line w hw0 μ hwμ
    exact ⟨k, hk ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hwU⟩
  · intro U hU hinv
    obtain ⟨b, hb0, hb⟩ := finrank_eq_one_iff'.mp hU
    obtain ⟨μ, hμ⟩ := hb ⟨shift b.1, hinv _ b.2⟩
    have hb0' : b.1 ≠ 0 := fun h => hb0 (Subtype.ext h)
    have : U = Submodule.span ℂ {b.1} := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr b.2)
      obtain ⟨c, hc⟩ := hb ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    obtain ⟨k, hk⟩ := eigen_line b.1 hb0' μ (congrArg Subtype.val hμ).symm
    exact ⟨k, this.trans hk⟩

/-! ### Exercise 8 -/

def swapRep : Representation (ZMod 2) (Perm (Fin 2)) (Fin 2 → ZMod 2) where
  toFun σ := LinearMap.funLeft (ZMod 2) (ZMod 2) σ.symm
  map_one' := by
    apply LinearMap.ext; intro v; funext i; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro v; funext i; rfl

def pi0 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun _ => 1)

def diagW : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {![1, 1]}

lemma mem_diagW (v : Fin 2 → ZMod 2) : v ∈ diagW ↔ v 0 = v 1 := by
  rw [diagW, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro h
    refine ⟨v 0, ?_⟩
    funext i; fin_cases i <;> simp [h]

/-- x.grp.extensions.representations-and-maschke.08.solution -/
theorem sol08 :
    (∀ (F G V : Type*) [Field F] [Group G] [Fintype G] [AddCommGroup V] [Module F V]
      (ρ : Representation F G V) (W : Submodule F V), Inv ρ W →
      -- step 1
      (∃ π : V →ₗ[F] V, (∀ v, π v ∈ W) ∧ ∀ w ∈ W, π w = w) ∧
      ∀ π : V →ₗ[F] V, (∀ v, π v ∈ W) → (∀ w ∈ W, π w = w) →
        -- steps 2 to 4
        (∀ h, ρ h * sig ρ π * ρ h⁻¹ = sig ρ π) ∧ Inv ρ (LinearMap.ker (sig ρ π)) ∧
        (∀ v, sig ρ π v ∈ W) ∧
        -- step 5, the correct equation and what goes wrong
        (∀ w ∈ W, sig ρ π w = Fintype.card G • w) ∧
        ((Fintype.card G : F) = 0 → ∀ w ∈ W, sig ρ π w = 0) ∧
        ((Fintype.card G : F) = 0 → W ≠ ⊥ → ¬ Set.SurjOn (sig ρ π) W W) ∧
        -- step 6 follows from the conclusion of step 5
        (Set.BijOn (sig ρ π) W W → IsCompl W (LinearMap.ker (sig ρ π))) ∧
        -- the case of invertible order
        ((Fintype.card G : F) ≠ 0 → IsCompl W (LinearMap.ker (sig ρ π)) ∧
          LinearMap.ker ((Fintype.card G : F)⁻¹ • sig ρ π) = LinearMap.ker (sig ρ π))) ∧
    (Inv swapRep diagW ∧ (∀ v, pi0 v ∈ diagW) ∧ (∀ w ∈ diagW, pi0 w = w) ∧
      (∀ v, sig swapRep pi0 v = ![v 0 + v 1, v 0 + v 1]) ∧
      LinearMap.ker (sig swapRep pi0) = diagW ∧
      ¬ ∃ U, Inv swapRep U ∧ IsCompl diagW U) := by
  constructor
  · intro F G V _ _ _ _ _ ρ W hW
    refine ⟨exists_proj W, fun π p1 p2 => ?_⟩
    have s5 : ∀ w ∈ W, sig ρ π w = (Fintype.card G : F) • w := sig_on ρ W hW π p2
    refine ⟨sig_comm ρ π, sig_ker_inv ρ π, sig_mem ρ W hW π p1, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [s5 w hw, Nat.cast_smul_eq_nsmul]
    · intro h0 w hw
      rw [s5 w hw, h0, zero_smul]
    · intro h0 hne hsurj
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
      obtain ⟨u, hu, e⟩ := hsurj hw
      rw [s5 u hu, h0, zero_smul] at e
      exact hw0 e.symm
    · intro hb
      constructor
      · rw [Submodule.disjoint_def]
        intro w hw hk
        have h00 : (0 : V) ∈ W := W.zero_mem
        exact hb.injOn hw h00 (by rw [map_zero]; exact hk)
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        obtain ⟨w, hw, e⟩ := hb.surjOn (sig_mem ρ W hW π p1 v)
        exact Submodule.mem_sup.mpr ⟨w, hw, v - w,
          by rw [LinearMap.mem_ker, map_sub, e, sub_self], add_sub_cancel _ _⟩
    · intro hc
      exact ⟨isCompl_ker_sig ρ W hW π p1 p2 hc, LinearMap.ker_smul _ _ (inv_ne_zero hc)⟩
  · have hσ : ∀ v, sig swapRep pi0 v = ![v 0 + v 1, v 0 + v 1] := by
      intro v
      rw [sig_apply]
      have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
      funext i
      change v ((1 : Perm (Fin 2))⁻¹.symm 1) + v ((swap (0:Fin 2) 1)⁻¹.symm 1)
        = ![v 0 + v 1, v 0 + v 1] i
      have e1 : (1 : Perm (Fin 2))⁻¹.symm 1 = 1 := by decide
      have e2 : (swap (0:Fin 2) 1)⁻¹.symm 1 = 0 := by decide
      rw [e1, e2]
      fin_cases i <;> simp [add_comm]
    have hinv : Inv swapRep diagW := by
      intro g v hv
      rw [mem_diagW] at hv ⊢
      have : ∀ i, v i = v 0 := by
        intro i; fin_cases i
        · rfl
        · exact hv.symm
      change v (g.symm 0) = v (g.symm 1)
      rw [this (g.symm 0), this (g.symm 1)]
    have two : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    refine ⟨hinv, fun v => (mem_diagW _).mpr rfl, ?_, hσ, ?_, ?_⟩
    · intro w hw
      rw [mem_diagW] at hw
      funext i; fin_cases i
      · exact hw.symm
      · rfl
    · ext v
      rw [LinearMap.mem_ker, hσ, mem_diagW, ← two]
      constructor
      · intro h
        simpa using congr_fun h 0
      · intro h
        funext i; fin_cases i <;> simp [h]
    · rintro ⟨U, hU, hc⟩
      have hne : U ≠ ⊥ := by
        intro h
        have : diagW = ⊤ := by simpa [h] using hc.sup_eq_top
        have h2 : (![1, 0] : Fin 2 → ZMod 2) ∈ diagW := this ▸ Submodule.mem_top
        rw [mem_diagW] at h2
        revert h2; decide
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hne
      have hs := hU (swap 0 1) u hu
      have hsum : u + swapRep (swap 0 1) u ∈ diagW := by
        rw [mem_diagW]
        change u 0 + u ((swap (0:Fin 2) 1).symm 0) = u 1 + u ((swap (0:Fin 2) 1).symm 1)
        have e1 : (swap (0:Fin 2) 1).symm 0 = 1 := by decide
        have e2 : (swap (0:Fin 2) 1).symm 1 = 0 := by decide
        rw [e1, e2, add_comm]
      have h0 := Submodule.disjoint_def.mp hc.disjoint _ hsum (U.add_mem hu hs)
      have h01 : u 0 + u 1 = 0 := by
        have := congr_fun h0 0
        change u 0 + u ((swap (0:Fin 2) 1).symm 0) = 0 at this
        have e1 : (swap (0:Fin 2) 1).symm 0 = 1 := by decide
        rwa [e1] at this
      rw [two] at h01
      exact hu0 (Submodule.disjoint_def.mp hc.disjoint u ((mem_diagW u).mpr h01) hu)

/-! ### Exercise 9 -/

lemma count_chars (G : Type*) [Group G] [Finite G] (k m : ℕ)
    (hk : Nat.card (commutator G) = k) (hm : Nat.card G = m * k) (hk0 : 0 < k) :
    Nat.card (G →* ℂˣ) = m := by
  have h1 : Nat.card (G →* ℂˣ) = Nat.card (Group.Abelianization G →* ℂˣ) :=
    Nat.card_congr Group.Abelianization.lift
  have h2 : Nat.card (Group.Abelianization G →* ℂˣ) = Nat.card (Group.Abelianization G) :=
    Nat.card_congr
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Group.Abelianization G) ℂ).some.toEquiv
  have h3 : Nat.card (Group.Abelianization G) = (commutator G).index := rfl
  have h4 := (commutator G).index_mul_card
  rw [hk, hm] at h4
  rw [h1, h2, h3]
  exact Nat.eq_of_mul_eq_mul_right hk0 h4

lemma card_commutator (G : Type*) [Group G] [Fintype G] [DecidableEq G] (T : Finset G)
    (hT : T = Finset.image (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) Finset.univ)
    (h1 : (1 : G) ∈ T) (hmul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) (hinv : ∀ x ∈ T, x⁻¹ ∈ T) :
    Nat.card (commutator G) = T.card := by
  have mem : ∀ x, x ∈ T ↔ ∃ a b : G, ⁅a, b⁆ = x := by
    intro x
    simp [hT, commutatorElement_def]
  let H : Subgroup G :=
    { carrier := T
      one_mem' := h1
      mul_mem' := fun a b => hmul _ a _ b
      inv_mem' := fun a => hinv _ a }
  have : commutator G = H := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      exact (mem _).mpr ⟨a, b, rfl⟩
    · intro x hx
      obtain ⟨a, b, rfl⟩ := (mem x).mp hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [this]
  change Nat.card (T : Set G) = T.card
  simp

/-- A finite non-abelian group has an irreducible complex representation of dimension `> 1`. -/
lemma exists_big_irreducible (G : Type*) [Group G] [Finite G] (hna : ¬ ∀ a b : G, a * b = b * a) :
    ∃ S : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
      IsSimpleModule (MonoidAlgebra ℂ G) S ∧
        1 < Module.finrank ℂ (S.restrictScalars ℂ) := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  by_contra hcon
  push Not at hcon
  apply hna
  intro a b
  set A := MonoidAlgebra ℂ G
  set c : A := MonoidAlgebra.of ℂ G a * MonoidAlgebra.of ℂ G b
    - MonoidAlgebra.of ℂ G b * MonoidAlgebra.of ℂ G a with hc
  have key : ∀ S : Submodule A A, IsSimpleModule A S → ∀ x ∈ S, c * x = 0 := by
    intro S hS x hx
    have hle := hcon S hS
    haveI := IsSimpleModule.nontrivial A S
    haveI : Nontrivial (S.restrictScalars ℂ) := ‹Nontrivial S›
    have h1 : Module.finrank ℂ (S.restrictScalars ℂ) = 1 := by
      have h2 : 0 < Module.finrank ℂ (S.restrictScalars ℂ) := Module.finrank_pos
      exact le_antisymm hle h2
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
    have sc : ∀ t : A, ∃ d : ℂ, ∀ y ∈ S, t * y = d • y := by
      intro t
      obtain ⟨d, hd⟩ := hv ⟨t * v.1, S.smul_mem t v.2⟩
      refine ⟨d, fun y hy => ?_⟩
      obtain ⟨e, he⟩ := hv ⟨y, hy⟩
      have hd' : d • (v : A) = t * v.1 := congrArg Subtype.val hd
      have he' : e • (v : A) = y := congrArg Subtype.val he
      rw [← he', mul_smul_comm, ← hd', smul_comm]
    obtain ⟨d, hd⟩ := sc (MonoidAlgebra.of ℂ G a)
    obtain ⟨e, he⟩ := sc (MonoidAlgebra.of ℂ G b)
    have m1 : d • x ∈ S := by rw [← hd x hx]; exact S.smul_mem _ hx
    have m2 : e • x ∈ S := by rw [← he x hx]; exact S.smul_mem _ hx
    rw [hc, sub_mul, mul_assoc, mul_assoc, he x hx, hd x hx, mul_smul_comm, mul_smul_comm,
      hd x hx, he x hx, smul_comm, sub_self]
  have h1 : (1 : A) ∈ sSup {m : Submodule A A | IsSimpleModule A m} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  have hc1 : ∀ x ∈ sSup {m : Submodule A A | IsSimpleModule A m}, c * x = 0 := by
    intro x hx
    rw [sSup_eq_iSup'] at hx
    induction hx using Submodule.iSup_induction' with
    | mem i x hx => exact key i.1 i.2 x hx
    | zero => rw [mul_zero]
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  have := hc1 1 h1
  rw [mul_one, hc, sub_eq_zero, ← map_mul, ← map_mul] at this
  exact MonoidAlgebra.of_injective this

lemma mem_commutator_iff_of (G : Type*) [Group G] [Fintype G] [DecidableEq G] (T : Finset G)
    (hT : T = Finset.image (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) Finset.univ)
    (h1 : (1 : G) ∈ T) (hmul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) (hinv : ∀ x ∈ T, x⁻¹ ∈ T)
    (x : G) : x ∈ commutator G ↔ x ∈ T := by
  have mem : ∀ x, x ∈ T ↔ ∃ a b : G, ⁅a, b⁆ = x := by
    intro x
    simp [hT, commutatorElement_def]
  let H : Subgroup G :=
    { carrier := T
      one_mem' := h1
      mul_mem' := fun a b => hmul _ a _ b
      inv_mem' := fun a => hinv _ a }
  have : commutator G = H := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      exact (mem _).mpr ⟨a, b, rfl⟩
    · intro x hx
      obtain ⟨a, b, rfl⟩ := (mem x).mp hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [this]; rfl

set_option maxRecDepth 20000 in
/-- x.grp.extensions.representations-and-maschke.09.solution -/
theorem sol09 :
    -- one-dimensional representations up to isomorphism are the homomorphisms to ℂˣ
    (∀ (G V : Type*) [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      Module.finrank ℂ V = 1 → ∃ χ : G →* ℂˣ, ∀ g v, ρ g v = (χ g : ℂ) • v) ∧
    (∀ (G : Type*) [Group G] (χ ψ : G →* ℂˣ) (e : ℂ ≃ₗ[ℂ] ℂ),
      (∀ g z, e ((χ g : ℂ) * z) = (ψ g : ℂ) * e z) → χ = ψ) ∧
    Nat.card (Perm (Fin 3) →* ℂˣ) = 2 ∧
    Nat.card (alternatingGroup (Fin 4) →* ℂˣ) = 3 ∧
    Nat.card (QuaternionGroup 2 →* ℂˣ) = 4 ∧
    Nat.card (DihedralGroup 4 →* ℂˣ) = 4 ∧
    (∀ (G : Type) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) →
      ∃ S : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
        IsSimpleModule (MonoidAlgebra ℂ G) S ∧
          1 < Module.finrank ℂ (S.restrictScalars ℂ)) ∧
    (¬ ∀ a b : Perm (Fin 3), a * b = b * a) ∧
    (¬ ∀ a b : alternatingGroup (Fin 4), a * b = b * a) ∧
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    -- the derived subgroups and their indices
    (commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      (commutator (Perm (Fin 3))).index = 2) ∧
    ((∀ x : alternatingGroup (Fin 4), x ∈ commutator (alternatingGroup (Fin 4)) ↔ x * x = 1) ∧
      Nat.card (commutator (alternatingGroup (Fin 4))) = 4 ∧
      (commutator (alternatingGroup (Fin 4))).index = 3) ∧
    ((commutator (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, QuaternionGroup.a 2} ∧
      (QuaternionGroup.a 2 : QuaternionGroup 2) = (QuaternionGroup.a 1) ^ 2 ∧
      (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 ∧ (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 ∧
      (commutator (QuaternionGroup 2)).index = 4) ∧
    ((commutator (DihedralGroup 4) : Set (DihedralGroup 4)) =
        Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4) ∧
      (commutator (DihedralGroup 4)).index = 4) ∧
    -- the two one-dimensional representations of `S₃`: trivial and sign
    ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Perm.sign (α := Fin 3)) ≠ 1 ∧
      ∀ χ : Perm (Fin 3) →* ℂˣ,
        χ = 1 ∨ χ = (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Perm.sign) := by
  have s3 : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
    ext x
    rw [mem_commutator_iff_of _ _ rfl (by decide) (by decide) (by decide), Perm.mem_alternatingGroup]
    revert x; decide
  have idx : ∀ (G : Type) [Group G] (H : Subgroup G) (k m : ℕ), Nat.card H = k → Nat.card G = m * k →
      0 < k → H.index = m := by
    intro G _ H k m hk hm hk0
    have := H.index_mul_card
    rw [hk, hm] at this
    exact Nat.eq_of_mul_eq_mul_right hk0 this
  have i3 : (commutator (Perm (Fin 3))).index = 2 := by
    refine idx _ _ 3 2 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  have a4c : Nat.card (commutator (alternatingGroup (Fin 4))) = 4 := by
    rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
  have sgn : (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Perm.sign (α := Fin 3)) ≠ 1 := by
    intro h
    have := congrArg Units.val (DFunLike.congr_fun h (Equiv.swap 0 1))
    rw [MonoidHom.comp_apply, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at this
    norm_num at this
  have c2 : Nat.card (Perm (Fin 3) →* ℂˣ) = 2 := by
    refine count_chars _ 3 2 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, ?_, c2, ?_, ?_, ?_, fun G _ _ h => exists_big_irreducible G h,
    by decide, by decide, by decide, by decide, ⟨s3, i3⟩, ⟨?_, a4c, ?_⟩,
    ⟨?_, by decide, by decide, by decide, ?_⟩, ⟨?_, ?_⟩, sgn, fun χ => ?_⟩
  · intro G V _ _ _ ρ h1
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
    choose c hc using fun g => hv (ρ g v)
    have act : ∀ g x, ρ g x = c g • x := by
      intro g x
      obtain ⟨d, rfl⟩ := hv x
      rw [map_smul, ← hc g, smul_comm]
    have inj : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv0 h
    let f : G →* ℂ :=
      { toFun := c
        map_one' := inj _ _ (by rw [← act, map_one, one_smul]; rfl)
        map_mul' := fun a b => inj _ _ (by
          rw [← act, map_mul, Module.End.mul_apply, act b, act a, smul_smul, mul_comm]) }
    exact ⟨f.toHomUnits, fun g x => act g x⟩
  · intro G _ χ ψ e h
    ext g
    have a := h g 1
    have b : e ((χ g : ℂ) * 1) = (χ g : ℂ) * e 1 := by
      rw [← smul_eq_mul, map_smul, smul_eq_mul]
    have e1 : e 1 ≠ 0 := e.map_ne_zero_iff.mpr one_ne_zero
    exact mul_right_cancel₀ e1 (b.symm.trans a)
  · refine count_chars _ 4 3 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · refine count_chars _ 2 4 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · refine count_chars _ 2 4 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · intro x
    rw [mem_commutator_iff_of _ _ rfl (by decide) (by decide) (by decide)]
    revert x; decide
  · refine idx _ _ 4 3 a4c ?_ (by norm_num)
    rw [Nat.card_eq_fintype_card]; decide
  · ext x
    rw [SetLike.mem_coe, mem_commutator_iff_of _ _ rfl (by decide) (by decide) (by decide),
      Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · refine idx _ _ 2 4 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_commutator_iff_of _ _ rfl (by decide) (by decide) (by decide),
      mem_zpowers_iff_mem_range_orderOf]
    have : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    rw [this]
    revert x; decide
  · refine idx _ _ 2 4 ?_ ?_ (by norm_num)
    · rw [card_commutator _ _ rfl (by decide) (by decide) (by decide)]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · have : Finite (Perm (Fin 3) →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [c2]; norm_num)
    have := Fintype.ofFinite (Perm (Fin 3) →* ℂˣ)
    rw [Nat.card_eq_fintype_card] at c2
    by_contra h
    push Not at h
    have := Finset.card_le_univ ({χ, 1, (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Perm.sign} :
      Finset (Perm (Fin 3) →* ℂˣ))
    rw [c2, Finset.card_insert_of_notMem (by rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact h),
      Finset.card_pair sgn.symm] at this
    omega

/-! ### Exercise 10 -/

/-- x.grp.extensions.representations-and-maschke.10.solution -/
theorem sol10 :
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ u : GL (Fin 2) (ZMod p), u.val = !![1, 1; 0, 1] ∧ orderOf u = p ∧
        ∀ (K : Type*) [Field K] [Algebra (ZMod p) K],
          ¬ ∃ (s : GL (Fin 2) K) (d : Fin 2 → K),
            (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) K) u).val
              = s.val * Matrix.diagonal d * (s⁻¹).val) ∧
    (∀ (n : ℕ) (A : GL (Fin n) ℂ), IsOfFinOrder A →
      ∃ (s : GL (Fin n) ℂ) (d : Fin n → ℂ), (s⁻¹).val * A.val * s.val = Matrix.diagonal d) := by
  constructor
  · intro p hp
    let u : GL (Fin 2) (ZMod p) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
    have hu : u.val = !![1, 1; 0, 1] := rfl
    have hpow : ∀ k : ℕ, (u ^ k).val = !![1, (k : ZMod p); 0, 1] := by
      intro k
      induction k with
      | zero => simp [Matrix.one_fin_two]
      | succ k ih =>
        rw [pow_succ, Units.val_mul, ih, hu, Matrix.mul_fin_two]
        simp [add_comm]
    have hone : ∀ k : ℕ, u ^ k = 1 ↔ p ∣ k := by
      intro k
      rw [← ZMod.natCast_eq_zero_iff, Units.ext_iff, hpow, Units.val_one, Matrix.one_fin_two]
      constructor
      · intro h
        simpa using congrFun (congrFun h 0) 1
      · intro h; rw [h]
    refine ⟨u, hu, ?_, ?_⟩
    · exact orderOf_eq_prime ((hone p).mpr dvd_rfl) (fun h => by
        have := (hone 1).mp (by rw [pow_one]; exact h)
        exact hp.out.not_dvd_one this)
    · intro K _ _
      rintro ⟨s, d, h⟩
      set M : Matrix (Fin 2) (Fin 2) K :=
        (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) K) u).val with hM
      have hMv : M = !![1, 1; 0, 1] := by
        ext i j
        change algebraMap (ZMod p) K (u.val i j) = _
        rw [hu]; fin_cases i <;> fin_cases j <;> simp
      have hsq : (M - 1) * (M - 1) = 0 := by
        rw [hMv, Matrix.one_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hs1 : (s⁻¹).val * s.val = 1 := s.inv_mul
      have hs2 : s.val * (s⁻¹).val = 1 := s.mul_inv
      have hD : Matrix.diagonal d = (s⁻¹).val * M * s.val := by
        rw [h]
        simp only [Matrix.mul_assoc, hs1, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hs1, Matrix.one_mul]
      have hD1 : Matrix.diagonal d - 1 = (s⁻¹).val * (M - 1) * s.val := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hs1, hD]
      have hsqD : (Matrix.diagonal d - 1) * (Matrix.diagonal d - 1) = 0 := by
        rw [hD1]
        have : (s⁻¹).val * (M - 1) * s.val * ((s⁻¹).val * (M - 1) * s.val)
            = (s⁻¹).val * ((M - 1) * ((s.val * (s⁻¹).val) * (M - 1))) * s.val := by
          simp only [Matrix.mul_assoc]
        rw [this, hs2, Matrix.one_mul, hsq, Matrix.mul_zero, Matrix.zero_mul]
      have hd : ∀ i, d i = 1 := by
        intro i
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal] at hsqD
        have := congrFun (congrFun hsqD i) i
        rw [Matrix.diagonal_apply_eq, Matrix.zero_apply] at this
        exact sub_eq_zero.mp (mul_self_eq_zero.mp this)
      have hdiag : Matrix.diagonal d = 1 := by
        rw [← Matrix.diagonal_one]; exact congrArg _ (funext hd)
      rw [hdiag, Matrix.mul_one, hs2, hMv] at h
      have := congrFun (congrFun h 0) 1
      simp at this
  · intro n A hA
    obtain ⟨m, hm, hAm⟩ := isOfFinOrder_iff_pow_eq_one.mp hA
    let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A.val
    have hfm : f ^ m = 1 := by
      have : A.val ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hAm, Units.val_one]
      simp only [f, ← map_pow, this, map_one]
    have hss : f.IsSemisimple := by
      refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (p := Polynomial.X ^ m - Polynomial.C (1 : ℂ)) ?_ ?_
      · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hm.ne')
          one_ne_zero).squarefree
      · simp [hfm]
    have htop : ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
      have := Module.End.iSup_maxGenEigenspace_eq_top f
      simpa only [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using this
    have hint : DirectSum.IsInternal (fun μ : ℂ => f.eigenspace μ) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep htop
    let b := hint.collectedBasis (fun μ => Module.finBasis ℂ (f.eigenspace μ))
    haveI : Finite (Σ μ : ℂ, Fin (Module.finrank ℂ (f.eigenspace μ))) :=
      Module.Finite.finite_basis b
    haveI := Fintype.ofFinite (Σ μ : ℂ, Fin (Module.finrank ℂ (f.eigenspace μ)))
    have hcard : Fintype.card (Σ μ : ℂ, Fin (Module.finrank ℂ (f.eigenspace μ))) = n := by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
    let e := Fintype.equivFinOfCardEq hcard
    let b' := b.reindex e
    let d : Fin n → ℂ := fun i => (e.symm i).1
    have hev : ∀ i, f (b' i) = d i • b' i := by
      intro i
      have := hint.collectedBasis_mem (fun μ => Module.finBasis ℂ (f.eigenspace μ)) (e.symm i)
      rw [Module.End.mem_eigenspace_iff] at this
      simpa only [b', Module.Basis.reindex_apply] using this
    let std := Pi.basisFun ℂ (Fin n)
    let S := std.toMatrix b'
    let T := b'.toMatrix std
    have h1 : S * T = 1 := std.toMatrix_mul_toMatrix_flip b'
    have h2 : T * S = 1 := b'.toMatrix_mul_toMatrix_flip std
    let s : GL (Fin n) ℂ := ⟨S, T, h1, h2⟩
    have hAS : A.val * S = S * Matrix.diagonal d := by
      ext i j
      have l : (A.val * S) i j = f (b' j) i := rfl
      rw [l, hev, Matrix.mul_diagonal]
      exact mul_comm (d j) (b' j i)
    refine ⟨s, d, ?_⟩
    change T * A.val * S = Matrix.diagonal d
    rw [Matrix.mul_assoc, hAS, ← Matrix.mul_assoc, h2, Matrix.one_mul]

end Arche.Lessons.Sol.L5.B17
