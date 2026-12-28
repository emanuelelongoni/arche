import Arche.Lessons.GroupProofs.FreeProducts1.TwoFactors
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! The factors of a free product, read off from the reduced sequences: the factors are the sequences
of length at most one, and the terms from one factor can be moved to the front. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.ReadOff

open Shared Diamond Evaluate TwoFactors

universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Different elements of `G` give different sequences. -/
theorem inG_injective : Function.Injective (inG : G →* FreeProd G H) := fun _ _ e =>
  congrArg ULift.down (iota_injective (G := Fam G H) true e)

theorem inH_injective : Function.Injective (inH : H →* FreeProd G H) := fun _ _ e =>
  congrArg ULift.down (iota_injective (G := Fam G H) false e)

/-- A one-term sequence with a letter of `G` is not one with a letter of `H`. -/
theorem inter : (inG : G →* FreeProd G H).range ⊓ inH.range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨g, rfl⟩, ⟨h, e⟩⟩
  by_cases hg : g = 1
  · rw [hg, map_one]
    exact Subgroup.one_mem _
  · exfalso
    have e' := congrArg Subtype.val e
    by_cases hh : h = 1
    · rw [hh, map_one, inG_val hg] at e'
      exact List.cons_ne_nil _ _ e'.symm
    · rw [inG_val hg, inH_val hh] at e'
      have := congrArg (List.map Sigma.fst) e'
      simp [letG, letH] at this

/-- The retraction of `G ∗ H`: multiply the terms from `G`. -/
noncomputable def retr : FreeProd G H →* G := eval (pair (MonoidHom.id G) (1 : H →* G))

theorem retr_apply (z : FreeProd G H) : retr z = (partG z.1).prod := by
  rw [retr, eval_apply, val_partG]

theorem retr_comp : (retr (G := G) (H := H)).comp inG = MonoidHom.id G ∧
    (retr (G := G) (H := H)).comp inH = 1 := by
  refine (comp_pair retr (pair (MonoidHom.id G) (1 : H →* G))).1 fun b => ?_
  rw [pair_in]
  exact eval_iota _ b

/-- A reduced sequence with first letter `x` is `[x]` times the rest. -/
theorem cons_eq (x : Letter (Fam G H)) (s : Sequence (Fam G H)) (hs : IsReduced (x :: s)) :
    ∃ hs' : IsReduced s, (⟨x :: s, hs⟩ : FreeProd G H) = iotaHom x.1 x.2 * ⟨s, hs'⟩ := by
  have hs' : IsReduced s := (isReduced_append (u := [x])).1 hs |>.2.1
  refine ⟨hs', ?_⟩
  rw [← rho_self ⟨x :: s, hs⟩, ← rho_self ⟨s, hs'⟩]
  exact (rho_append [x] s).trans (congrArg (· * _) (iota_eq_rho x.1 x.2).symm)

/-- Moving the terms from `G` to the front, by induction on the length: `z = ι(r(z)) n` with `n` in the
normal closure of the image of `H`. -/
theorem move_front : ∀ (s : Sequence (Fam G H)) (hs : IsReduced s),
    ∃ n ∈ Subgroup.normalClosure (Set.range (inH : H →* FreeProd G H)),
      (⟨s, hs⟩ : FreeProd G H) = inG (retr (⟨s, hs⟩ : FreeProd G H)) * n
  | [], hs => ⟨1, Subgroup.one_mem _, by
      have : (⟨[], hs⟩ : FreeProd G H) = 1 := rfl
      rw [this, map_one, map_one, one_mul]⟩
  | ⟨true, g⟩ :: s, hs => by
      obtain ⟨hs', e⟩ := cons_eq _ s hs
      obtain ⟨n, hn, e'⟩ := move_front s hs'
      have hx : iotaHom (G := Fam G H) true g = inG (ULift.down g) := rfl
      refine ⟨n, hn, ?_⟩
      have hr : retr (inG (ULift.down g) : FreeProd G H) = ULift.down g :=
        DFunLike.congr_fun retr_comp.1 _
      rw [e, hx, map_mul, hr, map_mul, mul_assoc, ← e']
  | ⟨false, h⟩ :: s, hs => by
      obtain ⟨hs', e⟩ := cons_eq _ s hs
      obtain ⟨n, hn, e'⟩ := move_front s hs'
      have hx : iotaHom (G := Fam G H) false h = inH (ULift.down h) := rfl
      have hr : retr (inH (ULift.down h) : FreeProd G H) = 1 := DFunLike.congr_fun retr_comp.2 _
      let g' := retr (⟨s, hs'⟩ : FreeProd G H)
      refine ⟨(inG g')⁻¹ * inH (ULift.down h) * inG g' * n, Subgroup.mul_mem _ ?_ hn, ?_⟩
      · simpa using (Subgroup.normalClosure_normal (s := Set.range (inH : H →* FreeProd G H))).conj_mem
          _ (Subgroup.subset_normalClosure ⟨ULift.down h, rfl⟩) (inG g')⁻¹
      · rw [e, hx, map_mul, hr, one_mul]
        conv_lhs => rw [e']
        change inH (ULift.down h) * (inG g' * n) = inG g' * _
        group

theorem ker_retr :
    (retr (G := G) (H := H)).ker = Subgroup.normalClosure (Set.range inH) := by
  apply le_antisymm
  · rintro ⟨s, hs⟩ hz
    obtain ⟨n, hn, e⟩ := move_front s hs
    rw [MonoidHom.mem_ker.1 hz, map_one, one_mul] at e
    rwa [e]
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨h, rfl⟩
    exact DFunLike.congr_fun retr_comp.2 h

/-- `grp.free.free-product-factors-embed.proof-read-off-the-normal-form`: for every free product of `G`
and `H` there is exactly one retraction onto `G` that is trivial on `H`; the factors embed, their
images meet in the identity only, and the kernel is the normal closure of the image of `H`. On reduced
sequences the retraction multiplies the terms from `G` in order. -/
theorem retraction_to_one_factor :
    (∀ (P : Type w) [Group P] (jG : G →* P) (jH : H →* P),
      IsFreeProduct₂.{u, v, w, max u v w} jG jH →
      ∃ r : P →* G, (r.comp jG = MonoidHom.id G ∧ r.comp jH = 1) ∧
        (∀ r' : P →* G, r'.comp jG = MonoidHom.id G → r'.comp jH = 1 → r' = r) ∧
        Function.Surjective r ∧ Function.Injective jG ∧ Function.Injective jH ∧
        jG.range ⊓ jH.range = ⊥ ∧ r.ker = Subgroup.normalClosure (Set.range jH)) ∧
    ∃ r : FreeProd G H →* G, (r.comp inG = MonoidHom.id G ∧ r.comp inH = 1) ∧
      ∀ z, r z = (partG z.1).prod := by
  refine ⟨fun P _ jG jH h => ?_, retr, retr_comp, retr_apply⟩
  -- transport along the isomorphism with `G ∗ H`
  let θ := iso₂ h
  have hG : θ.toMonoidHom.comp inG = jG := MonoidHom.ext (iso₂_inG h)
  have hH : θ.toMonoidHom.comp inH = jH := MonoidHom.ext (iso₂_inH h)
  have c₁ : (retr.comp θ.symm.toMonoidHom).comp jG = MonoidHom.id G := by
    refine MonoidHom.ext fun g => ?_
    rw [← hG]
    exact (congrArg retr (θ.symm_apply_apply (inG g))).trans (DFunLike.congr_fun retr_comp.1 g)
  have c₂ : (retr.comp θ.symm.toMonoidHom).comp jH = 1 := by
    refine MonoidHom.ext fun g => ?_
    rw [← hH]
    exact (congrArg retr (θ.symm_apply_apply (inH g))).trans (DFunLike.congr_fun retr_comp.2 g)
  refine ⟨retr.comp θ.symm.toMonoidHom, ⟨c₁, c₂⟩, fun r' h₁ h₂ => ?_,
    fun g => ⟨jG g, DFunLike.congr_fun c₁ g⟩, ?_, ?_, ?_, ?_⟩
  · exact (IsFreeProduct₂.lower.{u, v, w, u} h G (MonoidHom.id G) 1).unique ⟨h₁, h₂⟩ ⟨c₁, c₂⟩
  · rw [← hG]
    exact θ.injective.comp inG_injective
  · rw [← hH]
    exact θ.injective.comp inH_injective
  · rw [← hG, ← hH, MonoidHom.range_comp, MonoidHom.range_comp,
      ← Subgroup.map_inf _ _ θ.toMonoidHom θ.injective, inter, Subgroup.map_bot]
  · have : Set.range jH = θ.toMonoidHom '' Set.range inH := by
      rw [← hH, ← Set.range_comp]
      rfl
    rw [this, ← Subgroup.map_normalClosure _ θ.toMonoidHom θ.surjective, ← ker_retr]
    ext z
    rw [Subgroup.mem_map]
    constructor
    · intro hz
      exact ⟨θ.symm z, hz, θ.apply_symm_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      exact (congrArg retr (θ.symm_apply_apply y)).trans hy

end Arche.Lessons.GroupProofs.FreeProducts1.ReadOff
