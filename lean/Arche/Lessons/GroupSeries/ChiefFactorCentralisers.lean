import Mathlib.GroupTheory.SpecificGroups.Alternating
import Arche.Lessons.GroupSeries.ChiefByFactors

/-!
# Centralisers of chief factors

`G` acts on a factor `H / K` of normal subgroups by conjugation, and the centraliser `C_G(H / K)` is
the kernel of this action.
-/

namespace Arche.Lessons.GroupSeries.ChiefFactorCentralisers

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.ChiefByFactors

universe u

variable {G : Type u} [Group G]

section Action

variable (H K : Subgroup G) [H.Normal] [K.Normal]

/-- The action by conjugation `g ↦ θ_g`, where `θ_g (h K) = g h g⁻¹ K`. -/
def action : G →* MulAut (Factor H K) := MonoidHom.mk'
  (fun g => QuotientGroup.congr _ _ (MulAut.conjNormal g : MulAut H) (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ‹K.Normal›.conj_mem _ hy g
    · intro hx
      refine ⟨(MulAut.conjNormal g : MulAut H).symm x, ?_, MulEquiv.apply_symm_apply _ x⟩
      change (((MulAut.conjNormal g : MulAut H).symm x : H) : G) ∈ K
      rw [MulAut.conjNormal_symm_apply]
      simpa using ‹K.Normal›.conj_mem _ hx g⁻¹))
  fun g g' => by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    simp [MulAut.conjNormal_apply, mul_assoc]

theorem action_mk (g : G) (h : H) : action H K g (QuotientGroup.mk h) =
    QuotientGroup.mk ⟨g * h * g⁻¹, ‹H.Normal›.conj_mem h h.2 g⟩ :=
  congrArg QuotientGroup.mk (Subtype.ext (MulAut.conjNormal_apply g h))

omit [H.Normal] in
/-- Two cosets of `K` in `H` agree exactly when `x y⁻¹ ∈ K`, as `K` is normal. -/
theorem mk_eq_mk_iff (x y : H) :
    (QuotientGroup.mk x : Factor H K) = QuotientGroup.mk y ↔ (x : G) * (y : G)⁻¹ ∈ K := by
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]; rfl

theorem mem_ker_action (g : G) : g ∈ (action H K).ker ↔ g ∈ factorCentraliser H K := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg h hh => ?_, fun hg => MulEquiv.ext fun x => ?_⟩
  · have := DFunLike.congr_fun hg (QuotientGroup.mk ⟨h, hh⟩)
    rw [action_mk] at this
    exact (mk_eq_mk_iff H K _ _).1 this
  · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    rw [action_mk]
    exact (mk_eq_mk_iff H K _ _).2 (hg h h.2)

/-- `C_G(H / K)` as a subgroup: its set of elements is `factorCentraliser H K`, and it is the kernel
of the action. -/
def centraliser : Subgroup G := (action H K).ker.copy (factorCentraliser H K)
  (Set.ext fun g => (mem_ker_action H K g).symm)

theorem centraliser_eq_ker : centraliser H K = (action H K).ker := Subgroup.copy_eq _ _ _

variable {H K}

theorem mem_centraliser {g : G} : g ∈ centraliser H K ↔ ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ K := Iff.rfl

theorem le_centraliser : K ≤ centraliser H K := fun g hg h _ => by
  rw [show g * h * g⁻¹ * h⁻¹ = g * (h * g⁻¹ * h⁻¹) by group]
  exact mul_mem hg (‹K.Normal›.conj_mem _ (inv_mem hg) h)

/-- `gK` commutes with `H / K` in `G / K` exactly when `g ∈ C`. -/
theorem mk_mem_centralizer_iff (g : G) : (QuotientGroup.mk' K g) ∈
    Subgroup.centralizer (inQuotient H K : Set (G ⧸ K)) ↔ g ∈ centraliser H K := by
  rw [Subgroup.mem_centralizer_iff, mem_centraliser]
  have key (h : G) : QuotientGroup.mk' K h * QuotientGroup.mk' K g =
      QuotientGroup.mk' K g * QuotientGroup.mk' K h ↔ g * h * g⁻¹ * h⁻¹ ∈ K := by
    rw [← map_mul, ← map_mul, eq_comm]
    refine (QuotientGroup.eq_iff_div_mem (N := K) (x := g * h) (y := h * g)).trans ?_
    rw [div_eq_mul_inv, mul_inv_rev]; simp only [mul_assoc]
  constructor
  · exact fun hg h hh => (key h).1 (hg _ ⟨h, hh, rfl⟩)
  · rintro hg _ ⟨h, hh, rfl⟩
    exact (key h).2 (hg h hh)

theorem centraliser_inQuotient : inQuotient (centraliser H K) K =
    Subgroup.centralizer (inQuotient H K : Set (G ⧸ K)) := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
  rw [mk_mem_centralizer_iff, ← Subgroup.mem_comap, comap_inQuotient le_centraliser]

end Action

section ChiefFactors

variable {H K : Subgroup G} [H.Normal] [K.Normal]

/-- `Z(H / K) = (H ∩ C) / K`. -/
theorem mk_mem_center_iff (h : H) :
    (QuotientGroup.mk h : Factor H K) ∈ Subgroup.center (Factor H K) ↔
      (h : G) ∈ centraliser H K := by
  rw [Subgroup.mem_center_iff, mem_centraliser]
  constructor
  · intro hh x hx
    have := (mk_eq_mk_iff H K (h * ⟨x, hx⟩) ((⟨x, hx⟩ : H) * h)).1
      (hh (QuotientGroup.mk ⟨x, hx⟩)).symm
    simpa [mul_assoc] using this
  · intro hh y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine ((mk_eq_mk_iff H K (h * x) (x * h)).2 ?_).symm
    simpa [mul_assoc] using hh x x.2

/-- The isomorphism of `H / K`, as the quotient group, with `H / K`, as a subgroup of `G / K`. -/
noncomputable def toQuotient (H K : Subgroup G) [H.Normal] [K.Normal] :
    Factor H K ≃* inQuotient H K :=
  QuotientGroup.liftEquiv _ (φ := (QuotientGroup.mk' K).subgroupMap H)
    ((QuotientGroup.mk' K).subgroupMap_surjective H) (by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact (QuotientGroup.eq_one_iff (N := K) (x : G)).symm)

theorem toQuotient_mk (h : H) :
    (toQuotient H K (QuotientGroup.mk h) : G ⧸ K) = QuotientGroup.mk' K (h : G) := rfl

/-- Conjugation by `gK` on `H / K ≤ G / K` is the action of `g`. -/
theorem toQuotient_action (g : G) (x : Factor H K) : (toQuotient H K (action H K g x) : G ⧸ K) =
    QuotientGroup.mk' K g * toQuotient H K x * (QuotientGroup.mk' K g)⁻¹ := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  rw [action_mk, toQuotient_mk, toQuotient_mk, ← map_inv, ← map_mul, ← map_mul]

/-- A subgroup of a chief factor `H / K` that the action of `G` does not move is trivial or everything,
because `H / K` is a minimal normal subgroup of `G / K`. -/
theorem eq_bot_or_top_of_invariant (hc : IsChiefFactor H K) (U : Subgroup (Factor H K))
    (hU : ∀ g, ∀ x ∈ U, action H K g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hm := (chiefFactor_iff hc.1 hc.2.2.1).1 hc
  let f : Factor H K →* G ⧸ K := (inQuotient H K).subtype.comp (toQuotient H K).toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp (toQuotient H K).injective
  have hr : (⊤ : Subgroup (Factor H K)).map f = inQuotient H K := by
    have h1 : (⊤ : Subgroup (Factor H K)).map (toQuotient H K).toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective _ (toQuotient H K).surjective
    rw [← Subgroup.map_map, h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hn : (U.map f).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y
    exact ⟨action H K g x, hU g x hx, toQuotient_action g x⟩⟩
  rcases hm.2.2 _ hn (hr ▸ Subgroup.map_mono le_top) with h | h
  · left; exact (Subgroup.map_eq_bot_iff_of_injective _ hf).1 h
  · right; exact Subgroup.map_injective hf (h.trans hr.symm)

omit [H.Normal] in
theorem nontrivial_factor (hc : IsChiefFactor H K) : Nontrivial (Factor H K) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_factor_iff]
  exact hc.2.2.1.not_ge

/-- The centre of a chief factor is characteristic, so it is trivial or everything. -/
theorem center_eq_bot_or_top (hc : IsChiefFactor H K) :
    Subgroup.center (Factor H K) = ⊥ ∨ Subgroup.center (Factor H K) = ⊤ :=
  eq_bot_or_top_of_invariant hc _ fun g x hx => by
    have := Subgroup.characteristic_iff_map_le.1
      (inferInstance : (Subgroup.center (Factor H K)).Characteristic) (action H K g)
    exact this ⟨x, hx, rfl⟩

/-- Part 2, abelian case. -/
theorem le_centraliser_of_abelian (hab : ∀ x y : Factor H K, x * y = y * x) :
    H ≤ centraliser H K := fun h hh =>
  (mk_mem_center_iff ⟨h, hh⟩).1 (Subgroup.mem_center_iff.2 fun _ => hab _ _)

/-- Part 2, non-abelian case. -/
theorem inf_centraliser_of_not_abelian (hc : IsChiefFactor H K)
    (hab : ¬ ∀ x y : Factor H K, x * y = y * x) : H ⊓ centraliser H K = K := by
  have hz := (center_eq_bot_or_top hc).resolve_right fun h => hab fun x y =>
    (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top x) y).symm
  refine le_antisymm (fun h ⟨hh, hC⟩ => ?_) (le_inf hc.2.2.1.le le_centraliser)
  have h1 := (mk_mem_center_iff (H := H) (K := K) ⟨h, hh⟩).2 hC
  rw [hz, Subgroup.mem_bot] at h1
  exact (QuotientGroup.eq_one_iff (N := K.subgroupOf H) ⟨h, hh⟩).1 h1

/-- Part 3: if the action is trivial, it moves no subgroup of `H / K`. -/
theorem prime_of_central (hc : IsChiefFactor H K) (hC : centraliser H K = ⊤) :
    IsCyclic (Factor H K) ∧ (Nat.card (Factor H K)).Prime := by
  have hsub (Y : Subgroup (Factor H K)) : Y = ⊥ ∨ Y = ⊤ :=
    eq_bot_or_top_of_invariant hc Y fun g x hx => by
      have : g ∈ (action H K).ker := centraliser_eq_ker H K ▸ hC ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker.1 this]; exact hx
  have := nontrivial_factor hc
  obtain ⟨x, hx⟩ := exists_ne (1 : Factor H K)
  have htop : Subgroup.zpowers x = ⊤ :=
    (hsub _).resolve_left fun h => hx (Subgroup.zpowers_eq_bot.1 h)
  have hcyc : IsCyclic (Factor H K) := ⟨x, fun y => by
    have := Subgroup.mem_top y
    rwa [← htop] at this⟩
  have : IsSimpleGroup (Factor H K) := ⟨fun Y _ => hsub Y⟩
  exact ⟨hcyc, Group.is_simple_iff_prime_card.1 inferInstance⟩

/-- Part 4: `θ'_g = φ θ_g φ⁻¹` for a `G`-isomorphism `φ`. -/
theorem centraliser_eq_of_chiefIso {H' K' : Subgroup G} [H'.Normal] [K'.Normal]
    (h : ChiefIso H K H' K') : centraliser H K = centraliser H' K' := by
  obtain ⟨φ, hφ⟩ := h
  have key (g : G) : action H' K' g = (φ.symm.trans (action H K g)).trans φ := by
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h', e⟩ := QuotientGroup.mk_surjective (φ (QuotientGroup.mk h))
    change _ = φ (action H K g (φ.symm (φ (QuotientGroup.mk h))))
    rw [φ.symm_apply_apply, action_mk, hφ g h h' e.symm, ← e, action_mk]
  rw [centraliser_eq_ker, centraliser_eq_ker]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, key]
  constructor
  · intro hg
    ext y
    rw [hg]; exact φ.apply_symm_apply y
  · intro hg
    ext x
    have := DFunLike.congr_fun hg (φ x)
    change φ (action H K g (φ.symm (φ x))) = φ x at this
    rw [φ.symm_apply_apply] at this
    exact φ.injective this

end ChiefFactors

/-- grp.series.chief-factor-centraliser-properties.proof-kernel-of-the-action-on-the-factor -/
theorem centraliser_properties (G : Type u) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (_hKH : K ≤ H) :
    ((centraliser H K : Set G) = {g | ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ K} ∧
      (centraliser H K).Normal ∧ K ≤ centraliser H K ∧
      (centraliser H K).map (QuotientGroup.mk' K) =
        Subgroup.centralizer (H.map (QuotientGroup.mk' K) : Set (G ⧸ K)) ∧
      ∃ θ : G →* MulAut (Factor H K),
        (∀ (g : G) (h : H), θ g (QuotientGroup.mk h) =
          QuotientGroup.mk ⟨g * h * g⁻¹, ‹H.Normal›.conj_mem h h.2 g⟩) ∧
        θ.ker = centraliser H K ∧
        ∃ _ : (centraliser H K).Normal, Nonempty (G ⧸ centraliser H K ≃* θ.range)) ∧
    (IsChiefFactor H K →
      ((∀ x y : Factor H K, x * y = y * x) → H ≤ centraliser H K) ∧
      ((¬ ∀ x y : Factor H K, x * y = y * x) → H ⊓ centraliser H K = K)) ∧
    (IsChiefFactor H K → centraliser H K = ⊤ → (Nat.card (Factor H K)).Prime) ∧
    (∀ (H' K' : Subgroup G) [H'.Normal] [K'.Normal], K' ≤ H' → ChiefIso H K H' K' →
      centraliser H K = centraliser H' K') := by
  have hn : (centraliser H K).Normal := centraliser_eq_ker H K ▸ MonoidHom.normal_ker _
  refine ⟨⟨rfl, hn, le_centraliser, centraliser_inQuotient, action H K, action_mk H K,
    (centraliser_eq_ker H K).symm, hn, ⟨?_⟩⟩, fun hc => ⟨le_centraliser_of_abelian,
    inf_centraliser_of_not_abelian hc⟩, fun hc hC => (prime_of_central hc hC).2,
    fun H' K' _ _ _ h => centraliser_eq_of_chiefIso h⟩
  exact (QuotientGroup.quotientMulEquivOfEq (centraliser_eq_ker H K)).trans
    (QuotientGroup.quotientKerEquivRange (action H K))

/-- The remark that the converse of part 3 fails: `A₃ / 1` is a chief factor of `S₃` of order `3`
that is not central. -/
theorem converse_of_part_three_fails :
    IsChiefFactor (alternatingGroup (Fin 3)) ⊥ ∧
      Nat.card (Factor (alternatingGroup (Fin 3)) ⊥) = 3 ∧
      centraliser (alternatingGroup (Fin 3)) ⊥ ≠ ⊤ := by
  have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨inferInstance, inferInstance, bot_lt_iff_ne_bot.2 fun h => ?_, ?_⟩, ?_, fun h => ?_⟩
  · rw [h, Subgroup.card_bot] at h3; omega
  · rintro X - ⟨h1, h2⟩
    have hd := Subgroup.card_dvd_of_le h2.le
    rw [h3] at hd
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with e | e
    · exact h1.ne' (Subgroup.card_eq_one.1 e)
    · exact h2.ne (Subgroup.eq_of_le_of_card_ge h2.le (by rw [h3, e]))
  · obtain ⟨_, ⟨e⟩⟩ := factor_bot_equiv (alternatingGroup (Fin 3))
    exact (Nat.card_congr e.toEquiv).trans h3
  · have hm : Equiv.swap (0 : Fin 3) 1 ∈ centraliser (alternatingGroup (Fin 3)) ⊥ :=
      h ▸ Subgroup.mem_top _
    have := mem_centraliser.1 hm (Equiv.swap 0 1 * Equiv.swap 1 2)
      (Equiv.Perm.mem_alternatingGroup.2 (by decide))
    rw [Subgroup.mem_bot] at this
    revert this; decide

end Arche.Lessons.GroupSeries.ChiefFactorCentralisers
