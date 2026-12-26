import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Nth
import Arche.Lessons.GroupSeries.Defs

/-! Factors of a group for `Arche.Lessons.GroupSeries.Tools`: see the list of lemmas there. -/

namespace Arche.Lessons.GroupSeries.Tools

open Arche.Lessons.GroupSeries.Defs

universe u v w

section Factors

variable {G : Type u} {G' : Type v} {G'' : Type w} [Group G] [Group G'] [Group G'']

theorem normal_iff {H K : Subgroup G} : (K.subgroupOf H).Normal ↔
    ∀ g ∈ H, ∀ k ∈ K, k ∈ H → g * k * g⁻¹ ∈ K :=
  ⟨fun h g hg k hk hk' => h.conj_mem ⟨k, hk'⟩ hk ⟨g, hg⟩,
    fun h => ⟨fun k hk g => h g g.2 k hk k.2⟩⟩

/-- `normal_iff` under a name that does not clash with Mathlib's `_root_.normal_iff`. -/
theorem normalIn_iff {H K : Subgroup G} : (K.subgroupOf H).Normal ↔
    ∀ g ∈ H, ∀ k ∈ K, k ∈ H → g * k * g⁻¹ ∈ K := normal_iff

theorem normal_mono {H K L : Subgroup G} (h : (K.subgroupOf H).Normal) (hL : L ≤ H) :
    (K.subgroupOf L).Normal :=
  normal_iff.2 fun g hg k hk hk' => normal_iff.1 h g (hL hg) k hk (hL hk')

theorem normal_of_normal {H K : Subgroup G} (h : K.Normal) : (K.subgroupOf H).Normal :=
  normal_iff.2 fun g _ k hk _ => h.conj_mem k hk g

theorem factorIso_of_hom {H K : Subgroup G} {H' K' : Subgroup G'}
    (hn : (K'.subgroupOf H').Normal) (φ : H →* H')
    (hs : ∀ y : H', ∃ x : H, y⁻¹ * φ x ∈ K'.subgroupOf H')
    (hk : ∀ x : H, (x : G) ∈ K ↔ (φ x : G') ∈ K') : FactorIso H K H' K' := by
  let ψ : H →* H' ⧸ K'.subgroupOf H' := (QuotientGroup.mk' _).comp φ
  have hψ : ψ.ker = K.subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hk]
    exact QuotientGroup.eq_one_iff _
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, (QuotientGroup.eq.2 hx).symm⟩
  have hK : (K.subgroupOf H).Normal := hψ ▸ ψ.normal_ker
  exact ⟨hK, hn, ⟨(QuotientGroup.quotientMulEquivOfEq hψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)⟩⟩

theorem factorIso_refl {H K : Subgroup G} (h : (K.subgroupOf H).Normal) : FactorIso H K H K :=
  ⟨h, h, ⟨MulEquiv.refl _⟩⟩

theorem factorIso_symm {H K : Subgroup G} {H' K' : Subgroup G'} (h : FactorIso H K H' K') :
    FactorIso H' K' H K := let ⟨a, b, ⟨e⟩⟩ := h; ⟨b, a, ⟨e.symm⟩⟩

theorem factorIso_trans {H K : Subgroup G} {H' K' : Subgroup G'} {H'' K'' : Subgroup G''}
    (h : FactorIso H K H' K') (h' : FactorIso H' K' H'' K'') : FactorIso H K H'' K'' :=
  let ⟨a, _, ⟨e⟩⟩ := h; let ⟨_, d, ⟨e'⟩⟩ := h'; ⟨a, d, ⟨e.trans e'⟩⟩

theorem factorIso_congr {H K L M : Subgroup G} {H' K' L' M' : Subgroup G'}
    (h : FactorIso H K H' K') (h₁ : H = L) (h₂ : K = M) (h₃ : H' = L') (h₄ : K' = M') :
    FactorIso L M L' M' := by subst h₁ h₂ h₃ h₄; exact h

theorem factorIso_map (f : G →* G') {H K : Subgroup G} (hn : (K.subgroupOf H).Normal)
    (hf : ∀ x ∈ H, f x = 1 → x ∈ K) (hKH : K ≤ H) : FactorIso H K (H.map f) (K.map f) := by
  refine factorIso_of_hom (normal_iff.2 ?_) (f.subgroupMap H) ?_ fun x => ?_
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩ _
    exact ⟨g * k * g⁻¹, normal_iff.1 hn g hg k hk (hKH hk), by simp⟩
  · rintro ⟨_, x, hx, rfl⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_subgroupOf.2 ?_⟩
    have : ((⟨f x, x, hx, rfl⟩ : H.map f)⁻¹ * f.subgroupMap H ⟨x, hx⟩ : H.map f) = 1 := by
      rw [inv_mul_eq_one]; rfl
    rw [this]; exact one_mem _
  · refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨k, hk, e : f k = f x⟩
    have h1 : k⁻¹ * (x : G) ∈ K :=
      hf _ (mul_mem (inv_mem (hKH hk)) x.2) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa using mul_mem hk h1

theorem factorIso_map_injective {f : G →* G'} (hf : Function.Injective f) {H K : Subgroup G}
    (hn : (K.subgroupOf H).Normal) : FactorIso H K (H.map f) (K.map f) := by
  refine factorIso_of_hom (normal_iff.2 ?_) (f.subgroupMap H) ?_ fun x =>
    (Subgroup.mem_map_iff_mem hf).symm
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩ h
    exact ⟨g * k * g⁻¹, normal_iff.1 hn g hg k hk ((Subgroup.mem_map_iff_mem hf).1 h), by simp⟩
  · intro y
    obtain ⟨x, rfl⟩ := f.subgroupMap_surjective H y
    exact ⟨x, by rw [inv_mul_cancel]; exact one_mem _⟩

theorem factorIso_comap {f : G →* G'} {H' K' : Subgroup G'} (hf : H' ≤ f.range)
    (hn : (K'.subgroupOf H').Normal) : FactorIso (H'.comap f) (K'.comap f) H' K' := by
  refine factorIso_of_hom hn (f.subgroupComap H') ?_ fun x => Iff.rfl
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf hy
  refine ⟨⟨x, hy⟩, ?_⟩
  have : ((⟨f x, hy⟩ : H')⁻¹ * f.subgroupComap H' ⟨x, hy⟩ : H') = 1 := by
    rw [inv_mul_eq_one]; rfl
  rw [this]; exact one_mem _

theorem factorIso_subgroupOf {A H K : Subgroup G} (hH : H ≤ A) (hn : (K.subgroupOf H).Normal) :
    FactorIso (H.subgroupOf A) (K.subgroupOf A) H K :=
  factorIso_comap (f := A.subtype) (by simpa using hH) hn

theorem mem_sup_of_normal {H K L : Subgroup G} (hn : (K.subgroupOf H).Normal) (hK : K ≤ H)
    (hL : L ≤ H) {x : G} : x ∈ K ⊔ L ↔ ∃ k ∈ K, ∃ l ∈ L, k * l = x := by
  have h := Subgroup.coe_mul_of_right_le_normalizer_left K L
    (hL.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hK).1 hn))
  rw [← SetLike.mem_coe, h, Set.mem_mul]; rfl

theorem factorIso_second {H K L : Subgroup G} (hn : (K.subgroupOf H).Normal) (hK : K ≤ H)
    (hL : L ≤ H) (hs : H ≤ K ⊔ L) : FactorIso L (L ⊓ K) H K := by
  refine factorIso_of_hom hn (Subgroup.inclusion hL) ?_ fun x => ?_
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := (mem_sup_of_normal hn hK hL).1 (hs hy)
    refine ⟨⟨l, hl⟩, Subgroup.mem_subgroupOf.2 ?_⟩
    have := normal_iff.1 hn l⁻¹ (inv_mem (hL hl)) k⁻¹ (inv_mem hk) (inv_mem (hK hk))
    simpa [mul_assoc] using this
  · simp

theorem factorHas_of_iso {P : ∀ (Q : Type u) [Group Q], Prop}
    (hP : ∀ (Q R : Type u) [Group Q] [Group R], Nonempty (Q ≃* R) → P Q → P R)
    {A B : Type u} [Group A] [Group B] {H K : Subgroup A} {H' K' : Subgroup B}
    (h : FactorIso H K H' K') (hH : FactorHas P H K) : FactorHas P H' K' :=
  let ⟨_, b, e⟩ := h; let ⟨_, p⟩ := hH; ⟨b, hP _ _ e p⟩

theorem subsingleton_factor_iff {H K : Subgroup G} : Subsingleton (H ⧸ K.subgroupOf H) ↔ H ≤ K := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]

theorem factorIso_le_iff {H K : Subgroup G} {H' K' : Subgroup G'} (h : FactorIso H K H' K') :
    H ≤ K ↔ H' ≤ K' := by
  obtain ⟨_, _, ⟨e⟩⟩ := h
  rw [← subsingleton_factor_iff, ← subsingleton_factor_iff]
  exact e.toEquiv.subsingleton_congr

theorem factorIso_of_le {H K : Subgroup G} {H' K' : Subgroup G'} (h : H ≤ K) (h' : H' ≤ K') :
    FactorIso H K H' K' := by
  refine factorIso_of_hom (normal_iff.2 fun g hg k hk hk' => ?_) 1 (fun y => ⟨1, ?_⟩) fun x => ?_
  · exact h' (mul_mem (mul_mem hg hk') (inv_mem hg))
  · exact Subgroup.mem_subgroupOf.2 (h' (Subtype.prop _))
  · exact ⟨fun _ => one_mem _, fun _ => h x.2⟩

theorem factorHas_isSimpleGroup_iff {H K : Subgroup G} (hK : K ≤ H) :
    FactorHas (fun Q _ => IsSimpleGroup Q) H K ↔ (K.subgroupOf H).Normal ∧ K < H ∧
      ∀ X : Subgroup G, K ≤ X → X ≤ H → (X.subgroupOf H).Normal → X = K ∨ X = H := by
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, lt_of_le_of_ne hK ?_, fun X hKX hXH hX => ?_⟩
    · rintro rfl
      exact not_subsingleton _ (subsingleton_factor_iff.2 (le_refl K))
    · have hm := hX.map (QuotientGroup.mk' (K.subgroupOf H)) (QuotientGroup.mk'_surjective _)
      have hc : ((X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))).comap
          (QuotientGroup.mk' _) = X.subgroupOf H := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]
        exact fun x hx => hKX hx
      rcases hm.eq_bot_or_eq_top with h | h <;> rw [h] at hc
      · left
        rw [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at hc
        exact le_antisymm (fun x hx => (hc ▸ (show (⟨x, hXH hx⟩ : H) ∈ X.subgroupOf H from hx) :
          (⟨x, hXH hx⟩ : H) ∈ K.subgroupOf H)) hKX
      · right
        rw [Subgroup.comap_top] at hc
        exact le_antisymm hXH (Subgroup.subgroupOf_eq_top.1 hc.symm)
  · rintro ⟨hn, hlt, h⟩
    refine ⟨hn, ?_⟩
    have : Nontrivial (Factor H K) := by
      rw [← not_subsingleton_iff_nontrivial, subsingleton_factor_iff]
      exact hlt.not_ge
    refine ⟨fun N hN => ?_⟩
    have hN' := hN.comap (QuotientGroup.mk' (K.subgroupOf H))
    let X := (N.comap (QuotientGroup.mk' (K.subgroupOf H))).map H.subtype
    have hX : X.subgroupOf H = N.comap (QuotientGroup.mk' (K.subgroupOf H)) :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    have hNX : N = (X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H)) := by
      rw [hX, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
    have hKX : K ≤ X := fun x hx =>
      ⟨⟨x, hK hx⟩, by
        change QuotientGroup.mk' (K.subgroupOf H) ⟨x, hK hx⟩ ∈ N
        have e : QuotientGroup.mk' (K.subgroupOf H) ⟨x, hK hx⟩ = 1 :=
          (QuotientGroup.eq_one_iff (N := K.subgroupOf H) (⟨x, hK hx⟩ : H)).2 hx
        exact e ▸ one_mem N, rfl⟩
    rcases h X hKX (Subgroup.map_subtype_le _) (hX ▸ hN') with e | e
    · left
      rw [hNX, e, QuotientGroup.map_mk'_self]
    · right
      rw [hNX, e, Subgroup.subgroupOf_self]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- `FactorIso` read as an isomorphism with a group that is not given as a factor. -/
theorem factor_top_equiv (N : Subgroup G) [N.Normal] :
    Nonempty (Factor (⊤ : Subgroup G) N ≃* G ⧸ N) :=
  ⟨QuotientGroup.congr _ _ Subgroup.topEquiv (by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy)⟩

theorem factor_bot_equiv (H : Subgroup G) : ∃ _ : ((⊥ : Subgroup G).subgroupOf H).Normal,
    Nonempty (Factor H ⊥ ≃* H) :=
  ⟨normal_of_normal inferInstance, by
    have h : (⊥ : Subgroup G).subgroupOf H = ⊥ := by simp
    have := normal_of_normal (H := H) (K := (⊥ : Subgroup G)) inferInstance
    exact ⟨(QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot⟩⟩

end Factors
end Arche.Lessons.GroupSeries.Tools
