import Arche.Lessons.Fusion.Shared

namespace Arche.Lessons.Fusion.Saturated

open Shared
open scoped Pointwise

/-- A fusion system on a group `P`: a set of injective homomorphisms `Q → R` for all `Q, R ≤ P`.
`S` is the image of `φ` in `corestrict` and `inverse`. -/
structure FusionSystem (P : Type*) [Group P] where
  Hom (Q R : Subgroup P) : Set (Q →* R)
  injective {Q R} : ∀ φ ∈ Hom Q R, Function.Injective φ
  conj {Q R : Subgroup P} (x : P) (φ : Q →* R) : (∀ u : Q, (φ u : P) = x * u * x⁻¹) → φ ∈ Hom Q R
  comp {Q R S : Subgroup P} (φ : Q →* R) (ψ : R →* S) : φ ∈ Hom Q R → ψ ∈ Hom R S →
    ψ.comp φ ∈ Hom Q S
  corestrict {Q R S : Subgroup P} (φ : Q →* R) (φ' : Q →* S) : φ ∈ Hom Q R →
    (∀ s, s ∈ S ↔ ∃ u, (φ u : P) = s) → (∀ u, (φ' u : P) = φ u) → φ' ∈ Hom Q S
  inverse {Q R S : Subgroup P} (φ : Q →* R) (ψ : S →* Q) : φ ∈ Hom Q R →
    (∀ s, s ∈ S ↔ ∃ u, (φ u : P) = s) → (∀ (u : Q) (s : S), (φ u : P) = s → ψ s = u) → ψ ∈ Hom S Q

namespace FusionSystem
variable {P : Type*} [Group P] [Finite P] (F : FusionSystem P)

/-- `Aut_F(Q)`, as a group of automorphisms of `Q`. -/
def AutF (Q : Subgroup P) : Subgroup (MulAut Q) where
  carrier := {α | (α : Q ≃* Q).toMonoidHom ∈ F.Hom Q Q}
  mul_mem' {α β} ha hb := F.comp _ _ hb ha
  one_mem' := F.conj 1 _ fun u => by simp
  inv_mem' {α} ha := F.inverse (α : Q ≃* Q).toMonoidHom _ ha
    (fun s => ⟨fun hs => ⟨(α : Q ≃* Q).symm ⟨s, hs⟩, by simp⟩, by rintro ⟨u, rfl⟩; exact Subtype.prop _⟩)
    (fun u s h => by
      have : (α : Q ≃* Q) u = s := Subtype.ext h
      rw [← this]; exact (α : Q ≃* Q).symm_apply_apply u)

/-- `Aut_P(Q)`: the conjugations by elements of `N_P(Q)`. -/
def AutP (Q : Subgroup P) : Subgroup (MulAut Q) where
  carrier := {α | ∃ x ∈ Subgroup.normalizer (Q : Set P), ∀ u : Q, (α u : P) = x * u * x⁻¹}
  mul_mem' := by
    rintro α β ⟨x, hx, h⟩ ⟨y, hy, k⟩
    refine ⟨x * y, Subgroup.mul_mem _ hx hy, fun u => ?_⟩
    rw [MulAut.mul_apply, h, k]; group
  one_mem' := ⟨1, Subgroup.one_mem _, fun u => by simp⟩
  inv_mem' := by
    rintro α ⟨x, hx, h⟩
    refine ⟨x⁻¹, Subgroup.inv_mem _ hx, fun u => ?_⟩
    have := h (α⁻¹ u)
    rw [MulAut.apply_inv_self] at this
    rw [this]; group

/-- `N_φ`: the elements `x ∈ N_P(R)` for which `φ c_x φ⁻¹` is the conjugation by an element `y` of
`N_P(Q)`, that is, `φ(x r x⁻¹) = y φ(r) y⁻¹`. -/
def N {Q R : Subgroup P} (φ : R ≃* Q) : Subgroup P where
  carrier := {x | x ∈ Subgroup.normalizer (R : Set P) ∧ ∃ α ∈ AutP Q,
    ∀ r r' : R, (r' : P) = x * r * x⁻¹ → φ r' = α (φ r)}
  mul_mem' := by
    rintro x y ⟨hx, α, hα, h⟩ ⟨hy, β, hβ, k⟩
    refine ⟨Subgroup.mul_mem _ hx hy, α * β, Subgroup.mul_mem _ hα hβ, fun r r' e => ?_⟩
    have hr : y * r * y⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.1 hy r).1 r.2
    rw [MulAut.mul_apply, ← k r ⟨_, hr⟩ rfl]
    exact h _ _ (by rw [e]; group)
  one_mem' := ⟨Subgroup.one_mem _, 1, Subgroup.one_mem _, fun r r' e => by
    have : r' = r := Subtype.ext (by rw [e]; group)
    rw [this]; rfl⟩
  inv_mem' := by
    rintro x ⟨hx, α, hα, h⟩
    refine ⟨Subgroup.inv_mem _ hx, α⁻¹, Subgroup.inv_mem _ hα, fun r r' e => ?_⟩
    rw [h r' r (by rw [e]; group), MulAut.inv_apply_self]

/-- Two subgroups are conjugate in `F` if there is an isomorphism between them in `F`. -/
def Conj (Q R : Subgroup P) : Prop := ∃ φ : Q ≃* R, φ.toMonoidHom ∈ F.Hom Q R

/-- (S1) `Aut_P(Q)` is a Sylow `p`-subgroup of `Aut_F(Q)`. -/
def S1 (p : ℕ) (Q : Subgroup P) : Prop :=
  AutP Q ≤ F.AutF Q ∧ ∃ S : Sylow p (F.AutF Q), (S : Subgroup (F.AutF Q)) = (AutP Q).subgroupOf (F.AutF Q)

/-- (S2) Every isomorphism `φ : R → Q` in `F` is the restriction of a map `N_φ → P` in `F`. -/
def S2 (Q : Subgroup P) : Prop :=
  ∀ (R : Subgroup P) (φ : R ≃* Q), φ.toMonoidHom ∈ F.Hom R Q →
    ∃ ψ ∈ F.Hom (N φ) ⊤, ∀ r : R, ∃ h : (r : P) ∈ N φ, (ψ ⟨r, h⟩ : P) = φ r

/-- Each subgroup of `P` is conjugate in `F` to a subgroup with (S1) and (S2). -/
def IsSaturated (p : ℕ) : Prop := ∀ A : Subgroup P, ∃ Q, F.Conj A Q ∧ F.S1 p Q ∧ F.S2 Q
end FusionSystem

variable {G : Type*} [Group G]

/-- The fusion system `F_P(G)`: the maps `u ↦ g u g⁻¹`. -/
def ofGroup (P : Subgroup G) : FusionSystem P where
  Hom Q R := {φ | ∃ g : G, ∀ u : Q, ((φ u : P) : G) = g * (u : P) * g⁻¹}
  injective := by
    rintro Q R φ ⟨g, h⟩ u v e
    have := h u
    rw [e, h v] at this
    exact Subtype.ext (Subtype.ext (by simpa using this.symm))
  conj x φ h := ⟨x, fun u => by rw [h]; rfl⟩
  comp := by
    rintro Q R S φ ψ ⟨g, h⟩ ⟨k, h'⟩
    exact ⟨k * g, fun u => by rw [MonoidHom.comp_apply, h', h]; group⟩
  corestrict := by
    rintro Q R S φ φ' ⟨g, h⟩ _ e
    exact ⟨g, fun u => by rw [e, h]⟩
  inverse := by
    rintro Q R S φ ψ ⟨g, h⟩ hS e
    refine ⟨g⁻¹, fun s => ?_⟩
    obtain ⟨u, hu⟩ := (hS s).1 s.2
    rw [e u s hu, ← hu, h]; group

variable [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)

/-- The subgroup `Q` of `P` as a subgroup of `G`. -/
abbrev up {P : Subgroup G} (Q : Subgroup P) : Subgroup G := Q.map P.subtype

omit [Finite G] in
theorem mem_up {P : Subgroup G} {Q : Subgroup P} {x : P} : (x : G) ∈ up Q ↔ x ∈ Q :=
  Subgroup.mem_map_iff_mem P.subtype_injective

omit [Finite G] in
theorem up_mem {P : Subgroup G} {Q : Subgroup P} {x : G} (h : x ∈ up Q) : ∃ u : Q, ((u : P) : G) = x := by
  obtain ⟨u, hu, rfl⟩ := h; exact ⟨⟨u, hu⟩, rfl⟩

omit [Finite G] in
/-- `N_P(Q)` computed in `P` and in `G`. -/
theorem mem_normalizer_up {P : Subgroup G} {Q : Subgroup P} {x : P} :
    x ∈ Subgroup.normalizer (Q : Set P) ↔ (x : G) ∈ Subgroup.normalizer (up Q : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    constructor
    · intro hy
      obtain ⟨u, rfl⟩ := up_mem hy
      exact mem_up.2 ((h u).1 u.2)
    · intro hy
      obtain ⟨u, hu⟩ := up_mem hy
      have e : y = ((x⁻¹ * u * x : P) : G) := by push_cast; rw [hu]; group
      rw [e] at hy ⊢
      refine mem_up.2 ((h _).2 ?_)
      have : x * (x⁻¹ * u * x) * x⁻¹ = (u : P) := by group
      rw [this]; exact u.2
  · intro h y
    rw [← mem_up, h y, ← mem_up]; rfl

/-- Conjugation by an element of `N_G(Q)`, as an automorphism of `Q`. -/
noncomputable def conjQ {P : Subgroup G} (Q : Subgroup P) : Subgroup.normalizer (up Q : Set G) →* MulAut Q :=
  let e : Q ≃* up Q := Q.equivMapOfInjective P.subtype P.subtype_injective
  (MulAut.congr e.symm).toMonoidHom.comp (Subgroup.normalizerMonoidHom (up Q))

omit [Finite G] in
theorem conjQ_apply {P : Subgroup G} (Q : Subgroup P) (g : Subgroup.normalizer (up Q : Set G)) (u : Q) :
    ((conjQ Q g u : P) : G) = g * (u : P) * (g : G)⁻¹ := by
  let e : Q ≃* up Q := Q.equivMapOfInjective P.subtype P.subtype_injective
  have he (v : Q) : ((e v : up Q) : G) = (v : P) := rfl
  have h (w : up Q) : (((e.symm w : Q) : P) : G) = w := by rw [← he, e.apply_symm_apply]
  change (((e.symm (Subgroup.normalizerMonoidHom (up Q) g (e u)) : Q) : P) : G) = _
  rw [h]; rfl

/-- The map `N_G(Q) → Aut_F(Q)`. -/
noncomputable def toAut {P : Subgroup G} (Q : Subgroup P) :
    Subgroup.normalizer (up Q : Set G) →* (ofGroup P).AutF Q :=
  (conjQ Q).codRestrict _ fun g => ⟨g, conjQ_apply Q g⟩

omit [Finite G] in
/-- An automorphism in `F` is the conjugation by an element of `N_G(Q)`. -/
theorem toAut_surjective {P : Subgroup G} (Q : Subgroup P) : Function.Surjective (toAut Q) := by
  rintro ⟨α, g, hg⟩
  have hn : g ∈ Subgroup.normalizer (up Q : Set G) := by
    refine Subgroup.mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨u, rfl⟩ := up_mem hy
      rw [← hg u]; exact mem_up.2 (Subtype.prop _)
    · obtain ⟨u, hu⟩ := up_mem hy
      have := hg ((α : Q ≃* Q).symm u)
      have e : (((α : Q ≃* Q) ((α : Q ≃* Q).symm u) : P) : G) = (u : P) := by
        rw [MulEquiv.apply_symm_apply]
      have : y = (((α : Q ≃* Q).symm u : Q) : P) := by
        have h2 := e.symm.trans this
        rw [hu] at h2
        simpa using h2
      rw [this]; exact mem_up.2 (Subtype.prop _)
  refine ⟨⟨g, hn⟩, Subtype.ext (MulEquiv.ext fun u => Subtype.ext (Subtype.ext ?_))⟩
  exact (conjQ_apply Q ⟨g, hn⟩ u).trans (hg u).symm

omit [Finite G] in
theorem conjQ_mem_AutP {P : Subgroup G} (Q : Subgroup P) (g : Subgroup.normalizer (up Q : Set G))
    (h : (g : G) ∈ P) : conjQ Q g ∈ FusionSystem.AutP Q :=
  ⟨⟨g, h⟩, mem_normalizer_up.2 g.2, fun u => Subtype.ext (conjQ_apply Q g u)⟩

omit [Finite G] in
theorem exists_of_AutP {P : Subgroup G} (Q : Subgroup P) {α : MulAut Q} (h : α ∈ FusionSystem.AutP Q) :
    ∃ g : Subgroup.normalizer (up Q : Set G), (g : G) ∈ P ∧ conjQ Q g = α := by
  obtain ⟨x, hx, hα⟩ := h
  refine ⟨⟨x, mem_normalizer_up.1 hx⟩, x.2, MulEquiv.ext fun u => Subtype.ext (Subtype.ext ?_)⟩
  rw [conjQ_apply, hα u]; rfl

/-- Step 2. The image of a Sylow subgroup under a surjective homomorphism is a Sylow subgroup. -/
theorem s1 {Q : Subgroup P} (h : Full p P (up Q)) : (ofGroup (P : Subgroup G)).S1 p Q := by
  obtain ⟨S, hS⟩ := h
  have mem (g) : g ∈ (S : Subgroup (Subgroup.normalizer (up Q : Set G))) ↔ (g : G) ∈ P := by rw [hS]; rfl
  refine ⟨fun α hα => ?_, S.mapSurjective (toAut_surjective Q), ?_⟩
  · obtain ⟨g, -, rfl⟩ := exists_of_AutP Q hα
    exact (toAut Q g).2
  · rw [Sylow.coe_mapSurjective]
    ext α
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact conjQ_mem_AutP Q g ((mem g).1 hg)
    · intro hα
      obtain ⟨g, hg, e⟩ := exists_of_AutP Q hα
      exact ⟨g, (mem g).2 hg, Subtype.ext e⟩

/-- Step 3. A Sylow subgroup of `M = N_P(Q) C_G(Q)` is `N_P(Q)`, and `g N_φ g⁻¹ ≤ M`. -/
theorem s2 {Q : Subgroup P} (h : Full p P (up Q)) : (ofGroup (P : Subgroup G)).S2 Q := by
  rintro R φ ⟨g, hg⟩
  have hg : ∀ r : R, ((φ r : P) : G) = g * (r : P) * g⁻¹ := hg
  obtain ⟨S, hS⟩ := h
  have mem (g) : g ∈ (S : Subgroup (Subgroup.normalizer (up Q : Set G))) ↔ (g : G) ∈ P := by rw [hS]; rfl
  let H := Subgroup.normalizer (up Q : Set G)
  let C : Subgroup H := (Subgroup.centralizer (up Q : Set G)).subgroupOf H
  let M : Subgroup H := (S : Subgroup H) ⊔ C
  have memM {m : H} (hm : m ∈ M) : ∃ u ∈ (S : Subgroup H), ∃ c ∈ C, u * c = m := by
    have : C.Normal := Subgroup.normal_subgroupOf_centralizer_normalizer _
    have hC : ((S : Subgroup H) ⊔ C : Subgroup H) = M := rfl
    rw [← hC, ← SetLike.mem_coe, Subgroup.mul_normal] at hm
    exact Set.mem_mul.1 hm
  -- `g x g⁻¹ ∈ M` for `x ∈ N_φ`
  have key (x : P) (hx : x ∈ FusionSystem.N φ) : ∃ m ∈ M, (m : G) = g * x * g⁻¹ := by
    obtain ⟨hx, α, hα, hφ⟩ := hx
    obtain ⟨u, hu, rfl⟩ := exists_of_AutP Q hα
    have hc : (u : G)⁻¹ * (g * x * g⁻¹) ∈ Subgroup.centralizer (up Q : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro q hq
      obtain ⟨q, rfl⟩ := up_mem hq
      obtain ⟨r, rfl⟩ := φ.surjective q
      have hr : x * r * x⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.1 hx r).1 r.2
      have e := hφ r ⟨_, hr⟩ rfl
      have e := congrArg (fun q : Q => ((q : P) : G)) e
      simp only [conjQ_apply, hg] at e
      push_cast at e
      rw [hg]
      calc _ = (u : G)⁻¹ * (u * (g * (r : P) * g⁻¹) * (u : G)⁻¹) * (g * x * g⁻¹) := by group
        _ = (u : G)⁻¹ * (g * (x * r * (x : G)⁻¹) * g⁻¹) * (g * x * g⁻¹) := by rw [e]
        _ = _ := by group
    have hcH : (u : G)⁻¹ * (g * x * g⁻¹) ∈ H := Subgroup.centralizer_le_normalizer _ hc
    exact ⟨u * ⟨_, hcH⟩, Subgroup.mul_mem_sup ((mem u).2 hu) hc, by push_cast; group⟩
  -- the group `g N_φ g⁻¹`, as a subgroup of `M`
  let f : FusionSystem.N φ →* G := (MulAut.conj g).toMonoidHom.comp
    ((P : Subgroup G).subtype.comp (FusionSystem.N φ).subtype)
  have hf (x : FusionSystem.N φ) : f x = g * (x : P) * g⁻¹ := rfl
  let W : Subgroup M := (f.range.subgroupOf H).subgroupOf M
  have hW : IsPGroup p W := by
    have : IsPGroup p f.range :=
      (P.isPGroup.to_subgroup (FusionSystem.N φ)).of_surjective f.rangeRestrict f.rangeRestrict_surjective
    exact this.comap_subtype.comap_subtype
  obtain ⟨m, hm⟩ := exists_conj_mem (S.subtype (le_sup_left : (S : Subgroup H) ≤ M)) hW
  obtain ⟨u, hu, c, hc, e⟩ := memM m.2
  -- `m = u c`; the conjugation by `c g` is the extension
  have big (x : FusionSystem.N φ) : (c : G) * g * (x : P) * ((c : G) * g)⁻¹ ∈ (P : Subgroup G) := by
    obtain ⟨m', hm', e'⟩ := key x x.2
    have := hm ⟨m', hm'⟩ ⟨x, by rw [hf]; exact e'.symm⟩
    have : ((m : H) * m' * (m : H)⁻¹ : H) ∈ (S : Subgroup H) := this
    have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) this) hu
    have := (mem _).1 this
    rw [← e] at this
    push_cast at this
    rw [e'] at this
    have e2 : (u : G)⁻¹ * ((u : G) * (c : G) * (g * (x : P) * g⁻¹) * ((u : G) * (c : G))⁻¹) * u =
      c * g * (x : P) * (c * g)⁻¹ := by group
    rwa [e2] at this
  let ψ : FusionSystem.N φ →* (⊤ : Subgroup P) :=
    { toFun := fun x => ⟨⟨_, big x⟩, trivial⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (by push_cast; group)) }
  refine ⟨ψ, ⟨c * g, fun u => rfl⟩, fun r => ?_⟩
  have hr : (r : P) ∈ FusionSystem.N φ := by
    refine ⟨Subgroup.le_normalizer r.2, conjQ Q ⟨((φ r : Q) : P), Subgroup.le_normalizer
      (mem_up.2 (φ r).2)⟩, conjQ_mem_AutP Q _ (φ r : P).2, fun s s' h => ?_⟩
    have : s' = r * s * r⁻¹ := Subtype.ext h
    refine Subtype.ext (Subtype.ext ?_)
    rw [conjQ_apply, this]; simp
  refine ⟨hr, Subtype.ext ?_⟩
  change (c : G) * g * (r : P) * (c * g)⁻¹ = ((φ r : P) : G)
  have := Subgroup.mem_centralizer_iff.1 (show (c : G) ∈ Subgroup.centralizer (up Q : Set G) from hc)
    _ (mem_up.2 (φ r).2)
  calc _ = (c : G) * (g * (r : P) * g⁻¹) * (c : G)⁻¹ := by group
    _ = _ := by rw [← hg, ← this]; group

/-- Step 1. Each `A ≤ P` is conjugate in `G` to some `Q ≤ P` for which `N_P(Q)` is a Sylow subgroup of
`N_G(Q)`. -/
theorem step1 (A : Subgroup P) : ∃ Q : Subgroup P,
    (∃ x : G, up Q = MulAut.conj x • up A) ∧ (ofGroup (P : Subgroup G)).Conj A Q ∧ Full p P (up Q) := by
  obtain ⟨x, hx, full⟩ := exists_full P (Subgroup.map_subtype_le A)
  let Q : Subgroup P := (MulAut.conj x • up A).subgroupOf P
  have hQ : up Q = MulAut.conj x • up A := Subgroup.map_subgroupOf_eq_of_le hx
  refine ⟨Q, ⟨x, hQ⟩, ?_, hQ ▸ full⟩
  have big (a : A) : x * (a : P) * x⁻¹ ∈ (P : Subgroup G) := conj_le.1 hx _ (mem_up.2 a.2)
  let φ : A →* Q :=
    { toFun := fun a => ⟨⟨_, big a⟩, conj_le.1 le_rfl _ (mem_up.2 a.2)⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (by simp)) }
  have hφ (a : A) : ((φ a : P) : G) = x * (a : P) * x⁻¹ := rfl
  refine ⟨MulEquiv.ofBijective φ ⟨(ofGroup (P : Subgroup G)).injective φ ⟨x, hφ⟩, fun q => ?_⟩, x, hφ⟩
  obtain ⟨a, ha⟩ := up_mem (mem_conj.1 (show ((q : P) : G) ∈ MulAut.conj x • up A from q.2))
  exact ⟨a, Subtype.ext (Subtype.ext (by rw [hφ, ha]; group))⟩

/-- **`grp.fusion.saturated.proof`.** The fusion system of a finite group is saturated: each subgroup
of `P` is conjugate in `G` to some `Q` for which `N_P(Q)` is a Sylow subgroup of `N_G(Q)`, and every
such `Q` satisfies (S1) and (S2). -/
theorem saturated (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    (ofGroup (P : Subgroup G)).IsSaturated p ∧
    (∀ A : Subgroup P, ∃ Q : Subgroup P, (∃ x : G, up Q = MulAut.conj x • up A) ∧ Full p P (up Q)) ∧
    ∀ Q : Subgroup P, Full p P (up Q) →
      (ofGroup (P : Subgroup G)).S1 p Q ∧ (ofGroup (P : Subgroup G)).S2 Q := by
  refine ⟨fun A => ?_, fun A => ?_, fun Q h => ⟨s1 P h, s2 P h⟩⟩
  · obtain ⟨Q, -, h, full⟩ := step1 P A
    exact ⟨Q, h, s1 P full, s2 P full⟩
  · obtain ⟨Q, h, -, full⟩ := step1 P A
    exact ⟨Q, h, full⟩

end Arche.Lessons.Fusion.Saturated
