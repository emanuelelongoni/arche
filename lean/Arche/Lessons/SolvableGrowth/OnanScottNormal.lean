import Arche.Lessons.PermutationGroups.SharedB
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Algebra.Module.ZMod
import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.NormalSubgroup.Socle

/-!
Steps 1 to 4 of the proof of `grp.permutation-groups.onan-scott`: the normal subgroups of a finite
primitive group, the affine type, and the maximality of the stabiliser.
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.OnanScottNormal

open MulAction Subgroup
open Arche.Lessons.PermutationGroups.SharedB (Regular)

universe u v
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

/-- `M` is transitive on `X`. -/
def Trans (X : Type v) [MulAction G X] (M : Subgroup G) : Prop := ∀ y z : X, ∃ m ∈ M, m • y = z

/-- Step 1. Every normal subgroup `M ≠ 1` of a primitive group is transitive. -/
lemma step1 [FaithfulSMul G X] [IsPreprimitive G X] (M : Subgroup G) [M.Normal] (hM : M ≠ ⊥) :
    Trans X M := by
  -- the orbits are blocks, and one of them has more than one point
  obtain ⟨m, hm1⟩ : ∃ m : M, (m : G) ≠ 1 := by
    by_contra! h
    exact hM ((eq_bot_iff_forall M).2 fun m hm => h ⟨m, hm⟩)
  obtain ⟨y, hy⟩ : ∃ y : X, (m : G) • y ≠ y := by
    by_contra! h
    exact hm1 (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => by rw [h, one_smul])
  have hB : IsBlock G (orbit M y) := IsBlock.orbit_of_normal y
  have huniv : orbit M y = Set.univ := by
    refine (IsPreprimitive.isTrivialBlock_of_isBlock hB).resolve_left fun hs => hy ?_
    exact hs (mem_orbit y m) (mem_orbit_self y)
  intro z w
  obtain ⟨a, ha⟩ : z ∈ orbit M y := huniv ▸ trivial
  obtain ⟨b, hb⟩ : w ∈ orbit M y := huniv ▸ trivial
  refine ⟨b * (a : G)⁻¹, mul_mem b.2 (inv_mem a.2), ?_⟩
  change (a : G) • y = z at ha
  change (b : G) • y = w at hb
  rw [← ha, mul_smul, inv_smul_smul, hb]

/-- The remark after step 1: a permutation that commutes with a transitive group and fixes a point
is `1`. -/
lemma remark [FaithfulSMul G X] {M : Subgroup G} (hM : Trans X M) {c : G}
    (hc : ∀ m ∈ M, m * c = c * m) {y : X} (hy : c • y = y) : c = 1 := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X) fun z => ?_
  obtain ⟨m, hm, rfl⟩ := hM y z
  rw [one_smul, ← mul_smul, ← hc m hm, mul_smul, hy]

lemma regular_of {M : Subgroup G} (hM : Trans X M) (hf : ∀ m ∈ M, ∀ y : X, m • y = y → m = 1) :
    Regular M X := by
  intro y z
  obtain ⟨m, hm, h⟩ := hM y z
  refine ⟨⟨m, hm⟩, h, fun n (hn : (n : G) • y = z) => Subtype.ext ?_⟩
  have := hf (m⁻¹ * n) (mul_mem (inv_mem hm) n.2) y (by rw [mul_smul, hn, ← h, inv_smul_smul])
  exact (inv_mul_eq_one.1 this).symm

lemma Regular.eq_one {M : Subgroup G} (h : Regular M X) {m : G} (hm : m ∈ M) {y : X}
    (hy : m • y = y) : m = 1 :=
  congrArg Subtype.val ((h y y).unique (y₁ := ⟨m, hm⟩) (y₂ := 1) hy (one_smul M y))

lemma Regular.trans {M : Subgroup G} (h : Regular M X) : Trans X M := fun y z => by
  obtain ⟨m, hm, -⟩ := h y z
  exact ⟨m, m.2, hm⟩

lemma Regular.card {M : Subgroup G} (h : Regular M X) (x : X) : Nat.card M = Nat.card X :=
  Nat.card_congr (Equiv.ofBijective (fun m : M => m • x)
    ⟨fun _ b hab => (h x (b • x)).unique hab rfl, fun z => (h x z).exists⟩)

/-- Case 1. The socle `N` is isomorphic to the additive group of a vector space `V` over `𝔽_p` and is
regular; with `v ↦ v x` the set `X` is identified with `V`, the group is `N ⋊ G_x`, and `G_x` is a
group of (invertible) linear maps of `V` without invariant subspaces other than `0` and `V`. -/
def AffineType (G : Type u) {X : Type v} [Group G] [MulAction G X] (x : X) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
    (e : Multiplicative V ≃* socle G) (ρ : Representation (ZMod p) (stabilizer G x) V),
    Regular (socle G) X ∧
    Function.Bijective (fun v : V => (e (.ofAdd v) : G) • x) ∧
    (e (.ofAdd 0) : G) • x = x ∧
    IsComplement' (socle G) (stabilizer G x) ∧
    Function.Injective ρ ∧
    (∀ g v, (e (.ofAdd (ρ g v)) : G) = g * e (.ofAdd v) * (g : G)⁻¹) ∧
    (∀ (g : stabilizer G x) v, (g : G) • (e (.ofAdd v) : G) • x = (e (.ofAdd (ρ g v)) : G) • x) ∧
    ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

variable [FaithfulSMul G X] [IsPreprimitive G X] [Finite X] [Nontrivial X]

omit [Nontrivial X] in
/-- Step 2. If there is an abelian normal subgroup `M ≠ 1`, case 1 holds, and the socle is the only
minimal normal subgroup. -/
lemma step2 [Finite G] (x : X) (M₀ : Subgroup G) [M₀.Normal] (h0 : M₀ ≠ ⊥)
    (hab₀ : ∀ a ∈ M₀, ∀ b ∈ M₀, a * b = b * a) :
    AffineType G x ∧ (socle G).IsMinimalNormal ∧
      ∀ M : Subgroup G, M.IsMinimalNormal → M = socle G := by
  classical
  obtain ⟨M, hM, hMM₀⟩ := exists_isMinimalNormal_le h0
  have hab : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := fun a ha b hb => hab₀ a (hMM₀ ha) b (hMM₀ hb)
  have := hM.normal
  have hnt : Nontrivial M := (nontrivial_iff_ne_bot M).2 hM.ne_bot
  -- `M` is elementary abelian
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := M)).ne'
  have hpf : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G :=
    { carrier := {m | m ∈ M ∧ m ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hab a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hPn : P.Normal := ⟨fun m hm g => ⟨‹M.Normal›.conj_mem m hm.1 g, by
    rw [conj_pow, hm.2, mul_one, mul_inv_cancel]⟩⟩
  have hP : P = M := by
    refine (hM.eq_bot_or_eq hPn fun m hm => hm.1).resolve_left fun hbot => ?_
    obtain ⟨m, hm⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have h1 : (m : G) ∈ P := ⟨m.2, by
      have := pow_orderOf_eq_one m
      rw [hm] at this
      exact congrArg Subtype.val this⟩
    rw [hbot, mem_bot] at h1
    rw [show m = 1 from Subtype.ext h1, orderOf_one] at hm
    exact hp.one_lt.ne hm
  have hpow : ∀ m ∈ M, m ^ p = 1 := fun m hm => (hP ▸ hm : m ∈ P).2
  have hT : Trans X M := step1 M hM.ne_bot
  -- the centraliser of `M` acts without fixed points, so it is `M`
  have hfree : ∀ c ∈ centralizer (M : Set G), ∀ y : X, c • y = y → c = 1 := fun c hc y hy =>
    remark hT (fun m hm => mem_centralizer_iff.1 hc m hm) hy
  have hMC : M ≤ centralizer (M : Set G) := fun m hm =>
    mem_centralizer_iff.2 fun n hn => hab n hn m hm
  have hreg : Regular M X := regular_of hT fun m hm => hfree m (hMC hm)
  have hCM : centralizer (M : Set G) = M := by
    refine (eq_of_le_of_card_ge hMC ?_).symm
    rw [Regular.card hreg x]
    refine Nat.card_le_card_of_injective (fun c : centralizer (M : Set G) => (c : G) • x) ?_
    intro a b (h : (a : G) • x = (b : G) • x)
    have := hfree ((b : G)⁻¹ * a) (mul_mem (inv_mem b.2) a.2) x (by rw [mul_smul, h, inv_smul_smul])
    exact Subtype.ext (inv_mul_eq_one.1 this).symm
  have huniq : ∀ M' : Subgroup G, M'.IsMinimalNormal → M' = M := by
    intro M' hM'
    by_contra hne
    have hle : M' ≤ M := hCM ▸ hM.le_centralizer_of_ne hM' (Ne.symm hne)
    exact (hM.eq_bot_or_eq hM'.normal hle).elim hM'.ne_bot hne
  have hsoc : socle G = M := hM.socle_eq_of_forall_eq huniq
  refine ⟨?_, hsoc ▸ hM, hsoc ▸ huniq⟩
  unfold AffineType
  rw [hsoc]
  -- the vector space
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  let _ : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (n := p) fun a =>
    Additive.toMul.injective (Subtype.ext (hpow _ a.toMul.2))
  let e : Multiplicative (Additive M) ≃* M :=
    { toFun := fun a => a.toAdd.toMul
      invFun := fun a => .ofAdd (.ofMul a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let c (g : G) : Additive M →+ Additive M :=
    { toFun := fun a => .ofMul ⟨g * a.toMul * g⁻¹, ‹M.Normal›.conj_mem _ a.toMul.2 g⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (by
        change g * 1 * g⁻¹ = 1; group))
      map_add' := fun a b => Additive.toMul.injective (Subtype.ext (by
        change g * (a.toMul * b.toMul : G) * g⁻¹ = g * a.toMul * g⁻¹ * (g * b.toMul * g⁻¹); group)) }
  let ρ : Representation (ZMod p) (stabilizer G x) (Additive M) :=
    { toFun := fun g => (c g).toZModLinearMap p
      map_one' := LinearMap.ext fun a => Additive.toMul.injective (Subtype.ext (by
        change 1 * (a.toMul : G) * 1⁻¹ = a.toMul; group))
      map_mul' := fun g h => LinearMap.ext fun a => Additive.toMul.injective (Subtype.ext (by
        change (g * h : G) * (a.toMul : G) * (g * h : G)⁻¹ = g * (h * a.toMul * (h : G)⁻¹) * (g : G)⁻¹
        group)) }
  have hρ (g : stabilizer G x) (v : Additive M) :
      (e (.ofAdd (ρ g v)) : G) = g * e (.ofAdd v) * (g : G)⁻¹ := rfl
  have hgx (g : stabilizer G x) : (g : G) • x = x := g.2
  have hgi (g : stabilizer G x) : (g : G)⁻¹ • x = x := (inv_mem g.2 : (g : G)⁻¹ ∈ stabilizer G x)
  refine ⟨p, hpf, Additive M, inferInstance, inferInstance, e, ρ, hreg, ⟨?_, ?_⟩, ?_, ?_, ?_, hρ, ?_, ?_⟩
  · intro v w h
    have := (hreg x ((e (.ofAdd w) : G) • x)).unique (y₁ := e (.ofAdd v)) (y₂ := e (.ofAdd w)) h rfl
    exact Multiplicative.ofAdd.injective (e.injective this)
  · intro z
    obtain ⟨m, hm, h⟩ := hT x z
    exact ⟨.ofMul ⟨m, hm⟩, h⟩
  · exact one_smul G x
  · -- `G = N G_x` with trivial intersection
    refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff, eq_bot_iff]
      exact fun g hg => mem_bot.2 (Regular.eq_one hreg hg.1 hg.2)
    · refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨m, hm, h⟩ := hT x (g • x)
      exact ⟨m, hm, m⁻¹ * g, by
        change (m⁻¹ * g) • x = x
        rw [mul_smul, ← h, inv_smul_smul], mul_inv_cancel_left m g⟩
  · -- an element of `G_x` that commutes with `N` is `1`
    intro g h hgh
    have h1 : (h : G)⁻¹ * g = 1 := by
      refine remark hT (c := (h : G)⁻¹ * g) (y := x) (fun m hm => ?_) (by
        rw [mul_smul, hgx, hgi])
      have h2 := hρ g (.ofMul ⟨m, hm⟩)
      rw [hgh, hρ h] at h2
      change (h : G) * m * (h : G)⁻¹ = g * m * (g : G)⁻¹ at h2
      calc m * ((h : G)⁻¹ * g) = (h : G)⁻¹ * (h * m * (h : G)⁻¹) * g := by group
        _ = _ := by rw [h2]; group
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm
  · intro g v
    rw [hρ, mul_smul, mul_smul, hgi]
  · -- an invariant subspace is a normal subgroup of `G`
    intro W hW
    let K : Subgroup G :=
      { carrier := {m | ∃ h : m ∈ M, (.ofMul ⟨m, h⟩ : Additive M) ∈ W}
        one_mem' := ⟨one_mem _, W.zero_mem⟩
        mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, W.add_mem ha' hb'⟩
        inv_mem' := fun ⟨ha, ha'⟩ => ⟨inv_mem ha, W.neg_mem ha'⟩ }
    have hK : K.Normal := by
      refine ⟨fun k ⟨hk, hk'⟩ g => ?_⟩
      obtain ⟨m, hm, h⟩ := hT x (g • x)
      have hs : m⁻¹ * g ∈ stabilizer G x := by
        change (m⁻¹ * g) • x = x
        rw [mul_smul, ← h, inv_smul_smul]
      obtain ⟨h1, h2⟩ : (m⁻¹ * g) * k * (m⁻¹ * g)⁻¹ ∈ K :=
        ⟨‹M.Normal›.conj_mem _ hk _, hW ⟨_, hs⟩ _ hk'⟩
      have h3 : g * k * g⁻¹ = (m⁻¹ * g) * k * (m⁻¹ * g)⁻¹ := by
        have := hab m hm _ h1
        calc g * k * g⁻¹ = m * ((m⁻¹ * g) * k * (m⁻¹ * g)⁻¹) * m⁻¹ := by group
          _ = _ := by rw [this]; group
      rw [h3]; exact ⟨h1, h2⟩
    rcases hM.eq_bot_or_eq hK (fun m hm => hm.1) with hb | ht
    · left
      rw [Submodule.eq_bot_iff]
      intro v hv
      have : (v.toMul : G) ∈ K := ⟨v.toMul.2, hv⟩
      rw [hb, mem_bot] at this
      exact Additive.toMul.injective (Subtype.ext this)
    · right
      rw [Submodule.eq_top_iff']
      intro v
      have : (v.toMul : G) ∈ K := by rw [ht]; exact v.toMul.2
      exact this.2

omit [FaithfulSMul G X] [IsPreprimitive G X] [Finite X] [Nontrivial X] in
/-- In case 1 there is an abelian normal subgroup `≠ 1`, so the case is excluded by the assumption
that is made after step 2. -/
lemma not_affine [Finite G] [Nontrivial G] {x : X} (h : ∀ M : Subgroup G, M.IsMinimalNormal →
    ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) : ¬ AffineType G x := by
  rintro ⟨p, _, V, _, _, e, -⟩
  obtain ⟨M, hM, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
  refine h M hM fun a ha b hb => ?_
  have := e.symm.injective (a₁ := ⟨a, le_socle hM ha⟩ * ⟨b, le_socle hM hb⟩)
    (a₂ := ⟨b, le_socle hM hb⟩ * ⟨a, le_socle hM ha⟩) (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val this

omit [FaithfulSMul G X] [Finite X] in
/-- Step 4. Between `N_x` and `N` there is no group that is invariant under `G_x`. -/
lemma step4 (x : X) (N : Subgroup G) (K : Subgroup G) (h1 : N ⊓ stabilizer G x ≤ K)
    (h2 : K ≤ N) (hK : ∀ g ∈ stabilizer G x, ∀ k ∈ K, g * k * g⁻¹ ∈ K) :
    K = N ⊓ stabilizer G x ∨ K = N := by
  have hle : stabilizer G x ≤ normalizer (K : Set G) := by
    intro g hg
    rw [mem_normalizer_iff]
    refine fun k => ⟨hK g hg k, fun h => ?_⟩
    have := hK g⁻¹ (inv_mem hg) _ h
    rwa [show g⁻¹ * (g * k * g⁻¹) * g⁻¹⁻¹ = k by group] at this
  have hmul := coe_mul_of_right_le_normalizer_left K (stabilizer G x) hle
  have hmax : IsCoatom (stabilizer G x) := (isCoatom_stabilizer_iff_preprimitive G x).2 inferInstance
  rcases hmax.le_iff.1 (le_sup_right : stabilizer G x ≤ K ⊔ stabilizer G x) with htop | heq
  · right
    refine le_antisymm h2 fun n hn => ?_
    have : n ∈ ((K ⊔ stabilizer G x : Subgroup G) : Set G) := by rw [htop]; trivial
    rw [hmul] at this
    obtain ⟨k, hk, g, hg, rfl⟩ := this
    exact mul_mem hk (h1 ⟨by simpa using mul_mem (inv_mem (h2 hk)) hn, hg⟩)
  · left
    exact le_antisymm (le_inf h2 (heq ▸ le_sup_left)) h1

end Arche.Lessons.SolvableGrowth.OnanScottNormal
