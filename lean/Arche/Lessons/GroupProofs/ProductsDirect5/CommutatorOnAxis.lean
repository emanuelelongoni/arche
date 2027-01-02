import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

/-!
# Normal subgroups of a direct product that meet both factors trivially
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.CommutatorOnAxis

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- The first axis `G × 1`. -/
def firstAxis (G H : Type*) [Group G] [Group H] : Subgroup (G × H) := (⊤ : Subgroup G).prod ⊥

/-- The second axis `1 × H`. -/
def secondAxis (G H : Type*) [Group G] [Group H] : Subgroup (G × H) := (⊥ : Subgroup G).prod ⊤

theorem mem_firstAxis {p : G × H} : p ∈ firstAxis G H ↔ p.2 = 1 := by
  simp [firstAxis, mem_prod]

theorem mem_secondAxis {p : G × H} : p ∈ secondAxis G H ↔ p.1 = 1 := by
  simp [secondAxis, mem_prod]

instance : (firstAxis G H).Normal := prod_normal _ _
instance : (secondAxis G H).Normal := prod_normal _ _

/-- The set `{(a, θ(a)) : a ∈ A}`. -/
def graphSet {A : Subgroup G} {B : Subgroup H} (θ : A ≃* B) : Set (G × H) :=
  {p | ∃ a : A, p = ((a : G), (θ a : H))}

theorem centre_of_product : (center G).prod (center H) = center (G × H) := by
  ext ⟨a, b⟩
  simp only [mem_prod, mem_center_iff, Prod.forall, Prod.mk_mul_mk, Prod.mk.injEq]
  exact ⟨fun h g k => ⟨h.1 g, h.2 k⟩, fun h => ⟨fun g => (h g 1).1, fun k => (h 1 k).2⟩⟩

/-- The commutator of `(g, e)` and `(a, b)` lies in `N` and on the first axis. -/
theorem fst_central {N : Subgroup (G × H)} (normal : N.Normal) (meet : N ⊓ firstAxis G H = ⊥)
    {p : G × H} (hp : p ∈ N) : p.1 ∈ center G := by
  rw [mem_center_iff]
  intro g
  have hc : ((g, 1) : G × H) * p * (g, 1)⁻¹ * p⁻¹ ∈ N ⊓ firstAxis G H :=
    ⟨N.mul_mem (normal.conj_mem p hp _) (N.inv_mem hp), mem_firstAxis.mpr (by simp)⟩
  rw [meet, mem_bot] at hc
  have first : g * p.1 * g⁻¹ * p.1⁻¹ = 1 := congrArg Prod.fst hc
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp first)

/-- The commutator of `(e, h)` and `(a, b)` lies in `N` and on the second axis. -/
theorem snd_central {N : Subgroup (G × H)} (normal : N.Normal) (meet : N ⊓ secondAxis G H = ⊥)
    {p : G × H} (hp : p ∈ N) : p.2 ∈ center H := by
  rw [mem_center_iff]
  intro h
  have hc : ((1, h) : G × H) * p * (1, h)⁻¹ * p⁻¹ ∈ N ⊓ secondAxis G H :=
    ⟨N.mul_mem (normal.conj_mem p hp _) (N.inv_mem hp), mem_secondAxis.mpr (by simp)⟩
  rw [meet, mem_bot] at hc
  have second : h * p.2 * h⁻¹ * p.2⁻¹ = 1 := congrArg Prod.snd hc
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp second)

/-- Goursat's lemma when both axis parts are trivial: both projections are injective on `N`, so
`N` is the graph of an isomorphism between its projections. -/
theorem graph_of_trivial_axes {N : Subgroup (G × H)} (meet₁ : N ⊓ firstAxis G H = ⊥)
    (meet₂ : N ⊓ secondAxis G H = ⊥) :
    ∃ θ : N.map (MonoidHom.fst G H) ≃* N.map (MonoidHom.snd G H),
      (N : Set (G × H)) = graphSet θ := by
  have inj₁ : Function.Injective ((MonoidHom.fst G H).subgroupMap N) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨p, hp⟩ one
    have h : p ∈ N ⊓ secondAxis G H := ⟨hp, mem_secondAxis.mpr (congrArg Subtype.val one)⟩
    rw [meet₂] at h
    exact Subtype.ext (mem_bot.mp h)
  have inj₂ : Function.Injective ((MonoidHom.snd G H).subgroupMap N) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨p, hp⟩ one
    have h : p ∈ N ⊓ firstAxis G H := ⟨hp, mem_firstAxis.mpr (congrArg Subtype.val one)⟩
    rw [meet₁] at h
    exact Subtype.ext (mem_bot.mp h)
  let e₁ := MulEquiv.ofBijective _ ⟨inj₁, (MonoidHom.fst G H).subgroupMap_surjective N⟩
  let e₂ := MulEquiv.ofBijective _ ⟨inj₂, (MonoidHom.snd G H).subgroupMap_surjective N⟩
  have key : ∀ n : N, (e₁.symm.trans e₂) (e₁ n) = e₂ n := fun n => by simp
  refine ⟨e₁.symm.trans e₂, Set.ext fun p => ⟨fun hp => ⟨e₁ ⟨p, hp⟩, ?_⟩, ?_⟩⟩
  · rw [key]; rfl
  · rintro ⟨a, rfl⟩
    obtain ⟨n, rfl⟩ := e₁.surjective a
    rw [key]
    exact n.2

/-- The graph of an isomorphism between central subgroups is a normal subgroup that meets both
axes trivially. -/
theorem graph_is_normal {A : Subgroup G} {B : Subgroup H} (hA : A ≤ center G) (hB : B ≤ center H)
    (θ : A ≃* B) : ∃ N : Subgroup (G × H), (N : Set (G × H)) = graphSet θ ∧ N.Normal ∧
      N ⊓ firstAxis G H = ⊥ ∧ N ⊓ secondAxis G H = ⊥ := by
  let N : Subgroup (G × H) :=
    { carrier := graphSet θ
      one_mem' := ⟨1, by simp; rfl⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩; exact ⟨a * a', by simp⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp⟩ }
  refine ⟨N, rfl, ⟨?_⟩, ?_, ?_⟩
  · intro n hn x
    have central : n ∈ center (G × H) := by
      obtain ⟨a, rfl⟩ := hn
      rw [← centre_of_product]
      exact ⟨hA a.2, hB (θ a).2⟩
    rw [mem_center_iff.mp central x, mul_inv_cancel_right]
    exact hn
  · rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, h⟩
    have h' : θ a = 1 := Subtype.ext (mem_firstAxis.mp h)
    have one : a = 1 := by simpa using h'
    simp [one]
  · rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, h⟩
    have one : a = 1 := Subtype.ext (mem_secondAxis.mp h)
    simp [one]

theorem centre_trivial {S : Type*} [Group S] [IsSimpleGroup S]
    (nonabelian : ¬ ∀ x y : S, x * y = y * x) : center S = ⊥ := by
  refine (inferInstance : (center S).Normal).eq_bot_or_eq_top.resolve_right fun top => ?_
  exact nonabelian fun x y => mem_center_iff.mp (top ▸ mem_top y) x

/-- The four normal subgroups when both factors are simple and not abelian. The two axis parts are
normal in the factors, hence trivial or everything. -/
theorem normal_iff_four [IsSimpleGroup G] [IsSimpleGroup H]
    (hG : ¬ ∀ x y : G, x * y = y * x) (hH : ¬ ∀ x y : H, x * y = y * x) (N : Subgroup (G × H)) :
    N.Normal ↔ N = ⊥ ∨ N = firstAxis G H ∨ N = secondAxis G H ∨ N = ⊤ := by
  constructor
  swap
  · rintro (rfl | rfl | rfl | rfl) <;> infer_instance
  intro normal
  let A₀ : Subgroup G := N.comap (MonoidHom.inl G H)
  let B₀ : Subgroup H := N.comap (MonoidHom.inr G H)
  have split₁ : A₀ = ⊤ → ∀ p : G × H, p ∈ N ↔ p.2 ∈ B₀ := fun top p => by
    have ha : ((p.1, 1) : G × H) ∈ N := (top ▸ mem_top p.1 : p.1 ∈ A₀)
    have eq : p = (p.1, 1) * (1, p.2) := by simp
    change p ∈ N ↔ ((1, p.2) : G × H) ∈ N
    conv_lhs => rw [eq]
    exact N.mul_mem_cancel_left ha
  have split₂ : B₀ = ⊤ → ∀ p : G × H, p ∈ N ↔ p.1 ∈ A₀ := fun top p => by
    have hb : ((1, p.2) : G × H) ∈ N := (top ▸ mem_top p.2 : p.2 ∈ B₀)
    have eq : p = (p.1, 1) * (1, p.2) := by simp
    change p ∈ N ↔ ((p.1, 1) : G × H) ∈ N
    conv_lhs => rw [eq]
    exact N.mul_mem_cancel_right hb
  have normalA : A₀.Normal := normal.comap _
  have normalB : B₀.Normal := normal.comap _
  rcases normalA.eq_bot_or_eq_top with botA | topA
  · rcases normalB.eq_bot_or_eq_top with botB | topB
    · left
      have meet₁ : N ⊓ firstAxis G H = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨a, b⟩ ⟨hp, h⟩
        obtain rfl : b = 1 := mem_firstAxis.mp h
        have ha : a ∈ A₀ := hp
        rw [botA, mem_bot] at ha
        simp [ha]
      have meet₂ : N ⊓ secondAxis G H = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨a, b⟩ ⟨hp, h⟩
        obtain rfl : a = 1 := mem_secondAxis.mp h
        have hb : b ∈ B₀ := hp
        rw [botB, mem_bot] at hb
        simp [hb]
      rw [eq_bot_iff]
      intro p hp
      have h₁ := fst_central normal meet₁ hp
      have h₂ := snd_central normal meet₂ hp
      rw [centre_trivial hG, mem_bot] at h₁
      rw [centre_trivial hH, mem_bot] at h₂
      exact mem_bot.mpr (Prod.ext h₁ h₂)
    · right; right; left
      ext p
      rw [split₂ topB, botA, mem_bot, mem_secondAxis]
  · rcases normalB.eq_bot_or_eq_top with botB | topB
    · right; left
      ext p
      rw [split₁ topA, botB, mem_bot, mem_firstAxis]
    · right; right; right
      ext p
      rw [split₁ topA, topB]
      simp

/-- The cyclic group of order two. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The diagonal of `C₂ × C₂` is a normal subgroup other than the four of part 2. -/
theorem diagonal_is_fifth : IsSimpleGroup C₂ ∧ center C₂ = ⊤ ∧ ∃ D : Subgroup (C₂ × C₂),
    (D : Set (C₂ × C₂)) = graphSet (MulEquiv.refl (center C₂)) ∧ (∀ p, p ∈ D ↔ p.1 = p.2) ∧
      D.Normal ∧ D ≠ ⊥ ∧ D ≠ firstAxis C₂ C₂ ∧ D ≠ secondAxis C₂ C₂ ∧ D ≠ ⊤ := by
  have top : center C₂ = ⊤ :=
    eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => mul_comm y x
  obtain ⟨D, hD, normal, -, -⟩ := graph_is_normal (le_refl (center C₂)) (le_refl (center C₂))
    (MulEquiv.refl _)
  have mem : ∀ p, p ∈ D ↔ p.1 = p.2 := fun p => by
    rw [← SetLike.mem_coe, hD]
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro h
      exact ⟨⟨p.1, top ▸ mem_top _⟩, Prod.ext rfl h.symm⟩
  have ne : (Multiplicative.ofAdd 1 : C₂) ≠ 1 := by decide
  let t : C₂ := Multiplicative.ofAdd 1
  have ht : (t, t) ∈ D := (mem _).mpr rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨isSimpleGroup_of_prime_card (p := 2) (by simp [C₂]), top, D, hD, mem, normal, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, mem_bot] at ht
    exact ne (congrArg Prod.fst ht)
  · intro h
    rw [h, mem_firstAxis] at ht
    exact ne ht
  · intro h
    rw [h, mem_secondAxis] at ht
    exact ne ht
  · intro h
    have : (t, 1) ∈ D := h ▸ mem_top _
    exact ne ((mem _).mp this)

/-- Certifies `grp.products.normal-subgroup-meeting-factors-trivially.proof-commutator-falls-on-an-axis`:
first the description of the normal subgroups of `G × H` that meet both factors trivially, then its
converse. -/
theorem normal_meeting_axes_trivially :
    (∀ N : Subgroup (G × H), N.Normal → N ⊓ firstAxis G H = ⊥ → N ⊓ secondAxis G H = ⊥ →
      N ≤ (center G).prod (center H) ∧ (center G).prod (center H) = center (G × H) ∧
      ∃ (A : Subgroup G) (B : Subgroup H) (θ : A ≃* B), A ≤ center G ∧ B ≤ center H ∧
        (N : Set (G × H)) = graphSet θ) ∧
    (∀ (A : Subgroup G) (B : Subgroup H) (θ : A ≃* B), A ≤ center G → B ≤ center H →
      ∃ N : Subgroup (G × H), (N : Set (G × H)) = graphSet θ ∧ N.Normal ∧
        N ⊓ firstAxis G H = ⊥ ∧ N ⊓ secondAxis G H = ⊥) ∧
    (IsSimpleGroup G → IsSimpleGroup H → (¬ ∀ x y : G, x * y = y * x) →
      (¬ ∀ x y : H, x * y = y * x) → ∀ N : Subgroup (G × H),
        N.Normal ↔ N = ⊥ ∨ N = firstAxis G H ∨ N = secondAxis G H ∨ N = ⊤) ∧
    (IsSimpleGroup C₂ ∧ center C₂ = ⊤ ∧ ∃ D : Subgroup (C₂ × C₂),
      (D : Set (C₂ × C₂)) = graphSet (MulEquiv.refl (center C₂)) ∧ (∀ p, p ∈ D ↔ p.1 = p.2) ∧
        D.Normal ∧ D ≠ ⊥ ∧ D ≠ firstAxis C₂ C₂ ∧ D ≠ secondAxis C₂ C₂ ∧ D ≠ ⊤) := by
  refine ⟨fun N normal meet₁ meet₂ => ?_, fun A B θ hA hB => graph_is_normal hA hB θ,
    fun _ _ hG hH N => normal_iff_four hG hH N, diagonal_is_fifth⟩
  obtain ⟨θ, hθ⟩ := graph_of_trivial_axes meet₁ meet₂
  refine ⟨fun p hp => ⟨fst_central normal meet₁ hp, snd_central normal meet₂ hp⟩,
    centre_of_product, _, _, θ, ?_, ?_, hθ⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact fst_central normal meet₁ hp
  · rintro _ ⟨p, hp, rfl⟩
    exact snd_central normal meet₂ hp

end Arche.Lessons.GroupProofs.ProductsDirect5.CommutatorOnAxis
