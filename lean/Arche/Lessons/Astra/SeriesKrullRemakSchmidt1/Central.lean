import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
import Mathlib

namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Central

open Arche.Lessons.GroupSeries Defs RemakCentralAutomorphisms NormalEndomorphismDichotomy
open Subgroup

variable {G : Type*} [Group G]

def CentralEnd (f : G →* G) := ∀ x, x⁻¹ * f x ∈ center G

def shift (z : G →* center G) : G →* G where
  toFun x := x * z x
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, coe_mul]
    rw [mul_assoc, ← mul_assoc y, mem_center_iff.mp (z x).property y]
    simp [mul_assoc]

theorem central (z : G →* center G) : CentralEnd (shift z) := by
  intro x
  change x⁻¹ * (x * (z x : G)) ∈ center G
  rw [inv_mul_cancel_left]
  exact (z x).property

theorem unique (f : G →* G) (h : CentralEnd f) :
    ∃! z : G →* center G, shift z = f := by
  let z : G →* center G := {
    toFun := fun x => ⟨_, h x⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun x y => Subtype.ext (by
      change (x*y)⁻¹ * f (x*y) = x⁻¹ * f x * (y⁻¹ * f y)
      rw [mul_inv_rev, map_mul, mul_assoc, ← mul_assoc x⁻¹, ← mul_assoc,
        mem_center_iff.mp (h x), mul_assoc]) }
  refine ⟨z, ?_, ?_⟩
  · ext x
    exact mul_inv_cancel_left x (f x)
  · intro w hw
    ext x
    change (w x : G) = x⁻¹ * f x
    rw [← hw]
    exact (inv_mul_cancel_left x _).symm

theorem normal (f : G →* G) (h : CentralEnd f) : NormalEnd f := by
  obtain ⟨z, rfl, _⟩ := unique f h
  intro g x
  have he : z (g*x*g⁻¹) = z x := by
    rw [map_mul, map_mul, map_inv, show z g * z x = z x * z g from Subtype.ext (mem_center_iff.mp (z x).property _), mul_inv_cancel_right]
  change g*x*g⁻¹ * (z (g*x*g⁻¹) : G) = g * (x * (z x : G)) * g⁻¹
  rw [he, mul_assoc (g*x), mem_center_iff.mp (z x).property, ← mul_assoc, mul_assoc g x]

theorem descriptions (α : MulAut G) :
    (α ∈ centralAut G ↔ NormalEnd α.toMonoidHom) ∧
    (α ∈ centralAut G ↔ ∀ x, (α x : G ⧸ center G) = x) := by
  refine ⟨⟨normal α.toMonoidHom, mem_centralAut_of_normal⟩, ?_⟩
  exact ⟨fun h x => (QuotientGroup.eq.mpr (h x)).symm, fun h x => QuotientGroup.eq.mp (h x).symm⟩

theorem automorphisms (G : Type*) [Group G] :
    centralAut G = centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) ∧
    (centralAut G).Normal := by
  have eq : centralAut G = centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) := by
    ext α
    rw [(descriptions α).1, mem_centralizer_iff]
    constructor
    · rintro h _ ⟨g,rfl⟩
      exact MulEquiv.ext fun x => (h g x).symm
    · intro h g x
      exact DFunLike.congr_fun (h _ ⟨g,rfl⟩).symm x
  have : (MulAut.conj : G →* MulAut G).range.Normal := by
    constructor
    rintro _ ⟨g,rfl⟩ β
    refine ⟨β g, MulEquiv.ext fun x => ?_⟩
    change β g * x * (β g)⁻¹ = β (g * (β⁻¹ x) * g⁻¹)
    rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]
  exact ⟨eq, eq.symm ▸ (inferInstance : (centralizer
    ((MulAut.conj : G →* MulAut G).range : Set (MulAut G))).Normal)⟩

theorem kernel (z : G →* center G) (x : G) :
    x ∈ (shift z).ker ↔ x ∈ center G ∧ (z x : G) = x⁻¹ := by
  change x * (z x : G) = 1 ↔ _
  rw [mul_eq_one_iff_inv_eq, eq_comm]
  exact ⟨fun h => ⟨inv_mem_iff.mp (h ▸ (z x).property), h⟩, And.right⟩

theorem inj (z : G →* center G) :
    Function.Injective (shift z) ↔ ∀ c ∈ center G, c ≠ 1 → (z c : G) ≠ c⁻¹ := by
  rw [injective_iff_map_eq_one]
  exact ⟨fun h c hc hn he => hn (h _ ((kernel z c).mpr ⟨hc, he⟩)), fun h x hx =>
    let ⟨hc,he⟩ := (kernel z x).mp hx
    by_contra fun ne => h x hc ne he⟩

theorem auto (z : G →* center G) (mx : MaxOn G fun H => H.Normal) (mn : MinOn G fun H => H.Normal) :
    Function.Bijective (shift z) ↔ Function.Injective (shift z) := by
  refine ⟨And.left, fun hi => ⟨hi, ?_⟩⟩
  obtain ⟨n, hd, hb⟩ := fitting mx mn (normal _ (central z))
  have ker : (iter (shift z) n).ker = ⊥ := by
    apply (MonoidHom.ker_eq_bot_iff _).mpr
    intro x y eq
    rw [iter_apply, iter_apply] at eq
    exact hi.iterate n eq
  have top := hd.2.2.1
  rw [ker, sup_bot_eq] at top
  intro y
  obtain ⟨x,_,hx⟩ := hb.surjOn (show y ∈ (iter (shift z) n).range by rw [top]; trivial)
  exact ⟨x,hx⟩

def NoAbelian (G : Type*) [Group G] :=
  ∀ (H : Subgroup G) [H.Normal], (∀ x y : G ⧸ H, x*y = y*x) → H = ⊤

theorem perfect : NoAbelian G ↔ commutator G = ⊤ := by
  constructor
  · intro h
    exact h _ fun x y => (show (x : Group.Abelianization G) * y = y * x from
      mul_comm (G := Group.Abelianization G) x y)
  · intro h H hn hab
    apply top_unique
    rw [← h, commutator_eq_closure, closure_le]
    rintro _ ⟨x,y,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H _ = _
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hab _ _

theorem none (h : center G = ⊥ ∨ NoAbelian G) :
    (∀ z : G →* center G, z = 1) ∧ (∀ f : G →* G, CentralEnd f → f = MonoidHom.id G) := by
  have triv (z : G →* center G) : z = 1 := by
    rcases h with h|h
    · ext x
      exact mem_bot.mp (h ▸ (z x).property : (z x : G) ∈ (⊥ : Subgroup G))
    · have hk : z.ker = ⊤ := by
        apply h
        intro x y
        apply (QuotientGroup.quotientKerEquivRange z).injective
        rw [map_mul, map_mul]
        exact Subtype.ext (Subtype.ext (mem_center_iff.mp
          (QuotientGroup.quotientKerEquivRange z y).val.property _))
      exact MonoidHom.ext fun x => (show x ∈ z.ker by rw [hk]; trivial)
  refine ⟨triv, fun f hf => ?_⟩
  obtain ⟨z,rfl,_⟩ := unique f hf
  rw [triv z]
  ext x
  change x * (1 : G) = x
  exact mul_one _

theorem composition (z w : G →* center G) (x : G) :
    shift z (shift w x) = x * (z x : G) * (w x : G) * (z (w x) : G) := by
  change x * (w x : G) * (z (x * (w x : G)) : G) = _
  rw [map_mul, coe_mul, ← mul_assoc, mul_assoc x, mem_center_iff.mp (z x).property, ← mul_assoc]

def identityCenter (A : Type*) [CommGroup A] : A →* center A :=
  (MonoidHom.id A).codRestrict (center A) (by intro x; rw [center_eq_top]; trivial)

theorem doubling :
    let z := identityCenter (Multiplicative ℤ)
    (∀ x, (shift z x).toAdd = 2 * x.toAdd) ∧
    Function.Injective (shift z) ∧ ¬ Function.Surjective (shift z) := by
  intro z
  have eq (x) : (shift z x).toAdd = 2 * x.toAdd := (two_mul x.toAdd).symm
  refine ⟨eq, fun x y h => ?_, fun h => ?_⟩
  · have he := congrArg Multiplicative.toAdd h
    rw [eq,eq] at he
    exact Multiplicative.toAdd.injective (by omega)
  · obtain ⟨x,hx⟩ := h (Multiplicative.ofAdd 1)
    have h1 := eq x
    rw [hx] at h1
    change (1 : ℤ) = 2 * x.toAdd at h1
    omega

abbrev Two := Multiplicative (ZMod 2)

theorem noBijection : ¬ Nonempty (centralAut Two ≃ (Two →* center Two)) := by
  have all (α : MulAut Two) (x : Two) : α x = x := by
    by_cases hx : x = 1
    · simp [hx]
    have eq : ∀ u v : Two, u ≠ 1 → v ≠ 1 → u = v := by decide
    exact eq _ _ (fun h => hx (α.injective (h.trans (map_one α).symm))) hx
  rintro ⟨e⟩
  have h : e.symm (identityCenter Two) = e.symm 1 :=
    Subtype.ext (MulEquiv.ext (fun x => (all _ x).trans (all _ x).symm))
  have hh := congrArg (fun f : Two →* center Two => (f (Multiplicative.ofAdd 1) : Two))
    (e.symm.injective h)
  exact (by decide : (Multiplicative.ofAdd 1 : Two) ≠ 1) hh

local instance (G : Type*) [Group G] : CommGroup (center G) :=
  { (inferInstance : Group (center G)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x) }

theorem certificate (G : Type*) [Group G] :
    (∀ z : G →* center G, CentralEnd (shift z)) ∧
    (∀ f : G →* G, CentralEnd f → (∃! z, shift z = f) ∧ NormalEnd f) ∧
    (∀ α : MulAut G, (α ∈ centralAut G ↔ NormalEnd α.toMonoidHom) ∧
      (α ∈ centralAut G ↔ ∀ x, (α x : G ⧸ center G) = x)) ∧
    (centralAut G = centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) ∧
      (centralAut G).Normal) ∧
    (∀ z : G →* center G, (∀ x, x ∈ (shift z).ker ↔ x ∈ center G ∧ (z x : G) = x⁻¹) ∧
      (Function.Injective (shift z) ↔ ∀ c ∈ center G, c ≠ 1 → (z c : G) ≠ c⁻¹) ∧
      (MaxOn G (fun H => H.Normal) → MinOn G (fun H => H.Normal) →
        (Function.Bijective (shift z) ↔ Function.Injective (shift z))) ∧
      (Finite G → (Function.Bijective (shift z) ↔ Function.Injective (shift z)))) ∧
    (NoAbelian G ↔ commutator G = ⊤) ∧
    (center G = ⊥ ∨ NoAbelian G →
      (∀ z : G →* center G, z = 1) ∧ (∀ f : G →* G, CentralEnd f → f = MonoidHom.id G)) ∧
    (center G = ⊤ → centralAut G = ⊤) ∧
    (∀ z w : G →* center G, (shift z).comp (shift w) = shift (z*w) ↔
      ∀ x, z (w x) = 1) ∧
    (¬ Nonempty (centralAut Two ≃ (Two →* center Two))) ∧
    (let z := identityCenter (Multiplicative ℤ)
     (∀ x, (shift z x).toAdd = 2 * x.toAdd) ∧
      Function.Injective (shift z) ∧ ¬ Function.Surjective (shift z)) := by
  refine ⟨central, fun f h => ⟨unique f h, normal f h⟩, descriptions, automorphisms G,
    fun z => ⟨kernel z, inj z, auto z, fun _ => ?_⟩, perfect, none, ?_, ?_, noBijection, doubling⟩
  · obtain ⟨a,b⟩ := conditions_of_finite (G := G) fun H => H.Normal
    exact auto z a b
  · intro h
    exact top_unique fun α _ x => by rw [h]; trivial
  · intro z w
    rw [DFunLike.ext_iff]
    apply forall_congr'
    intro x
    rw [MonoidHom.comp_apply, composition]
    change _ = x * ((z x : G) * w x) ↔ _
    rw [← mul_assoc, mul_eq_left]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Central
