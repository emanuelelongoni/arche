import Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition
import Arche.Lessons.Homomorphisms.Automorphisms

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Automorphisms

open DihedralGroup Subgroup Arche.Lessons.Homomorphisms.Automorphisms

abbrev D := DihedralGroup 4
abbrev R : D := r 1
abbrev S : D := sr 0
def generators : Finset D := {R,R^3}
def reflections : Finset D := {S,R*S,R^2*S,R^3*S}
abbrev α : MulAut D := automorphismsD4OuterShift
abbrev β : MulAut D := conjugationAutomorphism S
def classes (x : D) : Finset D := Finset.univ.image (fun g => g*x*g⁻¹)
def K₁ : Finset D := {1,R^2,S,R^2*S}
def K₂ : Finset D := {1,R^2,R*S,R^3*S}

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem determined (f g : MulAut D) (hr : f R = g R) (hs : f S = g S) : f = g := by
  apply MulEquiv.ext
  intro x
  obtain ⟨i, rfl | rfl⟩ :=
    (by decide : ∀ x : D, ∃ i : Fin 4, x = R^i.val ∨ x = R^i.val*S) x
  · rw [map_pow,map_pow,hr]
  · rw [map_mul,map_mul,map_pow,map_pow,hr,hs]

theorem candidates (f : MulAut D) : f R ∈ generators ∧ f S ∈ reflections := by
  have h : f R ∈ generators := by
    apply (by decide : ∀ a : D, a^2 ≠ 1 → a ∈ generators) (f R)
    intro e
    exact (by decide : R^2 ≠ 1) (f.injective (by rw [map_pow,e,map_one]))
  refine ⟨h, ?_⟩
  by_contra bad
  obtain ⟨i,e⟩ := (by decide : ∀ a b : D, a ∈ generators → b ∉ reflections →
    ∃ i : Fin 4, a^i.val = b) _ _ h bad
  exact (by decide : ∀ i : Fin 4, R^i.val ≠ S) i
    (f.injective ((map_pow f R i.val).trans e))

theorem realise {a b : D} (ha : a ∈ generators) (hb : b ∈ reflections) :
    ∃! f : MulAut D, f R = a ∧ f S = b := by
  have ord : orderOf a = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · exact (by decide : ∀ a : D, a ∈ generators → a^2 ≠ 1) a ha
    · exact (by decide : ∀ a : D, a^4 = 1) a
  have out : b ∉ zpowers a := by
    intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
    exact (by decide : ∀ a b : D, a ∈ generators → b ∈ reflections → a*b ≠ b*a)
      a _ ha hb ((Commute.refl a).zpow_right k).eq
  have sq := (by decide : ∀ b : D, b ∈ reflections → b^2 = 1) b hb
  have inv := (by decide : ∀ a b : D, a ∈ generators → b ∈ reflections →
    b*a*b⁻¹ = a⁻¹) a b ha hb
  obtain ⟨f,h,k⟩ := Recognition.recognise (DihedralGroup.nat_card (n := 4)) ord out sq inv
  exact ⟨f, ⟨h,k⟩, fun g hg => determined g f (hg.1.trans h.symm) (hg.2.trans k.symm)⟩

theorem count : Nat.card (MulAut D) = 8 := by
  let images : MulAut D → generators × reflections := fun f =>
    (⟨f R, (candidates f).1⟩, ⟨f S, (candidates f).2⟩)
  have bij : Function.Bijective images := by
    constructor
    · intro f g h
      exact determined f g (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨f,⟨h,k⟩,_⟩ := realise ha hb
      exact ⟨f, Prod.ext (Subtype.ext h) (Subtype.ext k)⟩
  rw [Nat.card_congr (Equiv.ofBijective images bij), Nat.card_prod,
    Nat.card_eq_finsetCard, Nat.card_eq_finsetCard]
  decide

theorem alpha_order : orderOf α = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro e
    exact (by decide : (α^2) S ≠ S) (congrArg (fun f : MulAut D => f S) e)
  · exact determined _ _ (by decide) (by decide)

theorem beta_square : β^2 = 1 := determined _ _ (by decide) (by decide)

theorem beta_order : orderOf β = 2 :=
  orderOf_eq_prime beta_square (fun h => (by decide : β R ≠ R)
    (congrArg (fun f : MulAut D => f R) h))

theorem invert : β*α*β⁻¹ = α⁻¹ := determined _ _ (by decide) (by decide)

theorem structure_iso : ∃ e : D ≃* MulAut D, ∀ i j : ℤ, e (R^i*S^j) = α^i*β^j := by
  have outside : β ∉ zpowers α := by
    intro h
    exact (by decide : β R ≠ R) (smul_eq_self_of_mem_zpowers h (show α • R = R by decide))
  obtain ⟨e,h,k⟩ := Recognition.recognise count alpha_order outside beta_square invert
  refine ⟨e, fun i j => ?_⟩
  change e R = α at h
  change e S = β at k
  rw [map_mul,map_zpow,map_zpow,h,k]
