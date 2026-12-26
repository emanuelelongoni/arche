import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderTwicePrime

namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared

open Arche.Lessons.Catalogue.Sylow.OrderTwicePrime Subgroup

abbrev C := Multiplicative (ZMod 6)
abbrev S := Equiv.Perm (Fin 3)

def Abelian (G : Type*) [Group G] := ∀ x y : G, x*y = y*x

def Relations (G : Type*) [Group G] :=
  ∀ a b : G, orderOf a = 3 → b ∉ zpowers a →
    a^3 = 1 ∧ b^2 = 1 ∧ b*a*b⁻¹ = a⁻¹

def Classifies (G : Type*) [Group G] :=
  (Nonempty (G ≃* C) ∨ Nonempty (G ≃* S)) ∧
  (Abelian G → IsCyclic G ∧ Nonempty (G ≃* C)) ∧
  (¬ Abelian G → Nonempty (G ≃* S) ∧ Relations G)

theorem cardC : Nat.card C = 6 := Nat.card_zmod _
theorem cardS : Nat.card S = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide

def ρ : S := Equiv.swap 0 1 * Equiv.swap 1 2
def σ : S := Equiv.swap 0 1

lemma noncomm : ¬ Abelian S := by
  intro h
  have e := DFunLike.congr_fun (h σ ρ) 0
  revert e
  decide

lemma transport {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : Abelian H) : Abelian G :=
  fun x y => e.injective (by rw [map_mul,map_mul,h (e x) (e y)])

theorem models : Nat.card C = 6 ∧ Nat.card S = 6 ∧ IsEmpty (C ≃* S) :=
  ⟨cardC,cardS,⟨fun e => noncomm (transport e.symm (fun x y => mul_comm x y))⟩⟩

variable {G : Type*} [Group G]

lemma cyclic_model (h : Nat.card G = 6) (a : G) (ha : orderOf a = 6) :
    IsCyclic G ∧ Nonempty (G ≃* C) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := isCyclic_of_orderOf_eq_card a (ha.trans h.symm)
  exact ⟨this,⟨mulEquivOfCyclicCardEq (h.trans cardC.symm)⟩⟩

lemma normal_model (h : Nat.card G = 6) (a b : G) (ha : orderOf a = 3)
    (hb : orderOf b = 2) (tw : b * a * b⁻¹ = a⁻¹) : Nonempty (G ≃* DihedralGroup 3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨φ,h1,h2⟩ := dihedralMap (q:=3) (a:=a) (b:=b)
    (by rw [← ha,pow_orderOf_eq_one]) (by rw [← pow_two,← hb,pow_orderOf_eq_one]) tw
  have onto := MonoidHom.range_eq_top.mp
    (generated (q:=3) (by decide) (by decide) h ha hb
      (H := φ.range) ⟨_,h1⟩ ⟨_,h2⟩)
  exact ⟨(MulEquiv.ofBijective φ (onto.bijective_of_nat_card_le
    (by rw [DihedralGroup.nat_card,h]))).symm⟩

noncomputable def s3Dihedral : S ≃* DihedralGroup 3 := by
  have ho : orderOf ρ = 3 := by
    refine (orderOf_eq_prime ?_ ?_ : orderOf ρ = 3)
    · exact Equiv.Perm.ext (by decide)
    · exact fun h => (by decide : ρ 0 ≠ (1:S) 0) (DFunLike.congr_fun h 0)
  have ht : orderOf σ = 2 := by
    exact orderOf_eq_prime (Equiv.Perm.ext (by decide))
      (fun h => (by decide : σ 0 ≠ (1:S) 0) (DFunLike.congr_fun h 0))
  exact (normal_model cardS ρ σ ho ht (Equiv.Perm.ext (by decide))).some

lemma split_class (h : Nat.card G = 6)
    (proof : (∃ x : G, orderOf x = 6) ∨ (Nonempty (G ≃* S) ∧ Relations G)) :
    Classifies G := by
  rcases proof with ⟨a,ha⟩|⟨⟨e⟩,rel⟩
  · obtain ⟨cy,eq⟩ := cyclic_model h a ha
    exact ⟨.inl eq,fun _ => ⟨cy,eq⟩,fun hn => (hn
      (fun x y => (IsCyclic.commGroup (α:=G)).mul_comm x y)).elim⟩
  · exact ⟨.inr ⟨e⟩, fun comm => (noncomm (transport e.symm comm)).elim,fun _ => ⟨⟨e⟩,rel⟩⟩

lemma cases_order (h : Nat.card G = 6) (x : G) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 6 := by
  have he : orderOf x ∈ Nat.divisors 6 :=
    Nat.mem_divisors.mpr ⟨h ▸ _root_.orderOf_dvd_natCard x, by decide⟩
  simpa only [show Nat.divisors 6 = {1,2,3,6} by decide,
    Finset.mem_insert, Finset.mem_singleton] using he

end Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared
