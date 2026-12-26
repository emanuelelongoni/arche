import Arche.Drills.Items.TwoRunsPSquaredQ
import Arche.Lessons.Catalogue.Sylow.SharedS03
import Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Criterion
import Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Prime

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Scheme

open Arche.Drills.Items.TwoRunsPSquaredQ Arche.Lessons.Catalogue.Sylow.SharedS03
open Arche.Lessons.Products.SemidirectIsomorphismCriterion Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1
open SemidirectProduct
open scoped SemidirectProduct

variable {p q : ℕ} {G N H A B : Type*} [Group G] [Group N] [Group H] [Group A] [Group B]

theorem same {i j : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (cn : Nat.card N = p^i) (ch : Nat.card H = q^j) (φ ψ : H →* MulAut N) :
    Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) ↔
      ∃ (a : MulAut N) (b : MulAut H), ∀ h, ψ (b h) = a * φ h * a⁻¹ := by
  have := Fact.mk hq
  have := Nat.finite_of_card_ne_zero (cn.trans_ne (pow_ne_zero i hp.ne_zero))
  have := Nat.finite_of_card_ne_zero (ch.trans_ne (pow_ne_zero j hq.ne_zero))
  have co : (Nat.card N).Coprime (Nat.card H) := by
    rw [cn,ch]
    exact (((Nat.coprime_primes hp hq).mpr ne).pow_left i).pow_right j
  rw [criterionCoprimeWithPrimePowerActor φ ψ q j ch co]
  exact ⟨fun ⟨a,b,e⟩ => ⟨a,b,(Criterion.compat φ ψ a b).mpr e⟩,
    fun ⟨a,b,e⟩ => ⟨a,b,(Criterion.compat φ ψ a b).mp e⟩⟩

theorem split [Finite G] (N H : Subgroup G) [N.Normal]
    (card : Nat.card N * Nat.card H = Nat.card G) (co : (Nat.card N).Coprime (Nat.card H)) :
    N ⊓ H = ⊥ ∧ N.IsComplement' H ∧
    ∃ φ : H →* MulAut N, (∀ h x, (φ h x).val = h.val * x.val * h.val⁻¹) ∧
      Nonempty (G ≃* N ⋊[φ] H) := by
  have c := Subgroup.isComplement'_of_coprime (H := N) (K := H) card co
  exact ⟨c.disjoint.eq_bot,c,_,fun _ _ => rfl,⟨(mulEquivSubgroup c).symm⟩⟩

def Run (A B G : Type*) [Group A] [Group B] [Group G] : Prop :=
  ∃ φ : B →* MulAut A, Nonempty (G ≃* A ⋊[φ] B)

lemma transport [Finite G] {N H : Subgroup G} [N.Normal]
    (card : Nat.card N * Nat.card H = Nat.card G) (co : (Nat.card N).Coprime (Nat.card H))
    (f : N ≃* A) (g : H ≃* B) : Run A B G := by
  obtain ⟨_,_,φ,_,⟨e⟩⟩ := split N H card co
  exact ⟨_,⟨e.trans (SemidirectProduct.congr' (φ₁ := φ) f g)⟩⟩

theorem every (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (cg : Nat.card G = p^2*q) :
    ((∃ N : Subgroup G, N.Normal ∧ Nat.card N = p^2) ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = q) ∧
    (Run (C (p^2)) (C q) G ∨ Run (C p × C p) (C q) G ∨
      Run (C q) (C (p^2)) G ∨ Run (C q) (C p × C p) G) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := Nat.finite_of_card_ne_zero (cg.trans_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero))
  have co := ((Nat.coprime_primes hp hq).mpr ne).pow_left 2
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have cp := (sylow_data cg (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) P).1
  have cq : Nat.card Q = q := by
    have c : Nat.card G = q^1*p^2 := by rw [pow_one,mul_comm,cg]
    simpa using (sylow_data c (fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow h)).symm) Q).1
  obtain ⟨b⟩ := equiv_C hq cq
  have e : Nat.card P * Nat.card Q = Nat.card G := by rw [cp,cq,cg]
  have c : (Nat.card P).Coprime (Nat.card Q) := by rwa [cp,cq]
  rcases order_p2q hp hq ne cg with l|l
  · have := normal_of_count l P
    refine ⟨.inl ⟨P,by assumption,cp⟩,?_⟩
    rcases order_sq hp cp with ⟨a⟩|⟨a⟩
    · exact .inl (transport e c a b)
    exact .inr (.inl (transport e c a b))
  · have := normal_of_count l Q
    refine ⟨.inr ⟨Q,by assumption,cq⟩,.inr (.inr ?_)⟩
    rw [mul_comm] at e
    rcases order_sq hp cp with ⟨a⟩|⟨a⟩
    · exact .inl (transport e c.symm b a)
    exact .inr (transport e c.symm b a)

