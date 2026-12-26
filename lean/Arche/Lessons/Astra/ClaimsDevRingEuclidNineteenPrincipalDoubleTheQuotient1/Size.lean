import Arche.Lessons.Rings.Euclid

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Size

open Arche.Lessons.Rings.Euclid UniqueFactorizationMonoid

variable {A : Type*} [CommRing A] [IsDomain A]

def Reduces (s : Nonzero A → ℕ) : Prop :=
  ∀ (a : Nonzero A) (b : A), ¬ a.val ∣ b →
    ∃ x y : A, ∃ h : a.val*x + b*y ≠ 0, s ⟨_,h⟩ < s a

omit [IsDomain A] in
lemma generate {s : Nonzero A → ℕ} (hs : Reduces s) : IsPrincipalIdealRing A := by
  constructor
  intro I
  by_cases h : I = ⊥
  · exact ⟨0, by simp [h]⟩
  obtain ⟨a,ha,lo⟩ := least s h
  refine ⟨a.val, (inclusions ha ?_).2⟩
  intro b hb
  by_cases e : a.val ∣ b
  · obtain ⟨x,hx⟩ := e
    exact ⟨x, hx.trans (mul_comm _ _)⟩
  obtain ⟨x,y,hn,lt⟩ := hs a b e
  exact False.elim (lt.not_ge (lo ⟨_,hn⟩
    (I.add_mem (I.mul_mem_right x ha) (I.mul_mem_right y hb))))

noncomputable def count [IsPrincipalIdealRing A] (a : Nonzero A) :=
  (factors a.val).card

lemma factorCount [IsPrincipalIdealRing A] :
    Reduces (count (A := A)) ∧ IsNorm (count (A := A)) := by
  have add {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
      (factors (a*b)).card = (factors a).card + (factors b).card :=
    (Multiset.card_eq_card_of_rel (factors_mul ha hb)).trans (Multiset.card_add _ _)
  constructor
  · intro a b hab
    obtain ⟨⟨c,hc⟩⟩ := IsPrincipalIdealRing.principal (Ideal.span {a.val,b})
    change Ideal.span {a.val,b} = Ideal.span {c} at hc
    have d (r : A) (hr : r ∈ ({a.val,b} : Set A)) : c ∣ r :=
      Ideal.mem_span_singleton.mp (hc ▸ (show r ∈ Ideal.span {a.val,b} from Ideal.subset_span hr))
    obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp (show c ∈ Ideal.span {a.val,b} by
      rw [hc]; exact Ideal.subset_span (by simp))
    obtain ⟨u,hu⟩ := d a.val (by simp)
    have nz : c*u ≠ 0 := hu ▸ a.property
    have cn := left_ne_zero_of_mul nz
    have un := right_ne_zero_of_mul nz
    have nu : ¬ IsUnit u := by
      intro hunit
      apply hab
      obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp hunit
      exact dvd_trans (show a.val ∣ c from ⟨v, by rw [hu,mul_assoc,← hv,mul_one]⟩)
        (d b (by simp))
    have up : 0 < (factors u).card :=
      Multiset.card_pos.mpr (fun e => nu ((factors_eq_zero un).mp e))
    refine ⟨x,y,?_⟩
    rw [mul_comm a.val x, mul_comm b y,hxy]
    refine ⟨cn,?_⟩
    change (factors c).card < (factors a.val).card
    rw [hu,add cn un]
    exact Nat.lt_add_of_pos_right up
  · intro a b
    change (factors a.val).card ≤ (factors (a.val*b.val)).card
    rw [add a.property b.property]
    exact Nat.le_add_right _ _

theorem certificate :
    (IsPrincipalIdealRing A ↔ ∃ s : Nonzero A → ℕ, Reduces s) ∧
    (∀ [IsPrincipalIdealRing A], Reduces (count (A := A)) ∧ IsNorm (count (A := A))) := by
  refine ⟨⟨fun h => ?_, fun ⟨_,hs⟩ => generate hs⟩, fun [_] => factorCount⟩
  exact ⟨count, factorCount.1⟩

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Size
