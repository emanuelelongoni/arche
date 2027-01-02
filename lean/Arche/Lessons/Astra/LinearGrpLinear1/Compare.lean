import Arche.Lessons.Astra.LinearGrpLinear1.Groups
import Arche.Lessons.Astra.LinearGrpLinear1.Count
import Arche.Lessons.Astra.LinearGrpLinear1.Index

namespace Arche.Lessons.Astra.LinearGrpLinear1.Compare
open Groups Finset

/-- A non-scalar additive automorphism fixes zero, so it cannot hide a translation.
Conversely a missing affine representation detects a non-scalar linear part. -/
theorem proper_iff (F : Type*) [Field F] :
    aff F < hol F ↔ ∃ φ : F ≃+ F, ∀ a : F, ∃ x : F, φ x ≠ a * x := by
  constructor
  · intro h
    by_contra! hscalar
    apply h.not_ge
    intro f hf
    obtain ⟨φ,b,hf⟩ := mem_hol.mp hf
    obtain ⟨a,ha⟩ := hscalar φ
    have hn : a ≠ 0 := by
      intro e
      exact one_ne_zero (φ.injective (by rw [ha, ha, e, zero_mul, zero_mul]))
    exact mem_aff.mpr ⟨a,b,hn,fun x => by rw [hf,ha]⟩
  · rintro ⟨φ,hφ⟩
    refine lt_of_le_not_ge (inclusion F) fun h => ?_
    have hm : φ.toEquiv ∈ hol F := mem_hol.mpr ⟨φ,0,fun x => (add_zero _).symm⟩
    obtain ⟨a,b,_,he⟩ := mem_aff.mp (h hm)
    change ∀ x, φ x = a * x + b at he
    have hb : b = 0 := by simpa using (he 0).symm
    obtain ⟨x,hx⟩ := hφ a
    exact hx (by rw [he,hb,add_zero])

/-- The order comparison, including the prime-field boundary case. -/
theorem certificate (F : Type*) [Field F] {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (h : Nat.card F = p^n) :
    aff F ≤ hol F ∧
    Nat.card (aff F) = p^n * (p^n - 1) ∧
    Nat.card (hol F) = p^n * (∏ i ∈ range n, (p^n - p^i)) ∧
    (aff F).relIndex (hol F) = (∏ i ∈ range (n-1), (p^n - p^(i+1))) ∧
    (n = 1 → aff F = hol F) ∧
    (2 ≤ n → 2 ≤ (aff F).relIndex (hol F) ∧ aff F < hol F ∧
      ∃ φ : F ≃+ F, ∀ a : F, ∃ x : F, φ x ≠ a * x) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  have ha := card_aff F
  have hh := card_hol F
  rw [h] at ha
  rw [h, Count.count hp hn h] at hh
  have hi := Index.cancel (inclusion F) hn ha hh
  refine ⟨inclusion F,ha,hh,hi,?_,?_⟩
  · intro he
    exact le_antisymm (inclusion F) (Subgroup.relIndex_eq_one.mp (by simpa [he] using hi))
  · intro he
    have htwo := hi.symm ▸ Index.lower hp he
    have hlt : aff F < hol F := lt_of_le_not_ge (inclusion F) fun ge => by
      have := Subgroup.relIndex_eq_one.mpr ge
      omega
    exact ⟨htwo,hlt,(proper_iff F).mp hlt⟩

end Arche.Lessons.Astra.LinearGrpLinear1.Compare
