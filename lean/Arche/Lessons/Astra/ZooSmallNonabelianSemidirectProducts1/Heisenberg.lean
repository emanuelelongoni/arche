import Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Heisenberg
open Arche.Lessons.CertFour.LinEuclidean HeisenbergGroup
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "H" => heis (ZMod p)

lemma conj (a b c d e f : F) :
    el d e f * el a b c * (el d e f)⁻¹ = el a b (c + (d*b - a*e)) := by
  rw [el_inv, el_mul, el_mul, el_inj]
  constructor
  · ring
  constructor <;> ring

lemma move (a b c z : F) (h : (a,b) ≠ (0,0)) :
    IsConj (el a b c) (el a b (c + z)) := by
  rw [isConj_iff]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => h (Prod.ext ha hb)
    refine ⟨el 0 (-z/a) 0, ?_⟩
    rw [conj, zero_mul, mul_div_cancel₀ _ ha, zero_sub, neg_neg]
  · refine ⟨el (z/b) 0 0, ?_⟩
    rw [conj, div_mul_cancel₀ _ hb, mul_zero, sub_zero]

lemma same {a b c d e f : F} (h : IsConj (el a b c) (el d e f)) :
    (a,b) = (d,e) ∧ ((a,b) = (0,0) → c = f) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  obtain ⟨i,j,k,rfl⟩ := exists_el g
  rw [conj,el_inj] at hg
  refine ⟨Prod.ext hg.1 hg.2.1, ?_⟩
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simpa using hg.2.2

lemma countClasses : Nat.card (ConjClasses H) = p^2 + p - 1 := by
  let r : F ⊕ {x : F × F // x ≠ 0} → ConjClasses H :=
    Sum.elim (fun c => ConjClasses.mk (el 0 0 c))
      (fun x => ConjClasses.mk (el x.val.1 x.val.2 0))
  have bij : Function.Bijective r := by
    constructor
    · rintro (c|x) (d|y) h <;> simp only [r, Sum.elim_inl, Sum.elim_inr,
        ConjClasses.mk_eq_mk_iff_isConj] at h
      · rw [(same h).2 rfl]
      · exact (y.property (same h).1.symm).elim
      · exact (x.property (same h).1).elim
      · exact congrArg Sum.inr (Subtype.ext (same h).1)
    · intro C
      obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
      obtain ⟨a,b,c,rfl⟩ := exists_el g
      by_cases h : (a,b) = (0,0)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨.inl c,rfl⟩
      · refine ⟨.inr ⟨(a,b),h⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
        simpa using move a b 0 c h
  rw [← Nat.card_congr (Equiv.ofBijective r bij), Nat.card_sum, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : F × F => x = 0),
    Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card, sq]
  have := Nat.mul_pos hp.out.pos hp.out.pos
  omega

theorem certificate (p : ℕ) [Fact p.Prime] :
    (∀ a b c d e f : ZMod p, ⁅el a b c, el d e f⁆ = el 0 0 (a*e - d*b)) ∧
    Subgroup.center (heis (ZMod p)) = corner (ZMod p) ∧
    IsCyclic (corner (ZMod p)) ∧ Nat.card (corner (ZMod p)) = p ∧
    commutator (heis (ZMod p)) = corner (ZMod p) ∧
    (∃ E : heis (ZMod p) ⧸ Subgroup.center (heis (ZMod p)) ≃*
        Multiplicative (ZMod p × ZMod p), ∀ a b c : ZMod p,
        E (el a b c) = Multiplicative.ofAdd (a,b)) ∧
    (∀ x ∈ corner (ZMod p), {y | IsConj x y} = ({x} : Set (heis (ZMod p)))) ∧
    (∀ x : heis (ZMod p), x ∉ corner (ZMod p) →
      {y | IsConj x y} = (fun z => x * z) '' (corner (ZMod p) : Set _) ∧
      Nat.card {y // IsConj x y} = p) ∧
    Nat.card (ConjClasses (heis (ZMod p))) = p^2 + p - 1 := by
  have hc := HeisenbergPowers.card_center p
  rw [center_eq] at hc
  refine ⟨el_comm, center_eq, isCyclic_of_prime_card hc, hc, commutator_eq,
    ?_, ?_, ?_, countClasses⟩
  · have hk : Subgroup.center (heis (ZMod p)) = (proj (ZMod p)).ker :=
      center_eq.trans proj_ker.symm
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ proj_surjective), proj_el⟩
  · rintro x ⟨c,rfl⟩
    ext y
    obtain ⟨a,b,d,rfl⟩ := exists_el y
    change IsConj _ _ ↔ _ = _
    constructor
    · intro h
      exact (el_inj.mpr ⟨(Prod.mk.inj (same h).1).1, (Prod.mk.inj (same h).1).2,
        (same h).2 rfl⟩).symm
    · rintro h
      rw [h]
  · intro x hx
    obtain ⟨a,b,c,rfl⟩ := exists_el x
    have hn : (a,b) ≠ (0,0) := by
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hx ⟨c,rfl⟩
    have eq : {y | IsConj (el a b c) y} =
        (fun z => el a b c * z) '' (corner (ZMod p) : Set _) := by
      ext y
      constructor
      · intro hy
        obtain ⟨d,e,f,rfl⟩ := exists_el y
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same hy).1
        exact ⟨el 0 0 (f-c), ⟨_,rfl⟩, by simp [el_mul,el_inj]⟩
      · rintro ⟨_,⟨z,rfl⟩,rfl⟩
        simp only [Set.mem_ofPred_eq,el_mul,add_zero,mul_zero]
        exact move a b c z hn
    refine ⟨eq, ?_⟩
    change Nat.card ↥{y | IsConj (el a b c) y} = p
    rw [eq, Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (mul_right_injective (el a b c)).injOn).symm]
    exact hc

end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Heisenberg
