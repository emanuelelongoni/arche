import Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Order27
open Arche.Lessons.PGroups Arche.Lessons.Astra.PgroupsOrderPCubed1
open Subgroup CyclicIndexNormalForm HeisenbergRecognition PSquaredByPRecognition
open scoped commutatorElement

variable {G : Type*} [Group G] {a b : G}

private theorem data (card : Nat.card G = 3 ^ 3) (nab : Shared.NC G)
    (ha : orderOf a = 9) (hb : b ∉ zpowers a) : ∃ r s, IsPair 3 3 a b r s := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have idx := Omega.center_index card nab
  have hz : center G = zpowers (a ^ 3) := by
    symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr (CentralQuotientPSquared.pow_mem idx a))
    rw [Omega.center_card card nab, Nat.card_zpowers,
      orderOf_pow_of_dvd (by decide : 3 ≠ 0) (by rw [ha]; decide), ha]
  have le : center G ≤ zpowers a := hz ▸ zpowers_le.mpr (pow_mem (mem_zpowers _) _)
  have normalA : (zpowers a).Normal := by
    constructor
    intro x hx y
    have h : ⁅y,x⁆ ∈ commutator G := commutator_mem_commutator (mem_top _) (mem_top _)
    have := (zpowers a).mul_mem (le (CentralQuotientPSquared.derived_le idx h)) hx
    simpa [commutatorElement_def] using this
  obtain ⟨r,hr⟩ := mem_zpowers_iff.mp (normalA.conj_mem a (mem_zpowers a) b)
  obtain ⟨s,hs⟩ := mem_zpowers_iff.mp (le (CentralQuotientPSquared.pow_mem idx b))
  exact ⟨r,s,ha,hb,hr.symm,hs.symm⟩

private theorem normalize (card : Nat.card G = 3 ^ 3) (nab : Shared.NC G)
    (ha : orderOf a = 9) (hb : b ∉ zpowers a) :
    ∃ c s, IsPair 3 3 a c 4 s ∧ (c = b ∨ c = b ^ 2) := by
  obtain ⟨r,s,h⟩ := data card nab ha hb
  have hr := admissible h
  have ne := CyclicMaximalSubgroup.not_one (by decide) card nab h
  have cases : ∀ x : ZMod 9, x ^ 3 = 1 → x ≠ 1 → x = 4 ∨ x = 7 := by decide
  have eq : (r : ZMod 9) ^ 3 = 1 := by
    simpa using cast_pow hr
  have ne' : (r : ZMod 9) ≠ 1 := by
    rw [Ne, ← Int.cast_one (R := ZMod 9), ZMod.intCast_eq_intCast_iff]
    exact ne
  rcases cases r eq ne' with t | t
  · have er : r ≡ 4 [ZMOD ((9 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; norm_num; exact t
    exact ⟨b,s,CyclicMaximalSubgroup.congr_data h er (Int.ModEq.refl _),Or.inl rfl⟩
  · have er : r ≡ 7 [ZMOD ((9 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; norm_num; exact t
    have sq := power (by decide) card h (j := 2) (by decide)
    exact ⟨b ^ 2,_,CyclicMaximalSubgroup.congr_data sq
      ((er.pow 2).trans (by decide)) (Int.ModEq.refl _),Or.inr rfl⟩

private theorem finish (card : Nat.card G = 3 ^ 3) {s : ℤ}
    (h : IsPair 3 3 a b 4 s) (cube : b ^ 3 = 1) :
    (zpowers a).IsComplement' (zpowers b) ∧ Nonempty (G ≃* PSquaredByPRecognition.Model 3) := by
  have ob : orderOf b = 3 := orderOf_eq_prime cube fun e => h.out (e ▸ (zpowers a).one_mem)
  have act : b * a * b⁻¹ = a ^ (1 + 3 : ℕ) := by rw [h.act, ← zpow_natCast]; norm_num
  obtain ⟨e,_⟩ := (recognition card h.order ob act).2.2
  refine ⟨?_,⟨e⟩⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  apply isComplement'_of_card_mul_and_disjoint
  · rw [Nat.card_zpowers,Nat.card_zpowers,h.order,ob,card]; decide
  · rw [Subgroup.disjoint_def]
    intro z hz hb
    have hf : IsOfFinOrder b := orderOf_pos_iff.mp (by rw [ob]; decide)
    obtain ⟨j,rfl⟩ := hf.mem_powers_iff_mem_zpowers.mpr hb
    rw [← orderOf_dvd_iff_pow_eq_one, ob]
    exact (pow_mem_iff (by decide) card h.order h.out j).mp hz

/-- Shifting on the right by a power of a gives the coefficient
4 + 16 + 64 = 84 on cubing. -/
private theorem correction {s : ℤ} (h : IsPair 3 3 a b 4 s) (i : ℤ) :
    IsPair 3 3 a (b * a ^ i) 4 (84 * i + s) := by
  have e := pow_mul_zpow h.act 1 i
  rw [pow_one,pow_one] at e
  rw [e]
  have h' := shift h (i * 4)
  rw [show i * 4 * ∑ j ∈ Finset.range 3, (4 : ℤ) ^ j + s = 84 * i + s by
      norm_num [Finset.sum_range_succ]; ring] at h'
  exact h'

theorem twist (card : Nat.card G = 27) (nab : ¬ ∀ x y : G, x * y = y * x)
    (elem : ∃ x : G, orderOf x = 9) : Nonempty (G ≃* PSquaredByPRecognition.Model 3) := by
  obtain ⟨a,ha⟩ := elem
  have out : ∃ y : G, y ∉ zpowers a := by
    by_contra! h
    have he : zpowers a = ⊤ := eq_top_iff.mpr fun y _ => h y
    have := Nat.card_zpowers a
    rw [he,card_top,card,ha] at this
    contradiction
  obtain ⟨y,hy⟩ := out
  obtain ⟨b,s,h,-⟩ := normalize card nab ha hy
  have div := (admissible h).2
  change s * 3 % 9 = 0 at div
  obtain ⟨k,rfl⟩ : ∃ k, s = 3 * k := ⟨s / 3, by omega⟩
  have corrected := correction h (-k)
  refine (finish card corrected ?_).2
  rw [corrected.pow, ← zpow_zero a, zpow_eq_iff h.order]
  change (84 * -k + 3 * k) % 9 = 0
  omega

private theorem casesByCube (card : Nat.card G = 3 ^ 3) (nab : Shared.NC G) :
    Nonempty (G ≃* Heis 3) ∨ Nonempty (G ≃* PSquaredByPRecognition.Model 3) := by
  let K := (Omega.power (by decide) card nab).ker
  obtain ⟨_,hk,_,_,cases⟩ := Omega.certificate (by decide) card nab
  rcases cases with ⟨_,exp⟩ | ⟨size,_,_,a,_,ha⟩
  · left
    have idx := Omega.center_index card nab
    obtain ⟨x,y,hne⟩ := CentralQuotientPSquared.exists_noncommuting idx
    have central := ClassTwoCommutators.central (CentralQuotientPSquared.derived_le idx) x y
    have all (g : G) : g ^ 3 = 1 := by rw [← exp, Monoid.pow_exponent_eq_one]
    obtain ⟨e,_⟩ := (HeisenbergRecognition.normal_form card (z := ⁅x,y⁆) rfl hne
      (central x) (central y) (all x) (all y) (all _)).2.2.2
    exact ⟨e⟩
  · right
    have cap := (Kernel.intersection K hk ha).2
    have outside : ∃ y ∈ K, y ∉ zpowers a := by
      by_contra! h
      rw [inf_eq_left.mpr (show K ≤ zpowers a from fun y hy => h y hy)] at cap
      exact absurd (size.symm.trans cap) (by decide)
    obtain ⟨y,hy,ho⟩ := outside
    obtain ⟨b,s,h,alt⟩ := normalize card nab ha ho
    refine (finish card h ((hk b).mp ?_)).2
    rcases alt with rfl|rfl
    · exact hy
    · exact K.pow_mem hy _

def Shape (D : Type) [Group D] : Prop :=
  Nat.card (center D) = 3 ∧
  Nonempty ((D ⧸ center D) ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 3))

private theorem shape {D : Type} [Group D] (card : Nat.card D = 3 ^ 3)
    (nab : Shared.NC D) : Shape D :=
  ⟨Omega.center_card card nab, CentralQuotientPSquared.quotient_iso (Omega.center_index card nab)⟩

theorem centre (card : Nat.card G = 27) :
    Eight.Five 3 (Heis 3) (PSquaredByPRecognition.Model 3) G ∧
    Monoid.exponent (Heis 3) = 3 ∧ Monoid.exponent (PSquaredByPRecognition.Model 3) = 9 ∧
    Shape (Heis 3) ∧ Shape (PSquaredByPRecognition.Model 3) ∧
    (∀ u v : Heis 3, u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩) ∧
    ∃ x y : PSquaredByPRecognition.Model 3, orderOf x = 9 ∧ orderOf y = 3 ∧
      y * x * y⁻¹ = x ^ 4 ∧ closure {x,y} = ⊤ := by
  have h₁ := Shared.heisExp (p := 3) (by decide)
  have h₂ := Shared.modelExp 3
  have sep : ¬ Nonempty (Heis 3 ≃* PSquaredByPRecognition.Model 3) := by
    rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [h₁,h₂] at this
    contradiction
  have h := model_hyp 3
  refine ⟨Eight.five card (Heis.card_heis _) h.card (Shared.heisNC _) (Shared.modelNC _) sep
    (casesByCube card),h₁,h₂,shape (Heis.card_heis _) (Shared.heisNC _),
    shape h.card (Shared.modelNC _), Heis.mul_def, _,_,h.x_order,h.y_order,h.conj,?_⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨i,j,rfl⟩ := h.exists_form g
  exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Order27
