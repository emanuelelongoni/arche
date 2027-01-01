import Mathlib
namespace Arche.Lessons.Astra.TreatisesHalvesZero.Byte
open Polynomial
variable {K : Type*} [Field K] [CharP K 2]
private lemma period (a : K) (h : a^8+a^4+a^3+a^2+1=0) :
    a^255 = 1 ∧ a^85 ≠ 1 ∧ a^51 ≠ 1 ∧ a^15 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

noncomputable def code : (ZMod 2)[X] := X^8 + X^4 + X^3 + X^2 + 1

set_option maxRecDepth 2000 in
private lemma full {q : (ZMod 2)[X]} [Fact (Irreducible q)] (hd : q ∣ code) :
    IsPrimitiveRoot (AdjoinRoot.root q) 255 := by
  let : CharP (AdjoinRoot q) 2 := charP_of_injective_ringHom (AdjoinRoot.of q).injective 2
  have h := AdjoinRoot.mk_eq_zero.mpr hd
  simp only [code, map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := period _ h
  let a := AdjoinRoot.root q
  have hdvd : orderOf a ∣ 255 := orderOf_dvd_of_pow_eq_one h₁
  have possible : ∀ n : Fin 256, n.val ∣ 255 →
      n.val = 255 ∨ n.val ∣ 85 ∨ n.val ∣ 51 ∨ n.val ∣ 15 := by decide
  have e := possible ⟨orderOf a, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd
  rw [IsPrimitiveRoot.iff_orderOf]
  have one {n : ℕ} (d : orderOf a ∣ n) : a^n = 1 := by
    obtain ⟨k,rfl⟩ := d
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  rcases e with e | e | e | e
  · exact e
  · exact (h₂ (one e)).elim
  · exact (h₃ (one e)).elim
  · exact (h₄ (one e)).elim

private lemma noSmall (p : (ZMod 2)[X]) (hp : p.Monic) (h₀ : 0 < p.natDegree)
    (h₄ : p.natDegree ≤ 4) (h : p ∣ code) : False := by
  obtain ⟨q,hq,d⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => h₀.ne' (natDegree_eq_zero_of_isUnit hu)) hp.ne_zero
  let : Fact (Irreducible q) := ⟨hq⟩
  let b := (AdjoinRoot.powerBasis hq.ne_zero).basis
  let : Fintype (AdjoinRoot q) := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  have hc : Fintype.card (AdjoinRoot q) ≤ 16 := by
    rw [Module.card_fintype b, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((natDegree_le_of_dvd d hp.ne_zero).trans h₄))
  have hr := full (d.trans h)
  have he := FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero (by decide))
  have hl := Fintype.one_lt_card (α := AdjoinRoot q)
  have hn := hr.pow_inj (by omega) (by decide : 0 < 255) (he.trans (pow_zero _).symm)
  omega

theorem zero_byte : Irreducible code ∧
    ∀ i j : ℕ, i < 255 → j < 255 →
      AdjoinRoot.root code ^ i = AdjoinRoot.root code ^ j → i = j := by
  have hd : code.natDegree = 8 := by unfold code; compute_degree!
  have hm : code.Monic := by unfold code; monicity!
  have hi : Irreducible code := by
    rw [hm.irreducible_iff_lt_natDegree_lt (by intro h; simp [h] at hd), hd]
    intro p hp h
    rw [Finset.mem_Ioc] at h
    exact noSmall p hp h.1 h.2
  let : Fact (Irreducible code) := ⟨hi⟩
  exact ⟨hi, fun _ _ hi hj => (full (dvd_refl code)).pow_inj hi hj⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Byte
