import Mathlib

namespace Arche.Lessons.Astra.AbelianFreeAbelian1.Rank

open Module

variable {F ι κ : Type*} [AddCommGroup F]

def multiples (F : Type*) [AddCommGroup F] (p : ℕ) : AddSubgroup F :=
  (p • AddMonoidHom.id F).range

lemma mem (p : ℕ) (x : F) : x ∈ multiples F p ↔ ∃ y, p • y = x := Iff.rfl

lemma distinct (b : Basis ι ℤ F) :
    Function.Injective (fun i => QuotientAddGroup.mk' (multiples F 2) (b i)) := by
  classical
  intro i j h
  by_contra ne
  obtain ⟨y,hy⟩ := (mem 2 _).mp (QuotientAddGroup.eq.mp h)
  have e := congrArg (fun v => b.repr v i) hy
  simp [Basis.repr_self,ne,two_smul] at e
  omega

def reduce (ι : Type*) (p : ℕ) : (ι → ℤ) →+ (ι → ZMod p) where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma onto (ι : Type*) (p : ℕ) : Function.Surjective (reduce ι p) := by
  intro v
  choose g hg using fun i => ZMod.intCast_surjective (v i)
  exact ⟨g,funext hg⟩

lemma ker (ι : Type*) (p : ℕ) : (reduce ι p).ker = multiples (ι → ℤ) p := by
  ext v
  rw [AddMonoidHom.mem_ker,mem]
  constructor
  · intro h
    have dv (i) : (p : ℤ) ∣ v i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose z hz using dv
    exact ⟨z,funext fun i => by simp [hz]⟩
  · rintro ⟨z,rfl⟩
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z i, by simp⟩

lemma quotient (b : Basis ι ℤ F) [Finite ι] (p : ℕ) :
    Nonempty ((F ⧸ multiples F p) ≃+ (ι → ZMod p)) := by
  let θ := b.equivFun.symm.toAddEquiv
  let f := (QuotientAddGroup.mk' (multiples F p)).comp θ.toAddMonoidHom
  have sur : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective _).comp θ.surjective
  have k : f.ker = (reduce ι p).ker := by
    rw [ker]
    ext v
    rw [AddMonoidHom.mem_ker,mem]
    change (↑(θ v) : F ⧸ multiples F p) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff,mem]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := θ.surjective y
      exact ⟨z,θ.injective ((map_nsmul θ _ _).trans hy)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨θ z,(map_nsmul θ _ _).symm⟩
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f sur).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq k).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto ι p)))⟩

lemma count (b : Basis ι ℤ F) [Finite ι] (p : ℕ) :
    Nat.card (F ⧸ multiples F p) = p ^ Nat.card ι := by
  obtain ⟨e⟩ := quotient b p
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_zmod]

lemma by_count (b : Basis ι ℤ F) [Finite ι] (c : Basis κ ℤ F) :
    Finite κ ∧ Nat.card κ = Nat.card ι := by
  have h := count b 2
  have : Finite (F ⧸ multiples F 2) := Nat.finite_of_card_ne_zero
    (by rw [h]; positivity)
  have hk := Finite.of_injective _ (distinct c)
  exact ⟨hk,Nat.pow_right_injective (by decide : 2 ≤ 2) ((count c 2).symm.trans h)⟩

lemma denominators [Fintype κ] (q : κ → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : κ → ℤ, ∀ j, (c j : ℚ) = N * q j := by
  let N := ∏ j, (q j).den
  have pos : 0 < N := Finset.prod_pos fun j _ => (q j).den_pos
  have dv (j) : (q j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose d hd using dv
  refine ⟨N,pos,fun j => (d j : ℤ) * (q j).num,fun j => ?_⟩
  have e : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_ne_zero
  rw [hd j,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  calc
    _ = ((q j).den : ℚ) * d j * ((q j).num / (q j).den) := by field_simp
    _ = _ := by rw [Rat.num_div_den]

lemma relation [Fintype ι] [Fintype κ] (w : κ → ι → ℤ)
    (big : Fintype.card ι < Fintype.card κ) :
    ∃ c : κ → ℤ, ∑ j, c j • w j = 0 ∧ ∃ j, c j ≠ 0 := by
  let v : κ → ι → ℚ := fun j i => w j i
  have dep : ¬ LinearIndependent ℚ v := by
    intro li
    have h := li.fintype_card_le_finrank
    rw [finrank_pi] at h
    exact big.not_ge h
  obtain ⟨q,hq,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨N,hN,c,hc⟩ := denominators q
  have hn : (N : ℚ) ≠ 0 := by positivity
  refine ⟨c,?_,j,fun eq => mul_ne_zero hn hj ((hc j).symm.trans (by rw [eq];simp))⟩
  funext i
  have eq := congrFun (show ∑ j, (c j : ℚ) • v j = 0 by
    simp_rw [hc,mul_smul]
    rw [← Finset.smul_sum,hq,smul_zero]) i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,v] at eq
  simp only [Finset.sum_apply,Pi.zero_apply,zsmul_eq_mul]
  exact_mod_cast eq

lemma bound (b : Basis ι ℤ F) [Finite ι] {w : κ → F} (hw : LinearIndependent ℤ w) :
    Finite κ ∧ Nat.card κ ≤ Nat.card ι := by
  let := Fintype.ofFinite ι
  have li := hw.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  have small {J : Type} [Fintype J] (f : J ↪ κ) : Fintype.card J ≤ Fintype.card ι := by
    by_contra! h
    exact Fintype.not_linearIndependent_iff.mpr (relation _ h) (li.comp f f.injective)
  have fin : Finite κ := by
    by_contra h
    have : Infinite κ := ⟨h⟩
    have a := small ((Fin.valEmbedding (n := Fintype.card ι + 1)).trans (Infinite.natEmbedding κ))
    rw [Fintype.card_fin] at a
    omega
  let := Fintype.ofFinite κ
  refine ⟨fin,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  by_contra! h
  exact Fintype.not_linearIndependent_iff.mpr (relation _ h) li

lemma by_dependence (b : Basis ι ℤ F) [Finite ι] (c : Basis κ ℤ F) :
    Finite κ ∧ Nat.card κ = Nat.card ι := by
  obtain ⟨fin,le⟩ := bound b c.linearIndependent
  exact ⟨fin,le_antisymm le (bound c b.linearIndependent).2⟩

lemma prime_dimension (b : Basis ι ℤ F) [Finite ι] (p : ℕ) [Fact p.Prime] :
    letI : Module (ZMod p) (F ⧸ multiples F p) :=
      QuotientAddGroup.zmodModule fun x => (mem p _).mpr ⟨x,rfl⟩
    finrank (ZMod p) (F ⧸ multiples F p) = Nat.card ι := by
  let mod : Module (ZMod p) (F ⧸ multiples F p) :=
    QuotientAddGroup.zmodModule fun x => (mem p _).mpr ⟨x,rfl⟩
  let := Fintype.ofFinite ι
  obtain ⟨e⟩ := quotient b p
  let l := LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap p) e.bijective
  rw [l.finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

def asAdditive (F : Type*) [AddCommGroup F] :
    (F →ₗ[ℤ] ZMod 2) ≃ (F →+ ZMod 2) where
  toFun l := l.toAddMonoidHom
  invFun h := h.toIntLinearMap
  left_inv _ := rfl
  right_inv _ := rfl

lemma homs (b : Basis ι ℤ F) :
    Nonempty ((ι → ZMod 2) ≃ (F →+ ZMod 2)) ∧
    (Finite ι → Nat.card (F →+ ZMod 2) = 2 ^ Nat.card ι) ∧
    (Infinite ι → Infinite (F →+ ZMod 2)) ∧
    (∀ f : F →+ ZMod 2, ∃ g : (F ⧸ multiples F 2) →+ ZMod 2,
      ∀ x, g (QuotientAddGroup.mk' (multiples F 2) x) = f x) := by
  classical
  let e := (b.constr (M' := ZMod 2) ℤ).toEquiv.trans (asAdditive F)
  refine ⟨⟨e⟩,fun fin => ?_,fun inf => ?_,fun f => ?_⟩
  · rw [← Nat.card_congr e,Nat.card_fun,Nat.card_zmod]
  · apply Infinite.of_injective (fun i : ι => e (Pi.single i 1))
    intro i j h
    by_contra ne
    have k := congrFun (e.injective h) i
    simp [ne] at k
  · have h : multiples F 2 ≤ f.ker := by
      intro x hx
      obtain ⟨y,rfl⟩ := (mem _ _).mp hx
      rw [AddMonoidHom.mem_ker,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact ⟨QuotientAddGroup.lift _ f h,fun x => rfl⟩

theorem count_mod_two (b : Basis ι ℤ F) [Finite ι] (c : Basis κ ℤ F) :
    (Finite κ ∧ Nat.card κ = Nat.card ι) ∧
    ∀ n m : ℕ, ((Fin n → ℤ) ≃+ (Fin m → ℤ)) → n = m := by
  refine ⟨by_count b c,fun n m e => ?_⟩
  have h := (by_count (Pi.basisFun ℤ (Fin m))
    ((Pi.basisFun ℤ (Fin n)).map e.toIntLinearEquiv)).2
  simpa using h

theorem dependence_over_q (b : Basis ι ℤ F) [Finite ι] (c : Basis κ ℤ F) :
    (Finite κ ∧ Nat.card κ = Nat.card ι) ∧
    ∀ n m : ℕ, ((Fin n → ℤ) ≃+ (Fin m → ℤ)) → n = m := by
  refine ⟨by_dependence b c,fun n m e => ?_⟩
  have h := (by_dependence (Pi.basisFun ℤ (Fin m))
    ((Pi.basisFun ℤ (Fin n)).map e.toIntLinearEquiv)).2
  simpa using h

end Arche.Lessons.Astra.AbelianFreeAbelian1.Rank
