import Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared

namespace Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Maps
open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Arche.Lessons.GroupProofs.FreePresentations1.Shared
open Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
open Function
noncomputable section
set_option maxHeartbeats 800000

open Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared

private theorem substitutions : ∃ e : G₂ ≃* G₁, Substitution e := by
  apply identify
  · refine ⟨by rw [← pow_mul]; exact ab.1, ?_, ?_⟩
    · rw [show 4 = 2*2 by decide,pow_mul,ab.2.1,← pow_mul]; exact ab.1
    · rw [← conj_pow,ab.2.2,inv5 ab.1,← pow_mul,← pow_mul,reduce ab.1 10]
  · have h := ((commuteSq xy).symm.pow_left 2).mul_pow
    refine ⟨?_,?_,?_⟩
    · rw [h,← pow_mul,← pow_mul,reduce xy.1 12,reduce xy.2.1 12]
      norm_num
    · rw [h,← pow_mul,← pow_mul,reduce xy.1 6,reduce xy.2.1 6]
      norm_num
    · have he : (x^2*y^2)^6 = 1 := by
        rw [h,← pow_mul,← pow_mul,reduce xy.1 12,reduce xy.2.1 12]
        norm_num
      rw [inv5 he,h,← pow_mul,← pow_mul,reduce xy.1 10,reduce xy.2.1 10]
      calc
        _ = (y*x*y⁻¹)^2 * y^2 := by rw [conj_pow]; group
        _ = _ := by rw [xy.2.2,← pow_mul,reduce xy.1 4]

open Equiv
abbrev S := Perm (Fin 3)
abbrev C := Multiplicative (ZMod 4)
def parity : C →* ℤˣ where
  toFun k := (-1)^k.toAdd.val
  map_one' := by decide
  map_mul' := by decide +kernel

def signPair : S × C →* ℤˣ :=
  (Perm.sign.comp (MonoidHom.fst S C)) * (parity.comp (MonoidHom.snd S C))

abbrev X : S × C := (swap 0 1 * swap 1 2,1)
abbrev Y : S × C := (swap 0 1, Multiplicative.ofAdd 1)

lemma model :
    Nat.card signPair.ker = 12 ∧
    ∃ f : G₂ →* signPair.ker, (f x).val = X ∧ (f y).val = Y ∧ Injective (f ∘ normal) := by
  have hX : X ∈ signPair.ker := by decide +kernel
  have hY : Y ∈ signPair.ker := by decide +kernel
  let u : signPair.ker := ⟨X,hX⟩
  let v : signPair.ker := ⟨Y,hY⟩
  have h : second u v := by
    refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
    · exact (by decide +kernel : X^3 = 1)
    · exact (by decide +kernel : Y^4 = 1)
    · exact (by decide +kernel : Y*X*Y⁻¹ = X^2)
  obtain ⟨f,hx,hy⟩ := lift₂ h
  refine ⟨?_,f,congrArg Subtype.val hx,congrArg Subtype.val hy,?_⟩
  · have onto : Surjective signPair := by
      intro u
      rcases Int.units_eq_one_or u with rfl|rfl
      · exact ⟨1,map_one _⟩
      · exact ⟨(swap 0 1,1),by decide +kernel⟩
    have size := signPair.ker.card_mul_index
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,Subgroup.card_top,
      Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_prod,
      Nat.card_perm,Nat.card_fin,show Nat.card C = 4 from Nat.card_zmod 4] at size
    change Nat.card signPair.ker * 2 = 24 at size
    omega
  · intro p q e
    simp only [comp_apply,normal,map_mul,map_pow,hx,hy] at e
    have hj : ∀ i j : Fin 4, Y.2^i.val = Y.2^j.val → i = j := by decide +kernel
    have hi : ∀ i j : Fin 3, X.1^i.val = X.1^j.val → i = j := by decide +kernel
    have e' : X^p.1.val * Y^p.2.val = X^q.1.val * Y^q.2.val := congrArg Subtype.val e
    have j := hj p.2 q.2 (by simpa [X] using congrArg Prod.snd e')
    rw [j] at e'
    exact Prod.ext (hi _ _ (congrArg Prod.fst (mul_right_cancel e'))) j

/-- Pushing b past aᵏ and replacing each b² by a³. -/
abbrev J := Fin 6 × Fin 2
def law (p q : J) : J :=
  (⟨(p.1.val + 5 ^ p.2.val * q.1.val + 3*((p.2.val + q.2.val)/2))%6, Nat.mod_lt _ (by decide)⟩,
   ⟨(p.2.val + q.2.val)%2,Nat.mod_lt _ (by decide)⟩)

lemma product (p q : J) : form 3 p * form 3 q = form 3 (law p q) := by
  have move (j k : ℕ) : b^j * a^k = a^(5^j*k) * b^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step (r : ℕ) : b*a^r = a^(5*r)*b := by
        rw [pow_mul,← inv5 ab.1,← ab.2.2,conj_pow,inv_mul_cancel_right]
      rw [pow_succ' b,mul_assoc,ih,← mul_assoc,step,pow_succ' 5,mul_assoc 5,mul_assoc]
  have split (j : ℕ) : b^j = a^(3*(j/2)) * b^(j%2) := by
    rw [pow_mul,← ab.2.1,← pow_mul,← pow_add,Nat.div_add_mod]
  change a^p.1.val * b^p.2.val * (a^q.1.val * b^q.2.val) = a^(law p q).1.val * b^(law p q).2.val
  rw [← mul_assoc,mul_assoc (a^_),move,← mul_assoc,← pow_add,mul_assoc,← pow_add,split,
    ← mul_assoc,← pow_add,reduce ab.1 (p.1.val + _ + _)]
  rfl

theorem certificate : Claim := by
  obtain ⟨e,he⟩ := substitutions
  -- Collection in G₁ gives the upper bound, and the model gives twelve distinct words in G₂.
  have cover := form_surjective (n := 3) (by decide)
  have upper := Nat.card_le_card_of_surjective _ cover
  obtain ⟨_,f,_,_,hinj⟩ := model
  have fin₁ : Finite G₁ := Finite.of_surjective _ cover
  have fin₂ : Finite G₂ := Finite.of_injective _ e.injective
  have hn : Bijective normal := (Injective.of_comp hinj).bijective_of_nat_card_le (by
    rw [Nat.card_congr e.toEquiv]
    simpa [I,Nat.card_prod] using upper)
  have hf := cover.bijective_of_nat_card_le (by
    rw [← Nat.card_congr e.toEquiv,← Nat.card_congr (Equiv.ofBijective _ hn)]
    simp [I])
  refine conclude he hf hn ?_
  have fac : form 3 ((3,0) : J) = a^3 := by simp [form,a]
  rw [← fac]
  exact tabulate (form 3) hf law product (0,0) (3,0) (by simp [form])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

end Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Maps
