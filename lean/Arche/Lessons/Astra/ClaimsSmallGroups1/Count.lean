import Arche.Lessons.Astra.ClaimsSmallGroups1.Iso
import Arche.Lessons.Astra.ClaimsSmallGroups1.Growth

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Count
noncomputable section

open Rules
abbrev F := ZMod 2

def choices (d s : ℕ) := ∏ i : Fin s, (2^d - 2^i.val : ℕ)

theorem maps (I : Type) [Fintype I] (s : ℕ) (h : s ≤ Fintype.card I) :
    Nat.card {f : (I → F) →ₗ[F] (Fin s → F) // Function.Surjective f} =
    choices (Fintype.card I) s := by
  classical
  let e := (Matrix.toLin' : Matrix (Fin s) I F ≃ₗ[F] _).toEquiv
  have he (A : Matrix (Fin s) I F) : LinearIndependent F A.row ↔ Function.Surjective (e A) := by
    change _ ↔ Function.Surjective A.mulVec
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, Matrix.finrank_span_range_row, eq_comm]
  let E : {v : Fin s → I → F // LinearIndependent F v} ≃
      {f : (I → F) →ₗ[F] (Fin s → F) // Function.Surjective f} :=
    Equiv.subtypeEquiv e he
  rw [← Nat.card_congr E, card_linearIndependent (by simpa using h)]
  simp [choices,F,ZMod.card]

theorem autos (s : ℕ) : Nat.card ((Fin s → F) ≃ₗ[F] (Fin s → F)) = choices s s := by
  let E : ((Fin s → F) ≃ₗ[F] (Fin s → F)) ≃
      {f : (Fin s → F) →ₗ[F] (Fin s → F) // Function.Surjective f} := {
    toFun f := ⟨f.toLinearMap,f.surjective⟩
    invFun f := LinearEquiv.ofBijective f.1 (Finite.surjective_iff_bijective.mp f.2)
    left_inv _ := by ext; rfl
    right_inv _ := rfl }
  rw [Nat.card_congr E,maps _ _ (by simp),Fintype.card_fin]

theorem idx (r : ℕ) : Fintype.card (Idx r) = r + r.choose 2 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_subtype,← Finset.univ_product_univ,
    Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]


lemma step (d s : ℕ) : choices d (s+1) = choices d s * (2^d - 2^s) := by
  unfold choices
  simp only [Fin.prod_univ_eq_prod_range (fun i => (2^d - 2^i : ℕ)), Finset.prod_range_succ]

lemma upper (d s : ℕ) : choices d s ≤ (2^d)^s := by
  unfold choices
  simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin s => 2^d - 2^i.val)
    (g := fun _ => (2:ℕ)^d) (fun _ _ => Nat.sub_le ..)

lemma loss (d s : ℕ) :
    (2^d)^s * 2^d + (2^d)^s ≤ choices d s * 2^d + (2^d)^s * 2^s := by
  induction s with
  | zero => simp [choices]
  | succ s ih =>
    rw [step,pow_succ (2^d),pow_succ 2 s]
    have h := Nat.mul_le_mul_right (2^d) ih
    have j := Nat.mul_le_mul_right (2^s * 2^d) (upper d s)
    have k := Nat.mul_le_mul_right (choices d s * 2^d)
      (show 2^d ≤ 2^d - 2^s + 2^s by omega)
    linarith only [h,j,k]

lemma half (d s : ℕ) (h : s+1 ≤ d) : 2^(d*s) < 2 * choices d s := by
  rw [pow_mul]
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_left ((2^d)^s) h1
  apply lt_of_mul_lt_mul_right _ (show (0:ℕ) ≤ 2^d by positivity)
  have h3 : 0 < (2^d)^s := by positivity
  linarith only [h2,h3,loss d s]

variable {r s : ℕ}

def same (r s : ℕ) : Setoid (Full r s) where
  r f g := Nonempty (G f.val ≃* G g.val)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

abbrev Kinds (r s : ℕ) := Quotient (same r s)

def kind (f : Full r s) : Kinds r s := Quotient.mk _ f

theorem distinct (i j : Kinds r s) (h : i ≠ j) :
    ¬ Nonempty (G i.out.val ≃* G j.out.val) := by
  intro hi
  exact h (i.out_eq.symm.trans ((Quotient.sound hi).trans j.out_eq))

local instance ruleFinite (a b : ℕ) : Finite (Rule a b) :=
  Finite.of_injective (fun f : Rule a b => (⇑f)) (by intro x y he; exact LinearMap.ext (congrFun he))

local instance autoFinite (a : ℕ) : Finite (V a ≃ₗ[F] V a) :=
  Finite.of_injective (fun f : V a ≃ₗ[F] V a => (⇑f)) (by intro x y he; exact LinearEquiv.ext (congrFun he))

theorem copies (f : Full r s) :
    Nat.card {g : Full r s // Nonempty (G g.val ≃* G f.val)} ≤
      choices r r * choices s s := by
  obtain ⟨e⟩ := Iso.embedding f
  rw [← autos, ← autos, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective e e.injective

theorem count (r s : ℕ) (h : s ≤ r + r.choose 2) :
    choices (r + r.choose 2) s ≤ Nat.card (Kinds r s) * (choices r r * choices s s) := by
  classical
  let _ := Fintype.ofFinite (Kinds r s)
  have hc : Nat.card (Full r s) = choices (r + r.choose 2) s := by
    rw [←idx]
    exact maps (Idx r) s (by rwa [idx])
  rw [←hc, ←Nat.card_congr (Equiv.sigmaFiberEquiv (@kind r s)),Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Kinds r s, choices r r * choices s s := by
      apply Finset.sum_le_sum
      intro i _
      refine le_trans ?_ (copies i.out)
      apply Nat.card_le_card_of_injective
        (fun g : {f : Full r s // kind f = i} => (⟨g.val, Quotient.exact (g.property.trans i.out_eq.symm)⟩ :
          {g : Full r s // Nonempty (G g.val ≃* G i.out.val)}))
      exact fun _ _ he => Subtype.ext (congrArg (fun z : {g : Full r s // Nonempty (G g.val ≃* G i.out.val)} => z.val) he)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem thousand :
    Nat.card (Full 6 4) = (2^21-1)*(2^21-2)*(2^21-4)*(2^21-8) ∧
    (∀ f : Full 6 4, Nat.card {g : Full 6 4 // Nonempty (G g.val ≃* G f.val)} ≤
      (63*62*60*56*48*32)*(15*14*12*8)) ∧
    47595212000 < Nat.card (Kinds 6 4) ∧
    (∀ i : Kinds 6 4, Nat.card (G i.out.val) = 1024) ∧
    (∀ i j : Kinds 6 4, i ≠ j → ¬ Nonempty (G i.out.val ≃* G j.out.val)) := by
  refine ⟨?_,fun f => (copies f).trans ?_,?_,fun i => card _,distinct⟩
  · have h := maps (Idx 6) 4 (by rw [idx]; decide)
    rw [idx] at h
    exact h.trans (by norm_num [choices,Fin.prod_univ_succ,Nat.choose_two_right])
  · norm_num [choices,Fin.prod_univ_succ]
  · have h := count 6 4 (by decide)
    norm_num [choices,Fin.prod_univ_succ,Nat.choose_two_right] at h
    omega

theorem scale (m : ℕ) :
    2^((2*m^2+m)*m) < 2 * Nat.card (Kinds (2*m) m) * 2^((2*m)*(2*m)+m*m) := by
  have eq : 2*m + (2*m).choose 2 = 2*m^2+m := by
    rw [Nat.choose_two_right]
    cases m with
    | zero => decide
    | succ n =>
      rw [show 2*(n+1)-1 = 2*n+1 by omega, mul_assoc 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      ring
  have h := count (2*m) m (by omega)
  rw [eq] at h
  have a : 2^((2*m^2+m)*m) < 2 * choices (2*m^2+m) m := by
    by_cases hm : m = 0
    · simp [hm,choices]
    apply half
    have : 0 < m^2 := pow_pos (Nat.pos_of_ne_zero hm) _
    omega
  refine a.trans_le ((Nat.mul_le_mul_left 2 h).trans ?_)
  rw [mul_assoc, pow_add, pow_mul 2 (2*m), pow_mul 2 m]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (upper ..) (upper ..)))

theorem growth (m : ℕ) :
    ((2:ℝ)^((2:ℝ)/27*(3*(m:ℝ))^3 - 4/9*(3*(m:ℝ))^2 - 1) <
      Nat.card (Kinds (2*m) m)) ∧
    (∀ i : Kinds (2*m) m, Nat.card (G i.out.val) = 2^(3*m)) ∧
    (∀ i j : Kinds (2*m) m, i ≠ j → ¬ Nonempty (G i.out.val ≃* G j.out.val)) ∧
    2^1599 < Nat.card (Kinds 20 10) := by
  exact ⟨Growth.convert_bound m _ (scale m),fun i => by rw [card,show 2*m+m=3*m by omega],
    distinct,Growth.thirty _ (scale 10)⟩

end
end Arche.Lessons.Astra.ClaimsSmallGroups1.Count
