import Mathlib
import Arche.Lessons.GroupSeries.UnrefinableSeries
import Arche.Lessons.Catalogue.Sylow.SharedS08Flags

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Module

noncomputable section
abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev G (p n : ℕ) := Multiplicative (V p n)
abbrev CS (p n : ℕ) := {S : Series (G p n) // S.IsComposition}
abbrev Flag (p n : ℕ) [Fact p.Prime] := CompleteFlag (ZMod p) (V p n) n

variable {p n : ℕ} [hp : Fact p.Prime]

def spaces (p n : ℕ) [Fact p.Prime] :
    Subgroup (G p n) ≃o Submodule (ZMod p) (V p n) :=
  AddSubgroup.toSubgroup.symm.trans (AddSubgroup.toZModSubmodule p)

def dim (H : Subgroup (G p n)) := finrank (ZMod p) (spaces p n H)

lemma card (H : Subgroup (G p n)) : Nat.card H = p ^ dim H := by
  change Nat.card (spaces p n H) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  rfl

/-- For vector groups the quotient is simple precisely for a drop of one dimension. -/
lemma step {H K : Subgroup (G p n)} (le : K ≤ H) :
    FactorHas (fun Q _ => IsSimpleGroup Q) H K ↔ dim H = dim K + 1 := by
  have h : p ^ dim H = p ^ dim K * K.relIndex H := by
    rw [← card,← card,← Subgroup.relIndex_bot_left H,← Subgroup.relIndex_bot_left K]
    exact (Subgroup.relIndex_mul_relIndex _ _ _ bot_le le).symm
  constructor
  · rintro ⟨_,s⟩
    have prime : (K.relIndex H).Prime := Group.is_simple_iff_prime_card.mp s
    have dvd : K.relIndex H ∣ p ^ dim H := h.symm ▸ dvd_mul_left _ _
    have eq := (Nat.prime_dvd_prime_iff_eq prime hp.out).mp (prime.dvd_of_dvd_pow dvd)
    exact Nat.pow_right_injective hp.out.one_lt (by dsimp only; rw [pow_succ,h,eq])
  · intro drop
    rw [drop,pow_succ] at h
    have eq := (mul_left_cancel₀ (pow_ne_zero (dim K) hp.out.ne_zero) h).symm
    refine ⟨inferInstance,Group.is_simple_iff_prime_card.mpr ?_⟩
    change (K.relIndex H).Prime
    exact eq.symm ▸ hp.out

lemma rank (T : CS p n) (i : ℕ) (hi : i ≤ T.val.length) :
    dim (tm T.val i) + i = n := by
  induction i with
  | zero => rw [tm_zero,dim,map_top,finrank_top, Nat.add_zero]; exact finrank_fin_fun (ZMod p)
  | succ i ih =>
    have e := (step (tm_antitone T.val i.le_succ)).mp (factorsHave_iff.mp T.property i hi)
    have := ih (by omega)
    rw [Nat.succ_eq_add_one] at e
    omega

lemma length (T : CS p n) : T.val.length = n := by
  have h := rank T T.val.length le_rfl
  rw [tm_length,dim,map_bot,finrank_bot,zero_add] at h
  exact h

def toFlag (T : CS p n) : Flag p n where
  space j := spaces p n (tm T.val (n-j.val))
  mono := fun i j h => (spaces p n).monotone (tm_antitone T.val (Nat.sub_le_sub_left h _))
  finrank_space j := by
    have h := rank T (n-j.val) (by rw [length]; omega)
    change dim (tm T.val (n-j.val)) = j.val
    omega

lemma injective : Function.Injective (toFlag (p := p) (n := n)) := by
  intro T U h
  apply Subtype.ext
  apply series_ext ((length T).trans (length U).symm)
  intro i hi
  rw [length T] at hi
  have e := congrArg (fun W : Flag p n => W.space ⟨n-i,by omega⟩) h
  change spaces p n (tm T.val (n-(n-i))) = spaces p n (tm U.val (n-(n-i))) at e
  rw [Nat.sub_sub_self hi] at e
  exact (spaces p n).injective e

lemma surjective : Function.Surjective (toFlag (p := p) (n := n)) := by
  intro W
  let f (i : ℕ) := (spaces p n).symm (W.space ⟨n-i,by omega⟩)
  have d (i : ℕ) : dim (f i) = n-i := by
    unfold dim f
    rw [OrderIso.apply_symm_apply,W.finrank_space]
  have top : f 0 = ⊤ := by
    apply (spaces p n).injective
    rw [map_top]
    apply Submodule.eq_top_of_finrank_eq
    exact (d 0).trans (finrank_fin_fun (ZMod p)).symm
  have bot : f n = ⊥ := by
    apply (spaces p n).injective
    rw [map_bot]
    exact Submodule.finrank_eq_zero.mp ((d n).trans (Nat.sub_self _))
  have le (i : ℕ) (_hi : i < n) : f (i+1) ≤ f i :=
    (spaces p n).symm.monotone (W.mono (Fin.mk_le_mk.mpr (by omega)))
  let T := mkSeries n f top bot le
  have c : T.IsComposition := by
    apply factorsHave_iff.mpr
    intro i hi
    change i < n at hi
    rw [tm_mkSeries hi.le,tm_mkSeries hi]
    exact (step (le i hi)).mpr (by rw [d,d]; omega)
  refine ⟨⟨T,c⟩,CompleteFlag.ext (funext fun i => ?_)⟩
  change spaces p n (tm T (n-i.val)) = W.space i
  rw [tm_mkSeries (by omega)]
  unfold f
  rw [OrderIso.apply_symm_apply]
  exact congrArg W.space (Fin.ext (by simp [Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]))

theorem bridge (p n : ℕ) [Fact p.Prime] :
    Nat.card {S : Series (Multiplicative (Fin n → ZMod p)) // S.IsComposition} =
      Nat.card (CompleteFlag (ZMod p) (Fin n → ZMod p) n) :=
  Nat.card_congr (Equiv.ofBijective toFlag ⟨injective,surjective⟩)

end
end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge
