import Arche.Lessons.Next.N1Near.Sequences

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Sequences
open Arche.Lessons.Next.N1Near.Sequences

/-- Coordinate n is the (n+1)-st place in the question. -/
def allowed (P : ℕ → Prop) : Ideal Seq where
  carrier := {x | ∀ n : ℕ, ¬ P (n+1) → x n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy n hn := by simp [hx n hn,hy n hn]
  smul_mem' r x hx n hn := by simp [hx n hn]

open Classical in
noncomputable def mask (P : ℕ → Prop) : Seq := fun n => if P (n+1) then 1 else 0

lemma generate (P : ℕ → Prop) :
    allowed P = Ideal.span {mask P} ∧ (allowed P).FG := by
  classical
  have E : allowed P = Ideal.span {mask P} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro x hx
      rw [Ideal.mem_span_singleton]
      refine ⟨x,?_⟩
      funext n
      by_cases h : P (n+1)
      · simp [mask,h]
      · simp [mask,h,hx n h]
    · rintro _ (rfl : _ = mask P)
      intro n hn
      simp [mask,hn]
  exact ⟨E,⟨{mask P},by rw [E,Finset.coe_singleton]⟩⟩

lemma even_not_fg : ¬ (finiteOnes ⊓ allowed Even : Ideal Seq).FG := by
  rintro ⟨F, hF⟩
  have inS (x : Seq) (hx : x ∈ F) : x ∈ finiteOnes :=
    (show x ∈ finiteOnes ⊓ allowed Even from hF ▸ Submodule.subset_span hx).1
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ F, x ∈ zeroFrom n := by
    choose! k hk using fun x hx => ends (inS x hx)
    exact ⟨F.sup k, fun x hx m hm => hk x hx m ((Finset.le_sup hx).trans hm)⟩
  have all : finiteOnes ⊓ allowed Even ≤ zeroFrom n := hF ▸ Submodule.span_le.mpr hn
  have mem : (Pi.single (2*n+1) 1 : Seq) ∈ allowed Even := by
    intro m hm
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hm ⟨n+1,by omega⟩
  have H := all ⟨single_mem _,mem⟩ (2*n+1) (by omega)
  rw [Pi.single_eq_same] at H
  exact one_ne_zero H

theorem ideals_of_sequences :
    (∀ P : ℕ → Prop, allowed P = Ideal.span {mask P}) ∧
    (allowed (· ≤ 10)).FG ∧ ¬ finiteOnes.FG ∧ (allowed Even).FG ∧
    (⊤ : Ideal Seq).FG ∧ (⊤ : Ideal Seq) = Ideal.span {(1 : Seq)} ∧
    ¬ (finiteOnes ⊓ allowed Even : Ideal Seq).FG ∧
    (∀ x : Seq, x ∈ finiteOnes ↔ {n | x n = 1}.Finite) ∧
    (∀ x : Seq, x ∈ finiteOnes ⊓ allowed Even ↔
      {n : ℕ | Even (n+1) ∧ x n = 1}.Finite ∧ ∀ n : ℕ, Odd (n+1) → x n = 0) := by
  refine ⟨fun P => (generate P).1,(generate _).2,not_fg,(generate _).2,
    ⟨{1},by simp⟩,Ideal.span_singleton_one.symm,even_not_fg,fun _ => mem_finiteOnes,?_⟩
  intro x
  constructor
  · rintro ⟨fin,even⟩
    exact ⟨(mem_finiteOnes.mp fin).subset (fun _ h => h.2),
      fun n hn => even n (Nat.not_even_iff_odd.mpr hn)⟩
  · rintro ⟨fin,h⟩
    refine ⟨mem_finiteOnes.mpr (fin.subset ?_),fun n hn => h n (Nat.not_even_iff_odd.mp hn)⟩
    intro n hn
    refine ⟨?_,hn⟩
    by_contra he
    exact zero_ne_one ((h n (Nat.not_even_iff_odd.mp he)).symm.trans hn)

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Sequences
