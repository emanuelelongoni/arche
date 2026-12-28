import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsMeasure1.Circle
noncomputable section

open Finset Filter Topology
open scoped BigOperators
abbrev C := AddCircle (1 : ℝ)

lemma growth (k : ℕ) : ∀ᶠ n : ℕ in atTop, (n+1)^k < 2^n := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
  change ((↑(n+1 : ℕ) : ℝ)^k / 2^(n+1)) < 1/2 at hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),pow_succ] at hn
  exact_mod_cast (show (↑(n+1 : ℕ) : ℝ)^k < 2^n by linarith)

variable {ι : Type*} [Fintype ι]

lemma spread (r : ι → C) (f : Bool × C → C) (inj : Function.Injective f)
    (step : ∀ p : Bool × C, ∃ i, f p = p.2 + r i) (n : ℕ) :
    ∃ S : Finset C, S.card = 2^n ∧
      ∀ x ∈ S, ∃ c : ι → Fin (n+1), x = ∑ i, (c i).val • r i := by
  classical
  induction n with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro x hx
    exact ⟨fun _ => 0, by simp_all⟩
  | succ n ih =>
    obtain ⟨S,card,reach⟩ := ih
    refine ⟨(univ ×ˢ S).image f,?_,?_⟩
    · rw [card_image_of_injective _ inj,card_product,card]
      simp [pow_succ,mul_comm]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc⟩ := reach p.2 (mem_product.mp hp).2
    obtain ⟨j,hj⟩ := step p
    refine ⟨fun i => ⟨(c i).val + if i = j then 1 else 0,by split <;> omega⟩,?_⟩
    rw [hj,hc]
    simp [add_smul,sum_add_distrib,ite_smul]

/-- The colour chooses the target circle for each part. Even overlapping
copies on either target are allowed. -/
theorem certificate (A : ι → Set C) (separate : Pairwise (fun i j => Disjoint (A i) (A j)))
    (r : ι → C) (colour : ι → Bool) :
    ¬ (∀ b : Bool, ∀ x : C, ∃ i, colour i = b ∧ x - r i ∈ A i) := by
  classical
  intro h
  choose i hi hm using (fun p : Bool × C => h p.1 p.2)
  let f (p : Bool × C) := p.2 - r (i p)
  have inj : Function.Injective f := by
    intro p q eq
    have same : i p = i q := by
      by_contra ne
      exact Set.disjoint_left.mp (separate ne) (hm p) (eq.symm ▸ (show f q ∈ A (i q) from hm q) :
        f p ∈ A (i q))
    apply Prod.ext
    · rw [← hi p,← hi q,same]
    · unfold f at eq
      rw [same] at eq
      exact sub_left_inj.mp eq
  obtain ⟨n,hn⟩ := (growth (Fintype.card ι)).exists
  obtain ⟨S,card,reach⟩ := spread (fun j => -r j) f inj
    (fun p => ⟨i p,sub_eq_add_neg _ _⟩) n
  let value (c : ι → Fin (n+1)) := ∑ j, (c j).val • -r j
  have sub : S ⊆ univ.image value := by
    intro x hx
    obtain ⟨c,e⟩ := reach x hx
    exact mem_image.mpr ⟨c,mem_univ _,e.symm⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card,card_univ,Fintype.card_fun,Fintype.card_fin] at le
  exact hn.not_ge le

end
end Arche.Lessons.Astra.ClaimsMeasure1.Circle
