import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared


variable {ω T : ℂ}

/-- The subgroup fixing the quadratic generator and the chosen cubic
root. Below we identify it with the subgroup fixing all three e's. -/
def Fixed (ω T x : ℂ) : Prop := ∀ σ : Sym, σ ω = ω → σ T = T → σ x = x

lemma Fixed.mul {x y : ℂ} (hx : Fixed ω T x) (hy : Fixed ω T y) : Fixed ω T (x*y) :=
  fun σ h k => by rw [map_mul, hx σ h k, hy σ h k]

lemma Fixed.div {x y : ℂ} (hx : Fixed ω T x) (hy : Fixed ω T y) : Fixed ω T (x/y) :=
  fun σ h k => by rw [map_div₀, hx σ h k, hy σ h k]

lemma Fixed.neg {x : ℂ} (hx : Fixed ω T x) : Fixed ω T (-x) :=
  fun σ h k => by rw [map_neg, hx σ h k]

lemma Fixed.pow {x : ℂ} (hx : Fixed ω T x) (n : ℕ) : Fixed ω T (x^n) :=
  fun σ h k => by rw [map_pow, hx σ h k]

lemma one_sign {x : ℂ} (hx : Fixed ω T (x^2)) (σ : Sym) (h : σ ω = ω) (k : σ T = T) :
    σ x = x ∨ σ x = -x := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hx σ h k])

/-- The two possible coordinates in M(i) can be separated by signs.
If some symmetry negates γ it must negate i. Compose with that one
to see that *all* symmetries fixing M also fix iγ. -/
theorem remove_i {i γ : ℂ} (hi : i^2 = -1) (hg : Fixed ω T (γ^2))
    (h : ∀ σ : Sym, σ ω = ω → σ T = T → σ i = i → σ γ = γ) :
    Fixed ω T γ ∨ Fixed ω T (i*γ) := by
  by_cases hf : Fixed ω T γ
  · exact Or.inl hf
  unfold Fixed at hf
  push Not at hf
  obtain ⟨τ,hτ,kτ,nτ⟩ := hf
  have si : Fixed ω T (i^2) := by rw [hi]; intro σ _ _; simp
  have ti := (one_sign si τ hτ kτ).resolve_left (fun hti => nτ (h τ hτ kτ hti))
  have tg := (one_sign hg τ hτ kτ).resolve_left nτ
  right
  intro σ hσ kσ
  rw [map_mul]
  rcases one_sign si σ hσ kσ with isg|isg
  · rw [h σ hσ kσ isg,isg]
  · have hh := h (σ.trans τ) (by change τ (σ ω) = _; rw [hσ,hτ])
      (by change τ (σ T) = _; rw [kσ,kτ])
      (by change τ (σ i) = _; rw [isg,map_neg,ti,neg_neg])
    have sg : σ γ = -γ := τ.injective (by rw [map_neg,tg,neg_neg]; exact hh)
    rw [isg,sg,neg_mul_neg]

/-- Steps 5–7. All sign information is used at the level of field
automorphisms. Thus the fixed-field argument works whether i is in M
or generates a quadratic extension of M. -/
theorem extract {a b c s B C d₁ d₂ d₃ : ℂ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (ht : T = 16*d₁^2/(d₂*d₃))
    (ha : a^2 = d₁) (hb : b^2 = d₂) (hc : c^2 = d₃) (hs : s^2 = -d₁)
    (hB : B^4 = -d₁*d₃) (hC : C^4 = -d₁*d₂)
    (common : ∀ σ : Sym, σ ω = ω → σ T = T →
      (σ a = a ∧ σ b = b ∧ σ c = c) ∨ (σ a = -a ∧ σ b = -b ∧ σ c = -c))
    (both : ∀ σ : Sym, σ ω = ω → σ T = T → σ (s/a) = s/a → σ (B*C) = B*C) :
    ∃ w : ℂ, w^4 = T ∧ Fixed ω T w := by
  have na : a ≠ 0 := by intro h; simp [h,hd₁.symm] at ha
  have mb : Fixed ω T (b/a) := by
    intro σ f g
    rw [map_div₀]
    rcases common σ f g with ⟨e,d,_⟩|⟨e,d,_⟩ <;> rw [e,d]
    simp
  have nc : Fixed ω T (c/a) := by
    intro σ f g
    rw [map_div₀]
    rcases common σ f g with ⟨e,_,d⟩|⟨e,_,d⟩ <;> rw [e,d]
    simp
  have fd : Fixed ω T d₁ := by
    intro σ f g
    rw [← ha,map_pow]
    rcases common σ f g with ⟨e,_,_⟩|⟨e,_,_⟩ <;> rw [e]
    simp
  let i := s/a
  let γ := B*C/d₁
  have hi : i^2 = -1 := by unfold i; rw [div_pow,hs,ha,neg_div,div_self hd₁]
  have h4 : γ^4 = (b/a*(c/a))^2 := by
    unfold γ
    rw [div_pow,mul_pow,hB,hC,mul_pow,div_pow,div_pow,ha,hb,hc]
    field_simp
  have hg : Fixed ω T (γ^2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show (γ^2)^2 = (b/a*(c/a))^2 by rw [← pow_mul]; exact h4) with e|e
    · rw [e]; exact mb.mul nc
    · rw [e]; exact (mb.mul nc).neg
  have hf : ∀ σ : Sym, σ ω = ω → σ T = T → σ i = i → σ γ = γ := by
    intro σ f g he
    unfold γ
    rw [map_div₀,both σ f g he,fd σ f g]
  obtain ⟨r,hr,hr4⟩ : ∃ r : ℂ, Fixed ω T r ∧ r^4 = (b/a*(c/a))^2 := by
    rcases remove_i hi hg hf with e|e
    · exact ⟨γ,e,h4⟩
    · exact ⟨i*γ,e,by rw [mul_pow,show i^4=(i^2)^2 by ring, hi,h4];ring⟩
  refine ⟨2/r,?_,(show Fixed ω T 2 from fun σ _ _ => map_ofNat σ 2).div hr⟩
  rw [div_pow,hr4,mul_pow,div_pow,div_pow,ha,hb,hc,ht]
  field_simp
  ring
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals

