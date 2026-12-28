import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSpacesSolutionsOneAndAll1.Translate

lemma translates {E : Type*} [AddCommGroup E] (p q : E → Prop) (a : E)
    (sub : ∀ b, p b → q (b-a)) (add : ∀ k, q k → p (a+k)) (b : E) :
    p b ↔ ∃ k, q k ∧ b = a + k := by
  constructor
  · intro h
    exact ⟨b-a, sub b h, by abel⟩
  · rintro ⟨k,h,rfl⟩
    exact add k h

lemma clock (n : ℕ) (a : ℤ) (b x₀ : ZMod n) (h : a*x₀ = b) (x : ZMod n) :
    a*x = b ↔ ∃ k : ZMod n, a*k = 0 ∧ x = x₀ + k :=
  translates (fun y => a*y = b) (fun k => a*k = 0) x₀
    (fun y hy => by simp [mul_sub,h,hy]) (fun k hk => by simp [mul_add,h,hk]) x

theorem certificate :
    (∀ g f₀ : ℝ → ℝ, (∀ x, HasDerivAt f₀ (g x) x) → ∀ f : ℝ → ℝ,
      (∀ x, HasDerivAt f (g x) x) ↔ ∃ k : ℝ → ℝ, (∀ x, HasDerivAt k 0 x) ∧ f = f₀+k) ∧
    (∀ u : ℕ → ℝ, (∀ n, u (n+1) = 2*u n - 100) → ∀ v : ℕ → ℝ,
      (∀ n, v (n+1) = 2*v n - 100) ↔ ∃ k : ℕ → ℝ, (∀ n, k (n+1) = 2*k n) ∧ v = u+k) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ,
      (∀ b x₀ : ZMod n, a*x₀ = b → ∀ x : ZMod n,
        a*x = b ↔ ∃ k : ZMod n, a*k = 0 ∧ x = x₀+k) ∧
      ((∀ k : ZMod n, a*k = 0 → k = 0) → ∀ b : ZMod n, ∃! x : ZMod n, a*x = b) := by
  refine ⟨?_,?_,?_⟩
  · intro g f₀ h
    apply translates (fun f => ∀ x, HasDerivAt f (g x) x) (fun k => ∀ x, HasDerivAt k 0 x)
    · intro f hf x
      simpa using (hf x).sub (h x)
    · intro k hk x
      simpa using (h x).add (hk x)
  · intro u h
    apply translates (fun v : ℕ → ℝ => ∀ n, v (n+1) = 2*v n - 100)
      (fun k : ℕ → ℝ => ∀ n, k (n+1) = 2*k n)
    · intro v hv n
      simp only [Pi.sub_apply,hv,h]
      ring
    · intro k hk n
      simp only [Pi.add_apply,hk,h]
      ring
  · intro n hn a
    have : NeZero n := ⟨by omega⟩
    refine ⟨clock n a,?_⟩
    intro h b
    have inj : Function.Injective (fun x : ZMod n => a*x) := by
      intro x y he
      exact sub_eq_zero.mp (h _ (by rw [mul_sub]; exact sub_eq_zero.mpr he))
    obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) b
    exact ⟨x,hx,fun y hy => inj (hy.trans hx.symm)⟩

example : ∃! x : ZMod 1, (0:ℤ)*x = 0 :=
  (certificate.2.2 1 le_rfl 0).2 (fun _ _ => Subsingleton.elim _ _) 0

end Arche.Lessons.Astra.ClaimsDevLinSpacesSolutionsOneAndAll1.Translate
