import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Remedies
noncomputable section

-- At a node the two element lengths are a,b and their slopes are L,R.
-- With w = 1/2 these are the integrals against the nodal tent: diffusion
-- ε(L-R), transport (aL+bR)/2 and load (a+b)/2. On a uniform mesh w = 1
-- replaces the centered difference by the backward (upstream) difference.
def balance (ε a b w L R : ℝ) : Prop :=
  ε*(L-R) + w*a*L + (1-w)*b*R = w*a + (1-w)*b

-- The slopes of x - U are 1-L and 1-R. A negative product is a turn.
lemma criterion {ε a b w L R : ℝ} (he : 0 < ε) (ha : 0 < a) (hw : 0 ≤ w)
    (h : balance ε a b w L R) :
    (1-L)*(1-R) < 0 ↔ ε < (1-w)*b ∧ R ≠ 1 := by
  have hp : 0 < ε + w*a := by positivity
  have ht : (ε+w*a)*((1-L)*(1-R)) = (ε-(1-w)*b)*(1-R)^2 := by
    unfold balance at h
    linear_combination (R-1)*h
  rw [← mul_lt_mul_iff_right₀ hp, mul_zero, ht]
  constructor
  · intro hn
    constructor
    · by_contra! hle
      exact hn.not_ge (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))
    · rintro rfl
      norm_num at hn
  · rintro ⟨hlt,hne⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))

-- At two equal pieces the sole unknown U is the midpoint value.
def middle (ε U : ℝ) : Prop := balance ε (1/2) (1/2) (1/2) (2*U) (-2*U)

theorem certificate (ε : ℝ) (he : 0 < ε) :
    (∀ a b L R : ℝ, 0 < a → 0 < b → balance ε a b (1/2) L R →
      ((1-L)*(1-R) < 0 ↔ 2*ε < b ∧ R ≠ 1)) ∧
    (∀ a b L R : ℝ, 0 < a → 0 < b → b ≤ 2*ε → balance ε a b (1/2) L R →
      0 ≤ (1-L)*(1-R)) ∧
    (∀ b : ℝ, 0 < b → ∃ n : ℕ, 1 < n ∧ b/n < 2*ε) ∧
    (∀ a b L R : ℝ, 0 < a → 0 < b → balance ε a b 1 L R →
      0 ≤ (1-L)*(1-R)) ∧
    (∀ U : ℝ, middle ε U ↔ U = 1/(8*ε)) ∧
    (ε < 1/4 → ∀ U : ℝ, middle ε U → ∀ f : ℝ → ℝ,
      f 0 = 0 → f (1/2) = U → f 1 = 0 →
      ((1/2 - f (1/2)) - (0 - f 0)) * ((1 - f 1) - (1/2 - f (1/2))) < 0) := by
  have center (a b L R : ℝ) (ha : 0 < a) (h : balance ε a b (1/2) L R) :
      (1-L)*(1-R) < 0 ↔ 2*ε < b ∧ R ≠ 1 := by
    rw [criterion he ha (by norm_num) h]
    exact and_congr_left fun _ => by constructor <;> intro <;> linarith
  have mid (U : ℝ) : middle ε U ↔ U = 1/(8*ε) := by
    rw [middle, balance, eq_div_iff (by positivity : 8*ε ≠ 0)]
    constructor <;> intro <;> linarith
  refine ⟨fun a b L R ha _ => center a b L R ha, ?_, ?_, ?_, mid, ?_⟩
  · intro a b L R ha _ hb h
    exact le_of_not_gt fun hn => hb.not_gt ((center a b L R ha h).mp hn).1
  · intro b _
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (b/(2*ε)))
    obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
    have h : 1 < n := by exact_mod_cast hn₁
    refine ⟨n,h,(div_lt_iff₀ (by linarith : (0:ℝ) < n)).mpr ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hn₂
  · intro a b L R ha _ h
    apply le_of_not_gt
    rw [criterion he ha zero_le_one h]
    simp [he.not_gt]
  · intro hε U h f h0 hm h1
    have hu : 1/2 < U := by
      rw [(mid U).mp h, lt_div_iff₀ (by positivity : 0 < 8*ε)]
      linarith
    rw [h0,hm,h1]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Remedies
