import Mathlib
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Classes
open scoped BigOperators
noncomputable section

/-- Each arm runs from exponent one to n-1. The extra point is the middle. -/
abbrev Arm {k : ℕ} (n : Fin k → ℕ) := Σ j, Fin (n j - 1)
abbrev Lines {k : ℕ} (n : Fin k → ℕ) := Option (Arm n)

variable {G : Type*} [Group G] {k : ℕ} (n : Fin k → ℕ)
    (z : G) (gen : Fin k → G)

def tag : Option (Lines n) → ConjClasses G
  | none => ConjClasses.mk 1
  | some none => ConjClasses.mk z
  | some (some ⟨j,m⟩) => ConjClasses.mk (gen j ^ (m.val + 1))

/-- The classification in poles (d) includes the identity. -/
lemma removeId (hc : Function.Bijective (tag n z gen)) :
    ∃ B : Lines n ≃ {c : ConjClasses G // c ≠ ConjClasses.mk 1},
      ∀ l, (B l).val = tag n z gen (some l) := by
  let f : Lines n → {c : ConjClasses G // c ≠ ConjClasses.mk 1} :=
    fun l => ⟨tag n z gen (some l), fun h =>
      (show some l ≠ (none : Option (Lines n)) by simp) (hc.1 h)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Option.some.inj (hc.1 (congrArg Subtype.val h))
    · rintro ⟨c,ne⟩
      obtain ⟨_|l,rfl⟩ := hc.2 c
      · exact (ne rfl).elim
      exact ⟨l,rfl⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => rfl⟩

def alpha : Lines n → ℝ
  | none => 1/2
  | some ⟨j,m⟩ => (m.val + 1 : ℝ)/(2*n j)

/-- Monomial orders in the adapted coordinates of three-chains (c). -/
def value : Lines n → ℕ × ℕ → ℝ
  | none, (a,b) => ((a : ℝ)+b)/2
  | some ⟨j,m⟩, (a,b) =>
      (((m.val : ℝ)+1)*a + (2*(n j : ℝ)-(m.val+1))*b)/(2*n j)

lemma weights (hn : ∀ i, 2 ≤ n i) (l : Lines n) :
    0 < alpha n l ∧ alpha n l ≤ 1/2 ∧
    ∀ p : ℕ × ℕ, value n l p = alpha n l*p.1 + (1-alpha n l)*p.2 := by
  rcases l with _|⟨j,m⟩
  · norm_num [alpha, value]
    intros; ring
  have := hn j
  have b : (m.val : ℝ) + 1 < n j := by exact_mod_cast (show m.val + 1 < n j by omega)
  simp only [alpha]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rintro ⟨a,b⟩
    simp only [value]
    field_simp

/-- For either eigenvalue, taking the power of the generator gives the
angle in turns, with opposite signs in the two coordinates. -/
def eigen (sign : ℝ) : Lines n → ℂ
  | none => -1
  | some ⟨j,m⟩ =>
      Complex.exp (((sign * Real.pi / (n j : ℝ) : ℝ) : ℂ) * Complex.I) ^ (m.val+1)

lemma phase (l : Lines n) :
    eigen n 1 l = Complex.exp (↑(2*Real.pi*alpha n l) * Complex.I) ∧
    eigen n (-1) l = Complex.exp (↑(2*Real.pi*(1-alpha n l)) * Complex.I) := by
  rcases l with _|⟨j,m⟩
  · simp only [eigen,alpha,show (1:ℝ)-1/2 = 1/2 by norm_num,
      show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I, and_self]
  · simp only [eigen, alpha, ← Complex.exp_natCast_mul]
    constructor
    · congr 1; push_cast; ring
    · rw [← Complex.exp_periodic _]
      congr 1
      push_cast
      ring

/-- S is the nonempty monomial support in the ordered eigenbasis of the
representative in question. Thus the assertion works for each such choice. -/
theorem certificate (hn : ∀ i, 2 ≤ n i)
    (hc : Function.Bijective (tag n z gen)) (hz : ∀ j, gen j ^ n j = z) :
    (∃ B : Lines n ≃ {c : ConjClasses G // c ≠ ConjClasses.mk 1},
      (B none).val = ConjClasses.mk z ∧
      (∀ j (m : Fin (n j - 1)), (B (some ⟨j,m⟩)).val =
        ConjClasses.mk (gen j ^ (m.val + 1))) ∧
      ∀ j, (B none).val = ConjClasses.mk (gen j ^ n j)) ∧
    (∀ l : Lines n, 0 < alpha n l ∧ alpha n l ≤ 1/2 ∧
      eigen n 1 l = Complex.exp (↑(2*Real.pi*alpha n l) * Complex.I) ∧
      eigen n (-1) l = Complex.exp (↑(2*Real.pi*(1-alpha n l)) * Complex.I) ∧
      ∀ (S : Finset (ℕ × ℕ)) (hs : S.Nonempty),
        S.inf' hs (value n l) = S.inf' hs (fun p => alpha n l*p.1 + (1-alpha n l)*p.2)) ∧
    Nat.card (Lines n) = (∑ j, (n j - 1)) + 1 ∧
    Nat.card (ConjClasses G) = (∑ j, (n j - 1)) + 2 ∧
    (k = 3 → Nat.card (Lines n) = (∑ j, n j) - 2 ∧
      Nat.card (ConjClasses G) = (∑ j, n j) - 1) := by
  obtain ⟨B,hB⟩ := removeId n z gen hc
  have a : Nat.card (Lines n) = (∑ j, (n j - 1)) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    simp
  have b : Nat.card (ConjClasses G) = (∑ j, (n j - 1)) + 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hc), Nat.card_eq_fintype_card,
      Fintype.card_option, ← Nat.card_eq_fintype_card, a]
  refine ⟨⟨B,hB none,fun j m => hB _,fun j => by rw [hz]; exact hB none⟩, ?_, a,b,?_⟩
  · intro l
    obtain ⟨pos,le,eq⟩ := weights n hn l
    exact ⟨pos,le,(phase n l).1,(phase n l).2,fun S hs => by rw [funext eq]⟩
  · intro h
    have e : (∑ j, (n j - 1)) + k = ∑ j, n j := by
      have t : (∑ _j : Fin k, 1 : ℕ) = k := by simp
      conv_lhs => rhs; rw [← t]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (by have := hn j; omega)
    omega

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Classes
