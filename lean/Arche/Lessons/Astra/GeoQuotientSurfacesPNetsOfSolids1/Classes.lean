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

def rep : Lines n → G
  | none => z
  | some ⟨j,m⟩ => gen j ^ (m.val+1)

def angle (j : Fin k) (sign : ℝ) := Complex.exp (((sign * Real.pi / (n j : ℝ) : ℝ) : ℂ) * Complex.I)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : G →* (V ≃ₗ[ℂ] V))

lemma power {g : G} {v : V} {a : ℂ} (h : ρ g v = a • v) (m : ℕ) :
    ρ (g ^ m) v = a ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,map_mul,pow_succ]
    change ρ (g^m) (ρ g v) = _
    rw [h,map_smul,ih,smul_smul,mul_comm]

def Adapted (l : Lines n) (x y : V) : Prop :=
  match l with
  | none => True
  | some ⟨j,_⟩ => ρ (gen j) x = angle n j 1 • x ∧ ρ (gen j) y = angle n j (-1) • y

def Split := ∀ j (v : V), ∃ a b, v = a+b ∧ ρ (gen j) a = angle n j 1 • a ∧
    ρ (gen j) b = angle n j (-1) • b

lemma diff (hn : ∀ i, 2 ≤ n i) (j : Fin k) (m : Fin (n j - 1)) :
    angle n j 1 ^ (m.val+1) ≠ angle n j (-1) ^ (m.val+1) := by
  have h := hn j
  let t := ((m.val:ℝ)+1)*Real.pi/n j
  have hp : 0 < t := by unfold t; positivity
  have lt : t < Real.pi := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    have : (m.val:ℝ)+1 < n j := by exact_mod_cast (show m.val+1 < n j by omega)
    nlinarith [Real.pi_pos]
  have pos := Real.sin_pos_of_pos_of_lt_pi hp lt
  unfold angle
  rw [← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,
    show ((m.val+1 : ℕ) : ℂ) * (↑(1 * Real.pi / (n j:ℝ)) * Complex.I) = ↑t * Complex.I by
      unfold t; push_cast; ring,
    show ((m.val+1 : ℕ) : ℂ) * (↑(-1 * Real.pi / (n j:ℝ)) * Complex.I) = ↑(-t) * Complex.I by
      unfold t; push_cast; ring]
  intro e
  have r := congrArg Complex.im e
  rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg] at r
  linarith

lemma adapt (hn : ∀ i, 2 ≤ n i) (sp : Split n gen ρ) (l : Lines n) (x y : V)
    (hx : ρ (rep n z gen l) x = eigen n 1 l • x)
    (hy : ρ (rep n z gen l) y = eigen n (-1) l • y) : Adapted n gen ρ l x y := by
  rcases l with _|⟨j,m⟩
  · trivial
  have h := diff n hn j m
  constructor
  · obtain ⟨a,b,rfl,ha,hb⟩ := sp j x
    simp only [rep,map_add,power ρ ha,power ρ hb,smul_add] at hx
    have he := add_left_cancel hx
    have zero : b = 0 := (smul_eq_zero.mp (show
        (angle n j (-1) ^ (m.val+1) - angle n j 1 ^ (m.val+1)) • b = 0 by
      rw [sub_smul]; exact sub_eq_zero.mpr he)).resolve_left (sub_ne_zero.mpr h.symm)
    simpa [zero] using ha
  · obtain ⟨a,b,rfl,ha,hb⟩ := sp j y
    simp only [rep,map_add,power ρ ha,power ρ hb,smul_add] at hy
    have he := add_right_cancel hy
    have zero : a = 0 := (smul_eq_zero.mp (show
        (angle n j 1 ^ (m.val+1) - angle n j (-1) ^ (m.val+1)) • a = 0 by
      rw [sub_smul]; exact sub_eq_zero.mpr he)).resolve_left (sub_ne_zero.mpr h)
    simpa [zero] using hb

/-- Transport coordinates from any representative to the fixed generator
without changing the polynomial in those coordinates. -/
def SameOrders (ρ : G →* (V ≃ₗ[ℂ] V)) :=
  ∀ (orth : Module.Basis (Fin 2) ℂ V → Prop), (∀ B g, orth B → orth (B.map (ρ g))) →
  ∀ (F : V → ℂ) (v : Lines n → ℝ), (∀ g x, F (ρ g x) = F x) →
    ∀ (l : Lines n) (g : G), tag n z gen (some l) = ConjClasses.mk g →
    ∀ (B : Module.Basis (Fin 2) ℂ V), orth B →
      ρ g (B 0) = eigen n 1 l • B 0 → ρ g (B 1) = eigen n (-1) l • B 1 →
    ∀ (P : MvPolynomial (Fin 2) ℂ), P ≠ 0 →
      (∀ a b, F (a • B 0 + b • B 1) = MvPolynomial.eval ![a,b] P) →
      (∀ C : Module.Basis (Fin 2) ℂ V, orth C → Adapted n gen ρ l (C 0) (C 1) →
        (∀ a b, F (a • C 0 + b • C 1) = MvPolynomial.eval ![a,b] P) →
        IsLeast ((fun d : Fin 2 →₀ ℕ => value n l (d 0,d 1)) '' (P.support : Set _)) (v l)) →
      IsLeast ((fun d : Fin 2 →₀ ℕ => alpha n l*d 0 + (1-alpha n l)*d 1) ''
        (P.support : Set _)) (v l)

lemma transport (hn : ∀ i, 2 ≤ n i) (sp : Split n gen ρ) :
    SameOrders n z gen ρ := by
  intro orth unit F v inv l g hg B ho hx hy P _ eval orders
  have tagrep : tag n z gen (some l) = ConjClasses.mk (rep n z gen l) := by cases l <;> rfl
  rw [tagrep,ConjClasses.mk_eq_mk_iff_isConj] at hg
  obtain ⟨h,hh⟩ := isConj_iff.mp hg.symm
  have eig (u : V) (a : ℂ) (e : ρ g u = a • u) :
      ρ (rep n z gen l) (ρ h u) = a • ρ h u := by
    have he : rep n z gen l * h = h * g := by rw [← hh, mul_assoc, inv_mul_cancel, mul_one]
    change (ρ (rep n z gen l) * ρ h) u = _
    rw [← map_mul,he,map_mul]
    change ρ h (ρ g u) = _
    rw [e,map_smul]
  have hc := orders (B.map (ρ h)) (unit B h ho)
    (adapt n z gen ρ hn sp l _ _ (eig _ _ hx) (eig _ _ hy)) (by
      intro a b
      simp only [Module.Basis.map_apply, ← map_smul, ← map_add,inv,eval])
  have e : (fun d : Fin 2 →₀ ℕ => value n l (d 0,d 1)) =
      fun d : Fin 2 →₀ ℕ => alpha n l*d 0 + (1-alpha n l)*d 1 :=
    funext fun d => (weights n hn l).2.2 (d 0,d 1)
  rwa [e] at hc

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
    (∀ (ρ : G →* (V ≃ₗ[ℂ] V)), Split n gen ρ → SameOrders n z gen ρ) ∧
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
  refine ⟨⟨B,hB none,fun j m => hB _,fun j => by rw [hz]; exact hB none⟩, ?_, fun r => transport n z gen r hn, a,b,?_⟩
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

