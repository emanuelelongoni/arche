import Arche.Lessons.Rings.CommonPolynomial
namespace Arche.MonicGCD
open Polynomial
noncomputable section
open scoped Classical
variable {E : Type*} [Field E]

def Over (K : Subfield E) (p : E[X]) := ∀ n, p.coeff n ∈ K

theorem overIff (K : Subfield E) (p : E[X]) :
    Over K p ↔ ∃ q : K[X], q.map K.subtype = p := by
  refine ⟨liftTo K p,?_⟩
  rintro ⟨q,rfl⟩ n
  rw [coeff_map]
  exact (q.coeff n).property

theorem overMul {K : Subfield E} {g h : E[X]} (a : Over K g) (b : Over K h) :
    Over K (g*h) := by
  obtain ⟨u,rfl⟩ := (overIff K _).mp a
  obtain ⟨v,rfl⟩ := (overIff K _).mp b
  exact (overIff K _).mpr ⟨u*v,Polynomial.map_mul _⟩

theorem removeLeading {K : Subfield E} {g : E[X]} (hg : g ≠ 0) (a : Over K g)
    (h : E[X]) (b : Over K (g*h)) : Over K h := by
  induction e : h.support.card using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases hz : h = 0
    · simp [hz,Over]
    have lc : h.leadingCoeff ∈ K := by
      have t : (g*h).leadingCoeff ∈ K := b _
      rw [leadingCoeff_mul] at t
      have z := K.div_mem t (show g.leadingCoeff ∈ K from a _)
      rwa [mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hg)] at z
    let m := C h.leadingCoeff * X ^ h.natDegree
    have hm : Over K m := (overIff K _).mpr
      ⟨C (⟨_,lc⟩ : K) * X ^ h.natDegree, by simp [m]⟩
    have he : h.eraseLead + m = h := eraseLead_add_C_mul_X_pow h
    have cut : Over K (g*h.eraseLead) := by
      rw [show h.eraseLead = h-m from eq_sub_of_add_eq he,mul_sub]
      intro k
      rw [coeff_sub]
      exact K.sub_mem (b k) (overMul a hm k)
    have low := ih _ ((eraseLead_support_card_lt hz).trans_eq e) _ cut rfl
    intro k
    rw [← he,coeff_add]
    exact K.add_mem (low k) (hm k)

theorem anyTwo (K : Subfield E) (f g h : E[X]) (prod : f=g*h) :
    (Over K g → Over K h → Over K f) ∧
    (g ≠ 0 → Over K f → Over K g → Over K h) ∧
    (h ≠ 0 → Over K f → Over K h → Over K g) := by
  subst f
  exact ⟨fun a b => overMul a b,fun n b a => removeLeading n a _ b,
    fun n b a => removeLeading n a _ (mul_comm g h ▸ b)⟩

theorem zeroProduct :
    ∃ (K : Subfield ℂ) (f g h : ℂ[X]), K ≠ ⊤ ∧ g = 0 ∧ f = g*h ∧
      Over K f ∧ Over K g ∧ ¬ Over K h := by
  let K := Complex.ofRealHom.fieldRange
  have bad : Complex.I ∉ K := by
    rintro ⟨r,e⟩
    have k := congrArg Complex.im e
    simp at k
  refine ⟨K,0,0,C Complex.I,fun eq => bad (eq.symm ▸ Subfield.mem_top _),rfl,
    by simp,by simp [Over],by simp [Over],?_⟩
  intro hc
  exact bad (by simpa using hc 0)

theorem descentExercise (K : Subfield E) (f g h : E[X]) (prod : f=g*h) :
    ((Over K g → Over K h → Over K f) ∧
     (g ≠ 0 → Over K f → Over K g → Over K h) ∧
     (h ≠ 0 → Over K f → Over K h → Over K g)) ∧
    (∃ (L : Subfield ℂ) (u v w : ℂ[X]), L ≠ ⊤ ∧ v = 0 ∧ u = v*w ∧
      Over L u ∧ Over L v ∧ ¬ Over L w) ∧
    (1 : ℚ) = 2 * (1/2) ∧ ¬ ∃ z : ℤ, (z : ℚ) = 1/2 := by
  refine ⟨anyTwo K f g h prod,zeroProduct,by norm_num,?_⟩
  rintro ⟨z,hz⟩
  have two : z * 2 = 1 := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hz
  omega

theorem relationExercise {p q : E[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Relation p q ↔ Common p q) ∧
    (Common (0:E[X]) X ∧ ¬ Relation (0:E[X]) X) ∧
    (Common (X:E[X]) 0 ∧ ¬ Relation (X:E[X]) 0) := by
  refine ⟨bounded hp hq,(zeroRelation E).2.2.2,⟨X,by simp,dvd_rfl,dvd_zero _⟩,?_⟩
  rintro ⟨a,b,_,_,lt,_,_⟩
  simp at lt

def quad (A : Type) [Field A] : A[X] := X^2+1
def cube (A : Type) [Field A] : A[X] := X^3+X

theorem exampleFactors :
    (X-C Complex.I : ℂ[X]) ∣ quad ℂ ∧ (X-C Complex.I : ℂ[X]) ∣ cube ℂ ∧
    (quad ℝ).Monic ∧ (quad ℝ).natDegree = 2 ∧ quad ℝ ∣ cube ℝ ∧
    d (quad ℝ) (cube ℝ) = quad ℝ ∧ d (quad ℂ) (cube ℂ) = quad ℂ ∧
    quad ℂ = (X-C Complex.I)*(X+C Complex.I) ∧
    ∀ t : ℝ[X], t.Monic → 0 < t.natDegree → t ∣ quad ℝ → t ∣ cube ℝ → t = quad ℝ := by
  have split : (X-C Complex.I : ℂ[X]) ∣ quad ℂ := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simp [quad,Complex.I_sq]
  have e (A : Type) [Field A] : quad A ∣ cube A := ⟨X, by unfold quad cube;ring⟩
  have m : (quad ℝ).Monic := by unfold quad;monicity!
  have deg : (quad ℝ).natDegree = 2 := by simp [quad]
  have irr : Irreducible (quad ℝ) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    by_contra hn
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have h := (mem_roots m.ne_zero).mp ha
    simp [IsRoot.def,quad] at h
    nlinarith [sq_nonneg a]
  have real : d (quad ℝ) (cube ℝ) = quad ℝ := by
    symm
    exact (canonical _ _ (Or.inl m.ne_zero)).2.2.1 _ m ⟨dvd_rfl,e ℝ,fun _ h _ => h⟩
  have complex := extend Complex.ofRealHom (quad ℝ) (cube ℝ)
  rw [real] at complex
  have factor : quad ℂ = (X-C Complex.I)*(X+C Complex.I) := by
    rw [mul_comm,← sq_sub_sq,← map_pow,Complex.I_sq,map_neg,map_one,sub_neg_eq_add]
    rfl
  refine ⟨split,split.trans (e ℂ),m,deg,e ℝ,real,?_,factor,?_⟩
  · simpa [quad,cube] using complex.symm
  rintro t mt pos ⟨b,eb⟩ _
  have u := (irr.isUnit_or_isUnit eb).resolve_left fun h => by
    rw [mt.isUnit_iff.mp h] at pos
    simp at pos
  exact eq_of_monic_of_associated mt m ⟨u.unit,eb.symm⟩

end
end Arche.MonicGCD
