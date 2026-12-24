import Arche.Lessons.Rings.DerivativeTest
noncomputable section
namespace Arche.Multiple
open Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {f g : F[X]}
variable (p : ℕ) [Fact p.Prime] [CharP F p]
include p

omit [Fact p.Prime] in
theorem vanish : f.derivative = 0 ↔ ∀ i, f.coeff i ≠ 0 → p ∣ i := by
  constructor
  · intro h i hi
    cases i with
    | zero => exact dvd_zero _
    | succ i =>
      have c := coeff_derivative f i
      rw [h, coeff_zero, ← Nat.cast_add_one] at c
      exact (CharP.cast_eq_zero_iff F p _).mp ((mul_eq_zero.mp c.symm).resolve_left hi)
  · intro h
    ext i
    rw [coeff_zero,coeff_derivative,← Nat.cast_add_one]
    by_cases c : f.coeff (i+1) = 0
    · rw [c,zero_mul]
    rw [(CharP.cast_eq_zero_iff F p _).mpr (h _ c),mul_zero]

theorem descend (hi : Irreducible f) (hz : f.derivative = 0) :
    ∃ h : F[X], expand F p h = f ∧ Irreducible h ∧ h.natDegree < f.natDegree := by
  have hp := (Fact.out : p.Prime)
  have he := expand_contract p hz hp.ne_zero
  have hg := of_irreducible_expand hp.ne_zero (he.symm ▸ hi : Irreducible (expand F p (contract p f)))
  refine ⟨_,he,hg,?_⟩
  have e := congrArg natDegree he
  rw [natDegree_expand] at e
  rw [← e]
  exact lt_mul_of_one_lt_right hg.natDegree_pos hp.one_lt

theorem shape (hi : Irreducible f) :
    ¬f.Separable ↔ ∃ d : ℕ, 0 < d ∧ ∃ g : F[X], expand F (p^d) g = f := by
  rw [irreducibleTest hi,not_ne_iff]
  constructor
  · intro h
    obtain ⟨g,e,_⟩ := descend p hi h
    exact ⟨1,one_pos,g,by rwa [pow_one]⟩
  · rintro ⟨d,hd,g,rfl⟩
    rw [derivative_expand,Nat.cast_pow,CharP.cast_eq_zero,zero_pow hd.ne',zero_mul,mul_zero]

theorem maximal (hi : Irreducible f) {d : ℕ} (e : expand F (p^d) g = f) :
    Irreducible g ∧ (g.Separable ↔ ∀ n : ℕ, ∀ h : F[X], expand F (p^n) h = f → n ≤ d) := by
  have hp := (Fact.out : p.Prime)
  have hg := of_irreducible_expand_pow hp.ne_zero (e.symm ▸ hi : Irreducible (expand F (p^d) g))
  refine ⟨hg, ?_, ?_⟩
  · intro hs n h he
    by_contra! hlt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [← e,Nat.add_assoc,pow_add,expand_mul,expand_inj (pow_pos hp.pos d)] at he
    exact ((shape p hg).mpr ⟨k+1,Nat.succ_pos _,h,he⟩) hs
  · intro big
    by_contra hn
    obtain ⟨n,hn,h,eh⟩ := (shape p hg).mp hn
    have := big (d+n) h (by rw [pow_add,expand_mul,eh,e])
    omega

theorem stop (hi : Irreducible f) :
    ∃ d : ℕ, ∃ g : F[X], g.Separable ∧ expand F (p^d) g = f :=
  exists_separable_of_irreducible p hi (Fact.out : p.Prime).ne_zero

theorem exactOrder (hi : Irreducible f) {d : ℕ} (e : expand F (p^d) g = f)
    (big : ∀ n : ℕ, ∀ h : F[X], expand F (p^n) h = f → n ≤ d) (a : E) (ha : aeval a f = 0) :
    (f.map (algebraMap F E)).rootMultiplicity a = p^d := by
  let : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  obtain ⟨hg,hs⟩ := maximal p hi e
  rw [←eval_map_algebraMap,←e,map_expand,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,eval_map_algebraMap] at ha
  rw [←e,map_expand,rootMultiplicity_expand_pow,simpleEverywhere hg.ne_zero (hs.mpr big) _ ha,mul_one]

variable [Fintype F]
omit [Fact p.Prime] [CharP F p] in
theorem powerFormula (x : F) (n : ℕ) (hn : 0 < n) (e : Fintype.card F = p^n) :
    (x^(p^(n-1)))^p = x := by
  rw [←pow_mul,←pow_succ,Nat.sub_add_cancel hn, ← e, powerIdentity]

omit [Fact p.Prime] in
theorem pth (x : F) : ∃ y : F, y^p=x := by
  obtain ⟨n,_,e⟩ := FiniteField.card F p
  exact ⟨x^(p^(n.val-1)),powerFormula p x n n.pos e⟩

theorem finite (hi : Irreducible f) : f.Separable := by
  by_contra hn
  obtain ⟨g,e,_⟩ := descend p hi (not_ne_iff.mp (mt (irreducibleTest hi).mpr hn))
  have hs : Function.Surjective (frobenius F p) := pth p
  obtain ⟨h,rfl⟩ := Polynomial.map_surjective _ hs g
  rw [←map_expand,map_frobenius_expand] at e
  rw [←e] at hi
  exact not_irreducible_pow (Fact.out : p.Prime).ne_one hi

omit [Fintype F] in
theorem inseparable (hi : Irreducible f) :
    ¬AllSimple f ↔ ∃ d : ℕ, 0 < d ∧ ∃ g : F[X], expand F (p^d) g = f := by
  rw [← allSimple hi.ne_zero,shape p hi]

omit [Fintype F] in
theorem largest (hi : Irreducible f) :
    (∃ d : ℕ, ∃ g : F[X], AllSimple g ∧ expand F (p^d) g = f) ∧
    ∀ d : ℕ, ∀ g : F[X], expand F (p^d) g = f → Irreducible g ∧
      (AllSimple g ↔ ∀ n : ℕ, ∀ h : F[X], expand F (p^n) h = f → n ≤ d) := by
  constructor
  · obtain ⟨d,g,hs,e⟩ := stop p hi
    exact ⟨d,g,(allSimple (maximal p hi e).1.ne_zero).mp hs,e⟩
  intro d g e
  obtain ⟨hg,hs⟩ := maximal p hi e
  exact ⟨hg,(allSimple hg.ne_zero).symm.trans hs⟩

omit p [CharP F p] [Fact p.Prime] in
theorem finiteSimple (hi : Irreducible f) : AllSimple f := by
  obtain ⟨q,hq,prime,_⟩ := fieldSize (F:=F)
  let : Fact q.Prime := ⟨prime⟩
  exact (allSimple hi.ne_zero).mp (finite q hi)

end Arche.Multiple
