import Mathlib
import Arche.Lessons.Rings.SplitTower
noncomputable section
namespace Arche.Multiple
open Polynomial
universe u v
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {f : F[X]}

omit [Algebra F E] in
theorem product (g h : F[X]) (σ : F →+* E) :
    derivative (g*h) = derivative g * h + g * derivative h ∧
    derivative (g.map σ) = g.derivative.map σ ∧
    ∀ n, (derivative g).coeff n = g.coeff (n+1) * ((n:F)+1) :=
  ⟨derivative_mul,derivative_map _ _,coeff_derivative g⟩

theorem simple (hf : f ≠ 0) {a : F} (ha : f.IsRoot a) :
    f.rootMultiplicity a = 1 ↔ f.derivative.eval a ≠ 0 := by
  classical
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
  have nz : (X-C a)*g ≠ 0 := hg ▸ hf
  have e : f.derivative.eval a = g.eval a := by
    rw [hg,derivative_mul]
    simp
  rw [e,hg,rootMultiplicity_mul nz,rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have pos := rootMultiplicity_pos (right_ne_zero_of_mul nz) (x := a)
  rw [IsRoot] at pos
  rw [Nat.add_eq_left,Ne,← pos,Nat.not_lt,Nat.le_zero]

theorem simpleIn (hf : f ≠ 0) (a : E) (ha : aeval a f = 0) :
    (f.map (algebraMap F E)).rootMultiplicity a = 1 ↔ aeval a f.derivative ≠ 0 := by
  have r : IsRoot (f.map (algebraMap F E)) a := by rw [IsRoot,eval_map_algebraMap]; exact ha
  rw [simple (map_ne_zero hf) r,derivative_map,eval_map_algebraMap]

theorem criterion (hf : f ≠ 0) :
    IsRelPrime f f.derivative ↔ ∀ (L : Type u) [Field L] [Algebra F L] (a : L),
      aeval a f = 0 → (f.map (algebraMap F L)).rootMultiplicity a = 1 := by
  rw [Arche.RootCopy.common]
  constructor
  · intro no L _ _ a ha
    apply (simpleIn hf a ha).mpr
    intro hd
    apply no
    refine ⟨L, inferInstance, algebraMap F L, a, ?_, ?_⟩
    · rw [eval_map_algebraMap]; exact ha
    · rw [eval_map_algebraMap]; exact hd
  · rintro h ⟨L, inst, i, a, ha, hd⟩
    let _ := i.toAlgebra
    change (f.map (algebraMap F L)).eval a = 0 at ha
    change (f.derivative.map (algebraMap F L)).eval a = 0 at hd
    rw [eval_map_algebraMap] at ha hd
    exact (simpleIn hf a ha).mp (h L a ha) hd

theorem irreducibleTest (hi : Irreducible f) : f.Separable ↔ f.derivative ≠ 0 := by
  rw [separable_def,← isRelPrime_iff_isCoprime,hi.isRelPrime_iff_not_dvd]
  refine ⟨fun h z => h (z ▸ dvd_zero _),fun nz h => ?_⟩
  exact (natDegree_derivative_lt hi.natDegree_pos.ne').not_ge (natDegree_le_of_dvd h nz)

theorem characteristicZero [CharZero F] (hi : Irreducible f) : f.Separable := by
  apply (irreducibleTest hi).mpr
  intro h
  have c := coeff_derivative f (f.natDegree - 1)
  rw [h, coeff_zero, Nat.sub_add_cancel hi.natDegree_pos,coeff_natDegree, ← Nat.cast_add_one, Nat.sub_add_cancel hi.natDegree_pos] at c
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
    (Nat.cast_ne_zero.mpr hi.natDegree_pos.ne') c.symm

theorem zeroExample (p : ℕ) [Fact p.Prime] [CharP F p] :
    let g : F[X] := X^p + 1
    g.natDegree = p ∧ g.derivative = 0 ∧ g = (X+1)^p ∧ ¬ Irreducible g := by
  have hp := (Fact.out : p.Prime)
  have e : (X^p+1 : F[X]) = (X+1)^p := by rw [add_pow_char,one_pow]
  exact ⟨by simp, by simp [derivative_X_pow,CharP.cast_eq_zero],
    e, by rw [e]; exact not_irreducible_pow hp.ne_one⟩

theorem simpleEverywhere (hf : f ≠ 0) (hs : f.Separable)
    (a : E) (ha : aeval a f = 0) :
    (f.map (algebraMap F E)).rootMultiplicity a = 1 :=
  (simpleIn hf a ha).mpr ((aeval_ne_zero_of_isCoprime hs a).resolve_left (not_not.mpr ha))

def AllSimple (f : F[X]) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] (a : L),
    aeval a f = 0 → (f.map (algebraMap F L)).rootMultiplicity a = 1

theorem allSimple (hf : f ≠ 0) : f.Separable ↔ AllSimple f := by
  rw [separable_def,← isRelPrime_iff_isCoprime]
  exact criterion hf

theorem splittingTest (hf : f ≠ 0) (h : (f.map (algebraMap F E)).Splits) :
    AllSimple f ↔ ∀ a : E, aeval a f = 0 → (f.map (algebraMap F E)).rootMultiplicity a = 1 := by
  rw [← allSimple hf]
  refine ⟨simpleEverywhere hf,?_⟩
  intro hs
  rw [separable_def,← isRelPrime_iff_isCoprime]
  intro d hd hd'
  by_contra hn
  let i := algebraMap F E
  have sp := h.of_dvd (map_ne_zero hf) (Polynomial.map_dvd i hd)
  have dn : (d.map i).degree ≠ 0 := by
    rw [degree_map]
    exact mt isUnit_iff_degree_eq_zero.mpr hn
  obtain ⟨a,ha⟩ := sp.exists_eval_eq_zero dn
  have root : aeval a d = 0 := by rwa [←eval_map_algebraMap]
  have atRoot (g : F[X]) (hg : d ∣ g) : aeval a g = 0 := by
    obtain ⟨b,rfl⟩ := hg
    rw [map_mul,root,zero_mul]
  exact (simpleIn hf a (atRoot _ hd)).mp (hs a (atRoot _ hd)) (atRoot _ hd')

theorem irredSimple (hi : Irreducible f) : AllSimple f ↔ f.derivative ≠ 0 :=
  (allSimple hi.ne_zero).symm.trans (irreducibleTest hi)

theorem charZeroSimple [CharZero F] (hi : Irreducible f) : AllSimple f :=
  (allSimple hi.ne_zero).mp (characteristicZero hi)

theorem fieldSize [Fintype F] :
    ∃ p : ℕ, CharP F p ∧ p.Prime ∧ ∃ n : ℕ, 0 < n ∧ Fintype.card F = p^n := by
  obtain ⟨p,hp,n,hpr,e⟩ := FiniteField.card' F
  exact ⟨p,hp,hpr,n,n.pos,e⟩

theorem powerIdentity [Fintype F] (x : F) : x ^ Fintype.card F = x := by
  by_cases z : x = 0
  · rw [z,zero_pow Fintype.card_ne_zero]
  have one := FiniteField.pow_card_sub_one_eq_one x z
  calc
    _ = x ^ (Fintype.card F - 1 + 1) := by rw [Nat.sub_add_cancel Fintype.card_pos]
    _ = _ := by rw [pow_succ,one,one_mul]

end Arche.Multiple
