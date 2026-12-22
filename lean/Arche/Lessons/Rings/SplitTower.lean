import Arche.Lessons.Rings.RootCopy

set_option autoImplicit false
namespace Arche.RootCopy
open Polynomial
noncomputable section
open scoped Classical
universe u v
variable {F : Type u} [Field F]

private theorem splitCore (p : F[X]) :
    ∃ (L : Type u) (_ : Field L) (i : F →+* L), (p.map i).Splits := by
  suffices ∀ n : ℕ, ∀ {K : Type u} [Field K] (q : K[X]), q.natDegree = n →
      ∃ (L : Type u) (_ : Field L) (i : K →+* L), (q.map i).Splits from this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ q eq
    by_cases small : q.natDegree = 0
    · exact ⟨K,inferInstance,RingHom.id _,by rw [Polynomial.map_id]; exact Splits.of_natDegree_eq_zero small⟩
    obtain ⟨L,_,i,a,_,ha⟩ := root q (Nat.pos_of_ne_zero small)
    obtain ⟨r,er⟩ := dvd_iff_isRoot.mpr (show IsRoot (q.map i) a from ha)
    have nz : q.map i ≠ 0 := map_ne_zero (show q ≠ 0 by intro h; simp [h] at small)
    have rn : r ≠ 0 := right_ne_zero_of_mul (er ▸ nz)
    have d := natDegree_map (p := q) i
    rw [er,natDegree_mul (X_sub_C_ne_zero a) rn,natDegree_X_sub_C] at d
    obtain ⟨M,_,j,s⟩ := ih r.natDegree (by omega) r rfl
    refine ⟨M,inferInstance,j.comp i,?_⟩
    rw [← Polynomial.map_map,er,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
    exact (Splits.X_sub_C _).mul s

theorem splitOne (p : F[X]) :
    ∃ (L : Type u) (_ : Field L) (i : F →+* L), (p.map i).Splits ∧
      ∃ s : Multiset L, s.card = p.natDegree ∧
        p.map i = C (i p.leadingCoeff) * (s.map (X - C ·)).prod := by
  obtain ⟨L,_,i,hs⟩ := splitCore p
  refine ⟨L,inferInstance,i,hs,(p.map i).roots,?_,?_⟩
  · rw [← hs.natDegree_eq_card_roots,natDegree_map]
  · simpa only [leadingCoeff_map_of_injective i.injective] using hs.eq_prod_roots

theorem splitFamily (ps : List F[X]) :
    ∃ (L : Type u) (_ : Field L) (i : F →+* L), ∀ p ∈ ps, (p.map i).Splits := by
  induction ps with
  | nil => exact ⟨F,inferInstance,RingHom.id _,by simp⟩
  | cons p ps ih =>
    obtain ⟨L,_,i,older⟩ := ih
    obtain ⟨M,_,j,new,_⟩ := splitOne (p.map i)
    refine ⟨M,inferInstance,j.comp i,?_⟩
    intro q hq
    rw [← Polynomial.map_map]
    rcases List.mem_cons.mp hq with rfl | h
    · exact new
    exact (older q h).map j

def Shared (f g : F[X]) : Prop :=
  ∃ (E : Type u) (_ : Field E) (i : F →+* E) (a : E),
    (f.map i).eval a = 0 ∧ (g.map i).eval a = 0

theorem exclude {f g : F[X]} (h : IsRelPrime f g)
    {E : Type v} [Field E] (i : F →+* E) (a : E) :
    ¬ ((f.map i).eval a = 0 ∧ (g.map i).eval a = 0) := by
  rintro ⟨hf,hg⟩
  obtain ⟨r,s,e⟩ := h.isCoprime
  have bad := congrArg (fun p : F[X] => (p.map i).eval a) e
  simp [hf,hg] at bad

theorem common (f g : F[X]) :
    IsRelPrime f g ↔ ¬ Shared f g := by
  constructor
  · rintro cop ⟨_,_,i,a,ha⟩
    exact exclude cop i a ha
  intro none t tf tg
  by_cases ht : t = 0
  · subst t
    rw [zero_dvd_iff] at tf tg
    exact (none ⟨F,inferInstance,RingHom.id F,0,by simp [tf],by simp [tg]⟩).elim
  by_contra nu
  have pos : 0 < t.natDegree := by
    refine Nat.pos_of_ne_zero (fun e => nu ?_)
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ht,e]; rfl)
  obtain ⟨E,_,i,a,_,ha⟩ := root t pos
  refine none ⟨E,inferInstance,i,a,?_,?_⟩
  · obtain ⟨b,hb⟩ := tf
    rw [hb,Polynomial.map_mul,eval_mul,ha,zero_mul]
  · obtain ⟨b,hb⟩ := tg
    rw [hb,Polynomial.map_mul,eval_mul,ha,zero_mul]

theorem irreducibleTest {f g : F[X]} (hf : Irreducible f) :
    (Shared f g ↔ f ∣ g) ∧
    ((∃ (E : Type u) (_ : Field E) (i : F →+* E) (t : E[X]),
      0 < t.natDegree ∧ t ∣ f.map i ∧ t ∣ g.map i) ↔ f ∣ g) ∧
    (Irreducible g → ¬ Associated f g → IsRelPrime f g ∧ ¬ Shared f g) := by
  have roots : Shared f g ↔ f ∣ g := by
    constructor
    · intro s
      by_contra h
      exact (common f g).mp (hf.isRelPrime_iff_not_dvd.mpr h) s
    · rintro ⟨q,rfl⟩
      obtain ⟨E,_,i,a,_,ha⟩ := root f hf.natDegree_pos
      exact ⟨E,inferInstance,i,a,ha,by rw [Polynomial.map_mul,eval_mul,ha,zero_mul]⟩
  refine ⟨roots,⟨?_,?_⟩,?_⟩
  · rintro ⟨E,_,i,t,pos,tf,tg⟩
    by_contra h
    obtain ⟨r,s,e⟩ := (hf.isRelPrime_iff_not_dvd.mpr h).isCoprime
    have d := dvd_add (dvd_mul_of_dvd_right tf (r.map i)) (dvd_mul_of_dvd_right tg (s.map i))
    rw [← Polynomial.map_mul,← Polynomial.map_mul,← Polynomial.map_add,e,Polynomial.map_one] at d
    exact not_isUnit_of_natDegree_pos t pos (isUnit_of_dvd_one d)
  · intro h
    exact ⟨F,inferInstance,RingHom.id _,f,hf.natDegree_pos,by simp,by simpa using h⟩
  · intro hg na
    have nd : ¬ f ∣ g := by
      rintro ⟨b,hb⟩
      have u := (hg.isUnit_or_isUnit hb).resolve_left hf.not_isUnit
      exact na ⟨u.unit,hb.symm⟩
    exact ⟨hf.isRelPrime_iff_not_dvd.mpr nd,mt roots.mp nd⟩

theorem identify {E : Type v} [Field E] [Algebra F E] (a : E)
    {f : F[X]} (hm : f.Monic) (hi : Irreducible f) (h : aeval a f = 0) : f = minpoly F a := by
  have ia : IsIntegral F a := ⟨f,hm,h⟩
  have div : f ∣ minpoly F a := by
    by_contra nd
    apply exclude (hi.isRelPrime_iff_not_dvd.mpr nd) (algebraMap F E) a
    simp only [eval_map_algebraMap, h, minpoly.aeval,and_self]
  exact (eq_of_monic_of_dvd_of_natDegree_le hm (minpoly.monic ia) div
    (natDegree_le_natDegree (minpoly.min F a hm h))).symm

end
end Arche.RootCopy
