import Arche.Lessons.Rings.RootCopy

set_option autoImplicit false
namespace Arche.RootCopy
open Polynomial
noncomputable section
open scoped Classical
universe u v
variable {F : Type u} [Field F]

theorem splitOne (p : F[X]) :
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

theorem splitFamily (ps : List F[X]) :
    ∃ (L : Type u) (_ : Field L) (i : F →+* L), ∀ p ∈ ps, (p.map i).Splits := by
  induction ps with
  | nil => exact ⟨F,inferInstance,RingHom.id _,by simp⟩
  | cons p ps ih =>
    obtain ⟨L,_,i,older⟩ := ih
    obtain ⟨M,_,j,new⟩ := splitOne (p.map i)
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

theorem common (f g : F[X]) (h : f ≠ 0 ∨ g ≠ 0) :
    IsRelPrime f g ↔ ¬ Shared f g := by
  constructor
  · rintro cop ⟨_,_,i,a,ha⟩
    exact exclude cop i a ha
  intro none t tf tg
  obtain ⟨E,_,i,split⟩ := splitFamily [f,g]
  have st : (t.map i).Splits := by
    rcases h with hf | hg
    · exact (split f (by simp)).of_dvd (map_ne_zero hf) (map_dvd i tf)
    exact (split g (by simp)).of_dvd (map_ne_zero hg) (map_dvd i tg)
  by_contra nu
  have deg : (t.map i).degree ≠ 0 :=
    fun e => nu ((isUnit_map i).mp (isUnit_iff_degree_eq_zero.mpr e))
  obtain ⟨a,ha⟩ := st.exists_eval_eq_zero deg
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
      exact (common f g (Or.inl hf.ne_zero)).mp (hf.isRelPrime_iff_not_dvd.mpr h) s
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

end
end Arche.RootCopy
