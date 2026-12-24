import Arche.Lessons.Rings.MonicGCD
namespace Arche.MonicGCD
open Polynomial
noncomputable section
open scoped Classical
variable {F E : Type*} [Field F] [Field E]

def Common (f g : F[X]) := ∃ t, 0 < t.natDegree ∧ t ∣ f ∧ t ∣ g

theorem positive {f g : F[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    Common f g ↔ 0 < (d f g).natDegree := by
  have u := universal f g
  exact ⟨fun ⟨_,p,a,b⟩ => p.trans_le (natDegree_le_of_dvd (u.2.2 _ a b) (nz h)),
    fun p => ⟨_,p,u.1,u.2.1⟩⟩

theorem allZero (F : Type*) [Field F] : Common (0:F[X]) 0 :=
  ⟨X, by simp,dvd_zero _,dvd_zero _⟩

theorem invariant (i : F →+* E) (f g : F[X]) :
    Common (f.map i) (g.map i) ↔ Common f g := by
  by_cases z : f = 0 ∧ g = 0
  · obtain ⟨rfl,rfl⟩ := z
    simp [allZero]
  have h : f ≠ 0 ∨ g ≠ 0 := not_and_or.mp z
  have e : f.map i ≠ 0 ∨ g.map i ≠ 0 := h.imp map_ne_zero map_ne_zero
  rw [positive e, positive h, ← extend, natDegree_map_eq_of_injective i.injective]

theorem relative (f g : F[X]) : ¬ Common f g ↔ d f g = 1 := by
  by_cases z : f = 0 ∧ g = 0
  · obtain ⟨rfl,rfl⟩ := z
    simp [allZero,(bothZero F).1]
  have h : f ≠ 0 ∨ g ≠ 0 := not_and_or.mp z
  rw [positive h]
  constructor
  · intro hn
    obtain ⟨c,e⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    have t := (monic h).leadingCoeff
    rw [← e,leadingCoeff_C] at t
    rw [← e,t,map_one]
  · intro eq
    simp [eq]

theorem bezout (f g : F[X]) :
    (¬ Common f g ↔ ∃ a b, a*f+b*g = 1) ∧
    (¬ Common f g ↔ ∃ a b : (coeffField f g)[X],
       a.map (coeffField f g).subtype*f + b.map (coeffField f g).subtype*g = 1) := by
  have forward : ¬ Common f g → ∃ a b : (coeffField f g)[X],
       a.map (coeffField f g).subtype*f + b.map (coeffField f g).subtype*g = 1 := by
    intro ht
    obtain ⟨_,_,a,b,_,_,_,_,e⟩ := descend f g
    exact ⟨a,b,e.trans ((relative f g).mp ht)⟩
  have back : (∃ a b, a*f+b*g = 1) → ¬ Common f g := by
    rintro ⟨a,b,e⟩ ⟨t,p,u,v⟩
    have dt : t ∣ 1 := e ▸ dvd_add (dvd_mul_of_dvd_right u a) (dvd_mul_of_dvd_right v b)
    have k := natDegree_le_of_dvd dt one_ne_zero
    simp at k
    omega
  exact ⟨⟨fun h => by obtain ⟨a,b,e⟩ := forward h; exact ⟨_,_,e⟩,back⟩,
    ⟨forward,fun ⟨a,b,e⟩ => back ⟨_,_,e⟩⟩⟩

theorem coefficients (f g : F[X]) :
    let K := coeffField f g
    (∀ n, f.coeff n ∈ K) ∧ (∀ n, g.coeff n ∈ K) ∧
    (∀ L : Subfield F, (∀ n, f.coeff n ∈ L) → (∀ n, g.coeff n ∈ L) → K ≤ L) ∧
    (∀ n, (d f g).coeff n ∈ K) ∧
    ∃ r s a b : K[X], r.map K.subtype = f ∧ s.map K.subtype = g ∧
      (d r s).map K.subtype = d f g ∧ a*r+b*s = d r s ∧
      a.map K.subtype*f + b.map K.subtype*g = d f g := by
  obtain ⟨left,right,least⟩ := smallest f g
  refine ⟨left,right,least,?_,descend f g⟩
  obtain ⟨r,s,_,_,_,_,e,_,_⟩ := descend f g
  intro n
  rw [← e, coeff_map]
  exact ((d r s).coeff n).property

theorem relativeField (i : F →+* E) (f g : F[X]) :
    (¬ Common f g ↔ d f g = 1) ∧ (¬ Common (f.map i) (g.map i) ↔ ¬ Common f g) :=
  ⟨relative f g,not_congr (invariant i f g)⟩

def Relation (p q : F[X]) := ∃ a b : F[X], a ≠ 0 ∧ b ≠ 0 ∧
    a.degree < q.degree ∧ b.degree < p.degree ∧ a*p+b*q = 0

theorem bounded {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    Relation p q ↔ Common p q := by
  constructor
  · rintro ⟨a,b,na,_,lt,_,eq⟩
    by_contra h
    obtain ⟨u,v,e⟩ := (bezout p q).1.mp h
    have div : q ∣ a := by
      refine ⟨a*v-u*b,?_⟩
      calc
        a = a*(u*p+v*q)-u*(a*p+b*q) := by rw [eq,e];ring
        _ = q*(a*v-u*b) := by ring
    exact (not_le.mpr lt) (degree_le_of_dvd div na)
  · rintro ⟨t,ht,⟨r,er⟩,⟨s,es⟩⟩
    subst p; subst q
    have nr := right_ne_zero_of_mul hp
    have ns := right_ne_zero_of_mul hq
    have nt := left_ne_zero_of_mul hp
    refine ⟨s,-r,ns,neg_ne_zero.mpr nr,degree_lt_degree ?_,degree_lt_degree ?_,by ring⟩
    · rw [natDegree_mul nt ns]; omega
    · rw [natDegree_neg,natDegree_mul nt nr]; omega

theorem zeroRelation (F : Type*) [Field F] :
    (X : F[X]) ≠ 0 ∧ 0 < (X : F[X]).degree ∧
    (∀ b : F[X], b * X = 0 → b = 0) ∧ Common (0 : F[X]) X ∧ ¬ Relation (0:F[X]) X := by
  refine ⟨X_ne_zero,by simp,fun _ e => (mul_eq_zero.mp e).resolve_right X_ne_zero,
    ⟨X,by simp,dvd_zero _,dvd_rfl⟩,?_⟩
  rintro ⟨a,b,_,_,_,lt,_⟩
  simp at lt

end
end Arche.MonicGCD
