import Arche.Lessons.Rings.DivisorDuality

namespace Arche.Rings.EvenLinear
open Polynomial DivisorDuality
noncomputable section

def S : Subring ℤ[X] where
  carrier := {p | 2 ∣ p.coeff 1}
  one_mem' := by change (2:ℤ) ∣ (1:ℤ[X]).coeff 1; simp [coeff_one]
  zero_mem' := by change (2:ℤ) ∣ (0:ℤ[X]).coeff 1; simp
  add_mem' {p q} hp hq := by
    change (2:ℤ) ∣ (p+q).coeff 1
    rw [coeff_add]; exact dvd_add hp hq
  neg_mem' {p} hp := by
    change (2:ℤ) ∣ (-p).coeff 1
    rw [coeff_neg]; exact dvd_neg.mpr hp
  mul_mem' {p q} hp hq := by
    change (2:ℤ) ∣ (p*q).coeff 1
    rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
    simp only [Finset.sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ × ℕ))),Finset.sum_singleton]
    exact dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_left hp _)

def a : S := ⟨C 2,by change (2:ℤ) ∣ (C 2).coeff 1; simp⟩
def b : S := ⟨C 2 * X,by change (2:ℤ) ∣ (C (2:ℤ) * X).coeff 1; simp⟩
def x2 : S := ⟨X^2,by change (2:ℤ) ∣ (X^2).coeff 1; simp [coeff_X_pow]⟩
def x3 : S := ⟨X^3,by change (2:ℤ) ∣ (X^3).coeff 1; simp [coeff_X_pow]⟩

theorem pair {p q : ℤ[X]} (h : p*q = C 4) :
    ∃ r s : ℤ, p=C r ∧ q=C s ∧ r*s=4 := by
  have K {f : ℤ[X]} (d : f ∣ C (4:ℤ)) : f=C (f.coeff 0) := by
    have H := natDegree_le_of_dvd d (by simp)
    exact eq_C_of_natDegree_eq_zero (by simpa using H)
  have P := K (show p ∣ C (4:ℤ) from ⟨q,h.symm⟩)
  have Q := K (show q ∣ C (4:ℤ) from ⟨p,by rw [mul_comm,h]⟩)
  exact ⟨_,_,P,Q,C_injective (by rw [map_mul,← P,← Q,h])⟩

theorem options {r s : ℤ} (h : r*s=4) (e : 2 ∣ r) :
    (r=2 ∧ s=2) ∨ (r= -2 ∧ s= -2) ∨ (r=4 ∧ s=1) ∨ (r= -4 ∧ s= -1) := by
  have t := Int.natAbs_le_of_dvd_ne_zero (show r ∣ 4 from ⟨s,h.symm⟩) (by decide)
  have lo : -4 ≤ r := by omega
  have hi : r ≤ 4 := by omega
  interval_cases r <;> omega

theorem prodVal : (a*b).val=C 4 * X := by
  change C (2:ℤ)*(C 2 * X)=C 4 * X
  rw [← mul_assoc,← map_mul]; norm_num

def Listed (d : S) := d=1 ∨ d= -1 ∨ d=a ∨ d= -a ∨ d=b ∨ d= -b ∨ d=a*b ∨ d= -(a*b)

theorem oneSide {p q : S} (e : p*q=a*b) (k : X ∣ p.val) :
    (p=b ∧ q=a) ∨ (p= -b ∧ q= -a) ∨ (p=a*b ∧ q=1) ∨ (p= -(a*b) ∧ q= -1) := by
  obtain ⟨t,ht⟩ := k
  have eq : p.val*q.val=C 4 * X := (congrArg Subtype.val e).trans prodVal
  have h : t*q.val=C 4 := mul_left_cancel₀ (X_ne_zero (R:=ℤ)) (by
    rw [← mul_assoc,← ht,eq,mul_comm])
  obtain ⟨r,s,hr,hs,hrs⟩ := pair h
  have even : (2:ℤ) ∣ p.val.coeff 1 := p.property
  rw [ht,hr,mul_comm] at even
  have ev : 2 ∣ r := by simpa using even
  rw [hr,mul_comm] at ht
  rcases options hrs ev with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨Subtype.ext ht,Subtype.ext hs⟩
  · exact Or.inr (Or.inl ⟨Subtype.ext (by rw [ht,map_neg,neg_mul];rfl),
      Subtype.ext (by rw [hs,map_neg];rfl)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext (ht.trans prodVal.symm),
      Subtype.ext (by rw [hs,map_one];rfl)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext (by rw [ht,map_neg,neg_mul,←prodVal];rfl),
      Subtype.ext (by rw [hs,map_neg,map_one];rfl)⟩))

theorem divisors (d : S) : d ∣ a*b ↔ Listed d := by
  constructor
  · rintro ⟨q,hq⟩
    have h : X ∣ d.val*q.val := by
      change X ∣ (d*q).val
      rw [←hq,prodVal]; exact dvd_mul_left _ _
    unfold Listed
    rcases prime_X.dvd_or_dvd h with k|k
    · have H := oneSide hq.symm k; tauto
    · have H := oneSide ((mul_comm q d).trans hq.symm) k; tauto
  · intro l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem apart : ¬ a ∣ b ∧ ¬ b ∣ a := by
  constructor
  · rintro ⟨t,ht⟩
    have h : C (2:ℤ) * X = C 2 * t.val := congrArg Subtype.val ht
    have e : (2:ℤ) ∣ t.val.coeff 1 := t.property
    rw [← mul_left_cancel₀ (by simp : C (2:ℤ) ≠ 0) h] at e
    simp at e
  · rintro ⟨t,ht⟩
    have h : C (2:ℤ) = C 2 * X * t.val := congrArg Subtype.val ht
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [mul_assoc] at this

theorem irreduciblePair : Irreducible a ∧ Irreducible b := by
  have work (x y : S) (n : ¬x ∣ y) (m : ¬y ∣ x)
      (cases : ∀ d, d ∣ x → IsUnit d ∨ x ∣ d) : Irreducible x := by
    refine ⟨fun h => n h.dvd,?_⟩
    intro d t e
    rcases cases d ⟨t,e⟩ with u|dv
    · exact Or.inl u
    · have h : x ≠ 0 := by intro z; apply m; rw [z]; exact dvd_zero _
      obtain ⟨s,hs⟩ := dv
      have inv : t*s=1 := mul_left_cancel₀ h (by
        calc
          x*(t*s) = (x*s)*t := by ring
          _ = x*1 := by rw [← hs,← e,mul_one])
      exact Or.inr ⟨⟨t,s,inv,by rw [mul_comm,inv]⟩,rfl⟩
  constructor
  · apply work a b apart.1 apart.2
    intro d hd
    have nd : ¬b ∣ d := fun k => apart.2 (k.trans hd)
    rcases (divisors d).mp (hd.trans (dvd_mul_right _ b)) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
  · apply work b a apart.2 apart.1
    intro d hd
    have nd : ¬a ∣ d := fun k => apart.1 (k.trans hd)
    rcases (divisors d).mp (hd.trans (dvd_mul_left _ a)) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem classification :
    IsDomain S ∧ (Irreducible a ∧ Irreducible b) ∧ G a b 1 ∧ Relative a b ∧ (∀ d, d ∣ a*b ↔ Listed d) ∧
    (∀ m, Bound a b m ↔ m=a*b ∨ m= -(a*b)) ∧ Least a b (a*b) ∧ Least a b (-(a*b)) ∧
    CM a b (a*x3) ∧ ¬ a*b ∣ a*x3 ∧ ¬ ∃ m, L a b m := by
  have rel : Relative a b := by
    intro d h
    exact irreduciblePair.1.isRelPrime_iff_not_dvd.mpr apart.1 h.1 h.2
  have bounds (m : S) : Bound a b m ↔ m=a*b ∨ m= -(a*b) := by
    constructor
    · intro h
      have noA : ¬ m ∣ a := fun k => apart.2 (h.1.2.trans k)
      have noB : ¬ m ∣ b := fun k => apart.1 (h.1.1.trans k)
      rcases (divisors m).mp h.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
    · rintro (rfl|rfl) <;> simp [Bound,CM]
  have cm : CM a b (a*x3) := by
    refine ⟨dvd_mul_right _ _,⟨x2,Subtype.ext ?_⟩⟩
    change C (2:ℤ) * X^3=C 2 * X * X^2
    ring
  have no : ¬ a*b ∣ a*x3 := by
    rintro ⟨q,hq⟩
    have h : C (2:ℤ) * X^3 = C 4 * X * q.val := by
      rw [←prodVal]; exact congrArg Subtype.val hq
    have e := congrArg (fun p : ℤ[X] => p.coeff 3) h
    simp [mul_assoc,coeff_X_mul,coeff_X_pow] at e
    omega
  refine ⟨inferInstance,irreduciblePair,⟨⟨one_dvd _,one_dvd _⟩,fun d h => (rel d h).dvd⟩,rel,divisors,bounds,
    ⟨(bounds _).mpr (Or.inl rfl),?_⟩,⟨(bounds _).mpr (Or.inr rfl),?_⟩,cm,no,?_⟩
  · intro m h
    rcases (bounds m).mp h with rfl|rfl <;> simp
  · intro m h
    rcases (bounds m).mp h with rfl|rfl <;> simp
  · rintro ⟨m,hm⟩
    have d := hm.2 _ cm
    rcases (bounds m).mp ⟨hm.1,hm.2 _ ⟨dvd_mul_right a b,dvd_mul_left b a⟩⟩ with rfl|rfl
    · exact no d
    · exact no (neg_dvd.mp d)

theorem restrictedCounterexample :
    IsDomain S ∧ Least a b (a*b) ∧ ¬ L a b (a*b) := by
  obtain ⟨dom, _, _, _, _, _, least, _, cm, obstruction, _⟩ := classification
  exact ⟨dom, least, fun h => obstruction (h.2 _ cm)⟩

end
end Arche.Rings.EvenLinear
