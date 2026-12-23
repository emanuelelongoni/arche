import Mathlib

namespace Arche.Lessons.SumsOfSquares.Which

def Rep (n : ℕ) := ∃ x y : ℤ, (n : ℤ) = x^2+y^2

/-- nt.squares.which.proof (a) -/
theorem both {q : ℕ} (hq : q.Prime) (hm : q % 4 = 3) {x y : ℤ}
    (hd : (q : ℤ) ∣ x^2+y^2) : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
  let : Fact q.Prime := ⟨hq⟩
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at e
  have hy : (y : ZMod q) = 0 := by
    by_contra hn
    let z := (y : ZMod q)⁻¹
    have hz : (y : ZMod q)*z = 1 := mul_inv_cancel₀ hn
    have sq : IsSquare (-1 : ZMod q) := by
      refine ⟨x*z, ?_⟩
      linear_combination -z^2*e + ((y : ZMod q)*z+1)*hz
    exact ZMod.exists_sq_eq_neg_one_iff.mp sq hm
  have hx : (x : ZMod q) = 0 := by simpa [hy] using e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy⟩

lemma evenExp {q : ℕ} (hq : q.Prime) (hm : q % 4 = 3) (n : ℕ)
    (hn : 0 < n) (hr : Rep n) : Even (n.factorization q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : q ∣ n
    · obtain ⟨x,y,e⟩ := hr
      have d := Int.natCast_dvd_natCast.mpr hd
      rw [e] at d
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := both hq hm d
      let k := a.natAbs^2+b.natAbs^2
      have ek : (k : ℤ) = a^2+b^2 := by simp [k]
      have en : n = q^2*k := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [ek]
        linear_combination e
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at en; omega)
      have lt : k < n := by
        rw [en]
        exact lt_mul_of_one_lt_left hk (by have := hq.one_lt; nlinarith)
      have ev := ih k lt hk ⟨a,b,ek⟩
      rw [en,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hk.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hq.factorization_self]
      rw [Nat.even_iff] at ev ⊢
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

lemma product (s : Finset ℕ) (hs : ∀ p ∈ s, Rep p) : Rep (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨x,y,h⟩ := hs p (by simp)
    obtain ⟨a,b,k⟩ := ih (fun q hq => hs q (by simp [hq]))
    rw [Finset.prod_insert hp]
    unfold Rep
    rw [Nat.cast_mul]
    exact sq_add_sq_mul h k

/-- nt.squares.which.proof (b) -/
theorem which {n : ℕ} (hn : 0 < n) :
    Rep n ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q) := by
  refine ⟨fun hr q hq hm => evenExp hq hm n hn hr, ?_⟩
  intro he
  obtain ⟨m,k,rfl,hk⟩ := exists_sq_mul_squarefree n
  have nz := Nat.ne_of_gt hn
  have good (q : ℕ) (hq : q ∈ k.primeFactors) : Rep q := by
    have prime := Nat.prime_of_mem_primeFactors hq
    have oddExp := Nat.factorization_eq_one_of_squarefree hk prime (Nat.dvd_of_mem_primeFactors hq)
    have notThree : q % 4 ≠ 3 := by
      intro hm
      have ev := he q prime hm
      rw [Nat.factorization_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,oddExp,Nat.even_iff] at ev
      omega
    rcases prime.eq_two_or_odd with rfl|ho
    · exact ⟨1,1,by norm_num⟩
    have one : q % 4 = 1 := by omega
    let : Fact q.Prime := ⟨prime⟩
    obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
    exact ⟨a,b,by exact_mod_cast e.symm⟩
  have rep := product k.primeFactors good
  rw [Nat.prod_primeFactors_of_squarefree hk] at rep
  obtain ⟨a,b,e⟩ := rep
  exact ⟨m*a,m*b,by push_cast; rw [e]; ring⟩

lemma obstruct {n q : ℕ} (hn : 0 < n) (hp : q.Prime) (hm : q % 4 = 3)
    (hd : q ∣ n) (hs : ¬ q^2 ∣ n) : ¬ Rep n := by
  intro hr
  have ev := (which hn).mp hr q hp hm
  obtain ⟨k,rfl⟩ := hd
  have nd : ¬ q ∣ k := by
    intro d
    exact hs (by rw [sq]; exact mul_dvd_mul_left q d)
  rw [Nat.factorization_mul hp.ne_zero (right_ne_zero_of_mul hn.ne'),Finsupp.add_apply,
    hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd nd,Nat.even_iff] at ev
  omega

/-- nt.squares.eg-which -/
theorem five : ¬ Rep 2023 ∧ ¬ Rep 2024 ∧ ¬ Rep 2027 ∧ Rep 2025 ∧ Rep 2026 ∧
    (2025 : ℤ) = 45^2+0^2 ∧ (2025 : ℤ) = 27^2+36^2 ∧ (2026 : ℤ) = 1^2+45^2 := by
  have factors : 2023 = 7*17^2 ∧ 2024 = 2^3*11*23 ∧ 2025 = 3^4*5^2 ∧
      2026 = 2*1013 ∧ Nat.Prime 2027 := by norm_num
  have h₁ := obstruct (n := 2023) (q := 7) (by decide) (by norm_num) rfl (by decide) (by decide)
  have h₂ := obstruct (n := 2024) (q := 11) (by decide) (by norm_num) rfl (by decide) (by decide)
  have h₃ := obstruct (n := 2027) (q := 2027) (by decide) factors.2.2.2.2 rfl (by decide) (by decide)
  have also23 := obstruct (n := 2024) (q := 23) (by decide) (by norm_num) rfl (by decide) (by decide)
  have primes : Nat.Prime 17 ∧ Nat.Prime 23 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
      Nat.Prime 1013 ∧ 1013 % 4 = 1 := by norm_num
  have exp3 : Nat.factorization 2025 3 = 4 := by
    rw [factors.2.2.1,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,primes.2.2.1.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5^2)]
  have base : (25 : ℤ) = 3^2+4^2 := by norm_num
  have scale : (2025 : ℤ) = (9*3)^2+(9*4)^2 := by linear_combination 81*base
  have primeRep : (1013 : ℤ) = 22^2+23^2 := by norm_num
  have mult : (2026 : ℤ) = (22-23)^2+(23+22)^2 := by linear_combination 2*primeRep
  exact ⟨h₁,h₂,h₃,⟨27,36,scale⟩,⟨22-23,23+22,mult⟩,by norm_num,scale,by norm_num⟩

def Hyp (c : ℕ) := ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x^2+y^2 = (c : ℤ)^2
def Good (c : ℕ) := ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ c

lemma construct {c : ℕ} (hc : 0 < c) (hg : Good c) : Hyp c := by
  obtain ⟨p,hp,hm,k,rfl⟩ := hg
  have hk : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul hc.ne')
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, b ≤ a ∧ a^2+b^2 = p := by
    rcases le_total v u with h|h
    · exact ⟨u,v,h,e⟩
    · exact ⟨v,u,h,by rw [add_comm,e]⟩
  have hb : 0 < b := by
    by_contra! h
    have ep : a^2 = p := by simpa [show b = 0 by omega] using he
    have ef := hp.factorization_self
    rw [← ep,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ef
    omega
  have lt : b < a := by
    by_contra! h
    rw [show a = b by omega] at he
    omega
  have h₁ : 0 < (b : ℤ) := by omega
  have h₂ : (b : ℤ) < a := by omega
  have ha : 0 < (a : ℤ) := by omega
  have h₃ : 0 < (a : ℤ)^2-b^2 := by nlinarith
  have ep : (a : ℤ)^2+b^2 = p := by exact_mod_cast he
  refine ⟨k*((a : ℤ)^2-b^2),2*(k : ℤ)*a*b,mul_pos hk h₃,by positivity,?_⟩
  push_cast
  rw [← ep]
  ring

lemma descend (c : ℕ) (hc : 0 < c) (hr : Hyp c) : Good c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    obtain ⟨x,y,hx,hy,e⟩ := hr
    have ne : c ≠ 1 := by intro h; rw [h] at e; norm_num at e; nlinarith
    obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd ne
    by_cases hm : q % 4 = 1
    · exact ⟨q,hq,hm,dvd_mul_right _ _⟩
    push_cast at e
    have div : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
      rcases hq.eq_two_or_odd with rfl|ho
      · norm_num at e ⊢
        have eq : x^2+y^2 = 4*(k : ℤ)^2 := by linear_combination e
        have := Int.sq_emod_four x
        have := Int.sq_emod_four y
        omega
      · apply both hq (by omega)
        rw [e]
        exact dvd_pow (dvd_mul_right _ _) (by decide)
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := div
    have pos : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hc.ne')
    have lt := lt_mul_of_one_lt_left pos hq.one_lt
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    have small : Hyp k := by
      refine ⟨a,b,pos_of_mul_pos_right hx hq'.le,pos_of_mul_pos_right hy hq'.le,?_⟩
      apply mul_left_cancel₀ (show (q : ℤ)^2 ≠ 0 by positivity)
      linear_combination e
    obtain ⟨p,hp,h,d⟩ := ih k lt pos small
    exact ⟨p,hp,h,dvd_mul_of_dvd_right d q⟩

/-- x.nt.squares.hypotenuses.solution -/
theorem hypotenuses {c : ℕ} (hc : 0 < c) : Hyp c ↔ Good c :=
  ⟨descend c hc,construct hc⟩

/-- x.nt.squares.hypotenuses.solution, the initial segment. -/
theorem first {c : ℕ} (hc : 0 < c) (hu : c ≤ 20) :
    Hyp c ↔ c = 5 ∨ c = 10 ∨ c = 13 ∨ c = 15 ∨ c = 17 ∨ c = 20 := by
  rw [hypotenuses hc]
  constructor
  · rintro ⟨p,hp,hm,hd⟩
    have le := (Nat.le_of_dvd hc hd).trans hu
    have lo := hp.two_le
    interval_cases p <;> try omega
    norm_num at hp
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨5,by norm_num,rfl,by decide⟩
    · exact ⟨5,by norm_num,rfl,by decide⟩
    · exact ⟨13,by norm_num,rfl,by decide⟩
    · exact ⟨5,by norm_num,rfl,by decide⟩
    · exact ⟨17,by norm_num,rfl,by decide⟩
    · exact ⟨5,by norm_num,rfl,by decide⟩

/-- nt.squares.which.proof, both parts. -/
theorem criterion :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → ∀ x y : ℤ,
      (q : ℤ) ∣ x^2+y^2 → (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y) ∧
    (∀ n : ℕ, 0 < n → (Rep n ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q))) :=
  ⟨fun _ hp hm _ _ => both hp hm, fun _ hn => which hn⟩

/-- x.nt.squares.hypotenuses.solution, classification and initial segment. -/
theorem triangles (c : ℕ) (hc : 0 < c) :
    (Hyp c ↔ Good c) ∧ (c ≤ 20 →
      (Hyp c ↔ c = 5 ∨ c = 10 ∨ c = 13 ∨ c = 15 ∨ c = 17 ∨ c = 20)) :=
  ⟨hypotenuses hc,first hc⟩

end Arche.Lessons.SumsOfSquares.Which
