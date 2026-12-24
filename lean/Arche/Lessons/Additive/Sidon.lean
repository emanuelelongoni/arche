import Mathlib
open Finset Real
namespace Arche.Lessons.Additive.Sidon

def Sid (A : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
  a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

lemma dist {A : Finset ℕ} (h : Sid A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ne : a ≠ b) (eq : a+d=c+b) : a=c ∧ b=d := by
  rcases h a ha d hd c hc b hb eq with p|p <;> omega

-- t is the right endpoint, so offsets run from zero to u-1.
def W (A : Finset ℕ) (u t : ℕ) := A.filter fun x => x ≤ t ∧ t < x+u

lemma windows {A : Finset ℕ} {N : ℕ} (sub : A ⊆ Icc 1 N) (h : Sid A) (u : ℕ) :
    (u * #A)^2 ≤ (N+u)*(u * #A + u^2) := by
  let T := Ico 1 (N+u)
  let w := W A u
  have total : ∑ t ∈ T, #(w t) = u * #A := by
    rw [← card_sigma,← card_range u,← card_product]
    apply card_bij (fun p _ => (p.1-p.2,p.2))
    · simp only [mem_sigma,w,W,mem_filter,mem_product,mem_range]
      grind
    · rintro ⟨t,a⟩ ha ⟨s,b⟩ hb e
      simp only [mem_sigma,w,W,mem_filter,Prod.mk.injEq] at *
      congr 1 <;> omega
    · rintro ⟨i,a⟩ p
      obtain ⟨l,m⟩ := mem_Icc.mp (sub (mem_product.mp p).2)
      refine ⟨⟨a+i,a⟩,?_,by simp⟩
      simp only [T,mem_Ico,mem_product,mem_range,mem_sigma,w,W,mem_filter] at *
      grind
  -- For a distance δ the u-δ placements are precisely the offset pairs
  -- with that difference. Count both orientations.
  have pairs : #(T.sigma fun t => (w t).offDiag) ≤ #(range u).offDiag := by
    apply card_le_card_of_injOn (fun p => (p.1-p.2.1,p.1-p.2.2))
    · rintro ⟨t,a,b⟩ m
      simp only [mem_coe,mem_sigma,w,W,mem_offDiag,mem_filter,mem_range] at *
      omega
    · rintro ⟨t,a,b⟩ m ⟨s,c,d⟩ n e
      simp only [mem_coe,mem_sigma,w,W,mem_offDiag,mem_filter,Prod.mk.injEq] at *
      obtain ⟨rfl,rfl⟩ := dist h m.2.1.1 m.2.2.1.1 n.2.1.1 n.2.2.1.1 m.2.2.2 (by omega)
      have : t=s := by omega
      subst s
      rfl
  have squares : ∑ t ∈ T, #(w t)^2 ≤ u * #A + u^2 := by
    have e : ∀ t, #(w t)^2 = #(w t) + #(w t).offDiag := by
      intro t
      rw [offDiag_card,sq]
      have := Nat.le_mul_self #(w t)
      omega
    simp_rw [e]
    rw [sum_add_distrib,total]
    rw [card_sigma,offDiag_card,card_range] at pairs
    exact Nat.add_le_add_left (pairs.trans (by rw [sq]; omega)) _
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) (fun t => #(w t))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,total] at cs
  exact cs.trans (Nat.mul_le_mul (by simp [T]) squares)

lemma rough {A : Finset ℕ} {N : ℕ} (sub : A ⊆ Icc 1 N) (h : Sid A) :
    (#A : ℝ) ≤ 2 * √N := by
  have cnt : #A.offDiag ≤ #(Ico 1 (2*N)) := by
    apply card_le_card_of_injOn (fun p => p.1+N-p.2)
    · rintro ⟨a,b⟩ m
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp m
      have := mem_Icc.mp (sub ha)
      have := mem_Icc.mp (sub hb)
      exact mem_Ico.mpr (by dsimp; omega)
    · rintro ⟨a,b⟩ m ⟨c,d⟩ n e
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp m
      obtain ⟨hc,hd,_⟩ := mem_offDiag.mp n
      have := mem_Icc.mp (sub hb)
      have := mem_Icc.mp (sub hd)
      obtain ⟨rfl,rfl⟩ := dist h ha hb hc hd ne (by dsimp at *; omega)
      rfl
  rw [offDiag_card,Nat.card_Ico] at cnt
  have k := card_le_card sub
  simp at k
  have l : (#A : ℝ)^2 ≤ 4*N := by exact_mod_cast (show #A^2 ≤ 4*N by rw [sq]; omega)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N),Real.sqrt_nonneg (N:ℝ)]

/-- nt.additive.sidon.proof (a), fourth root written as two square roots. -/
theorem bound {A : Finset ℕ} {N : ℕ} (sub : A ⊆ Icc 1 N) (h : Sid A) :
    (#A : ℝ) ≤ √N + 2 * √(√N) := by
  have r := rough sub h
  by_cases z : N = 0
  · simpa [z] using r
  let x := √(√(N:ℝ))
  have p : 0 < x := by unfold x; positivity
  have e : x^2 = √N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have f : x^4 = N := by rw [show 4 = 2*2 by rfl,pow_mul,e,Real.sq_sqrt (by positivity)]
  have l : 1 ≤ x := by
    have q : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr q)
  let u := ⌈x^3⌉₊
  have lo : x^3 ≤ (u:ℝ) := Nat.le_ceil _
  have up : (u:ℝ) ≤ 2*x^3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x^3 by positivity)
    unfold u
    linarith [one_le_pow₀ l (n := 3)]
  have pu : (0:ℝ) < u := lt_of_lt_of_le (by positivity) lo
  have a : (N:ℝ)+u ≤ x^3*(x+2) := by linarith
  have b : ((u:ℝ)*#A + u^2)*x ≤ (u:ℝ)^2*(x+2) := by
    have k : (#A:ℝ)*x ≤ 2*u := by nlinarith [mul_le_mul_of_nonneg_right r p.le]
    nlinarith [mul_le_mul_of_nonneg_left k pu.le]
  have w : ((u:ℝ)*#A)^2 ≤ ((N:ℝ)+u)*(u*#A + (u:ℝ)^2) := by
    exact_mod_cast windows sub h u
  have q : ((u:ℝ)*#A)^2*x ≤ x^3*(x+2)*((u:ℝ)^2*(x+2)) := by
    apply (mul_le_mul_of_nonneg_right w p.le).trans
    rw [mul_assoc]
    exact mul_le_mul a b (by positivity) (by positivity)
  have sqle : (#A:ℝ)^2 ≤ (x^2+2*x)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ)^2*x by positivity)
    linarith
  rw [← e,Real.sqrt_sq p.le]
  change (#A:ℝ) ≤ x^2+2*x
  nlinarith

def code (p i : ℕ) := 2*p*i + i^2%p

lemma blocks {q a b c d : ℕ} (hb : b < q) (hd : d < q)
    (e : q*a+b=q*c+d) : a=c ∧ b=d := by
  have ac : a=c := by
    rcases lt_trichotomy a c with h|h|h
    · nlinarith [Nat.mul_le_mul_left q h]
    · exact h
    · nlinarith [Nat.mul_le_mul_left q h]
  subst c
  exact ⟨rfl,by omega⟩

lemma roots {K : Type} [Field K] {a b c d : K} (two : (2:K) ≠ 0)
    (s : a+b=c+d) (q : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have prod : a*b=c*d := by
    apply mul_left_cancel₀ two
    linear_combination (a+b+c+d)*s - q
  have root : (a-c)*(a-d)=0 := by linear_combination a*s - prod
  rcases mul_eq_zero.mp root with l|l
  · exact Or.inl ⟨sub_eq_zero.mp l,by linear_combination s - l⟩
  · exact Or.inr ⟨sub_eq_zero.mp l,by linear_combination s - l⟩

/-- nt.additive.sidon.proof (b), recover the sum and product over the prime field. -/
theorem exampleSet (p : ℕ) (hp : Nat.Prime p) (odd : Odd p) :
    let A := (range p).image (code p);
    #A = p ∧ A ⊆ Ico 0 (2*p^2) ∧ Sid A := by
  let : Fact p.Prime := ⟨hp⟩
  have rem (i : ℕ) := Nat.mod_lt (i^2) hp.pos
  have big : 2 < p := by
    obtain ⟨k,e⟩ := odd
    have := hp.two_le
    omega
  have two : (2 : ZMod p) ≠ 0 := by
    have v : ((↑(2:ℕ) : ZMod p)).val = 2 := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt big]
    norm_num at v
    intro e
    simp [e] at v
  have liftEq {a b : ℕ} (ha : a ∈ range p) (hb : b ∈ range p)
      (e : (a : ZMod p) = b) : a=b := by
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using congrArg ZMod.val e
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i _ j _ e
    exact (blocks (q := 2*p) (b := i^2%p) (d := j^2%p)
      (by have := rem i; omega) (by have := rem j; omega) e).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_Ico.mpr ⟨by omega,?_⟩
    unfold code
    nlinarith [Nat.mul_le_mul_left (2*p) (mem_range.mp hi),rem i]
  · intro a ha b hb c hc d hd eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
    unfold code at eq
    obtain ⟨s,r⟩ := blocks (q := 2*p) (a := i+j) (c := k+l)
      (b := i^2%p+j^2%p) (d := k^2%p+l^2%p)
      (by have := rem i; have := rem j; omega) (by have := rem k; have := rem l; omega)
      (by linarith)
    have S := congrArg (Nat.cast : ℕ → ZMod p) s
    have R := congrArg (Nat.cast : ℕ → ZMod p) r
    simp only [Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow] at S R
    rcases roots two S R with e|e
    · rw [liftEq hi hk e.1,liftEq hj hl e.2]
      simp
    · rw [liftEq hi hl e.1,liftEq hj hk e.2]
      simp

/-- nt.additive.sidon.proof, both the upper bound and the prime construction. -/
theorem sidon :
    (∀ (A : Finset ℕ) (N : ℕ), A ⊆ Icc 1 N → Sid A → (#A : ℝ) ≤ √N + 2 * √(√N)) ∧
    (∀ p : ℕ, Nat.Prime p → Odd p →
      let A := (range p).image (code p);
      #A = p ∧ A ⊆ Ico 0 (2*p^2) ∧ Sid A) :=
  ⟨fun _ _ => bound, exampleSet⟩
end Arche.Lessons.Additive.Sidon
