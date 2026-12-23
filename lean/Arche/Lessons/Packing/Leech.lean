import Mathlib
import Arche.Lessons.Designs.Golay

namespace Arche.Lessons.Packing.Leech
set_option maxHeartbeats 800000
open Arche.Lessons.Designs.Golay Finset
abbrev V := I → ℤ
def b (a : F) : ℤ := a.val
def Q (x : V) := ∑ i, x i ^ 2
def Rep (x : V) (m : F) (c : Word) :=
  (∀ i, (x i - b m - 2*b (c i)) % 4 = 0) ∧ ((∑ i, x i) - 4*b m) % 8 = 0
def L (x : V) := ∃ m c, c ∈ G ∧ Rep x m c

lemma ones : (1 : Word) ∈ G := by
  refine ⟨(0,0,8), ?_⟩
  funext i
  exact (by decide +kernel : ∀ i, code (0,0,8) i = 1) i

lemma bits (a d : F) : b (a+d) = b a + b d - 2*(b a*b d) := by
  exact (by decide : ∀ a d, b (a+d) = b a + b d - 2*(b a*b d)) a d

lemma bb (a : F) : b a = 0 ∨ b a = 1 := by
  exact (by decide : ∀ a, b a = 0 ∨ b a = 1) a

lemma carry (m n : F) (c d : Word) (hc : c ∈ G) (hd : d ∈ G) :
    c+d+(m*n) • (1 : Word) ∈ G := G.add_mem (G.add_mem hc hd) (G.smul_mem _ ones)

def lattice : AddSubgroup V where
  carrier := {x | L x}
  zero_mem' := ⟨0,0,G.zero_mem,by unfold Rep; simp [b]⟩
  add_mem' := by
    rintro x y ⟨m,c,hc,hx,s⟩ ⟨n,d,hd,hy,t⟩
    refine ⟨m+n,_,carry m n c d hc hd,?_,?_⟩
    · intro i
      specialize hx i
      specialize hy i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, bits]
      have h : b (m*n) = b m*b n := (by decide : ∀ a d, b (a*d) = b a*b d) m n
      rw [h]
      omega
    · simp only [Pi.add_apply,sum_add_distrib,bits]
      omega
  neg_mem' := by
    rintro x ⟨m,c,hc,hx,s⟩
    refine ⟨m,c+m • (1 : Word),G.add_mem hc (G.smul_mem _ ones),?_,?_⟩
    · intro i
      specialize hx i
      simp only [Pi.neg_apply, Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,bits]
      omega
    · simp only [Pi.neg_apply,sum_neg_distrib]
      omega

lemma sumB (c : Word) : ∑ i, b (c i) = (weight c : ℤ) := by unfold weight b; rw [Nat.cast_sum]
lemma par (m z : ℤ) (w : ℕ) (hw : w % 4 = 0)
    (h : (24*m + 2*w + 4*z - 4*m) % 8 = 0) : (z+m)%2 = 0 := by omega

lemma modQ (m z r : ℤ) (w : ℕ) (hw : w % 4 = 0) (hm : m = 0 ∨ m = 1)
    (hz : (z+m)%2 = 0) :
    (24*m + (4+4*m)*w + 8*m*z + 16*r)%16 = 0 := by
  rcases hm with rfl|rfl <;> norm_num at * <;> omega

lemma expand {x : V} {m : F} {c : Word} (hc : c ∈ G) (h : Rep x m c) :
    ∃ z : V, (∀ i, x i = b m + 2*b (c i) + 4*z i) ∧
      ((∑ i, z i) + b m) % 2 = 0 := by
  let z : V := fun i => (x i - b m - 2*b (c i))/4
  have e (i) : x i = b m + 2*b (c i) + 4*z i := by
    have := h.1 i
    unfold z
    omega
  refine ⟨z,e,?_⟩
  have s := h.2
  simp only [e,sum_add_distrib,← mul_sum,sumB,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at s
  exact par _ _ _ (weights c hc).1 s

lemma evenQ (x : V) (hx : L x) : Q x % 16 = 0 := by
  obtain ⟨m,c,hc,h⟩ := hx
  obtain ⟨z,e,s⟩ := expand hc h
  have w := (weights c hc).1
  have eq (i) : x i ^ 2 = b m + (4+4*b m)*b (c i) + (8*b m)*z i +
      16*(b (c i)*z i + z i^2) := by
    rw [e]
    rcases bb m with a|a <;> rcases bb (c i) with d|d <;> rw [a,d] <;> ring
  simp only [Q,eq,sum_add_distrib,← mul_sum,sumB,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  exact modQ _ _ _ _ w (bb m) s


lemma polar (x y : V) (hx : L x) (hy : L y) : (∑ i, x i*y i)%8 = 0 := by
  have h : Q (x+y) = Q x + Q y + 2*(∑ i, x i*y i) := by
    simp only [Q,Pi.add_apply, mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  exact (show ∀ a d e t : ℤ, a%16=0 → d%16=0 → e%16=0 → e=a+d+2*t → t%8=0 by
    intros; omega) _ _ _ _ (evenQ x hx) (evenQ y hy) (evenQ _ (lattice.add_mem hx hy)) h

-- The period lattice 4D has two cosets in 4ℤ^24, distinguished by parity.
def D (z : V) := (∑ i, z i)%2 = 0
def period (x : V) := (∀ i, x i % 4 = 0) ∧ (∑ i, x i)%8 = 0
def unit : V := Pi.single (0,0) 1
lemma su : ∑ i, unit i = 1 := by simp [unit,Pi.single_apply]
lemma indexD (z : V) : D z ↔ ¬ D (z-unit) := by
  simp only [D,Pi.sub_apply,sum_sub_distrib,su]
  omega

lemma scaleD (x : V) : period x ↔ ∃ z : V, D z ∧ ∀ i, x i = 4*z i := by
  constructor
  · rintro ⟨h,s⟩
    let z : V := fun i => x i/4
    have e (i) : x i = 4*z i := by specialize h i; unfold z; omega
    refine ⟨z,?_,e⟩
    simp only [e,← mul_sum] at s
    unfold D
    omega
  · rintro ⟨z,h,e⟩
    unfold D at h
    constructor
    · intro i; rw [e]; omega
    · simp only [e,← mul_sum]; omega

lemma realized (m : F) (c : G) : ∃ x, Rep x m c.val := by
  refine ⟨fun i => b m + 2*b (c.val i) - 4*b m*unit i,?_,?_⟩
  · intro i
    dsimp only
    rw [mul_assoc]
    omega
  · simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,su,sumB,sum_const,
      card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    exact (show ∀ a : ℤ, ∀ w : ℕ, w%4=0 →
      (24*a + 2*w - 4*a*1 - 4*a)%8=0 by intros; omega) _ _ (weights _ c.property).1

lemma label {x y : V} {m n : F} {c d : Word} (h : Rep x m c) (k : Rep y n d) :
    period (x-y) ↔ m=n ∧ c=d := by
  constructor
  · intro p
    have eq (i) : m=n ∧ c i=d i := by
      have a := h.1 i
      have r := k.1 i
      have t := p.1 i
      rw [Pi.sub_apply] at t
      have u := bb m
      have v := bb n
      have w := bb (c i)
      have z := bb (d i)
      have inj : Function.Injective b := by unfold Function.Injective; decide
      exact ⟨inj (by omega),inj (by omega)⟩
    exact ⟨(eq (0,0)).1,funext fun i => (eq i).2⟩
  · rintro ⟨rfl,rfl⟩
    constructor
    · intro i
      rw [Pi.sub_apply]
      have := h.1 i
      have := k.1 i
      omega
    · simp only [Pi.sub_apply,sum_sub_distrib]
      have a := h.2
      have d' := k.2
      omega

open scoped Classical
lemma volume : (2 * 4^24 : ℝ) / (Fintype.card G * (Fintype.card F : ℝ)) /
    (Real.sqrt 8)^24 = 1 := by
  rw [Module.card_eq_pow_finrank (K := F),dimension,
    show Fintype.card F = 2 by decide,show 24 = 2*12 by decide,pow_mul (Real.sqrt 8),
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma minQ (x : V) (hx : L x) (hn : x ≠ 0) : 32 ≤ Q x := by
  have q := evenQ x hx
  obtain ⟨m,c,hc,h⟩ := hx
  obtain ⟨z,e,s⟩ := expand hc h
  rcases bb m with a|a
  · by_cases hw : weight c = 0
    · have ez (i) : x i = 4*z i := by
        have le : b (c i) ≤ (weight c : ℤ) := by
          rw [← sumB]
          exact single_le_sum (f := fun j => b (c j)) (fun j _ => Int.natCast_nonneg _) (mem_univ i)
        have u := bb (c i)
        specialize e i
        omega
      have nz : 0 < Q z := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
        change x i ≠ 0 at hi
        have zi : z i ≠ 0 := by rw [ez] at hi; omega
        exact lt_of_lt_of_le (sq_pos_of_ne_zero zi)
          (single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
      have even : 2 ∣ Q z - ∑ i, z i := by
        rw [Q,← sum_sub_distrib]
        apply dvd_sum
        intro i _
        rw [sq,← mul_sub_one]
        rcases Int.even_or_odd (z i) with ⟨t,ht⟩|⟨t,ht⟩
        · exact dvd_mul_of_dvd_left (by omega) _
        · exact dvd_mul_of_dvd_right (by omega) _
      have eq : Q x = 16*Q z := by simp only [Q,ez,mul_pow,← mul_sum]; norm_num
      omega
    · have bound : 4*(weight c : ℤ) ≤ Q x := by
        rw [← sumB,mul_sum]
        apply sum_le_sum
        intro i _
        have u := bb (c i)
        specialize e i
        rcases u with u|u
        · rw [u,mul_zero]; exact sq_nonneg _
        · rw [u]
          rcases (show x i ≤ -2 ∨ 2 ≤ x i by omega) with l|l <;> nlinarith
      have := weights c hc
      omega
  · have bound : (∑ _i : I, (1 : ℤ)) ≤ Q x := by
      apply sum_le_sum
      intro i _
      specialize e i
      have : 0 < x i ^ 2 := sq_pos_of_ne_zero (by omega)
      omega
    norm_num [I] at bound
    omega

/-- geo.packing.leech.proof. Integer model with the metric divided by eight.
The labels enumerate the cosets modulo the scaled even-sum lattice. -/
theorem certificate :
    (∀ z, D z ↔ ¬ D (z-unit)) ∧
    (∀ x, period x ↔ ∃ z : V, D z ∧ ∀ i, x i = 4*z i) ∧
    (∀ x, x ∈ lattice ↔ L x) ∧
    (∀ x y, L x → L y → (∑ i, x i*y i)%8 = 0) ∧
    (∀ x, L x → Q x%16=0) ∧
    (∀ m (c : G), ∃ x, Rep x m c.val) ∧
    (∀ x y m n c d, Rep x m c → Rep y n d → (period (x-y) ↔ m=n ∧ c=d)) ∧
    (2 * 4^24 : ℝ) / (Fintype.card G * (Fintype.card F : ℝ)) / (Real.sqrt 8)^24 = 1 ∧
    (∀ x, L x → x ≠ 0 → 32 ≤ Q x) :=
  ⟨indexD,scaleD,fun _ => Iff.rfl,polar,evenQ,realized,fun _ _ _ _ _ _ => label,volume,minQ⟩
end Arche.Lessons.Packing.Leech

