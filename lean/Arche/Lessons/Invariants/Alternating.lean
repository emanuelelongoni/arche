import Arche.Lessons.Invariants.Invariant
namespace Arche.Lessons.Invariants.Alternating
noncomputable section
open MvPolynomial Finset Equiv Equiv.Perm
variable {K : Type*} [Field K] {n : ℕ}
local notation "F" => Fin n
local notation "P" => MvPolynomial (Fin n) K

def delta (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin n) K := ∏ i, ∏ j ∈ Ioi i, (X i - X j)

lemma nz : delta K n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (X_injective.ne (mem_Ioi.mp hj).ne)

lemma signDelta (e : Perm F) :
    rename e (delta K n) = (e.sign : ℤ) * delta K n := by
  simp only [delta, map_prod, map_sub, rename_X]
  exact e.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => (X i - X j : P))
    (fun _ _ => by ring)

def collapse (i j k : F) := if k = i then j else k

lemma diagonal (i j : F) (p : P) :
    (X i - X j) ∣ p ↔ rename (collapse i j) p = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp [collapse]
  intro h
  suffices (X i - X j) ∣ p - rename (collapse i j) p by simpa [h] using this
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, rename_X]
    have hx : (X i - X j : P) ∣ X k - X (collapse i j k) := by
      by_cases e : k = i <;> simp [collapse,e]
    rw [show p * X k - rename (collapse i j) p * X (collapse i j k) =
        (p - rename (collapse i j) p) * X k +
        rename (collapse i j) p * (X k - X (collapse i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

local notation "Pair" => Σ _ : Fin n, Fin n

lemma combine (s : Finset Pair) (lt : ∀ a ∈ s, a.1 < a.2) (p : P)
    (h : ∀ a ∈ s, rename (collapse a.1 a.2) p = 0) :
    (∏ a ∈ s, (X a.1 - X a.2)) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    obtain ⟨q,rfl⟩ := (diagonal _ _ p).mpr (h a (mem_insert_self _ _))
    apply mul_dvd_mul_left
    apply ih (fun b hb => lt b (mem_insert_of_mem hb))
    intro b hb
    have e := h b (mem_insert_of_mem hb)
    rw [map_mul,map_sub,rename_X,rename_X] at e
    apply (mul_eq_zero.mp e).resolve_left
    intro z
    have eq := X_injective (sub_eq_zero.mp z)
    have la := lt a (mem_insert_self _ _)
    have lb := lt b (mem_insert_of_mem hb)
    have ne : a ≠ b := by rintro rfl; contradiction
    apply ne
    have : a.1 = b.1 ∧ a.2 = b.2 := by
      unfold collapse at eq
      split_ifs at eq <;> omega
    exact Sigma.ext this.1 (heq_of_eq this.2)

variable (two : (2 : K) ≠ 0)
include two in
lemma cancelNeg {p : P} (h : p = -p) : p = 0 := by
  have t : C (σ := F) (2 : K) ≠ 0 := by simpa using two
  apply (mul_eq_zero.mp _).resolve_left t
  rw [map_ofNat, two_mul]
  exact eq_neg_iff_add_eq_zero.mp h

include two in
lemma divide (p : P) (h : ∀ e : Perm F, rename e p = (e.sign : ℤ) * p) :
    ∃ b : P, b.IsSymmetric ∧ p = b * delta K n := by
  have dvd : delta K n ∣ p := by
    unfold delta
    rw [prod_sigma']
    apply combine _ (by simp)
    rintro ⟨i,j⟩ hij
    have lt : i < j := by simpa using hij
    have e := h (swap i j)
    simp [sign_swap lt.ne] at e
    have same : collapse i j ∘ swap i j = collapse i j := by
      funext k
      by_cases a : k = i
      · simp [a,collapse,lt.ne']
      by_cases b : k = j
      · simp [b,collapse,lt.ne']
      simp [swap_apply_of_ne_of_ne a b]
    apply cancelNeg two
    simpa only [rename_rename, same, map_neg] using congrArg (rename (collapse i j)) e
  obtain ⟨b,rfl⟩ := dvd
  refine ⟨b,?_,mul_comm _ _⟩
  intro e
  have eq := h e
  rw [map_mul, signDelta, ← mul_assoc] at eq
  apply mul_left_cancel₀ _ eq
  rcases Int.units_eq_one_or e.sign with s|s <;> simp [s,nz]

include two in
/-- ring.invariants.alternating.proof. Unique symmetric coefficients
for the decomposition along 1 and the Vandermonde product. -/
theorem alternating (hn : 2 ≤ n) (p : P)
    (hp : ∀ e : Perm F, e.sign = 1 → rename e p = p) :
    (∃! ab : P × P, ab.1.IsSymmetric ∧ ab.2.IsSymmetric ∧
      p = ab.1 + ab.2 * delta K n) ∧ (delta K n ^ 2).IsSymmetric := by
  let i : F := ⟨0,by omega⟩
  let j : F := ⟨1,by omega⟩
  let t := swap i j
  have ht : t.sign = -1 := sign_swap (by simp [i,j])
  let q := rename t p
  have odd (e : Perm F) (s : e.sign = -1) : rename e p = q := by
    have eq := hp (t * e) (by simp [s,ht])
    have u := congrArg (rename t) eq
    simp only [rename_rename, ← Perm.coe_mul, ← mul_assoc, t, swap_mul_self, one_mul] at u
    exact u
  let c : P := C (2 : K)⁻¹
  have hc (e : Perm F) : rename e c = c := by simp [c]
  let a := c * (p + q)
  let r := c * (p - q)
  have both (e : Perm F) : rename e a = a ∧ rename e r = (e.sign : ℤ) * r := by
    have eq : rename e q = rename (e*t) p := rename_rename _ _ _
    dsimp only [a,r]
    rw [map_mul,map_add,map_mul,map_sub,hc,eq]
    rcases Int.units_eq_one_or e.sign with s|s
    · rw [hp e s, odd (e*t) (by simp [s,ht])]; simp [s]
    · rw [odd e s, hp (e*t) (by simp [s,ht])]; simp [s, add_comm]; ring
  obtain ⟨b,hb,hr⟩ := divide two r fun e => (both e).2
  have dec : p = a + b * delta K n := by
    rw [← hr]
    have hc2 : c * 2 = 1 := by
      dsimp [c]
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two,map_one]
    dsimp [a,r]
    linear_combination -p * hc2
  constructor
  · refine ⟨(a,b),⟨fun e => (both e).1,hb,dec⟩,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
    change p = x + y * delta K n at hxy
    have e := hxy.symm.trans dec
    have e' := congrArg (rename t) e
    simp only [map_add,map_mul,hx t,hy t,(both t).1,hb t,signDelta,ht] at e'
    simp at e'
    have h : y * delta K n = b * delta K n := by
      apply sub_eq_zero.mp
      apply cancelNeg two
      linear_combination e - e'
    exact Prod.ext (add_right_cancel (e.trans (by rw [h]))) (mul_right_cancel₀ nz h)
  · intro e
    rw [map_pow,signDelta]
    rcases Int.units_eq_one_or e.sign with s|s <;> simp [s]

end
end Arche.Lessons.Invariants.Alternating
