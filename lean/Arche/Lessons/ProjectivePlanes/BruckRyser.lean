import Mathlib
namespace Arche.Lessons.ProjectivePlanes.BruckRyser
open Finset Configuration Configuration.ProjectivePlane
noncomputable section
variable {P : Type*} [Fintype P]
abbrev V (P : Type*) := Option P → ℚ
open scoped Classical

def lines (I : P → P → ℚ) (i : P) : V P →ₗ[ℚ] ℚ where
  toFun x := ∑ j, I i j * x (some j)
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_left_comm]

lemma incidence (I : P → P → ℚ) (n : ℕ)
    (h : ∀ j k, ∑ i, I i j * I i k = (if j = k then (n:ℚ) else 0) + 1)
    (x : V P) :
    ∑ i, (lines I i x)^2 = n * (∑ j, x (some j)^2) + (∑ j, x (some j))^2 := by
  let z (j : P) := x (some j)
  calc
    _ = ∑ i, ∑ j, ∑ k, I i j * I i k * (z j * z k) := by
      simp only [lines,LinearMap.coe_mk,AddHom.coe_mk,sq,sum_mul,mul_sum,z]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      ring
    _ = ∑ j, ∑ k, ((if j = k then (n:ℚ) else 0) + 1) * (z j * z k) := by
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [sum_comm]
      simp_rw [← sum_mul,h]
    _ = _ := by simp [add_mul,sum_add_distrib,ite_mul,z,sq,sum_mul,mul_sum]; exact sum_comm

def block (a b c d : ℚ) (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![a*x 0-b*x 1-c*x 2-d*x 3,a*x 1+b*x 0+c*x 3-d*x 2,
    a*x 2-b*x 3+c*x 0+d*x 1,a*x 3+b*x 2-c*x 1+d*x 0]

lemma four (n : ℕ) (hn : 0 < n) (div : 4 ∣ Fintype.card (Option P)) :
    ∃ H : V P ≃ₗ[ℚ] V P, ∀ x, ∑ i, (H x i)^2 = n * ∑ i, x i ^ 2 := by
  obtain ⟨k,hk⟩ := div
  let e := Fintype.equivOfCardEq (α := Option P) (β := Fin k × Fin 4) (by simp [hk,mul_comm])
  obtain ⟨a,b,c,d,eq⟩ := Nat.sum_four_squares n
  let f (x : V P) (i : Fin k) := block a b c d (fun j => x (e.symm (i,j)))
  let H : V P →ₗ[ℚ] V P := {
    toFun := fun x i => f x (e i).1 (e i).2
    map_add' := by
      intro x y; ext i
      simp only [Pi.add_apply,f]
      generalize (e i).2 = j
      fin_cases j <;> simp [block] <;> ring
    map_smul' := by
      intro r x; ext i
      simp only [Pi.smul_apply,f,RingHom.id_apply]
      generalize (e i).2 = j
      fin_cases j <;> simp [block] <;> ring }
  have norm (x : V P) : ∑ i, (H x i)^2 = n * ∑ i, x i ^ 2 := by
    rw [← e.symm.sum_comp (fun i => (H x i)^2),← e.symm.sum_comp (fun i => x i ^ 2),
      Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl; intro i _
    simp [H,f,block,Fin.sum_univ_succ,← eq]
    ring
  have inj : Function.Injective H := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have t := norm x
    rw [hx] at t
    simp [hn.ne'] at t
    funext i
    have u := single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    simp only [Pi.zero_apply]
    rw [Fintype.sum_option] at u
    nlinarith
  exact ⟨LinearEquiv.ofBijective H ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,norm⟩

-- U records all substitutions made up to this point.
omit [Fintype P] in
lemma cancel (L : P → V P →ₗ[ℚ] ℚ) (s : Finset P) :
    ∃ y : V P, y none = 1 ∧ ∀ i ∈ s, (L i y)^2 = (y (some i))^2 := by
  induction s using Finset.induction_on generalizing L with
  | empty => exact ⟨fun _ => 1,rfl,by simp⟩
  | @insert i s hi ih =>
    let v : V P := Pi.single (some i) 1
    let c := L i v
    let r : ℚ := if c = 1 then -1 else 1
    have nz : c-r ≠ 0 := by unfold r; split <;> grind
    have rr : r^2 = 1 := by unfold r; split <;> norm_num
    let D : V P →ₗ[ℚ] ℚ := L i - r • LinearMap.proj (some i)
    let U : V P →ₗ[ℚ] V P := LinearMap.id - ((c-r)⁻¹ • D).smulRight v
    have changeVar (x : V P) : U x = x - ((c-r)⁻¹ * D x) • v := rfl
    have fixed (x : V P) (j : Option P) (ne : j ≠ some i) : U x j = x j := by
      simp [changeVar,v,Pi.single_eq_of_ne ne]
    obtain ⟨x,hx,t⟩ := ih (fun j => (L j).comp U)
    refine ⟨U x,(fixed x none (by simp)).trans hx,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · have dv : D v = c-r := by simp [D,c,v]
      have zero : D (U x) = 0 := by
        rw [changeVar,map_sub,map_smul,dv,smul_eq_mul]
        field_simp
        ring
      change L j (U x) - r * U x (some j) = 0 at zero
      rw [sub_eq_zero.mp zero,mul_pow,rr,one_mul]
    · rw [fixed x (some j) (by grind)]
      exact t j hs

lemma integral (n : ℕ) (x w : ℚ) (eq : n*x^2 = 1+w^2) :
    ∃ a b : ℕ, n = a^2+b^2 := by
  have xn : x ≠ 0 := by intro e; rw [e] at eq; nlinarith [sq_nonneg w]
  let r := x.num.natAbs * w.den
  have rn : r ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr xn)) w.den_pos.ne'
  have scaled : n*r^2 = (x.den*w.den)^2 + (w.num.natAbs*x.den)^2 := by
    have e : (n:ℤ)*(x.num*w.den)^2 = ((x.den:ℤ)*w.den)^2 + (w.num*x.den)^2 := by
      have q : (n:ℚ)*((x.num:ℚ)*w.den)^2 = ((x.den:ℚ)*w.den)^2 + ((w.num:ℚ)*x.den)^2 := by
        rw [← x.mul_den_eq_num,← w.mul_den_eq_num]
        linear_combination ((x.den:ℚ)*w.den)^2 * eq
      exact_mod_cast q
    unfold r
    zify
    simp only [mul_pow,sq_abs] at *
    exact e
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp rem
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  let _ : Fact p.Prime := ⟨prime⟩
  have H := (Nat.eq_sq_add_sq_iff (n := n*r^2)).mp ⟨_,_,scaled⟩ p
    (Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_left dvd _,mul_ne_zero nz (pow_ne_zero _ rn)⟩) rem
  rw [Nat.padicValNat_def,Nat.multiplicity_mul nz (pow_ne_zero _ rn),Nat.multiplicity_pow,
    Nat.even_add] at H
  rw [Nat.padicValNat_def]
  exact H.mpr (even_two.mul_right _)

variable (P L : Type*) [Fintype P] [Fintype L] [Membership P L] [ProjectivePlane P L]

/-- geo.projective.bruck-ryser.proof. Natural squares also give integer squares. -/
theorem certificate (n : ℕ) (ord : order P L = n) (rem : n%4 = 1 ∨ n%4 = 2) :
    ∃ a b : ℕ, n = a^2+b^2 := by
  have pos := one_lt_order P L
  rw [ord] at pos
  let e : P ≃ L := Fintype.equivOfCardEq (card_points_eq_card_lines P L)
  let I (i j : P) : ℚ := if j ∈ e i then 1 else 0
  have gram (j k : P) : ∑ i, I i j * I i k = (if j = k then (n:ℚ) else 0) + 1 := by
    unfold I
    rw [e.sum_comp (fun l => (if j ∈ l then (1:ℚ) else 0) * (if k ∈ l then 1 else 0))]
    by_cases h : j = k
    · subst k
      have t := lineCount_eq L j
      rw [lineCount,Nat.card_eq_fintype_card,Fintype.card_subtype,ord] at t
      have idem (l : L) : (if j ∈ l then (1:ℚ) else 0) * (if j ∈ l then 1 else 0) =
          (if j ∈ l then 1 else 0) := by split <;> simp
      simp only [idem,sum_boole,t,ite_true,Nat.cast_add,Nat.cast_one]
    obtain ⟨l,⟨jl,kl⟩,u⟩ := HasLines.existsUnique_line P L j k h
    rw [sum_eq_single l]
    · simp [jl,kl,h]
    · intro m _ ne
      by_cases a : j ∈ m
      · simp [show k ∉ m from fun b => ne (u m ⟨a,b⟩)]
      simp [a]
    · simp
  have div : 4 ∣ Fintype.card (Option P) := by
    rw [Fintype.card_option,card_points P L,ord,Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod, Nat.add_mod (n^2+n),Nat.add_mod (n^2),Nat.pow_mod]
    rcases rem with r|r <;> rw [r]
  obtain ⟨H,norm⟩ := four n (by omega) div
  obtain ⟨y,one,cancelled⟩ := cancel (fun i => (lines I i).comp H.symm.toLinearMap) univ
  let x := H.symm y
  have c (i : P) : (lines I i x)^2 = (y (some i))^2 := cancelled i (mem_univ i)
  have a := incidence I n gram x
  simp_rw [c] at a
  have b := norm x
  rw [show H x = y from H.apply_symm_apply _,Fintype.sum_option,Fintype.sum_option,one] at b
  apply integral n (x none) (∑ j, x (some j))
  linarith

/-- geo.projective.false-order.witness. The squares at most six are zero, one and four. -/
theorem six : order P L ≠ 6 := by
  intro eq
  obtain ⟨a,b,h⟩ := certificate P L 6 eq (by decide)
  have small (x : ℕ) (hx : x^2 ≤ 6) : x ≤ 2 := by nlinarith
  have ha := small a (by omega)
  have hb := small b (by omega)
  interval_cases a <;> interval_cases b <;> norm_num at h
open scoped LinearAlgebra.Projectivization
/-- geo.projective.false-order.witness. The positive prime-power assertion. -/
theorem primePower (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    let X := ℙ (GaloisField p k) (Fin 3 → GaloisField p k)
    @order X X _ (by classical exact inferInstance) = p ^ k := by
  classical
  let X := ℙ (GaloisField p k) (Fin 3 → GaloisField p k)
  let _ := Fintype.ofFinite X
  have t := card_points X X
  rw [← Nat.card_eq_fintype_card,Projectivization.card_of_finrank (GaloisField p k) _
    (n := 3) (by simp),GaloisField.card p k hk] at t
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at t
  change order X X = p^k
  generalize order X X = n at *
  generalize p^k = q at *
  nlinarith

/-- geo.projective.bruck-ryser.proof. The integer formulation and small-order consequences. -/
theorem integerSquares (n : ℕ) (ord : order P L = n) (rem : n%4 = 1 ∨ n%4 = 2) :
    ∃ a b : ℤ, (n : ℤ) = a^2+b^2 := by
  obtain ⟨a,b,e⟩ := certificate P L n ord rem
  exact ⟨a,b,by exact_mod_cast e⟩

/-- geo.projective.bruck-ryser.proof. Ten passes this necessary condition. -/
theorem examples : order P L ≠ 14 ∧ order P L ≠ 21 ∧ order P L ≠ 22 ∧
    (10 : ℕ) = 1^2 + 3^2 := by
  have exclude (n : ℕ) (e : n = 14 ∨ n = 21 ∨ n = 22) : order P L ≠ n := by
    intro ord
    obtain ⟨a,b,eq⟩ := certificate P L n ord (by omega)
    have small (x : ℕ) (hx : x^2 ≤ n) : x ≤ 4 := by
      have : n ≤ 22 := by omega
      nlinarith
    have ha := small a (by omega)
    have hb := small b (by omega)
    interval_cases a <;> interval_cases b <;> norm_num at eq <;> omega
  exact ⟨exclude 14 (by decide),exclude 21 (by decide),exclude 22 (by decide),rfl⟩
end

end Arche.Lessons.ProjectivePlanes.BruckRyser
