import Mathlib

namespace Arche.RingMapTests

variable {R S : Type*} [Ring R] [Ring S]

theorem identity {G H : Type*} [Group G] [Group H] (f : G → H)
    (hf : ∀ a b, f (a*b) = f a * f b) (g : R → S) (hg : ∀ a b, g (a*b) = g a * g b) :
    f 1 = 1 ∧ g 1 * g 1 = g 1 ∧
    (Function.Surjective g → g 1 = 1) ∧
    ((∀ x y : S, x*y = 0 → x = 0 ∨ y = 0) →
      (g 1 = 0 ∨ g 1 = 1) ∧ (g 1 = 0 → ∀ r, g r = 0)) := by
  have h : f 1 * f 1 = f 1 := by rw [← hf,one_mul]
  have idem : g 1 * g 1 = g 1 := by rw [← hg,one_mul]
  refine ⟨mul_left_cancel (h.trans (mul_one _).symm),idem,?_,?_⟩
  · intro onto
    obtain ⟨r,hr⟩ := onto 1
    calc g 1 = g 1 * 1 := (mul_one _).symm
      _ = g 1 * g r := by rw [hr]
      _ = 1 := by rw [← hg,one_mul,hr]
  · intro nodiv
    have hz : g 1 * (g 1 - 1) = 0 := by rw [mul_sub,idem,mul_one,sub_self]
    refine ⟨(nodiv _ _ hz).imp_right sub_eq_zero.mp,?_⟩
    intro hzero r
    calc g r = g (1*r) := by rw [one_mul]
      _ = 0 := by rw [hg,hzero,zero_mul]

theorem zeroTest (R S : Type*) [Ring R] [Ring S] :
    let z : R → S := fun _ => 0
    (∀ a b, z (a+b) = z a + z b ∧ z (a*b) = z a * z b) ∧
    ((1 : S) ≠ 0 → z 1 ≠ 1) ∧ ((1 : S) = 0 → z 1 = 1) :=
  ⟨fun _ _ => ⟨(zero_add _).symm,(zero_mul _).symm⟩,fun h => Ne.symm h, fun h => h.symm⟩

theorem corner (R : Type*) [Ring R] [Nontrivial R] :
    let D : R → Matrix (Fin 2) (Fin 2) R := fun a => !![a,0;0,0]
    Function.Injective D ∧ (∀ a b, D (a+b) = D a + D b ∧ D (a*b) = D a * D b) ∧ D 1 ≠ 1 := by
  intro D
  refine ⟨fun a b e => congrArg (fun M => M 0 0) e, ?_, ?_⟩
  · intro a b
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply,Fin.sum_univ_two]
  · intro e
    have h := congrArg (fun M => M 1 1) e
    simp [D] at h

theorem units (f : R →+* S) (u : Rˣ) :
    f u * f (↑u⁻¹ : R) = 1 ∧ f (↑u⁻¹ : R) * f u = 1 ∧
    IsUnit (f u) ∧ ∀ t : S, t * f u = 1 → t = f (↑u⁻¹ : R) := by
  have h : f u * f (↑u⁻¹ : R) = 1 := by rw [← map_mul,Units.mul_inv,map_one]
  have k : f (↑u⁻¹ : R) * f u = 1 := by rw [← map_mul,Units.inv_mul,map_one]
  exact ⟨h,k,⟨⟨_,_,h,k⟩,rfl⟩,fun t ht => by rw [← one_mul (f (↑u⁻¹ : R)),← ht,mul_assoc,h,mul_one]⟩

theorem inverse (f : R →+* S) (hf : Function.Bijective f) :
    ∃ g : S →+* R, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      Function.Bijective g := by
  let e := Equiv.ofBijective f hf
  let g : S → R := e.symm
  have l (a : R) : g (f a) = a := e.symm_apply_apply _
  have r (b : S) : f (g b) = b := e.apply_symm_apply _
  have add (a b : S) : g (a+b) = g a + g b := by
    obtain ⟨x,rfl⟩ := hf.2 a
    obtain ⟨y,rfl⟩ := hf.2 b
    rw [← map_add,l,l,l]
  have mul (a b : S) : g (a*b) = g a * g b := by
    obtain ⟨x,rfl⟩ := hf.2 a
    obtain ⟨y,rfl⟩ := hf.2 b
    rw [← map_mul,l,l,l]
  exact ⟨⟨⟨⟨g,by rw [← map_one f,l]⟩,mul⟩,by change g 0 = 0; rw [← map_zero f,l],add⟩,l,r,e.symm.bijective⟩

theorem injective (f : R →+* S) :
    Function.Injective f ↔ {x | f x = 0} = ({0} : Set R) := by
  constructor
  · intro h
    ext x
    exact ⟨fun hx => h (hx.trans (map_zero f).symm),fun hx => by
      change x = 0 at hx
      exact hx.symm ▸ map_zero f⟩
  · intro h x y e
    have hx : x-y ∈ {z | f z = 0} := by change f (x-y) = 0; rw [map_sub,e,sub_self]
    rw [h] at hx
    exact sub_eq_zero.mp hx

theorem epic :
    ¬Function.Surjective (Int.castRingHom ℚ) ∧
    ∀ (T : Type*) [Ring T] (f g : ℚ →+* T),
      f.comp (Int.castRingHom ℚ) = g.comp (Int.castRingHom ℚ) → f = g := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h (1/2)
    change (n : ℚ) = 1/2 at hn
    have : n * 2 = 1 := by exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hn
    omega
  · intro T _ f g h
    have eq (m : ℤ) : f m = g m := DFunLike.congr_fun h m
    apply RingHom.ext
    intro x
    have d : f (x.den : ℚ) = g (x.den : ℚ) := by simpa only [Int.cast_natCast] using eq x.den
    have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have inv : f (x.den : ℚ)⁻¹ = g (x.den : ℚ)⁻¹ := by
      apply left_inv_eq_right_inv (a := g (x.den : ℚ))
      · rw [← d,← map_mul,inv_mul_cancel₀ hn,map_one]
      · rw [← map_mul,mul_inv_cancel₀ hn,map_one]
    rw [← x.num_div_den,div_eq_mul_inv,map_mul,map_mul,eq,inv]

open Polynomial

theorem evaluation (F : Type*) [Field F] (a : F) :
    (∀ p : F[X], evalRingHom a p = eval a p) ∧ Function.Surjective (evalRingHom a) ∧
    RingHom.ker (evalRingHom a) = {p : F[X] | p.IsRoot a} := by
  refine ⟨fun _ => rfl,fun c => ⟨C c, eval_C⟩,?_⟩
  ext p
  rfl

theorem polynomialRings :
    ¬Nonempty (ℝ[X] ≃+* ℤ[X]) ∧ ¬Nonempty (ℤ[X] ≃+* ℝ[X]) := by
  have h : ¬Nonempty (ℝ[X] ≃+* ℤ[X]) := by
    rintro ⟨e⟩
    have h2 : IsUnit (C (2 : ℝ)) := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map C
    obtain ⟨u,hu⟩ := h2
    have h' := (units e.toRingHom u).2.2.1
    rw [hu] at h'
    obtain ⟨n,hn,eq⟩ := Polynomial.isUnit_iff.mp h'
    rcases Int.isUnit_iff.mp hn with h1|h1
    · subst n
      have t : C (2 : ℝ) = 1 := e.injective (by simpa using eq.symm)
      have h0 := congrArg (eval (0 : ℝ)) t
      norm_num at h0
    · subst n
      have t : C (2 : ℝ) = -1 := e.injective (by simpa using eq.symm)
      have h0 := congrArg (eval (0 : ℝ)) t
      norm_num at h0
  exact ⟨h,fun ⟨e⟩ => h ⟨e.symm⟩⟩

open Matrix

abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

theorem scalar (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    let s : F → Mat n F := fun c => diagonal (fun _ => c)
    (∀ a b, s (a+b) = s a + s b ∧ s (a*b) = s a * s b) ∧ s 1 = 1 ∧ Function.Injective s := by
  intro s
  refine ⟨fun _ _ => ⟨(diagonal_add _ _).symm,(diagonal_mul_diagonal _ _).symm⟩,
    diagonal_one,?_⟩
  intro a b h
  let i : Fin n := ⟨0,by omega⟩
  simpa [s] using congrArg (fun A => A i i) h

theorem determinant (F : Type*) [Field F] :
    ((∀ A : Mat 1 F, det A = A 0 0) ∧
      (∀ A B : Mat 1 F, det (A+B) = det A + det B)) ∧
    (∀ n : ℕ, det (1 : Mat n F) = 1 ∧ ∀ A B : Mat n F, det (A*B) = det A * det B) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ A B : Mat n F, det A = 0 ∧ det B = 0 ∧ A+B = 1 ∧
      det (A+B) ≠ det A + det B) := by
  refine ⟨⟨det_fin_one,fun A B => by simp only [det_fin_one, Matrix.add_apply]⟩,
    fun _ => ⟨det_one, det_mul⟩,?_⟩
  intro n hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  let a : Fin n → F := fun k => if k = i then 1 else 0
  let b : Fin n → F := fun k => if k = i then 0 else 1
  have ha : det (diagonal a) = 0 := by
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a,ne])
  have hb : det (diagonal b) = 0 := by
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [b])
  have h : diagonal a + diagonal b = 1 := by
    rw [diagonal_add,← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [a,b,hk]
  exact ⟨_,_,ha,hb,h,by rw [ha,hb,h,det_one,zero_add];exact one_ne_zero⟩

theorem traceTest (F : Type*) [Field F] :
    (∀ n : ℕ, trace (1 : Mat n F) = (n : F) ∧ ∀ A B : Mat n F, trace (A+B) = trace A + trace B) ∧
    (∀ A : Mat 1 F, trace A = A 0 0) ∧
    (∀ A B : Mat 1 F, trace (A*B) = trace A * trace B) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ A B : Mat n F, trace A = 0 ∧ trace B = 0 ∧ trace (A*B) = 1 ∧
      trace (A*B) ≠ trace A * trace B) ∧
    (∀ n : ℕ, 2 ≤ n → trace (1 : Mat n ℝ) ≠ 1) := by
  refine ⟨fun n => ⟨by rw [trace_one,Fintype.card_fin],trace_add⟩,trace_fin_one,
    fun A B => by simp [trace_fin_one, Matrix.mul_apply],?_,?_⟩
  · intro n hn
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have ne : j ≠ i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
    refine ⟨single i j 1,single j i 1,?_⟩
    simp [single_mul_single_same,trace_single_eq_of_ne j i (1 : F) ne,trace_single_eq_of_ne i j (1 : F) ne.symm]
  · intro n hn
    rw [trace_one,Fintype.card_fin]
    exact_mod_cast (show n ≠ 1 by omega)

end Arche.RingMapTests
