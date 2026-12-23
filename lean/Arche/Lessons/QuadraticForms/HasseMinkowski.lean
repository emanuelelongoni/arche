import Mathlib
import Arche.Lessons.QuadraticForms.Quaternary
import Arche.Lessons.QuadraticForms.Approximation

/-! nt.quadratic.hasse-minkowski.proof, steps 3 and 4, and the whole statement. -/

namespace Arche.Lessons.QuadraticForms.HasseMinkowski
open Shared Representing Diagonal Local QuadraticMap Shared2 Quaternary Module

/-! ### Step 3 -/

/-- If `g` has the value `t`, then `⟨t⟩ ⊥ (-g)` is isotropic. Here `-g = ⟨r₁,…,rₙ⟩`. -/
lemma consZero {K : Type*} [Field K] {n : ℕ} {r : Fin n → K} {t : K} (h : ∃ y, diag (fun i => -r i) y = t) :
    Isotropic (diag (Fin.cons t r : Fin (n+1) → K)) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨Fin.cons 1 y,fun z => one_ne_zero (congrFun z 0),?_⟩
  rw [cons_apply,← hy,diag_apply,diag_apply]
  simp

lemma castCons {K : Type*} [DivisionRing K] {n : ℕ} (t : ℚ) (r : Fin n → ℚ) :
    (fun i => ((Fin.cons t r : Fin (n+1) → ℚ) i : K)) = Fin.cons (t : K) fun i => (r i : K) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

/-- Three coefficients that are units at an odd prime give a zero. -/
lemma unitZero (p : Nat.Primes) (h : (p : ℕ) ≠ 2) {n : ℕ} (a : Fin (n+3) → ℚ) (u : ∀ i, ‖(a i : ℚ_[p])‖ = 1) :
    Isotropic (diag fun i => (a i : ℚ_[p])) := by
  have inj : Function.Injective (Fin.castLE (show 3 ≤ n+3 by omega)) := Fin.castLE_injective _
  refine restrictZero _ inj ((threeVariables ?_).mpr (hilb_one.mp ?_))
  · exact norm_ne_zero_iff.mp (by simp [u])
  · have := Product.unitPlace p h (a := -(a (Fin.castLE (by omega) (0 : Fin 3))*a (Fin.castLE (by omega) (2 : Fin 3))))
      (b := -(a (Fin.castLE (by omega) (1 : Fin 3))*a (Fin.castLE (by omega) (2 : Fin 3))))
      (by push_cast; rw [norm_neg,norm_mul,u,u,one_mul]) (by push_cast; rw [norm_neg,norm_mul,u,u,one_mul])
    rw [symbol_prime] at this
    push_cast at this; exact this

/-- Step 3: the induction on the number of variables, which begins with four variables. -/
theorem fromFour (n : ℕ) : ∀ a : Fin (n+4) → ℚ, (∀ i, a i ≠ 0) → LocalZero a → Isotropic (diag a) := by
  induction n with
  | zero => exact four
  | succ n ih =>
    intro a ha h
    obtain ⟨S,h2,unit⟩ := badPrimes a ha
    have loc := localCommon (n := n+2) ha h
    choose t ht hh hg using fun p : Nat.Primes => loc (.prime p)
    obtain ⟨s,hs,hhR,hgR⟩ := loc .infinite
    obtain ⟨r₀,r₁,T0,sim,simR⟩ := Approximation.rationalValue S (a := a 0) (b := a 1) (t := t) ht (s := s) hs hh hhR
    let T := a 0*r₀^2+a 1*r₁^2
    let r : Fin (n+3) → ℚ := fun i => a i.succ.succ
    have hr (i) : r i ≠ 0 := ha _
    have hb (i) : (Fin.cons T r : Fin (n+4) → ℚ) i ≠ 0 := Fin.cases T0 hr i
    have neg {K : Type} [Field K] [CharZero K] {c : K} (k : ∃ y, diag (fun i : Fin (n+3) => ((-a i.succ.succ : ℚ) : K)) y = c) :
        ∃ y, diag (fun i => -(r i : K)) y = c := by
      obtain ⟨y,hy⟩ := k
      refine ⟨y,?_⟩
      rw [← hy]; congr 2; funext i; exact (Rat.cast_neg _).symm
    -- `⟨t⟩ ⊥ (-g)` is isotropic everywhere
    have zero : LocalZero (Fin.cons T r : Fin (n+4) → ℚ) := by
      intro v
      cases v with
      | infinite =>
        change Isotropic (diag fun i => ((Fin.cons T r : Fin (n+4) → ℚ) i : ℝ))
        rw [castCons]
        exact consZero (neg (K := ℝ) (valueSim hs (castNe T0) simR hgR))
      | prime p =>
        change Isotropic (diag fun i => ((Fin.cons T r : Fin (n+4) → ℚ) i : ℚ_[p]))
        by_cases hp : p ∈ S
        · rw [castCons]
          exact consZero (neg (K := ℚ_[p]) (valueSim (ht p) (castNe T0) (sim p hp) (hg p)))
        · have odd : (p : ℕ) ≠ 2 := fun e => hp (by rw [show p = Product.two from Subtype.ext e]; exact h2)
          exact restrictZero _ (Fin.succ_injective _) (unitZero p odd r fun i => unit p hp _)
    obtain ⟨x,ne,e⟩ := ih _ hb zero
    -- as `h` has the value `t`, the form is isotropic
    rw [← Fin.cons_self_tail x,cons_apply] at e
    have val : diag a (Fin.cons (r₀*x 0) (Fin.cons (r₁*x 0) (Fin.tail x) : Fin (n+4) → ℚ) : Fin (n+5) → ℚ) = 0 := by
      rw [← Fin.cons_self_tail a,← Fin.cons_self_tail (Fin.tail a),cons_apply,cons_apply]
      change a 0*(r₀*x 0)^2+(a 1*(r₁*x 0)^2+diag r (Fin.tail x)) = 0
      simp only [T] at e; linear_combination e
    refine ⟨_,fun z => ne ?_,val⟩
    have z0 : r₀*x 0 = 0 := congrFun z 0
    have z1 : r₁*x 0 = 0 := congrFun z 1
    have x0 : x 0 = 0 := by
      by_contra k
      have q0 := (mul_eq_zero.mp z0).resolve_right k
      have q1 := (mul_eq_zero.mp z1).resolve_right k
      exact T0 (by rw [q0,q1]; ring)
    funext i
    refine Fin.cases x0 (fun j => ?_) i
    exact congrFun z j.succ.succ

/-- Steps 1 to 3 for diagonal forms. -/
theorem zeros {n : ℕ} (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) (h : LocalZero a) : Isotropic (diag a) := by
  match n with
  | 0 => exact (atMostThree.1 a h).elim
  | 1 => exact (atMostThree.2.1 a ha h).elim
  | 2 => exact atMostThree.2.2.1 a ha h
  | 3 => exact atMostThree.2.2.2 a ha h
  | n+4 => exact fromFour n a ha h

/-- A rational zero is a zero over `ℚ_v`. -/
lemma castZero {K : Type*} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℚ} (h : Isotropic (diag a)) :
    Isotropic (diag fun i => (a i : K)) := by
  obtain ⟨x,ne,e⟩ := h
  refine ⟨fun i => x i,fun z => ne (funext fun i => Rat.cast_eq_zero.mp (congrFun z i)),?_⟩
  rw [diag_apply] at e ⊢
  exact_mod_cast congrArg (Rat.cast : ℚ → K) e

/-- The additional claim: a form with values of both signs has a real zero. -/
lemma realZero {n : ℕ} {a : Fin n → ℝ} {x y : Fin n → ℝ} (hx : 0 < diag a x) (hy : diag a y < 0) : Isotropic (diag a) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0 < a i := by
    by_contra! n
    rw [diag_apply] at hx
    exact absurd hx (not_lt.mpr (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (n i) (sq_nonneg _)))
  obtain ⟨j,hj⟩ : ∃ j, a j < 0 := by
    by_contra! n
    rw [diag_apply] at hy
    exact absurd hy (not_lt.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (n i) (sq_nonneg _)))
  have ij : i ≠ j := by rintro rfl; exact lt_asymm hi hj
  refine restrictZero a (ι := ![i,j]) (fun k l e => ?_) ((twoVariables (a := a ∘ ![i,j]) hi.ne').mpr
    (Real.isSquare_iff.mpr ?_))
  · fin_cases k <;> fin_cases l <;> first | rfl | exact absurd e ij | exact absurd e ij.symm
  · change 0 ≤ -(a i*a j)
    linarith [mul_neg_of_pos_of_neg hi hj]

/-! ### Step 4 -/

/-- An isometry over `ℚ` is one over every field that contains `ℚ`. -/
lemma castCongr {K : Type*} [Field K] [CharZero K] {n m : ℕ} {a : Fin n → ℚ} {b : Fin m → ℚ}
    (h : (diag a).Equivalent (diag b)) : (diag fun i => (a i : K)).Equivalent (diag fun i => (b i : K)) :=
  (baseDiag (A := K) a).symm.trans ((baseCongr h).trans (baseDiag (A := K) b))

/-- Step 4 for diagonal forms, by induction on the number of variables. -/
theorem isometric {n : ℕ} (a b : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ v : Place, (diag fun i => (a i : v.Completion)).Equivalent (diag fun i => (b i : v.Completion))) :
    (diag a).Equivalent (diag b) := by
  induction n with
  | zero => rw [Subsingleton.elim a b]; exact .refl _
  | succ n ih =>
    -- a value `t` of `q`
    let t := a 0
    have ht : t ≠ 0 := ha 0
    have ea : a = Fin.cons t (Fin.tail a) := (Fin.cons_self_tail a).symm
    have value (K : Type) [Field K] [CharZero K] : ∃ x, diag (fun i => (a i : K)) x = (t : K) := by
      refine ⟨Pi.single 0 1,?_⟩
      rw [diag_apply,Finset.sum_eq_single 0 (fun i _ ne => by simp [ne]) (by simp)]; simp [t]
    -- it is a value of `q'` over all `ℚ_v`, so over `ℚ`
    have hb' (i) : (Fin.cons (-t) b : Fin (n+2) → ℚ) i ≠ 0 := Fin.cases (neg_ne_zero.mpr ht) hb i
    have val : ∃ x, diag b x = t := by
      refine (valueDiag two_ne_zero hb t).mpr (zeros _ hb' fun v => ?_)
      have two : (2 : v.Completion) ≠ 0 := two_ne_zero
      have := (valueDiag two (fun i => castNe (hb i)) (t : v.Completion)).mp ((valueCongr (h v) _).mp (value v.Completion))
      rw [castCons,Rat.cast_neg]; exact this
    obtain ⟨d,hd,ed⟩ := splitValue two_ne_zero hb ht val
    -- cancellation over all `ℚ_v`
    have rest : (diag (Fin.tail a)).Equivalent (diag d) := by
      refine ih _ d (fun i => ha _) hd fun v => ?_
      have two : (2 : v.Completion) ≠ 0 := two_ne_zero
      have k := (h v).trans (castCongr (K := v.Completion) ed)
      rw [ea,castCons,castCons] at k
      exact cancelFirst two (castNe ht) k
    rw [ea]
    exact (consCongr t rest).trans ed.symm

/-! ### The statement -/

section Spaces
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
  [FiniteDimensional ℚ W]

omit [FiniteDimensional ℚ V] in
lemma baseCast {K : Type*} [Field K] [CharZero K] {q : QuadraticForm ℚ V} {n : ℕ} {a : Fin n → ℚ}
    (e : q.Equivalent (diag a)) : (q.baseChange K).Equivalent (diag fun i => (a i : K)) :=
  (baseCongr e).trans (baseDiag (A := K) a)

/-- nt.quadratic.hasse-minkowski.proof (a). -/
theorem isotropic_iff {q : QuadraticForm ℚ V} (nd : q.Nondegenerate) :
    Isotropic q ↔ ∀ v : Place, Isotropic (q.baseChange v.Completion) := by
  obtain ⟨a,ha,e⟩ := diagonalise two_ne_zero nd rfl
  constructor
  · exact fun h v => isotropicCongr (baseCast e) (castZero (isotropicCongr e.symm h))
  · exact fun h => isotropicCongr e (zeros a ha fun v => isotropicCongr (baseCast e).symm (h v))

/-- nt.quadratic.hasse-minkowski.proof (a), at least five variables. -/
theorem fiveVariables {q : QuadraticForm ℚ V} (nd : q.Nondegenerate) (dim : 5 ≤ finrank ℚ V)
    (pos : ∃ x, 0 < q.baseChange ℝ x) (neg : ∃ x, q.baseChange ℝ x < 0) : Isotropic q := by
  obtain ⟨a,ha,e⟩ := diagonalise two_ne_zero nd rfl
  refine isotropicCongr e (zeros a ha fun v => ?_)
  cases v with
  | infinite =>
    obtain ⟨x,hx⟩ := pos
    obtain ⟨y,hy⟩ := neg
    obtain ⟨x',ex⟩ := (valueCongr (baseCast (K := ℝ) e) _).mp ⟨x,rfl⟩
    obtain ⟨y',ey⟩ := (valueCongr (baseCast (K := ℝ) e) _).mp ⟨y,rfl⟩
    exact realZero (ex.symm ▸ hx) (ey.symm ▸ hy)
  | prime p =>
    exact manyVariables (p := p) (q := diag fun i => (a i : ℚ_[p])) (nondegenerate twoNe fun i => castNe (ha i))
      (by rw [finrank_fin_fun]; exact dim)

/-- nt.quadratic.hasse-minkowski.proof (b). -/
theorem equivalent_iff {q : QuadraticForm ℚ V} {q' : QuadraticForm ℚ W} (nd : q.Nondegenerate) (nd' : q'.Nondegenerate) :
    q.Equivalent q' ↔ ∀ v : Place, (q.baseChange v.Completion).Equivalent (q'.baseChange v.Completion) := by
  refine ⟨fun h v => baseCongr h,fun h => ?_⟩
  have dim : finrank ℚ W = finrank ℚ V := by
    obtain ⟨f⟩ := h .infinite
    have := f.toLinearEquiv.finrank_eq
    rw [finrank_baseChange,finrank_baseChange] at this; exact this.symm
  obtain ⟨a,ha,e⟩ := diagonalise two_ne_zero nd rfl
  obtain ⟨b,hb,e'⟩ := diagonalise two_ne_zero nd' dim
  exact e.trans ((isometric a b ha hb fun v => (baseCast e).symm.trans ((h v).trans (baseCast e'))).trans e'.symm)

end Spaces

/-- nt.quadratic.hasse-minkowski.proof: for nondegenerate quadratic forms on finite-dimensional spaces over `ℚ`,
zeros and isometries exist over `ℚ` exactly if they exist over `ℚ_v` for every place `v`, and a form in at least
five variables with positive and negative real values has a rational zero. -/
theorem hasseMinkowski :
    (∀ {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (q : QuadraticForm ℚ V), q.Nondegenerate →
      (Isotropic q ↔ ∀ v : Place, Isotropic (q.baseChange v.Completion)) ∧
      (5 ≤ finrank ℚ V → (∃ x, 0 < q.baseChange ℝ x) → (∃ x, q.baseChange ℝ x < 0) → Isotropic q)) ∧
    ∀ {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
      [FiniteDimensional ℚ W] (q : QuadraticForm ℚ V) (q' : QuadraticForm ℚ W), q.Nondegenerate → q'.Nondegenerate →
      (q.Equivalent q' ↔ ∀ v : Place, (q.baseChange v.Completion).Equivalent (q'.baseChange v.Completion)) :=
  ⟨fun _ nd => ⟨isotropic_iff nd,fiveVariables nd⟩,fun _ _ nd nd' => equivalent_iff nd nd'⟩

end Arche.Lessons.QuadraticForms.HasseMinkowski
