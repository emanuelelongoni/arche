import Mathlib
import Arche.Lessons.QuadraticForms.Formulas
import Arche.Lessons.QuadraticForms.Chains

/-! nt.quadratic.invariant.proof, step 2 and the statement. In part (a) the case of one variable is an
exception that the atom does not mention: `⟨1⟩` and `⟨4⟩` are isometric over `ℚ`, but a binary step needs two
places. See `oneVariable` and `exception`. -/

namespace Arche.Lessons.QuadraticForms.Invariant
open Shared Representing Diagonal Chains QuadraticMap Relation Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- `ε(q) = ∏_{i<j} (aᵢ,aⱼ)` for `q = ⟨a₁,…,aₙ⟩`. -/
noncomputable def hasse (a : Fin n → K) : ℤˣ := ∏ i, ∏ j ∈ Ioi i, hilb (a i) (a j)

lemma hasse_cons (t : K) (c : Fin n → K) : hasse (Fin.cons t c : Fin (n+1) → K) = (∏ j, hilb t (c j)) * hasse c := by
  unfold hasse
  rw [Fin.prod_univ_succ,Fin.prod_Ioi_zero]
  congr 1
  exact prod_congr rfl fun i _ => by rw [Fin.prod_Ioi_succ]; rfl

lemma hasse_pairs (a : Fin n → K) : hasse a = ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), hilb (a p.1) (a p.2) := by
  rw [prod_filter,← univ_product_univ,prod_product]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  exact prod_congr (by ext; simp) fun _ _ => rfl

/-- The product over all pairs does not depend on the order. -/
lemma hasse_perm (a : Fin n → K) (σ : Equiv.Perm (Fin n)) : hasse (a ∘ σ) = hasse a := by
  let f (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) := if σ p.1 < σ p.2 then (σ p.1,σ p.2) else (σ p.2,σ p.1)
  have mem (σ : Equiv.Perm (Fin n)) (p) (hp : p.1 < p.2) : (f σ p).1 < (f σ p).2 := by
    unfold f; split
    · assumption
    · rename_i h; exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hp.ne')
  have back (σ τ : Equiv.Perm (Fin n)) (h : ∀ x, τ (σ x) = x) (p) (hp : p.1 < p.2) : f τ (f σ p) = p := by
    unfold f; split <;> simp [h,hp,hp.le]
  rw [hasse_pairs,hasse_pairs]
  refine prod_nbij' (f σ) (f σ.symm) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · simpa using mem σ p (by simpa using hp)
  · simpa using mem σ.symm p (by simpa using hp)
  · exact back σ σ.symm (by simp) p (by simpa using hp)
  · exact back σ.symm σ (by simp) p (by simpa using hp)
  · unfold f; split
    · rfl
    · exact swap _ _

/-- The symbol is multiplicative in the first argument. This is proved for each `ℚ_v` in `Formulas.lean`. -/
def MulFirst (K : Type*) [Field K] : Prop :=
  ∀ a a' b : K, a ≠ 0 → a' ≠ 0 → b ≠ 0 → hilb (a*a') b = hilb a b * hilb a' b

lemma mulProd (mul : MulFirst K) {t : K} (ht : t ≠ 0) {c : Fin n → K} (hc : ∀ i, c i ≠ 0) :
    ∏ j, hilb t (c j) = hilb t (∏ j, c j) := by
  induction n with
  | zero => simp [ofSquare t (IsSquare.one)]
  | succ n ih =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,ih fun i => hc _,swap t (_*_),
      mul _ _ _ (hc 0) (prod_ne_zero_iff.mpr fun i _ => hc _) ht,swap t,swap t]

/-- `(a,b) = 1` exactly if `⟨a,b⟩` has the value `1`. -/
lemma hilb_value (two : (2 : K) ≠ 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilb a b = 1 ↔ ∃ x, diag ![a,b] x = 1 := by
  rw [value_iff two (nondegenerate two (fun i => by fin_cases i <;> simp [ha,hb])) 1,hilb_one]
  constructor
  · rintro ⟨x,y,z,ne,e⟩
    refine ⟨(![x,y],z),fun h => ne ?_,?_⟩
    · have h1 := congrArg (fun p => p.1 0) h
      have h2 := congrArg (fun p => p.1 1) h
      have h3 := congrArg Prod.snd h
      simp at h1 h2 h3; rw [h1,h2,h3]
    · rw [QuadraticMap.prod_apply,line_apply,pairValue]; linear_combination -e
  · rintro ⟨⟨x,z⟩,ne,e⟩
    refine ⟨x 0,x 1,z,fun h => ne ?_,?_⟩
    · simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun i => ?_) h.2.2
      fin_cases i
      · exact h.1
      · exact h.2.1
    · rw [QuadraticMap.prod_apply,line_apply,diag_apply,Fin.sum_univ_two] at e
      simp at e; linear_combination -e

/-- Step 2. A binary step does not change the invariant, and it changes the determinant by a square. -/
theorem stepInvariant (two : (2 : K) ≠ 0) (mul : MulFirst K) {a b : Fin n → K} (h : Step a b) :
    hasse a = hasse b ∧ ∃ s, ∏ i, b i = (∏ i, a i)*s^2 := by
  obtain ⟨na,nb,h | ⟨σ,rfl⟩⟩ := h
  swap
  · exact ⟨(hasse_perm a σ).symm,1,by rw [one_pow,mul_one]; exact Equiv.prod_comp σ a⟩
  obtain ⟨k,rfl,σ,x,y,x',y',r,iso,ha,hb⟩ := binaryFront h
  change a ∘ σ = _ at ha
  change b ∘ σ = _ at hb
  have va (i) : (Fin.cons x (Fin.cons y r : Fin (k+1) → K) : Fin (k+2) → K) i ≠ 0 := by rw [← ha]; exact na _
  have vb (i) : (Fin.cons x' (Fin.cons y' r : Fin (k+1) → K) : Fin (k+2) → K) i ≠ 0 := by rw [← hb]; exact nb _
  have hx : x ≠ 0 := va 0
  have hy : y ≠ 0 := va 1
  have hx' : x' ≠ 0 := vb 0
  have hy' : y' ≠ 0 := vb 1
  have hr (i) : r i ≠ 0 := va i.succ.succ
  obtain ⟨s,hs⟩ := pairDet two iso
  have s0 : s ≠ 0 := by rintro rfl; exact mul_ne_zero hx' hy' (by rw [hs]; ring)
  constructor
  · have first : hilb x y = hilb x' y' := congrOne (by
      rw [hilb_value two hx hy,hilb_value two hx' hy']; exact valueCongr iso 1)
    have other : (∏ j, hilb x (r j)) * ∏ j, hilb y (r j) = (∏ j, hilb x' (r j)) * ∏ j, hilb y' (r j) := by
      rw [← prod_mul_distrib,← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [← mul _ _ _ hx hy (hr j),← mul _ _ _ hx' hy' (hr j),hs,sqLeft _ _ s0]
    rw [← hasse_perm a σ,← hasse_perm b σ,ha,hb]
    simp only [hasse_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [first,mul_assoc,mul_assoc,← mul_assoc (∏ j, hilb x (r j)),other,mul_assoc]
  · refine ⟨s,?_⟩
    rw [← Equiv.prod_comp σ b,← Equiv.prod_comp σ a]
    change ∏ i, (b ∘ σ) i = (∏ i, (a ∘ σ) i)*s^2
    rw [ha,hb]
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    linear_combination (∏ i, r i)*hs

/-- With one variable the coefficients of isometric forms differ by a square. -/
lemma oneVariable {a b : Fin 1 → K} (hb : b 0 ≠ 0) : (diag a).Equivalent (diag b) ↔ ∃ s, s ≠ 0 ∧ b 0 = a 0*s^2 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (valueCongr h (b 0)).mpr ⟨fun _ => 1,by rw [diag_apply]; simp⟩
    rw [diag_apply] at hx
    have e : b 0 = a 0*x 0^2 := by rw [← hx]; simp
    exact ⟨x 0,by intro z; rw [z] at e; exact hb (e.trans (by ring)),e⟩
  · rintro ⟨s,hs,e⟩
    refine Equivalent.symm ⟨⟨LinearEquiv.smulOfNeZero K _ s hs,fun x => ?_⟩⟩
    change diag a (s • x) = _
    rw [diag_apply,diag_apply]; simp [e]; ring

/-- Step 2 along a chain. -/
theorem invariants (two : (2 : K) ≠ 0) (mul : MulFirst K) {a b : Fin n → K} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (h : (diag a).Equivalent (diag b)) :
    hasse a = hasse b ∧ ∃ s, ∏ i, b i = (∏ i, a i)*s^2 := by
  match n with
  | 0 => rw [Subsingleton.elim a b]; exact ⟨rfl,1,by ring⟩
  | 1 =>
    obtain ⟨s,-,e⟩ := (oneVariable (hb 0)).mp h
    exact ⟨by simp [hasse],s,by simpa using e⟩
  | n+2 =>
    have c := chain two a b ha hb h
    clear h hb
    induction c with
    | refl => exact ⟨rfl,1,by ring⟩
    | tail _ st ih =>
      obtain ⟨h1,s,h2⟩ := ih
      obtain ⟨k1,t,k2⟩ := stepInvariant two mul st
      exact ⟨h1.trans k1,s*t,by rw [k2,h2]; ring⟩

/-- In one variable the chains of part (a) do not reach all isometric forms. -/
theorem exception : (diag ![(1 : ℚ)]).Equivalent (diag ![(4 : ℚ)]) ∧ ¬ Chain ![(1 : ℚ)] ![(4 : ℚ)] := by
  refine ⟨(oneVariable (by simp)).mpr ⟨2,by norm_num,by simp; norm_num⟩,fun h => ?_⟩
  have fixed {b : Fin 1 → ℚ} (h : Chain ![(1 : ℚ)] b) : b = ![1] := by
    induction h with
    | refl => rfl
    | tail _ s ih =>
      obtain ⟨-,-,⟨i,j,ne,-⟩ | ⟨σ,rfl⟩⟩ := s
      · exact (ne (Subsingleton.elim _ _)).elim
      · rw [ih]; ext i; simp
  have := congrFun (fixed h) 0
  norm_num at this

lemma completionTwo (v : Place) : (2 : v.Completion) ≠ 0 := two_ne_zero

/-- nt.quadratic.invariant.proof, with the correction that part (a) needs: chains exist for every number of
variables except one, where isometric forms differ by a square. Part (b) holds for all numbers of variables. -/
theorem invariant :
    (∀ {K : Type*} [Field K], (1 : K)+1 ≠ 0 → ∀ {n : ℕ} (a b : Fin n → K), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      (diag a).Equivalent (diag b) → (n ≠ 1 → Chain a b) ∧ (n = 1 → ∃ s, s ≠ 0 ∧ ∀ i, b i = a i*s^2)) ∧
    ∀ (v : Place) {V : Type*} [AddCommGroup V] [Module v.Completion V] (q : QuadraticForm v.Completion V)
      {n : ℕ} (a b : Fin n → v.Completion), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      q.Equivalent (diag a) → q.Equivalent (diag b) → hasse a = hasse b ∧ Sim (∏ i, a i) (∏ i, b i) := by
  constructor
  · intro K _ two n a b ha hb h
    rw [one_add_one_eq_two] at two
    match n with
    | 0 => rw [Subsingleton.elim a b]; exact ⟨fun _ => .refl,by simp⟩
    | 1 =>
      obtain ⟨s,hs,e⟩ := (oneVariable (hb 0)).mp h
      exact ⟨by simp,fun _ => ⟨s,hs,fun i => by rw [Subsingleton.elim i 0,e]⟩⟩
    | n+2 => exact ⟨fun _ => chain two a b ha hb h,by simp⟩
  · intro v V _ _ q n a b ha hb h k
    obtain ⟨e,s,hs⟩ := invariants (completionTwo v) (fun _ _ _ => Formulas.mul v) ha hb (h.symm.trans k)
    refine ⟨e,(sim_iff_mul (prod_ne_zero_iff.mpr fun i _ => hb i)).mpr ⟨(∏ i, a i)*s,by rw [hs]; ring⟩⟩

end Arche.Lessons.QuadraticForms.Invariant
