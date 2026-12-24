import Mathlib

namespace Arche.Lessons.Designs.StronglyRegular
open Finset Matrix
open scoped Matrix RealInnerProductSpace
noncomputable section

open Polynomial in
lemma integral (l m k : ℕ) (x : ℝ)
    (root : x^2 = (l-(m:ℝ))*x + (k-(m:ℝ))) (q : ℚ) (e : x = q) :
    ∃ a : ℤ, x = a := by
  let p : ℤ[X] := X^2 - (C ((l:ℤ)-m)*X + C ((k:ℤ)-m))
  have mon : p.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have h : aeval q p = 0 := by
    simp [p]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← e]
    linarith
  obtain ⟨a,ha⟩ := isInteger_of_is_root_of_monic mon h
  exact ⟨a,by rw [e,← ha]; simp⟩

lemma integers {k l m f g : ℕ} {a b : ℝ}
    (root : a^2 = (l-(m:ℝ))*a + (k-(m:ℝ))) (s : a+b = l-(m:ℝ))
    (trace : f*a + g*b = -(k:ℝ)) (ne : f ≠ g) :
    (∃ i : ℤ, a = i) ∧ (∃ j : ℤ, b = j) := by
  have d : (f:ℝ)-g ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have rat : a = (( (-(k:ℚ)-g*((l:ℚ)-m))/(f-g) : ℚ) : ℝ) := by
    push_cast
    apply (eq_div_iff d).mpr
    linear_combination trace - (g:ℝ)*s
  obtain ⟨i,hi⟩ := integral _ _ _ a root _ rat
  exact ⟨⟨i,hi⟩,⟨(l:ℤ)-m-i,by push_cast; linarith⟩⟩

lemma moore {k f g : ℕ} {a b : ℝ} (hk : 1 < k) (s : a+b = -1)
    (prod : a*b = 1-(k:ℝ)) (lt : b < a)
    (total : f+g = k^2) (trace : f*a+g*b = -(k:ℝ))
    (int : f ≠ g → (∃ i : ℤ, a = i) ∧ (∃ j : ℤ, b = j)) :
    k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  have t : (f:ℝ)+g = (k:ℝ)^2 := by exact_mod_cast total
  have eq : (a-b)*((f:ℝ)-g) = (k:ℝ)^2-2*k := by
    linear_combination 2*trace - ((f:ℝ)+g)*s + t
  by_cases e : f = g
  · rw [e,sub_self, mul_zero] at eq
    left
    have h : (1:ℝ) < k := by exact_mod_cast hk
    have : (k:ℝ) = 2 := by
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (k:ℝ)*(k-2) = 0 by linarith)).resolve_left
        (by linarith))
    exact_mod_cast this
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := int e
  let d := i-j
  have cast : (d:ℝ) = a-b := by simp [d,hi,hj]
  have pos : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  have sq : d^2 + 3 = 4*(k:ℤ) := by
    exact_mod_cast (show (d:ℝ)^2 + 3 = 4*k by rw [cast]; nlinarith [congrArg (· ^ 2) s])
  rw [← cast] at eq
  have div : d*((f:ℤ)-g) = (k:ℤ)^2-2*k := by exact_mod_cast eq
  have dvd : d ∣ 15 := by
    refine ⟨d^3-2*d-16*((f:ℤ)-g),?_⟩
    linear_combination -(d^2+3+4*(k:ℤ)-8)*sq + 16*div
  have small := Int.le_of_dvd (by decide : (0:ℤ) < 15) dvd
  interval_cases d <;> norm_num at sq <;> norm_num at dvd <;> omega

variable {V : Type} [Fintype V] [DecidableEq V] {k l m : ℕ} {A : Matrix V V ℝ}

/-- Adjacency matrix formulation. The common-neighbour count is the row dot product. -/
structure Regular (A : Matrix V V ℝ) (k l m : ℕ) : Prop where
  sym : A.IsHermitian
  simple : ∀ i j, A i j = 0 ∨ A i j = 1
  diag : ∀ i, A i i = 0
  degree : ∀ i, ∑ j, A i j = k
  common : ∀ i j, i ≠ j → ∑ x, A i x * A j x = if A i j = 1 then (l:ℝ) else m
  pos : 0 < m
  less : m < k
  bound : k < Fintype.card V - 1

lemma square (h : Regular A k l m) (i j : V) :
    (A*A) i j = (if i=j then (k:ℝ)-m else 0) + ((l:ℝ)-m)*A i j + m := by
  have sym (x) : A x j = A j x := by
    simpa using (congrArg (fun M : Matrix V V ℝ => M j x) h.sym.eq)
  rw [Matrix.mul_apply]
  simp_rw [sym]
  by_cases e : i = j
  · subst i
    have sq (x) : A j x * A j x = A j x := by rcases h.simple j x with a|a <;> simp [a]
    simp [sq,h.degree,h.diag]
  rw [h.common i j e,ite_eq_right e,← sym i]
  rcases h.simple i j with a|a <;> simp [a]

/-- comb.designs.strongly-regular.proof (a), two-step paths from a fixed vertex,
subtracting returns and the paths ending at neighbours. -/
theorem count (h : Regular A k l m) :
    (k:ℝ)*(k-l-1) = ((Fintype.card V:ℝ)-k-1)*m := by
  have b := h.bound
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have pairs : ∑ j, (A*A) p j = (k:ℝ)*k := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum,h.degree]
    rw [← sum_mul,h.degree]
  simp only [square h,sum_add_distrib,← mul_sum,h.degree,sum_ite_eq,mem_univ,
    ite_true,sum_const,card_univ,nsmul_eq_mul] at pairs
  linarith


lemma classify (h : Regular A k l m) :
    let E := h.sym.eigenvalues
    ∃ i, E i = k ∧ ∀ j, j ≠ i →
      E j ^ 2 = ((l:ℝ)-m)*E j + ((k:ℝ)-m) := by
  intro E
  let B := h.sym.eigenvectorBasis
  let x (i : V) := (B i).ofLp
  have b := h.bound
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have nonzero (i) : x i ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  have ev (i) : A *ᵥ x i = E i • x i := h.sym.mulVec_eigenvectorBasis i
  have row (i j) : ∑ t, A j t * x i t = E i * x i j := congrFun (ev i) j
  have scalar (i j) :
      (E i ^ 2 - ((l:ℝ)-m)*E i - ((k:ℝ)-m))*x i j = m * ∑ t, x i t := by
    have q : ∑ t, (A*A) j t * x i t = E i * (E i * x i j) := by
      change ((A*A) *ᵥ x i) j = _
      rw [← mulVec_mulVec,ev,mulVec_smul,ev]
      rfl
    simp only [square h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
      mem_univ,ite_true,mul_assoc,← mul_sum,row] at q
    linarith
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => 1)
  have existsSum : ∃ i, (∑ t, x i t) ≠ 0 := by
    by_contra! hz
    have r : B.repr u = 0 := by
      apply PiLp.ext
      intro i
      rw [B.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct,u,x] using hz i
    have z := B.repr.injective (r.trans B.repr.map_zero.symm)
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun y : EuclideanSpace ℝ V => y p) z)
  obtain ⟨i,hi⟩ := existsSum
  have nz : (m:ℝ) * ∑ t, x i t ≠ 0 := mul_ne_zero (by exact_mod_cast h.pos.ne') hi
  have factor := (mul_ne_zero_iff.mp ((scalar i p).trans_ne nz))
  have const (j) : x i j = x i p :=
    mul_left_cancel₀ factor.1 ((scalar i j).trans (scalar i p).symm)
  have principal : E i = k := by
    apply mul_right_cancel₀ factor.2
    rw [← row]
    simp_rw [const]
    rw [← sum_mul,h.degree]
  refine ⟨i,principal,?_⟩
  intro j ne
  have orth := B.orthonormal.inner_eq_zero ne
  rw [EuclideanSpace.inner_eq_star_dotProduct] at orth
  change (∑ t, x i t * star (x j t)) = 0 at orth
  simp only [star_trivial,const,← mul_sum] at orth
  have zero := (mul_eq_zero.mp orth).resolve_left factor.2
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (nonzero j)
  have q := scalar j t
  rw [zero,mul_zero] at q
  have z := (mul_eq_zero.mp q).resolve_right ht
  linarith


/-- comb.designs.strongly-regular.proof (a–d). Multiplicity counts indices in the
orthonormal eigenbasis. The final implication gives the Moore degrees. -/
theorem spectrum (h : Regular A k l m) :
    let E := h.sym.eigenvalues
    (k:ℝ)*(k-l-1) = ((Fintype.card V:ℝ)-k-1)*m ∧
    ∃ a b : ℝ, ∃ f g : ℕ, b < a ∧
      (∀ z : ℝ, z^2 = (l-(m:ℝ))*z + (k-(m:ℝ)) ↔ z = a ∨ z = b) ∧
      (∀ i, E i = k ∨ E i = a ∨ E i = b) ∧
      #{i | E i = k} = 1 ∧ #{i | E i = a} = f ∧ #{i | E i = b} = g ∧
      0 < f ∧ 0 < g ∧ f + g = Fintype.card V - 1 ∧ f*a + g*b = -(k:ℝ) ∧
      (f ≠ g → (∃ i : ℤ, a = i) ∧ (∃ j : ℤ, b = j)) ∧
      (l = 0 → m = 1 → Fintype.card V = k^2 + 1 ∧ (k=2 ∨ k=3 ∨ k=7 ∨ k=57)) := by
  intro E
  obtain ⟨i,hi,rest⟩ := classify h
  change E i = k at hi
  let v := Fintype.card V
  have bound : k < v-1 := h.bound
  have pos := h.pos
  have less := h.less
  have km : (m:ℝ) < k := by exact_mod_cast less
  let s := Real.sqrt (((l:ℝ)-m)^2 + 4*((k:ℝ)-m))
  let a := ((l:ℝ)-m+s)/2
  let b := ((l:ℝ)-m-s)/2
  have ds : 0 < ((l:ℝ)-m)^2 + 4*((k:ℝ)-m) := by nlinarith
  have ss : s^2 = ((l:ℝ)-m)^2 + 4*((k:ℝ)-m) := Real.sq_sqrt ds.le
  have lt : b < a := by unfold a b; have : 0 < s := Real.sqrt_pos.mpr ds; linarith
  have add : a+b = l-(m:ℝ) := by unfold a b; ring
  have prod : a*b = (m:ℝ)-k := by unfold a b; nlinarith
  have roots (z : ℝ) : z^2 = (l-(m:ℝ))*z + (k-(m:ℝ)) ↔ z = a ∨ z = b := by
    rw [← sub_eq_zero (a := z) (b := a),← sub_eq_zero (a := z) (b := b),← mul_eq_zero]
    rw [show (z-a)*(z-b) = z^2-((l-(m:ℝ))*z+(k-(m:ℝ))) by
      linear_combination prod - z*add]
    exact sub_eq_zero.symm
  have param := count h
  have nk : ¬ ((k:ℝ) = a ∨ (k:ℝ) = b) := by
    intro q
    have d := (roots _).mpr q
    have pv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    have pm : 0 < (m:ℝ) := by exact_mod_cast pos
    linarith [mul_pos pv pm]
  have other (j) (ne : j ≠ i) : E j = a ∨ E j = b := (roots _).mp (rest j ne)
  have simple : #{j | E j = k} = 1 := by
    apply card_eq_one.mpr
    use i
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    by_cases ne : j = i
    · simp [ne,hi]
    have := other j ne
    grind
  let U := univ.erase i
  let f := #{j ∈ U | E j = a}
  let g := #{j ∈ U | E j ≠ a}
  have total : f+g = v-1 := by
    unfold f g
    rw [card_filter_add_card_filter_not,card_erase_of_mem (mem_univ _),card_univ]
  have tr : f*a + g*b = -(k:ℝ) := by
    have z : ∑ j, E j = 0 := by
      refine Eq.trans (show ∑ j, E j = A.trace from h.sym.trace_eq_sum_eigenvalues.symm) ?_
      simp [Matrix.trace,h.diag]
    rw [← add_sum_erase _ _ (mem_univ i),hi] at z
    have t : ∑ j ∈ U, E j = f*a + g*b := by
      rw [← sum_filter_add_sum_filter_not U (fun j => E j = a)]
      have q (j) (hj : j ∈ U.filter fun j => E j ≠ a) : E j = b :=
        (other j (mem_erase.mp (mem_filter.mp hj).1).1).resolve_left (mem_filter.mp hj).2
      rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2),sum_congr rfl q]
      simp [f,g]
    exact t.symm.trans (eq_neg_of_add_eq_zero_right z)
  have int := integers ((roots a).mpr (.inl rfl)) add tr
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have big : (k:ℝ) < (f:ℝ)+g := by exact_mod_cast (show k < f+g by omega)
  have positive : 0 < f ∧ 0 < g := by
    by_contra! fail
    have ne : f ≠ g := by omega
    obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := int ne
    have impossible (z : ℤ) (e : ((f:ℝ)+g)*z = -(k:ℝ)) : False := by
      have q : (z:ℝ) < 0 := by nlinarith
      have w : (-1:ℝ) < z := by nlinarith
      have : z < 0 := by exact_mod_cast q
      have : -1 < z := by exact_mod_cast w
      omega
    by_cases e : f = 0
    · apply impossible t; rw [← ht]; simpa [e] using tr
    have d : g = 0 := by omega
    apply impossible r; rw [← hr]; simpa [d] using tr
  refine ⟨param,a,b,f,g,lt,roots,?_,simple,?_,?_,positive.1,positive.2,total,tr,int,?_⟩
  · intro j
    by_cases e : j = i
    · exact .inl (e.symm ▸ hi)
    exact .inr (other j e)
  · unfold f U
    congr 1
    ext j
    simp only [mem_filter,mem_univ,mem_erase]
    grind
  · unfold g U
    congr 1
    ext j
    simp only [mem_filter,mem_univ,mem_erase]
    by_cases e : j = i
    · grind
    have := other j e
    grind
  intro el em
  have order : Fintype.card V = k^2+1 := by
    rw [el,em] at param
    push_cast at param
    exact_mod_cast (show (Fintype.card V:ℝ) = (k:ℝ)^2+1 by linarith)
  refine ⟨order,moore (by omega : 1 < k) ?_ ?_ lt ?_ tr int⟩
  · simpa [el,em] using add
  · simpa [em] using prod
  · simpa [v,order] using total

end
end Arche.Lessons.Designs.StronglyRegular
