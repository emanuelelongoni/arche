import Mathlib
import Arche.Lessons.QuadraticForms.TwoAdic

/-! nt.quadratic.formulas.proof-subgroups-of-index-two. The numbers `b` with `(a,b) = 1` form a subgroup of
index at most two. So the symbol is multiplicative, and its values on a few classes give the formulas.
Only definitions and lemmas on squares are taken from the files of the other proof, none of its values
of the symbol. -/

namespace Arche.Lessons.QuadraticForms.SubgroupsOfIndexTwo
open Shared PadicInt Padic.Squares OddPrimes TwoAdic

section General
variable {K : Type*} [Field K]

/-- Step 1: the group `N_a` of the nonzero numbers `z² - ay²`. -/
def N (a : K) : Subgroup Kˣ where
  carrier := {b | ∃ z y : K, (b : K) = z^2 - a*y^2}
  one_mem' := ⟨1,0,by simp⟩
  mul_mem' := by
    rintro b c ⟨z,y,h⟩ ⟨t,s,k⟩
    exact ⟨_,_,by rw [Units.val_mul,h,k]; exact normMul z y t s⟩
  inv_mem' := by
    rintro b ⟨z,y,h⟩
    have := b.ne_zero
    refine ⟨z/b,y/b,?_⟩
    rw [Units.val_inv_eq_inv_val]
    field_simp
    exact h

/-- Step 1: `(a,b) = 1` if and only if `b` lies in `N_a`. -/
lemma mem {a : K} (ha : ¬ IsSquare a) (b : Kˣ) : hilb a (b : K) = 1 ↔ b ∈ N a := by
  rw [swap,hilb_one,isNorm ha]; rfl

/-- The nonzero squares. -/
def squares (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {x | IsSquare (x : K)}
  one_mem' := by simp
  mul_mem' := fun {x y} h k => by change IsSquare ((x*y : Kˣ) : K); rw [Units.val_mul]; exact h.mul k
  inv_mem' := fun {x} h => by simpa using IsSquare.inv h

lemma squares_le (a : K) : squares K ≤ N a := by
  rintro x ⟨c,hc⟩
  exact ⟨c,0,by rw [hc]; ring⟩

/-- `N_a` depends only on the class of `a`. -/
lemma N_congr (a : K) {c : K} (hc : c ≠ 0) : N (a*c^2) = N a := by
  ext b
  constructor
  · rintro ⟨z,y,h⟩; exact ⟨z,c*y,by rw [h]; ring⟩
  · rintro ⟨z,y,h⟩; exact ⟨z,y/c,by rw [h]; field_simp⟩

/-- `N_a` has a finite index, and it is at most two. -/
def AtMostTwo (a : K) : Prop := (N a).index ≠ 0 ∧ (N a).index ≤ 2

/-- Step 2, the count. If there are at most `n` classes modulo squares, and `k` different ones lie in
`N_a`, where `n < 3k`, then the index of `N_a` is at most two. -/
lemma count {n k : ℕ} (small : n < 3*k) (f : Fin n → K) (hf : ∀ i, f i ≠ 0)
    (all : ∀ x : K, x ≠ 0 → ∃ i, ∃ c : K, x = f i*c^2)
    {a : K} (g : Fin k → K) (hg : ∀ i, g i ≠ 0) (inN : ∀ i, ∃ z y : K, g i = z^2 - a*y^2)
    (dist : ∀ i j, i < j → ¬ IsSquare (g i * g j)) : AtMostTwo a := by
  have sur : Function.Surjective (fun i => (QuotientGroup.mk (Units.mk0 (f i) (hf i)) : Kˣ ⧸ squares K)) := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i,c,h⟩ := all x x.ne_zero
    refine ⟨i,QuotientGroup.eq.mpr ⟨c,?_⟩⟩
    have := hf i
    simp only [Units.val_mul,Units.val_inv_eq_inv_val,Units.val_mk0]
    rw [h]; field_simp
  have fin : Finite (Kˣ ⧸ squares K) := Finite.of_surjective _ sur
  have le : (squares K).index ≤ n := by simpa [Subgroup.index] using Nat.card_le_card_of_surjective _ sur
  have ne : (squares K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have prod := Subgroup.relIndex_mul_index (squares_le a)
  have rel : (squares K).relIndex (N a) ≠ 0 := by rintro h; rw [h,zero_mul] at prod; exact ne prod.symm
  have : Finite (N a ⧸ (squares K).subgroupOf (N a)) := Nat.finite_of_card_ne_zero rel
  let m (i : Fin k) : N a := ⟨Units.mk0 (g i) (hg i),inN i⟩
  have ds (i j) (h : i ≠ j) : ¬ IsSquare (g i * g j) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact dist _ _ h
    · rw [mul_comm]; exact dist _ _ h
  have inj : Function.Injective (fun i => (QuotientGroup.mk (m i) : N a ⧸ (squares K).subgroupOf (N a))) := by
    intro i j h
    by_contra d
    obtain ⟨c,hc⟩ := QuotientGroup.eq.mp h
    have gi := hg i
    replace hc : (g i)⁻¹*g j = c*c := hc
    exact ds i j d ⟨c*g i,by field_simp at hc; linear_combination g i*hc⟩
  have ge : k ≤ (squares K).relIndex (N a) := by
    simpa [Subgroup.relIndex,Subgroup.index] using Nat.card_le_card_of_injective _ inj
  have nz : (N a).index ≠ 0 := by rintro h; rw [h,mul_zero] at prod; exact ne prod.symm
  refine ⟨nz,?_⟩
  by_contra! big
  have := Nat.mul_le_mul ge (Nat.succ_le_of_lt big)
  omega

/-- Step 3: the product of two elements outside a subgroup of index at most two lies inside. -/
lemma outside {G : Type*} [Group G] {H : Subgroup G} (h0 : H.index ≠ 0) (h2 : H.index ≤ 2) {x y : G}
    (hx : x ∉ H) (hy : y ∉ H) : x*y ∈ H := by
  have two : H.index = 2 := by
    have : H.index ≠ 1 := fun h => hx (by rw [Subgroup.index_eq_one.mp h]; trivial)
    omega
  exact (Subgroup.mul_mem_iff_of_index_two two).mpr (iff_of_false hx hy)

/-- Step 3: the symbol is multiplicative, before any value `-1` is known. -/
lemma right (H : ∀ a : K, a ≠ 0 → ¬ IsSquare a → AtMostTwo a) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : hilb a (b*c) = hilb a b * hilb a c := by
  by_cases sq : IsSquare a
  · rw [ofSquareLeft _ sq,ofSquareLeft _ sq,ofSquareLeft _ sq,one_mul]
  obtain ⟨h0,h2⟩ := H a ha sq
  lift b to Kˣ using hb.isUnit
  lift c to Kˣ using hc.isUnit
  have val (x : Kˣ) (hx : x ∉ N a) : hilb a (x : K) = -1 :=
    Int.units_ne_iff_eq_neg.mp fun h => hx ((mem sq x).mp h)
  rw [← Units.val_mul]
  by_cases hb : b ∈ N a <;> by_cases hc : c ∈ N a
  · rw [(mem sq _).mpr hb,(mem sq _).mpr hc,(mem sq _).mpr (mul_mem hb hc),one_mul]
  · rw [(mem sq _).mpr hb,val c hc,val _ (fun h => hc ((Subgroup.mul_mem_cancel_left _ hb).mp h)),one_mul]
  · rw [(mem sq _).mpr hc,val b hb,val _ (fun h => hb ((Subgroup.mul_mem_cancel_right _ hc).mp h)),mul_one]
  · rw [val b hb,val c hc,(mem sq _).mpr (outside h0 h2 hb hc)]; rfl

lemma left (H : ∀ a : K, a ≠ 0 → ¬ IsSquare a → AtMostTwo a) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : hilb (a*b) c = hilb a c * hilb b c := by
  rw [swap,right H hc ha hb,swap c,swap c]

lemma power (H : ∀ a : K, a ≠ 0 → ¬ IsSquare a → AtMostTwo a) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) :
    hilb (a^n) b = hilb a b^n := by
  let f : Kˣ →* ℤˣ :=
    { toFun := fun x => hilb (x : K) b
      map_one' := ofSquareLeft _ (by simp)
      map_mul' := fun x y => by rw [Units.val_mul]; exact left H x.ne_zero y.ne_zero hb }
  simpa [f] using map_zpow f (Units.mk0 a ha) n

/-- Multiply out `(π^α u, π^β w)`. -/
lemma expand (H : ∀ a : K, a ≠ 0 → ¬ IsSquare a → AtMostTwo a) {π u w : K} (hπ : π ≠ 0) (hu : u ≠ 0)
    (hw : w ≠ 0) (α β : ℤ) :
    hilb (π^α*u) (π^β*w) = (hilb π π^(α*β) * hilb π w^α) * (hilb u π^β * hilb u w) := by
  have a := zpow_ne_zero α hπ
  have b := zpow_ne_zero β hπ
  rw [left H a hu (mul_ne_zero b hw),right H a b hw,right H hu b hw,power H hπ hw,power H hπ b,
    swap π (π^β),power H hπ hπ,swap u (π^β),power H hπ hu,swap π u,← zpow_mul,mul_comm β]

end General

section Odd
variable {p : ℕ} [hp : Fact p.Prime]

/-- Units with the same symbol differ by a square. -/
lemma same (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) (l : leg u = leg w) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (u : ℚ_[p]) = w*c^2 := by
  have s : IsSquare ((u*w : ℤ_[p]) : ℚ_[p]) :=
    (leg_square h (hu.mul hw)).mpr (by rw [leg_mul hu hw,l]; exact Int.units_mul_self _)
  rw [PadicInt.coe_mul] at s
  exact ((sim_iff_mul (unitNe hw)).mpr s).exists (unitNe hu) (unitNe hw)

/-- A unit `e` whose remainder is not a square. -/
lemma nonsquare (h : p ≠ 2) : ∃ e : ℤ_[p], IsUnit e ∧ leg e = -1 := by
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨b,rfl⟩ := lift x
  exact ⟨b,(unitRed b).mpr (by intro z; rw [z] at hx; exact hx (IsSquare.zero)),
    Int.units_ne_iff_eq_neg.mp fun l => hx (leg_one.mp l)⟩

/-- `p` divides `pu` to an odd power, so `pu` is not a square. -/
lemma oddOrder {u : ℤ_[p]} (hu : IsUnit u) : ¬ IsSquare ((p : ℚ_[p])*u) := fun s =>
  absurd ((criterion _ (mul_ne_zero pNe (unitNe hu)) (1,u) ⟨hu,by simp⟩).mp s).1 (by change ¬ Even (1:ℤ); decide)

/-- The four classes `1, e, p, ep`. -/
lemma fourClasses (h : p ≠ 2) {e : ℤ_[p]} (he : IsUnit e) (le : leg e = -1) (x : ℚ_[p]) (hx : x ≠ 0) :
    ∃ i, ∃ c : ℚ_[p], c ≠ 0 ∧ x = (![1,(e : ℚ_[p]),p*(1 : ℤ_[p]),p*e] : Fin 4 → ℚ_[p]) i*c^2 := by
  obtain ⟨⟨α,u⟩,⟨hu,rfl⟩,_⟩ := decompose x hx
  have l1 : leg (1 : ℤ_[p]) = 1 := leg_one.mpr (by simp)
  have np := pNe (p := p)
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α <;> rcases Int.units_eq_one_or (leg u) with l | l
  · obtain ⟨c,hc,k'⟩ := same h hu isUnit_one (l.trans l1.symm)
    refine ⟨0,(p : ℚ_[p])^k*c,mul_ne_zero (zpow_ne_zero _ np) hc,?_⟩
    simp only [Matrix.cons_val]; rw [k',two_mul,zpow_add₀ np]; push_cast; ring
  · obtain ⟨c,hc,k'⟩ := same h hu he (l.trans le.symm)
    refine ⟨1,(p : ℚ_[p])^k*c,mul_ne_zero (zpow_ne_zero _ np) hc,?_⟩
    simp only [Matrix.cons_val]; rw [k',two_mul,zpow_add₀ np]; ring
  · obtain ⟨c,hc,k'⟩ := same h hu isUnit_one (l.trans l1.symm)
    refine ⟨2,(p : ℚ_[p])^k*c,mul_ne_zero (zpow_ne_zero _ np) hc,?_⟩
    simp only [Matrix.cons_val]; rw [k',two_mul,zpow_add₀ np,zpow_add₀ np,zpow_one]; ring
  · obtain ⟨c,hc,k'⟩ := same h hu he (l.trans le.symm)
    refine ⟨3,(p : ℚ_[p])^k*c,mul_ne_zero (zpow_ne_zero _ np) hc,?_⟩
    simp only [Matrix.cons_val]; rw [k',two_mul,zpow_add₀ np,zpow_add₀ np,zpow_one]; ring

/-- Step 2: the sets of all `z²` and of all `e + ey²` modulo `p` meet, since each has at least
`(p+1)/2` elements. -/
lemma meet (h : p ≠ 2) {e : ZMod p} (he : e ≠ 0) : ∃ z y : ZMod p, z^2 - e*y^2 = e := by
  classical
  let A : Finset (ZMod p) := Finset.univ.image (fun z => z^2)
  let B : Finset (ZMod p) := Finset.univ.image (fun y => e+e*y^2)
  have cA : p+1 ≤ 2*A.card := by
    have k := FiniteField.card_image_polynomial_eval (R := ZMod p) (p := Polynomial.X^2) (by simp)
    rw [ZMod.card,Polynomial.natDegree_X_pow] at k
    simp only [Polynomial.eval_pow,Polynomial.eval_X] at k
    have o := hp.out.eq_two_or_odd.resolve_left h
    change p ≤ 2*A.card at k
    omega
  have cB : B.card = A.card := by
    have : B = A.image (fun s => e+e*s) := by simp [A,B,Finset.image_image,Function.comp_def]
    rw [this]
    exact Finset.card_image_of_injective _ fun s t k => mul_left_cancel₀ he (add_left_cancel k)
  have nd : ¬ Disjoint A B := by
    intro d
    have := (Finset.card_union_of_disjoint d).symm.trans_le (Finset.card_le_univ _)
    rw [ZMod.card] at this
    omega
  obtain ⟨s,sA,sB⟩ := Finset.not_disjoint_iff.mp nd
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp sA
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp sB
  exact ⟨z,y,by linear_combination -hy⟩

/-- Step 2 for `a = e`: a number `z² - ey²` that differs from `e` by a square. -/
lemma eNorm (h : p ≠ 2) {e : ℤ_[p]} (he : IsUnit e) :
    ∃ v : ℤ_[p], IsUnit v ∧ leg v = leg e ∧ ∃ z y : ℚ_[p], (v : ℚ_[p]) = z^2 - e*y^2 := by
  obtain ⟨z,y,k⟩ := meet h ((unitRed e).mp he)
  obtain ⟨z,rfl⟩ := lift z
  obtain ⟨y,rfl⟩ := lift y
  have red : toZMod (z^2-e*y^2) = toZMod e := by simpa using k
  exact ⟨z^2-e*y^2,(unitRed _).mpr (by rw [red]; exact (unitRed e).mp he),by unfold leg; rw [red],
    z,y,by push_cast; ring⟩

/-- Step 2 for odd `p`. -/
lemma indexOdd (h : p ≠ 2) (a : ℚ_[p]) (ha : a ≠ 0) (sq : ¬ IsSquare a) : AtMostTwo a := by
  obtain ⟨e,he,le⟩ := nonsquare h
  have ne := unitNe he
  have np := pNe (p := p)
  have done {a : ℚ_[p]} (r : ℚ_[p]) (hr : r ≠ 0) (n : ¬ IsSquare r) (k : ∃ z y : ℚ_[p], r = z^2-a*y^2) :
      AtMostTwo a := by
    refine count (n := 4) (k := 2) (by norm_num) ![1,(e : ℚ_[p]),p*(1 : ℤ_[p]),p*e] ?_
      (fun x hx => (fourClasses h he le x hx).imp fun i ⟨c,_,k⟩ => ⟨c,k⟩) ![1,r] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp [ne,np]
    · intro i; fin_cases i <;> simp [hr]
    · intro i; fin_cases i
      · exact ⟨1,0,by simp⟩
      · exact k
    · intro i j ij; fin_cases i <;> fin_cases j <;> simp_all
  have minus {u : ℤ_[p]} (hu : IsUnit u) : AtMostTwo ((p : ℚ_[p])*u) := by
    refine done (-((p : ℚ_[p])*u)) (neg_ne_zero.mpr (mul_ne_zero np (unitNe hu))) ?_ ⟨0,1,by ring⟩
    have := oddOrder hu.neg
    rwa [PadicInt.coe_neg,mul_neg] at this
  obtain ⟨i,c,hc,rfl⟩ := fourClasses h he le a ha
  rw [AtMostTwo,N_congr _ hc]
  fin_cases i
  · exact absurd ⟨c,by simp [pow_two]⟩ sq
  · obtain ⟨v,hv,lv,k⟩ := eNorm h he
    exact done _ (unitNe hv) (by rw [leg_square h hv,lv,le]; decide) k
  · exact minus isUnit_one
  · exact minus he

/-- Step 4: units have the symbol one, by `(e,e) = 1`. -/
lemma unitsOne (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) : hilb (u : ℚ_[p]) w = 1 := by
  rcases Int.units_eq_one_or (leg u) with l | l
  · exact ofSquareLeft _ ((leg_square h hu).mpr l)
  rcases Int.units_eq_one_or (leg w) with k | k
  · exact ofSquare _ ((leg_square h hw).mpr k)
  obtain ⟨v,hv,lv,z,y,e⟩ := eNorm h hu
  obtain ⟨c,hc,q⟩ := same h hw hv (k.trans (l.symm.trans lv.symm))
  rw [q,sqRight _ _ hc]
  exact hilb_one.mpr ⟨y,1,z,by simp,by rw [e]; ring⟩

/-- Step 4: `p` is not of the form `z² - ey²`, because the right side has an even order. -/
lemma notNorm {e : ℤ_[p]} (le : leg e = -1) (z y : ℚ_[p]) : (p : ℚ_[p]) ≠ z^2 - e*y^2 := by
  intro q
  have np := pNe (p := p)
  -- divide by the coordinate with the larger absolute value
  obtain ⟨m,s,t,hm,un,hz,hy⟩ : ∃ (m : ℚ_[p]) (s t : ℤ_[p]), m ≠ 0 ∧ (IsUnit s ∨ IsUnit t) ∧ z = m*s ∧ y = m*t := by
    rcases le_total ‖y‖ ‖z‖ with k | k
    · have hz : z ≠ 0 := by
        rintro rfl
        have : y = 0 := by simpa using k
        rw [this] at q; exact np (by simpa using q)
      exact ⟨z,1,⟨y/z,(norm_div _ _).trans_le (div_le_one_of_le₀ k (norm_nonneg _))⟩,hz,.inl isUnit_one,
        by simp,by change y = z*(y/z); field_simp⟩
    · have hy : y ≠ 0 := by
        rintro rfl
        have : z = 0 := by simpa using k
        rw [this] at q; exact np (by simpa using q)
      exact ⟨y,⟨z/y,(norm_div _ _).trans_le (div_le_one_of_le₀ k (norm_nonneg _))⟩,1,hy,.inr isUnit_one,
        by change z = y*(z/y); field_simp,by simp⟩
  have hv : IsUnit (s^2-e*t^2) := by
    rw [unitRed]
    intro zero
    simp only [map_sub,map_mul,map_pow] at zero
    have t0 : toZMod t = 0 := by
      by_contra t0
      have : leg e = 1 := leg_one.mpr ⟨toZMod s/toZMod t,by field_simp; linear_combination -zero⟩
      rw [this] at le; exact absurd le (by decide)
    have s0 : toZMod s = 0 := by simpa [t0] using zero
    exact un.elim (fun k => (unitRed s).mp k s0) (fun k => (unitRed t).mp k t0)
  refine oddOrder hv ⟨m*((s^2-e*t^2 : ℤ_[p]) : ℚ_[p]),?_⟩
  rw [q,hz,hy]; push_cast; ring

/-- Step 4: `(u,p) = (u/p)` for each unit `u`. -/
lemma unitPrime (h : p ≠ 2) {u : ℤ_[p]} (hu : IsUnit u) : hilb (u : ℚ_[p]) p = leg u := by
  rcases Int.units_eq_one_or (leg u) with l | l
  · rw [l,ofSquareLeft _ ((leg_square h hu).mpr l)]
  have ns : ¬ IsSquare (u : ℚ_[p]) := by rw [leg_square h hu,l]; decide
  rw [l,swap,hilb_neg,isNorm ns]
  rintro ⟨z,y,q⟩
  exact notNorm l z y q

/-- Step 4: `(p,p) = (p,-p)(p,-1) = (-1/p)`. -/
lemma primePrime (h : p ≠ 2) : hilb (p : ℚ_[p]) p = (-1)^((p-1)/2) := by
  have np := pNe (p := p)
  have k := unitPrime h (u := (-1 : ℤ_[p])) isUnit_one.neg
  rw [leg_neg_one h] at k
  rw [← k,show hilb (p : ℚ_[p]) p = hilb (p : ℚ_[p]) (-p*-1) by simp,
    right (indexOdd h) np (neg_ne_zero.mpr np) (by simp),negSelf,one_mul,swap]
  simp

/-- Step 4: part (a). -/
theorem oddFormula (h : p ≠ 2) (α β : ℤ) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((p : ℚ_[p])^α*u) ((p : ℚ_[p])^β*w) = (-1)^(α*β*((p-1)/2 : ℕ)) * leg u^β * leg w^α := by
  rw [expand (indexOdd h) pNe (unitNe hu) (unitNe hw),primePrime h,unitsOne h hu hw,unitPrime h hu,
    swap _ (w : ℚ_[p]),unitPrime h hw,mul_one,mul_comm (α*β),zpow_mul _ _ (α*β),zpow_natCast]
  exact mul_right_comm _ _ _

/-- Step 6 for odd `p`: if `(a,e) = (a,p) = 1`, then `a` is a square. -/
lemma oddPartner (h : p ≠ 2) {a : ℚ_[p]} (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    ∃ b : ℚ_[p], b ≠ 0 ∧ hilb a b = -1 := by
  by_contra! no
  replace no (b : ℚ_[p]) (hb : b ≠ 0) : hilb a b = 1 := by
    by_contra n; exact no b hb (Int.units_ne_iff_eq_neg.mp n)
  obtain ⟨e,he,le⟩ := nonsquare h
  obtain ⟨⟨α,u⟩,⟨hu,rfl⟩,_⟩ := decompose a ha
  have l1 : leg (1 : ℤ_[p]) = 1 := leg_one.mpr (by simp)
  have x := oddFormula h α 0 hu he
  rw [no _ (mul_ne_zero (zpow_ne_zero _ pNe) (unitNe he)),le] at x
  have y := oddFormula h α 1 hu isUnit_one
  rw [no _ (mul_ne_zero (zpow_ne_zero _ pNe) (unitNe isUnit_one)),l1] at y
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
  · rw [mul_one,mul_assoc 2,evenPow] at y
    exact sq ((criterion _ ha (2*k,u) ⟨hu,rfl⟩).mpr ⟨even_two_mul k,
      (odd h u hu).mpr (leg_one.mp (by simpa using y.symm))⟩)
  · rw [oddPow] at x; simp at x

end Odd

section Two

/-- An odd number that is not `1` modulo eight is not a square in `ℚ_2`. -/
lemma oddInt (m : ℤ) (o : (m : ZMod 8) = 3 ∨ (m : ZMod 8) = 5 ∨ (m : ZMod 8) = 7) : ¬ IsSquare (m : ℚ_[2]) := by
  have rm : r (m : ℤ_[2]) = m := map_intCast _ _
  have hu : IsUnit (m : ℤ_[2]) := rUnit.mpr (.inr (by rwa [rm]))
  rw [show (m : ℚ_[2]) = ((m : ℤ_[2]) : ℚ_[2]) by simp,integralSquare _ hu,two _ hu,eight,r,map_sub,map_one,
    sub_eq_zero]
  change r (m : ℤ_[2]) ≠ 1
  rw [rm]
  revert o; generalize (m : ZMod 8) = x; revert x; decide

/-- Twice an odd number is not a square in `ℚ_2`. -/
lemma twiceInt (m : ℤ) (o : (m : ZMod 8) = 1 ∨ (m : ZMod 8) = 3 ∨ (m : ZMod 8) = 5 ∨ (m : ZMod 8) = 7) :
    ¬ IsSquare ((2*m : ℤ) : ℚ_[2]) := by
  have hu : IsUnit (m : ℤ_[2]) := rUnit.mpr (by rwa [r,map_intCast])
  have := oddOrder hu
  simpa using this

/-- If `um ≡ 1 (mod 8)`, then `u` and `m` differ by a square. -/
lemma classOf {u : ℤ_[2]} (m : ℤ) (h : r u*m = 1) : ∃ c : ℚ_[2], c ≠ 0 ∧ (u : ℚ_[2]) = m*c^2 := by
  have e : r (u*m) = 1 := by rw [r,map_mul,map_intCast]; exact h
  obtain ⟨d,hd,k⟩ := root e
  have hm : (m : ℚ_[2]) ≠ 0 := by
    intro z
    have : m = 0 := by exact_mod_cast z
    rw [this,Int.cast_zero,mul_zero] at h; exact absurd h (by decide)
  refine ⟨d/m,div_ne_zero hd hm,?_⟩
  push_cast at k
  field_simp
  linear_combination -k

/-- The eight classes. -/
noncomputable def classes : Fin 8 → ℚ_[2] := ![1,-1,5,-5,2,-2,10,-10]

lemma eightClasses (x : ℚ_[2]) (hx : x ≠ 0) : ∃ i, ∃ c : ℚ_[2], c ≠ 0 ∧ x = classes i*c^2 := by
  obtain ⟨⟨α,u⟩,⟨hu,rfl⟩,_⟩ := decompose x hx
  have n2 : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num
  have go (m : ℤ) (h : r u*m = 1) (i j : Fin 8) (hi : classes i = m) (hj : classes j = 2*m) :
      ∃ i, ∃ c : ℚ_[2], c ≠ 0 ∧ ((2 : ℕ) : ℚ_[2])^α*u = classes i*c^2 := by
    obtain ⟨c,hc,k'⟩ := classOf m h
    obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
    · refine ⟨i,((2 : ℕ) : ℚ_[2])^k*c,mul_ne_zero (zpow_ne_zero _ n2) hc,?_⟩
      rw [hi,k',two_mul,zpow_add₀ n2]; ring
    · refine ⟨j,((2 : ℕ) : ℚ_[2])^k*c,mul_ne_zero (zpow_ne_zero _ n2) hc,?_⟩
      rw [hj,k',two_mul,zpow_add₀ n2,zpow_add₀ n2,zpow_one]; push_cast; ring
  rcases rUnit.mp hu with h | h | h | h
  · exact go 1 (by rw [h]; decide) 0 4 (by simp [classes]) (by simp [classes])
  · exact go (-5) (by rw [h]; decide) 3 7 (by simp [classes]) (by simp [classes]; norm_num)
  · exact go 5 (by rw [h]; decide) 2 6 (by simp [classes]) (by simp [classes]; norm_num)
  · exact go (-1) (by rw [h]; decide) 1 5 (by simp [classes]) (by simp [classes])

/-- Two classes `s, t` in `N_a`, different from each other and from `1`, are enough. -/
lemma column {a : ℚ_[2]} (s t : ℚ_[2]) (hs : ¬ IsSquare s) (ht : ¬ IsSquare t) (hst : ¬ IsSquare (s*t))
    (ks : ∃ z y : ℚ_[2], s = z^2-a*y^2) (kt : ∃ z y : ℚ_[2], t = z^2-a*y^2) : AtMostTwo a := by
  have s0 : s ≠ 0 := by rintro rfl; exact hs IsSquare.zero
  have t0 : t ≠ 0 := by rintro rfl; exact ht IsSquare.zero
  refine count (n := 8) (k := 3) (by norm_num) classes ?_
    (fun x hx => (eightClasses x hx).imp fun i ⟨c,_,k⟩ => ⟨c,k⟩) ![1,s,t] ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [classes]
  · intro i; fin_cases i <;> simp [s0,t0]
  · intro i; fin_cases i
    · exact ⟨1,0,by simp⟩
    · exact ks
    · exact kt
  · intro i j ij; fin_cases i <;> fin_cases j <;> simp_all

/-- Step 2 for `p = 2`: the table. -/
lemma indexTwo (a : ℚ_[2]) (ha : a ≠ 0) (sq : ¬ IsSquare a) : AtMostTwo a := by
  obtain ⟨i,c,hc,rfl⟩ := eightClasses a ha
  rw [AtMostTwo,N_congr _ hc]
  have m1 : ¬ IsSquare (-1 : ℚ_[2]) := by simpa using oddInt (-1) (by decide)
  have m5 : ¬ IsSquare (-5 : ℚ_[2]) := by simpa using oddInt (-5) (by decide)
  have p5 : ¬ IsSquare (5 : ℚ_[2]) := by simpa using oddInt 5 (by decide)
  have p3 : ¬ IsSquare (3 : ℚ_[2]) := by simpa using oddInt 3 (by decide)
  have p11 : ¬ IsSquare (11 : ℚ_[2]) := by simpa using oddInt 11 (by decide)
  have p2 : ¬ IsSquare (2 : ℚ_[2]) := by simpa using twiceInt 1 (by decide)
  have m2 : ¬ IsSquare (-2 : ℚ_[2]) := by simpa using twiceInt (-1) (by decide)
  have p6 : ¬ IsSquare (6 : ℚ_[2]) := by have := twiceInt 3 (by decide); norm_num at this; exact this
  have p10 : ¬ IsSquare (10 : ℚ_[2]) := by have := twiceInt 5 (by decide); norm_num at this; exact this
  have m10 : ¬ IsSquare (-10 : ℚ_[2]) := by have := twiceInt (-5) (by decide); norm_num at this; exact this
  have p30 : ¬ IsSquare (30 : ℚ_[2]) := by have := twiceInt 15 (by decide); norm_num at this; exact this
  have p110 : ¬ IsSquare (110 : ℚ_[2]) := by have := twiceInt 55 (by decide); norm_num at this; exact this
  fin_cases i
  · exact absurd ⟨c,by simp [classes,pow_two]⟩ sq
  · exact column 2 5 p2 p5 (by norm_num; exact p10) ⟨1,1,by simp [classes]; norm_num⟩ ⟨2,1,by simp [classes]; norm_num⟩
  · exact column (-1) (-5) m1 m5 (by norm_num; exact p5) ⟨1/2,1/2,by simp [classes]; norm_num⟩
      ⟨0,1,by simp [classes]⟩
  · exact column 5 6 p5 p6 (by norm_num; exact p30) ⟨0,1,by simp [classes]⟩ ⟨1,1,by simp [classes]; norm_num⟩
  · exact column (-1) (-2) m1 m2 (by norm_num; exact p2) ⟨1,1,by simp [classes]; norm_num⟩ ⟨0,1,by simp [classes]⟩
  · exact column 2 3 p2 p3 (by norm_num; exact p6) ⟨0,1,by simp [classes]⟩ ⟨1,1,by simp [classes]; norm_num⟩
  · exact column (-1) (-10) m1 m10 (by norm_num; exact p10) ⟨1/3,1/3,by simp [classes]; norm_num⟩
      ⟨0,1,by simp [classes]⟩
  · exact column 10 11 p10 p11 (by norm_num; exact p110) ⟨0,1,by simp [classes]⟩ ⟨1,1,by simp [classes]; norm_num⟩

/-- Step 5: the six values on `-1, 2, 5`. -/
lemma minusTwo : hilb (-1 : ℚ_[2]) 2 = 1 := hilb_one.mpr ⟨1,1,1,by simp,by norm_num⟩
lemma minusFive : hilb (-1 : ℚ_[2]) 5 = 1 := hilb_one.mpr ⟨1,1,2,by simp,by norm_num⟩

lemma twoTwo : hilb (2 : ℚ_[2]) 2 = 1 := by
  rw [show hilb (2 : ℚ_[2]) 2 = hilb (2 : ℚ_[2]) (-2*-1) by norm_num,
    right indexTwo (by norm_num) (by norm_num) (by norm_num),negSelf,swap,minusTwo,one_mul]

lemma fiveFive : hilb (5 : ℚ_[2]) 5 = 1 := by
  rw [show hilb (5 : ℚ_[2]) 5 = hilb (5 : ℚ_[2]) (-5*-1) by norm_num,
    right indexTwo (by norm_num) (by norm_num) (by norm_num),negSelf,swap,minusFive,one_mul]

/-- A solution of `x² + y² + z² = 0` would have three even coordinates. -/
lemma minusMinus : hilb (-1 : ℚ_[2]) (-1) = -1 := by
  rw [hilb_neg]
  intro s
  obtain ⟨x,y,z,un,e⟩ := primitive s
  have e' : x^2+y^2+z^2 = 0 := by
    apply PadicInt.coe_inj.mp; push_cast; linear_combination e
  have t : r x^2+r y^2+r z^2 = 0 := by simpa only [r,map_add,map_pow,map_zero] using congrArg r e'
  rw [rUnit,rUnit,rUnit] at un
  revert un t
  generalize r x = a; generalize r y = b; generalize r z = c
  revert a b c; decide

/-- A solution of `2x² = z² - 5y²` would have three even coordinates. -/
lemma twoFive : hilb (2 : ℚ_[2]) 5 = -1 := by
  rw [hilb_neg]
  intro s
  obtain ⟨x,y,z,un,e⟩ := primitive s
  have e' : z^2 = 2*x^2+5*y^2 := by
    apply PadicInt.coe_inj.mp; push_cast; exact e
  have t : r z^2 = 2*r x^2+5*r y^2 := by
    simpa only [r,map_add,map_mul,map_pow,map_ofNat] using congrArg r e'
  rw [rUnit,rUnit,rUnit] at un
  revert un t
  generalize r x = a; generalize r y = b; generalize r z = c
  revert a b c; decide

/-- Step 5: a unit `u` differs from `(-1)^ε(u) 5^ω(u)` by a square. -/
lemma unitClass {u : ℤ_[2]} (hu : IsUnit u) :
    ∃ c : ℚ_[2], c ≠ 0 ∧ (u : ℚ_[2]) = (-1)^eps u*5^omega u*c^2 := by
  rw [epsVal,omegaVal]
  rcases rUnit.mp hu with h | h | h | h
  · obtain ⟨c,hc,k⟩ := classOf 1 (by rw [h]; decide : r u*((1:ℤ) : ZMod 8) = 1)
    exact ⟨c,hc,by rw [k,h,ite_eq_left (by decide),ite_eq_left (by decide)]; simp⟩
  · obtain ⟨c,hc,k⟩ := classOf (-5) (by rw [h]; decide : r u*((-5:ℤ) : ZMod 8) = 1)
    exact ⟨c,hc,by rw [k,h,ite_eq_right (by decide),ite_eq_right (by decide)]; simp⟩
  · obtain ⟨c,hc,k⟩ := classOf 5 (by rw [h]; decide : r u*((5:ℤ) : ZMod 8) = 1)
    exact ⟨c,hc,by rw [k,h,ite_eq_left (by decide),ite_eq_right (by decide)]; simp⟩
  · obtain ⟨c,hc,k⟩ := classOf (-1) (by rw [h]; decide : r u*((-1:ℤ) : ZMod 8) = 1)
    exact ⟨c,hc,by rw [k,h,ite_eq_right (by decide),ite_eq_left (by decide)]; simp⟩

/-- The symbol of a unit with any number. -/
lemma unitLeft {u : ℤ_[2]} (hu : IsUnit u) {b : ℚ_[2]} (hb : b ≠ 0) :
    hilb (u : ℚ_[2]) b = hilb (-1) b^eps u * hilb 5 b^omega u := by
  obtain ⟨c,hc,k⟩ := unitClass hu
  have n1 : (-1 : ℚ_[2]) ≠ 0 := by norm_num
  have n5 : (5 : ℚ_[2]) ≠ 0 := by norm_num
  rw [k,sqLeft _ _ hc,left indexTwo (zpow_ne_zero _ n1) (zpow_ne_zero _ n5) hb,power indexTwo n1 hb,
    power indexTwo n5 hb]

/-- Step 5: part (b). -/
theorem twoFormula (α β : ℤ) {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((2 : ℚ_[2])^α*u) ((2 : ℚ_[2])^β*w) = (-1)^(eps u*eps w + α*omega w + β*omega u) := by
  have n1 : (-1 : ℚ_[2]) ≠ 0 := by norm_num
  have n5 : (5 : ℚ_[2]) ≠ 0 := by norm_num
  have n2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have two (v : ℤ_[2]) (hv : IsUnit v) : hilb (v : ℚ_[2]) 2 = (-1)^omega v := by
    rw [unitLeft hv n2,minusTwo,swap 5,twoFive,one_zpow,one_mul]
  have uu : hilb (u : ℚ_[2]) w = (-1)^(eps u*eps w) := by
    rw [unitLeft hu (unitNe hw),swap (-1),swap 5,unitLeft hw n1,unitLeft hw n5,minusMinus,swap 5,minusFive,
      fiveFive]
    rw [one_zpow,one_zpow,mul_one,mul_one,one_zpow,mul_one,← zpow_mul,mul_comm]
  rw [expand indexTwo n2 (unitNe hu) (unitNe hw),twoTwo,one_zpow,one_mul,swap 2,two w hw,two u hu,uu,
    zpow_add,zpow_add,← zpow_mul,← zpow_mul,mul_comm (omega w),mul_comm (omega u)]
  rw [mul_comm ((-1 : ℤˣ)^(β*omega u)),← mul_assoc,mul_comm ((-1 : ℤˣ)^(α*omega w))]

/-- Step 6 for `p = 2`: if `(a,5) = (a,-1) = (a,2) = 1`, then `a` is a square. -/
lemma twoPartner {a : ℚ_[2]} (ha : a ≠ 0) (sq : ¬ IsSquare a) : ∃ b : ℚ_[2], b ≠ 0 ∧ hilb a b = -1 := by
  by_contra! no
  replace no (b : ℚ_[2]) (hb : b ≠ 0) : hilb a b = 1 := by
    by_contra n; exact no b hb (Int.units_ne_iff_eq_neg.mp n)
  obtain ⟨⟨α,u⟩,⟨hu,rfl⟩,_⟩ := decompose a ha
  have r5 : r 5 = 5 := by rw [r,map_ofNat]
  have r7 : r (-1) = 7 := by rw [r,map_neg,map_one]; decide
  have u5 : IsUnit (5 : ℤ_[2]) := rUnit.mpr (.inr (.inr (.inl r5)))
  have f (β : ℤ) {w : ℤ_[2]} (hw : IsUnit w) : (-1 : ℤˣ)^(eps u*eps w + α*omega w + β*omega u) = 1 := by
    rw [← twoFormula α β hu hw]
    exact no _ (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (unitNe hw))
  have x := f 0 u5
  have y := f 0 isUnit_one.neg
  have z := f 1 isUnit_one
  rw [epsVal 5,omegaVal 5,r5,ite_eq_left (.inr rfl),ite_eq_right (by decide)] at x
  rw [epsVal (-1),omegaVal (-1),r7,ite_eq_right (by decide),ite_eq_left (.inr rfl)] at y
  rw [epsVal 1,omegaVal 1,show r 1 = 1 from map_one _,ite_eq_left (.inl rfl),ite_eq_left (.inl rfl)] at z
  simp only [mul_zero,mul_one,zero_mul,zero_add,add_zero,one_mul] at x y z
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
  · have one : r u = 1 := by
      rw [epsVal] at y; rw [omegaVal] at z
      rcases rUnit.mp hu with h | h | h | h
      · exact h
      all_goals rw [h] at y z; exact absurd (And.intro y z) (by decide)
    exact sq ((criterion _ ha (2*k,u) ⟨hu,rfl⟩).mpr ⟨even_two_mul k,
      (Padic.Squares.two u hu).mpr ((eight _).mpr (by rw [r,map_sub,map_one]; exact sub_eq_zero.mpr one))⟩)
  · rw [oddPow] at x; exact absurd x (by decide)

end Two

/-- Step 2 for `v = ∞`: there are only two classes. -/
lemma indexReal (a : ℝ) : AtMostTwo a := by
  refine count (n := 2) (k := 1) (by norm_num) ![1,-1] ?_ ?_ ![1] ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨1,√(-x),by simp [Real.sq_sqrt (neg_nonneg.mpr h.le)]⟩
    · exact ⟨0,√x,by simp [Real.sq_sqrt h.le]⟩
  · intro i; simp
  · intro i; exact ⟨1,0,by simp⟩
  · intro i j ij; exact absurd ij (by simp [Subsingleton.elim i j])

/-- Step 2 at every place: if `a` is not a square, `N_a` has index at most two. -/
theorem index (v : Place) (a : v.Completion) (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    (N a).index ≠ 0 ∧ (N a).index ≤ 2 := by
  cases v with
  | prime p =>
    obtain ⟨p,hp⟩ := p
    by_cases h : p = 2
    · subst h; exact indexTwo a ha sq
    · exact indexOdd (p := p) (hp := ⟨hp⟩) h a ha sq
  | infinite => exact indexReal a

/-- Step 6 at every place. -/
theorem partner (v : Place) (a : v.Completion) (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    ∃ b : v.Completion, b ≠ 0 ∧ hilb a b = -1 := by
  cases v with
  | prime p =>
    obtain ⟨p,hp⟩ := p
    by_cases h : p = 2
    · subst h; exact twoPartner ha sq
    · exact oddPartner (p := p) (hp := ⟨hp⟩) h ha sq
  | infinite =>
    refine ⟨(-1 : ℝ),(by norm_num : (-1 : ℝ) ≠ 0),(real _ _).mpr ⟨?_,by norm_num⟩⟩
    exact not_le.mp fun h => sq (Real.isSquare_iff.mpr h)

/-- nt.quadratic.formulas.proof-subgroups-of-index-two: the formula for odd primes, the formula for the prime
two, and at every place multiplicativity and a partner with symbol `-1`. -/
theorem formulas :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (α β : ℤ) (u w : ℤ_[p]), IsUnit u → IsUnit w →
      hilb ((p : ℚ_[p])^α*u) ((p : ℚ_[p])^β*w) = (-1)^(α*β*((p-1)/2 : ℕ)) * leg u^β * leg w^α) ∧
    (∀ (α β : ℤ) (u w : ℤ_[2]), IsUnit u → IsUnit w →
      hilb ((2 : ℚ_[2])^α*u) ((2 : ℚ_[2])^β*w) = (-1)^(eps u*eps w + α*omega w + β*omega u)) ∧
    ∀ v : Place,
      (∀ a a' b : v.Completion, a ≠ 0 → a' ≠ 0 → b ≠ 0 → hilb (a*a') b = hilb a b * hilb a' b) ∧
      ∀ a : v.Completion, a ≠ 0 → ¬ IsSquare a → ∃ b : v.Completion, b ≠ 0 ∧ hilb a b = -1 :=
  ⟨fun _ _ h α β _ _ hu hw => oddFormula h α β hu hw,fun α β _ _ hu hw => twoFormula α β hu hw,
    fun v => ⟨fun _ _ _ ha ha' hb => left (index v) ha ha' hb,partner v⟩⟩

end Arche.Lessons.QuadraticForms.SubgroupsOfIndexTwo
