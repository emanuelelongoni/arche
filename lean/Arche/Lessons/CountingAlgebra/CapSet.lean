import Mathlib

namespace Arche.Lessons.CountingAlgebra.CapSet
open Finset
local notation "K" => ZMod 3
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

private lemma large (W : Submodule K (A → K)) :
    ∃ h : W, Module.finrank K W ≤ #{x | h.val x ≠ 0} := by
  classical
  let supp (h : W) := univ.filter fun x => h.val x ≠ 0
  obtain ⟨h,_,maximal⟩ := exists_max_image univ (fun h => #(supp h)) univ_nonempty
  refine ⟨h,?_⟩
  let T := supp h
  let res : W →ₗ[K] (T → K) := LinearMap.pi fun i => (LinearMap.proj i.val).comp W.subtype
  have inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro g hg
    have zero (i) (hi : i ∈ T) : g.val i = 0 := congrFun (LinearMap.mem_ker.mp hg) ⟨i,hi⟩
    change g = 0
    by_contra ng
    obtain ⟨j,hj⟩ := Function.ne_iff.mp
      (show g.val ≠ 0 from fun e => ng (Subtype.ext e))
    have hj' : j ∉ T := fun hjt => hj (zero _ hjt)
    have sub : T ⊂ supp (h+g) := by
      constructor
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, by
          simpa [zero i hi] using (mem_filter.mp hi).2⟩
      · intro back
        have h0 : h.val j = 0 := by simpa [T,supp] using hj'
        exact hj' (back (mem_filter.mpr ⟨mem_univ _,by simpa [h0] using hj⟩))
    exact (maximal (h+g) (mem_univ _)).not_gt (card_lt_card sub)
  have H := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at H
  exact H

-- Contract in z, then factor the remaining rank-one matrices through B ⊕ C.
private lemma diagonal {C J : Type} [Fintype C] [Fintype J]
    (u : B → A → K) (p : C → A → K) (q : J → A → K)
    (v : B → A → A → K) (w : C → A → A → K) (r : J → A → A → K)
    (D : ∀ x y z, (if x = y ∧ x = z then (1:K) else 0) =
      (∑ i, u i x * v i y z) + (∑ i, p i y * w i x z) + ∑ i, q i z * r i x y) :
    Fintype.card A ≤ Fintype.card B + Fintype.card C + Fintype.card J := by
  classical
  let L : (A → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun i => ∑ z, q i z • (LinearMap.proj z : (A → K) →ₗ[K] K)
  have dim := L.finrank_range_add_finrank_ker
  have le := (LinearMap.range L).finrank_le
  simp at dim le
  obtain ⟨h,hs⟩ := large (LinearMap.ker L)
  have kill (i) : ∑ z, h.val z * q i z = 0 := by
    simpa [L,LinearMap.sum_apply,mul_comm] using congrFun (LinearMap.mem_ker.mp h.property) i
  let P : Matrix A (B ⊕ C) K := Matrix.of fun x => Sum.elim (fun i => u i x)
    (fun i => ∑ z, h.val z * w i x z)
  let Q : Matrix (B ⊕ C) A K := Matrix.of (Sum.elim (fun i y => ∑ z, h.val z * v i y z) p)
  have eq : Matrix.diagonal h.val = P * Q := by
    ext x y
    calc
      _ = ∑ z, h.val z * (if x = y ∧ x = z then (1:K) else 0) := by
        by_cases e : x = y <;> simp [e]
      _ = _ := by
        simp_rw [D,mul_add,mul_sum,sum_add_distrib]
        rw [sum_comm, sum_comm (f := fun z i => h.val z * (p i y * w i x z)),
          sum_comm (f := fun z i => h.val z * (q i z * r i x y))]
        simp_rw [← mul_assoc (h.val _) (q _ _) (r _ _ _), ← sum_mul,kill,zero_mul,sum_const_zero,add_zero]
        rw [Matrix.mul_apply,Fintype.sum_sum_type]
        simp [P,Q,mul_sum,mul_comm,mul_assoc]
  have bound := (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  rw [← eq,Matrix.rank_diagonal,Fintype.card_sum,Fintype.card_subtype] at bound
  omega

variable {n : ℕ}
abbrev Expn (n : ℕ) := Fin n → Fin 3
def deg (e : Expn n) := ∑ i, (e i).val
def small (n : ℕ) := univ.filter fun e : Expn n => 3 * deg e ≤ 2*n
def mon (e : Expn n) (x : Fin n → K) := ∏ i, x i ^ (e i).val

private def a : Fin 7 → Fin 3 := ![0,2,0,0,1,1,0]
private def b : Fin 7 → Fin 3 := ![0,0,2,0,1,0,1]
private def c : Fin 7 → Fin 3 := ![0,0,0,2,0,1,1]
private def coeff : Fin 7 → K := ![1,-1,-1,-1,1,1,1]
private def cf (j : Fin n → Fin 7) := ∏ i, coeff (j i)

private lemma expand (x y z : Fin n → K) :
    (∏ i, (1 - (x i + y i + z i)^2)) =
    ∑ j : Fin n → Fin 7, cf j * mon (a ∘ j) x * mon (b ∘ j) y * mon (c ∘ j) z := by
  have E : ∀ u v w : K, 1-(u+v+w)^2 =
      ∑ k : Fin 7, coeff k * u ^ (a k).val * v ^ (b k).val * w ^ (c k).val := by
    intro u v w
    simp [Fin.sum_univ_succ,coeff,a,b,c]
    have e : (3 : K) = 0 := by decide
    linear_combination -(u*v+u*w+v*w) * e
  simp_rw [E]
  rw [Fintype.prod_sum]
  simp [cf,mon,prod_mul_distrib]

private lemma low (j : Fin n → Fin 7) :
    a ∘ j ∈ small n ∨ b ∘ j ∈ small n ∨ c ∘ j ∈ small n := by
  have H : deg (a ∘ j) + deg (b ∘ j) + deg (c ∘ j) ≤ 2*n := by
    unfold deg
    rw [← sum_add_distrib,← sum_add_distrib]
    apply le_trans (b := ∑ _ : Fin n, 2) _ (by simp [mul_comm])
    exact sum_le_sum fun i _ =>
      (show ∀ k, (a k).val + (b k).val + (c k).val ≤ 2 by decide) (j i)
  simp only [small,mem_filter,mem_univ,true_and]
  omega

private lemma collect (f : Fin 7 → Fin 3) (x : Fin n → K) (v : (Fin n → Fin 7) → K) :
    (∑ e : small n, mon e.val x * ∑ j, if e.val = f ∘ j then v j else 0) =
      ∑ j, if f ∘ j ∈ small n then mon (f ∘ j) x * v j else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : f ∘ j ∈ small n
  · rw [ite_eq_left h,sum_eq_single (⟨f ∘ j,h⟩ : small n)]
    · simp
    · intro e _ he
      rw [ite_eq_right (fun eq => he (Subtype.ext eq)),mul_zero]
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun e _ => by
      rw [ite_eq_right (fun eq : e.val = f ∘ j => h (eq ▸ e.property)),mul_zero]

private lemma slices (U : Finset (Fin n → K))
    (cap : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z → x+y+z ≠ 0) :
    #U ≤ 3 * #(small n) := by
  have diag (x y z : U) : (if x = y ∧ x = z then (1:K) else 0) =
      ∏ i, (1 - (x.val i + y.val i + z.val i)^2) := by
    have eq : x.val+y.val+z.val = 0 ↔ x = y ∧ x = z := by
      constructor
      · intro h
        have pair : x = y ∨ x = z ∨ y = z := by
          by_contra! hne
          exact cap _ x.property _ y.property _ z.property
            (fun e => hne.1 (Subtype.ext e)) (fun e => hne.2.1 (Subtype.ext e))
            (fun e => hne.2.2 (Subtype.ext e)) h
        have coord : ∀ u v w : K, u+v+w = 0 → u = v ∨ u = w ∨ v = w → u = v ∧ u = w := by decide
        have H (i) := coord (x.val i) (y.val i) (z.val i) (congrFun h i)
          (by rcases pair with rfl|rfl|rfl <;> simp)
        exact ⟨Subtype.ext (funext fun i => (H i).1),Subtype.ext (funext fun i => (H i).2)⟩
      · rintro ⟨rfl,rfl⟩
        exact funext fun i => (show ∀ u : K, u+u+u = 0 by decide) (x.val i)
    simp only [← eq,funext_iff]
    have test : ∀ t : K, 1-t^2 = if t = 0 then 1 else 0 := by decide
    simp only [test,Pi.add_apply,Pi.zero_apply,Fintype.prod_ite_zero,prod_const_one]
  let v (e : small n) (y z : U) := ∑ j : Fin n → Fin 7, if e.val = a ∘ j then
    cf j * mon (b ∘ j) y.val * mon (c ∘ j) z.val else 0
  let w (e : small n) (x z : U) := ∑ j : Fin n → Fin 7, if e.val = b ∘ j then
    (if a ∘ j ∈ small n then 0 else cf j * mon (a ∘ j) x.val * mon (c ∘ j) z.val) else 0
  let r (e : small n) (x y : U) := ∑ j : Fin n → Fin 7, if e.val = c ∘ j then
    (if a ∘ j ∈ small n ∨ b ∘ j ∈ small n then 0 else
      cf j * mon (a ∘ j) x.val * mon (b ∘ j) y.val) else 0
  rw [← Fintype.card_coe,← Fintype.card_coe]
  let m (e : small n) (x : U) := mon e.val x.val
  rw [show 3 * Fintype.card (small n) = Fintype.card (small n) +
    Fintype.card (small n) + Fintype.card (small n) by omega]
  apply diagonal m m m v w r
  unfold m
  intro x y z
  unfold v w r
  rw [diag,expand,collect,collect,collect,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have := low j
  split_ifs <;> first | ring1 | tauto

private lemma generating (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (#(small n) : ℝ)^3 * t^(2*n) ≤ ((1+t+t^2)^3)^n := by
  have gen : (∑ e : Expn n, t ^ deg e) = (1+t+t^2)^n := by
    have H := Fintype.prod_sum (fun (_ : Fin n) (i : Fin 3) => t^i.val)
    simpa [deg,Fin.sum_univ_succ,prod_pow_eq_pow_sum,add_assoc] using H.symm
  let u := t ^ (2*n)
  have hu : 0 < u := by unfold u; positivity
  let v := u ^ (((3:ℕ):ℝ)⁻¹)
  have hv : v ^ 3 = u := Real.rpow_inv_natCast_pow hu.le (by decide)
  have hv' : 0 ≤ v := by unfold v; positivity
  have lower : (∑ _e ∈ small n, v) ≤ (1+t+t^2)^n := by
    rw [← gen]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (small n))
      (fun i _ _ => by positivity))
    apply sum_le_sum
    intro e he
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [hv,← pow_mul,mul_comm (deg e)]
    exact pow_le_pow_of_le_one ht.le ht' (mem_filter.mp he).2
  rw [sum_const,nsmul_eq_mul] at lower
  have H := pow_le_pow_left₀ (by positivity) lower 3
  rw [mul_pow,hv,← pow_mul,mul_comm n,pow_mul] at H
  exact H

private lemma estimate (n : ℕ) : (#(small n) : ℝ) ≤ (2.76:ℝ)^n := by
  let t : ℝ := 0.6
  have ht : 0 < t := by unfold t; norm_num
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < t^(2*n) by positivity)
  apply (generating n t ht (by unfold t; norm_num)).trans
  rw [← pow_mul (2.76:ℝ),mul_comm n,pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold t; norm_num) _

/-- comb.algebraic.cap-set.proof. Diagonal contraction, low-degree slices, and t = 3/5. -/
theorem capSet (_hn : 1 ≤ n) (U : Finset (Fin n → K))
    (cap : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z → x+y+z ≠ 0) :
    #U ≤ 3 * #(small n) ∧ 3 * (#(small n) : ℝ) ≤ 3 * (2.76:ℝ)^n :=
  ⟨slices U cap, mul_le_mul_of_nonneg_left (estimate n) (by norm_num)⟩

/-- comb.algebraic.cap-set.proof. For distinct points the third lies on the affine
line through the first two exactly when the sum vanishes. -/
theorem line (x y z : Fin n → K) (_xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    x + y + z = 0 ↔ ∃ t : K, z = x + t • (y - x) := by
  have third : ∀ a b c : K, a + b + c = 0 ↔ c = a + 2 * (b - a) := by decide
  constructor
  · intro h
    exact ⟨2, funext fun i => (third _ _ _).mp (congrFun h i)⟩
  · rintro ⟨t, rfl⟩
    rcases (show ∀ u : K, u = 0 ∨ u = 1 ∨ u = 2 by decide) t with rfl|rfl|rfl
    · simp at xz
    · simp at yz
    · exact funext fun i => (third _ _ _).mpr rfl

end Arche.Lessons.CountingAlgebra.CapSet
