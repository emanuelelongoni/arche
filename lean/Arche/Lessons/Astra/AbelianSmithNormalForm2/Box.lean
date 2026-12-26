import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Box

open Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner Matrix

variable {n : ℕ}

/-- Euclidean elimination in any family closed under row additions,
restricted to a specified set of indices. -/
lemma thin {α : Type*} (P : α → Prop) (read : α → Fin n → ℤ)
    (allowed : Fin n → Prop) (start : ∃ a, P a)
    (add : ∀ a, P a → ∀ i j, allowed i → allowed j → i ≠ j → ∀ q : ℤ,
      ∃ b, P b ∧ read b i = read a i + q * read a j ∧
        ∀ l, l ≠ i → read b l = read a l) :
    ∃ a, P a ∧ ∀ i j, allowed i → allowed j → read a i ≠ 0 → read a j ≠ 0 → i = j := by
  classical
  let weight (a : α) := ∑ i, (read a i).natAbs
  have ex : ∃ w, ∃ a, P a ∧ weight a = w := by
    obtain ⟨a,h⟩ := start
    exact ⟨_,a,h,rfl⟩
  obtain ⟨a,ha,ea⟩ := Nat.find_spec ex
  have aux (i j : Fin n) (hi : allowed i) (hj : allowed j) (ne : i ≠ j)
      (nz : read a j ≠ 0) (le : (read a j).natAbs ≤ (read a i).natAbs) : False := by
    obtain ⟨q,hq⟩ : ∃ q : ℤ, (read a i + q * read a j).natAbs < (read a i).natAbs := by
      by_cases h : (read a i + read a j).natAbs < (read a i).natAbs
      · exact ⟨1,by simpa using h⟩
      exact ⟨-1,by rw [neg_one_mul]; omega⟩
    obtain ⟨b,hb,ei,el⟩ := add a ha i j hi hj ne q
    have low : weight a ≤ weight b := ea ▸ Nat.find_min' ex ⟨b,hb,rfl⟩
    apply (not_lt.mpr low)
    apply Finset.sum_lt_sum
    · intro l _
      by_cases e : l = i
      · subst l; rw [ei]; exact hq.le
      rw [el l e]
    · exact ⟨i,Finset.mem_univ _,by rw [ei]; exact hq⟩
  refine ⟨a,ha,?_⟩
  intro i j hi hj ni nj
  by_contra ne
  exact (le_total (read a j).natAbs (read a i).natAbs).elim
    (aux i j hi hj ne nj) (aux j i hj hi (Ne.symm ne) ni)

abbrev Vec (n : ℕ) := Fin n → ℤ

def Good (A T : Mat n n) (k : ℕ) : Prop :=
  T.vecMulLinear.range = A.vecMulLinear.range ∧ T.det.natAbs = A.det.natAbs ∧
    ∀ j : Fin n, j.val < k → 0 ≤ T j j ∧ ∀ i, j < i → T i j = 0

lemma invariants (T : Mat n n) (o : Op n) :
    (o.act T).vecMulLinear.range = T.vecMulLinear.range ∧
    (o.act T).det.natAbs = T.det.natAbs := by
  rw [← o.mul]
  constructor
  · obtain ⟨U,hU⟩ := o.unit
    rw [← hU]
    ext v
    change (∃ x, x ᵥ* (U.val * T) = v) ↔ ∃ x, x ᵥ* T = v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,vecMul_vecMul x U.val T⟩
    · rintro ⟨x,rfl⟩
      refine ⟨x ᵥ* U⁻¹.val,?_⟩
      rw [← vecMul_vecMul,vecMul_vecMul x U⁻¹.val U.val,Units.inv_mul,vecMul_one]
  · rw [det_mul,Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp o.unit),one_mul]

lemma preserve {A T : Mat n n} {k : ℕ} (h : Good A T k) (o : Op n)
    (fixes : ∀ i j : Fin n, j.val < k → o.act T i j = T i j) : Good A (o.act T) k := by
  refine ⟨(invariants T o).1.trans h.1,(invariants T o).2.trans h.2.1,?_⟩
  intro j hj
  simp only [fixes _ j hj]
  exact h.2.2 j hj

lemma advance (A : Mat n n) (k : Fin n) (start : ∃ T, Good A T k.val) :
    ∃ T, Good A T (k.val+1) := by
  obtain ⟨T,ht,uniq⟩ := thin (Good A · k.val) (fun T i => T i k) (k ≤ ·) start (by
    intro T ht i j hi hj ne q
    refine ⟨(Op.add i j ne q).act T,preserve ht _ ?_,by simp [Op.act],?_⟩
    · intro l d hd
      simp [Op.act,(ht.2.2 d hd).2 j (by omega)]
    · intro l hl
      simp [Op.act,hl])
  obtain ⟨p,hp,hz⟩ : ∃ p, k ≤ p ∧ ∀ i, k ≤ i → i ≠ p → T i k = 0 := by
    by_cases h : ∃ i, k ≤ i ∧ T i k ≠ 0
    · obtain ⟨p,hp,hn⟩ := h
      exact ⟨p,hp,fun i hi ne => by by_contra hn'; exact ne (uniq i p hi hp hn' hn)⟩
    · exact ⟨k,le_rfl,fun i hi _ => by by_contra hn; exact h ⟨i,hi,hn⟩⟩
  let S := (Op.swap p k).act T
  have hs : Good A S k := by
    apply preserve ht
    intro i d hd
    have z := (ht.2.2 d hd).2
    by_cases e : i = p
    · subst i; simp [Op.act,z k (by omega),z p (by omega)]
    by_cases f : i = k
    · subst i; simp [Op.act,z k (by omega),z p (by omega)]
    simp [Op.act,Equiv.swap_apply_of_ne_of_ne e f]
  have zeros (i : Fin n) (hi : k < i) : S i k = 0 := by
    by_cases e : i = p
    · subst i; simp [S,Op.act,hz k le_rfl hi.ne]
    simp [S,Op.act,Equiv.swap_apply_of_ne_of_ne e hi.ne',hz i hi.le e]
  obtain ⟨B,hb,pos,zero⟩ : ∃ B, Good A B k ∧ 0 ≤ B k k ∧ ∀ i, k < i → B i k = 0 := by
    by_cases h : 0 ≤ S k k
    · exact ⟨S,hs,h,zeros⟩
    refine ⟨(Op.neg k).act S,preserve hs _ ?_,?_,?_⟩
    · intro i d hd
      by_cases e : i = k
      · subst i; simp [Op.act,(hs.2.2 d hd).2 k (by omega)]
      simp [Op.act,e]
    · simp [Op.act,le_of_not_ge h]
    · intro i hi; simp [Op.act,zeros i hi]
  refine ⟨B,hb.1,hb.2.1,?_⟩
  intro j hj
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with h|h
  · obtain rfl := Fin.ext h
    exact ⟨pos,zero⟩
  exact hb.2.2 j h

lemma triangular (A : Mat n n) (ha : A.det ≠ 0) :
    ∃ T : Mat n n, T.vecMulLinear.range = A.vecMulLinear.range ∧ T.det.natAbs = A.det.natAbs ∧
      T.IsUpperTriangular ∧ ∀ i, 0 < T i i := by
  have ex (k : ℕ) (hk : k ≤ n) : ∃ T, Good A T k := by
    induction k with
    | zero => exact ⟨A,rfl,rfl,fun j h => by omega⟩
    | succ k ih => exact advance A ⟨k,hk⟩ (ih (by omega))
  obtain ⟨T,h⟩ := ex n le_rfl
  have tri : T.IsUpperTriangular := fun i j l => (h.2.2 j j.isLt).2 i l
  refine ⟨T,h.1,h.2.1,tri,?_⟩
  intro i
  refine lt_of_le_of_ne (h.2.2 i i.isLt).1 ?_
  intro e
  have z : T.det = 0 := by
    rw [det_of_isUpperTriangular tri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) e.symm
  have := h.2.1
  omega

abbrev Digit (T : Mat n n) := ∀ i, Fin (T i i).natAbs

def rep (T : Mat n n) (w : Digit T) : Vec n := fun i => (w i).val

def project (T : Mat n n) (w : Digit T) : Vec n ⧸ T.vecMulLinear.range :=
  Submodule.Quotient.mk (rep T w)

lemma reaches (T : Mat n n) (tri : T.IsUpperTriangular) (pos : ∀ i, 0 < T i i) :
    Function.Surjective (project T) := by
  intro q
  have step (k : ℕ) (hk : k ≤ n) : ∃ v : Vec n,
      (Submodule.Quotient.mk v : Vec n ⧸ T.vecMulLinear.range) = q ∧
        ∀ j : Fin n, j.val < k → 0 ≤ v j ∧ v j < T j j := by
    induction k with
    | zero =>
      obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective T.vecMulLinear.range q
      exact ⟨v,hv,fun j h => by omega⟩
    | succ k ih =>
      obtain ⟨v,hv,good⟩ := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      let d := v i / T i i
      refine ⟨v - d • T.row i,?_,?_⟩
      · rw [← hv,Submodule.Quotient.eq,sub_right_comm,sub_self,zero_sub]
        apply Submodule.neg_mem
        exact ⟨Pi.single i d,single_vecMul T i d⟩
      · intro j hj
        change 0 ≤ v j - d * T i j ∧ v j - d * T i j < T j j
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with e|e
        · have : j = i := Fin.ext e
          subst j
          rw [mul_comm,← Int.emod_def]
          exact ⟨Int.emod_nonneg _ (pos _).ne',Int.emod_lt_of_pos _ (pos _)⟩
        · rw [tri (show j < i from e),mul_zero,sub_zero]
          exact good j e
  obtain ⟨v,hv,h⟩ := step n le_rfl
  let w : Digit T := fun i => ⟨(v i).toNat,by have := h i i.isLt; omega⟩
  have eq : rep T w = v := funext fun i => Int.toNat_of_nonneg (h i i.isLt).1
  exact ⟨w,by rw [project,eq,hv]⟩

lemma unique (T : Mat n n) (tri : T.IsUpperTriangular) (pos : ∀ i, 0 < T i i) :
    Function.Injective (project T) := by
  intro w u e
  obtain ⟨x,hx⟩ := (Submodule.Quotient.eq T.vecMulLinear.range).mp e
  change x ᵥ* T = rep T w - rep T u at hx
  have zero : x = 0 := by
    by_contra h
    obtain ⟨l,hl⟩ := Function.ne_iff.mp h
    let s := Finset.univ.filter fun i => x i ≠ 0
    have hs : s.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
    let i := s.min' hs
    have nz : x i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have z : (x ᵥ* T) i = x i * T i i := by
      rw [vecMul,dotProduct,Finset.sum_eq_single i]
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with a|a
        · have : x j = 0 := by
            by_contra hj
            exact a.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
          rw [this,zero_mul]
        · exact mul_eq_zero_of_right _ (tri a)
      · simp
    rw [hx] at z
    change ((w i).val : ℤ) - (u i).val = x i * T i i at z
    have md : ((w i).val : ℤ) % T i i = (u i).val % T i i :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [z]; simp)
    have hw := (w i).isLt
    have hu := (u i).isLt
    have hp := pos i
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at md
    exact (mul_ne_zero nz hp.ne') (by omega)
  rw [zero,zero_vecMul,eq_comm,sub_eq_zero] at hx
  funext i
  apply Fin.ext
  exact_mod_cast (show ((w i).val : ℤ) = (u i).val from congrFun hx i)

/-- The nonzero null vector gives a functional on the quotient.
Multiples of a coordinate vector have distinct images. -/
lemma singular (A : Mat n n) (ha : A.det = 0) : Infinite (Vec n ⧸ A.vecMulLinear.range) := by
  obtain ⟨c,hc,h⟩ := exists_mulVec_eq_zero_iff.mpr ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  change c i ≠ 0 at hi
  let f : Vec n →ₗ[ℤ] ℤ :=
    { toFun := fun v => v ⬝ᵥ c
      map_add' := fun x y => add_dotProduct x y c
      map_smul' := fun r x => smul_dotProduct r x c }
  have le : A.vecMulLinear.range ≤ f.ker := by
    rintro _ ⟨v,rfl⟩
    change v ᵥ* A ⬝ᵥ c = 0
    rw [← dotProduct_mulVec,h,dotProduct_zero]
  let g := A.vecMulLinear.range.liftQ f le
  apply Infinite.of_injective (fun z : ℤ =>
    (Submodule.Quotient.mk (Pi.single i z) : Vec n ⧸ A.vecMulLinear.range))
  intro x y he
  have eq := congrArg g he
  change Pi.single i x ⬝ᵥ c = Pi.single i y ⬝ᵥ c at eq
  rw [single_dotProduct,single_dotProduct] at eq
  exact mul_right_cancel₀ hi eq

theorem certificate (A : Mat n n) :
    (Finite (Vec n ⧸ A.vecMulLinear.range) ↔ A.det ≠ 0) ∧
    (A.det ≠ 0 → Nat.card (Vec n ⧸ A.vecMulLinear.range) = A.det.natAbs) := by
  by_cases ha : A.det = 0
  · have := singular A ha
    simpa [ha] using this
  obtain ⟨T,eq,det,tri,pos⟩ := triangular A ha
  have e := Equiv.ofBijective _ (show Function.Bijective (project T) from
    ⟨unique T tri pos,reaches T tri pos⟩)
  rw [← eq,← det]
  refine ⟨iff_of_true (Finite.of_equiv _ e) ha,fun _ => ?_⟩
  rw [← Nat.card_congr e,det_of_isUpperTriangular tri,Int.natAbs_prod]
  simp [Digit]

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Box
