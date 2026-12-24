import Mathlib
import Arche.Lessons.Geometric.Heisenberg
import Arche.Lessons.Geometric.FreeNotAmenable

namespace Arche.Lessons.Geometric.Amenable
open FreeNotAmenable (loss Amen average subgroup)

open Finset
open scoped Classical
noncomputable section
variable {G H : Type*} [Group G] [Group H]

lemma loss_eq [DecidableEq G] (F : Finset G) (k : G) :
    loss F k = (F.filter fun x => k*x ∉ F).card := by
  unfold loss
  congr 1
  ext
  simp

lemma finiteGroup [Finite G] : Amen G := by
  let := Fintype.ofFinite G
  intro K ε he
  refine ⟨univ,univ_nonempty,fun k _ => ?_⟩
  simp [loss]
  positivity

abbrev Z := Multiplicative ℤ

lemma integers : Amen Z := by
  intro K ε he
  let m := K.sup fun k => k.toAdd.natAbs
  obtain ⟨n,hn⟩ := exists_nat_gt ((m : ℝ)/ε)
  have size := (div_lt_iff₀ he).mp hn
  have pos : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at size
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let F := (Icc (1 : ℤ) n).map Multiplicative.ofAdd.toEmbedding
  have card : F.card = n := by unfold F; rw [card_map,Int.card_Icc]; omega
  have mem (x : Z) : x ∈ F ↔ 1 ≤ x.toAdd ∧ x.toAdd ≤ n := by
    simp [F]
  refine ⟨F,card_pos.mp (by omega),?_⟩
  intro k hk
  have bound : k.toAdd.natAbs ≤ m := le_sup (f := fun x : Z => x.toAdd.natAbs) hk
  let t := if 0 ≤ k.toAdd then (n : ℤ) - m else 0
  have small : loss F k ≤ (Icc (1 : ℤ) m).card := by
    rw [loss_eq]
    apply card_le_card_of_injOn (fun x : Z => x.toAdd - t)
    · intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      rw [mem] at h h'
      change ¬ (1 ≤ k.toAdd + x.toAdd ∧ k.toAdd + x.toAdd ≤ n) at h'
      simp only [mem_coe,mem_Icc,t]
      split <;> omega
    · exact (fun _ _ _ _ e => Multiplicative.toAdd.injective (sub_left_inj.mp e))
  rw [Int.card_Icc] at small
  rw [card,mul_comm]
  exact (Nat.cast_le.mpr (show loss F k ≤ m by omega)).trans size.le

omit [Group H] in
lemma layers (S : Finset H) (w v : H → ℕ) (n : ℕ) (hw : ∀ q, w q ≤ n) :
    (∑ j ∈ range n, (S.filter fun q => j < w q ∧ v q ≤ j).card) =
      ∑ q ∈ S, (w q - v q) := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← card_filter]
  have e : ((range n).filter fun j => j < w q ∧ v q ≤ j) = Ico (v q) (w q) := by
    ext j
    simp
    have := hw q
    omega
  rw [e,Nat.card_Ico]

lemma quotient (am : Amen G) (π : G →* H) (onto : Function.Surjective π) : Amen H := by
  choose r hr using onto
  intro K ε he
  apply average (I := ℕ) K ε he am r
  intro F _
  let S := F.image π
  let A := fun q => F.filter fun x => π x = q
  let w := fun q => (A q).card
  let P := fun j => S.filter fun q => j < w q
  have hw (q) : w q ≤ F.card := card_filter_le _ _
  have mem (q j) : q ∈ P j ↔ j < w q := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le j |>.trans_lt h : 0 < (A q).card)
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  refine ⟨range F.card,P,?_,?_⟩
  · have e := layers S w (fun _ => 0) _ hw
    simp only [Nat.zero_le,and_true,Nat.sub_zero] at e
    exact e.trans (card_eq_sum_card_fiberwise (s := F) (t := S) (f := π)
      (fun x hx => mem_image_of_mem _ hx)).symm
  intro k _
  let L := F.filter fun x => r k*x ∉ F
  have eq (j) : loss (P j) k = (S.filter fun q => j < w q ∧ w (k*q) ≤ j).card := by
    unfold loss
    congr 1
    ext q
    simp only [mem_filter,mem,not_lt]
    exact ⟨fun h => ⟨(mem_filter.mp ((mem q j).mpr h.1)).1,h⟩,fun h => h.2⟩
  simp_rw [eq]
  rw [layers S w (fun q => w (k*q)) _ hw]
  change _ ≤ L.card
  rw [card_eq_sum_card_fiberwise (s := L) (t := S) (f := π)
    (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)]
  apply sum_le_sum
  intro q _
  have small : ((A q).filter fun x => r k*x ∈ F).card ≤ w (k*q) := by
    apply card_le_card_of_injOn (r k * ·) _ (mul_right_injective _).injOn
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,by simp [hr,(mem_filter.mp hx).2]⟩
  have split := card_filter_add_card_filter_not (s := A q) (fun x => r k*x ∈ F)
  have e : (L.filter fun x => π x = q) = ((A q).filter fun x => r k*x ∉ F) := by
    ext
    simp [L,A,and_assoc,and_comm,and_left_comm]
  rw [e]
  change (A q).card - _ ≤ _
  omega
lemma extension (N : Subgroup G) [N.Normal] (hn : Amen N) (hq : Amen (G ⧸ N)) :
    Amen G := by
  let π := QuotientGroup.mk' N
  choose r hr using (QuotientGroup.mk'_surjective N)
  have sec (a) : π (r a) = a := hr a
  let c : G → G ⧸ N → N := fun k a =>
    ⟨(r (π k*a))⁻¹*k*r a, by
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = 1
      rw [map_mul,map_mul,map_inv,sec,sec]
      group⟩
  let f := fun p : (G ⧸ N) × N => r p.1 * p.2.val
  have proj (a) (b : N) : π (f (a,b)) = a := by
    have e : π b.val = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
    simp [f,map_mul,sec,e]
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨d,e⟩ h
    have eq := congrArg π h
    rw [proj,proj] at eq
    subst d
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  intro K ε he
  obtain ⟨A,ha,hA⟩ := hq (K.image π) _ (half_pos he)
  obtain ⟨B,hb,hB⟩ := hn ((K ×ˢ A).image fun p => c p.1 p.2) _ (half_pos he)
  let F := (A ×ˢ B).image f
  refine ⟨F,(ha.product hb).image _,?_⟩
  intro k hk
  let out := fun a b => k*f (a,b) ∉ F
  have size : F.card = A.card*B.card := by
    unfold F
    rw [card_image_of_injective _ inj,card_product]
  have split : loss F k = ∑ a ∈ A, (B.filter (out a)).card := by
    unfold loss F
    rw [filter_image,card_image_of_injective _ inj,card_filter,sum_product]
    simp only [out,card_filter,F]
  rw [size,split,Nat.cast_sum,Nat.cast_mul]
  calc
    _ ≤ ∑ a ∈ A, ((if π k*a ∉ A then (B.card : ℝ) else 0) + ε/2*B.card) := by
      apply sum_le_sum
      intro a ha'
      split
      · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_right (by positivity))
      · rename_i h
        rw [zero_add]
        have h' := hB (c k a) (mem_image.mpr ⟨(k,a),mem_product.mpr ⟨hk,ha'⟩,rfl⟩)
        rw [loss_eq] at h'
        apply le_trans _ h'
        apply Nat.cast_le.mpr
        apply card_le_card
        intro b hb'
        refine mem_filter.mpr ⟨(mem_filter.mp hb').1,fun e => (mem_filter.mp hb').2 ?_⟩
        exact mem_image.mpr ⟨(π k*a,c k a*b),mem_product.mpr ⟨not_not.mp h,e⟩,
          by simp only [f,c,Subgroup.coe_mul]; group⟩
    _ = (loss A (π k) : ℝ)*B.card + A.card*(ε/2*B.card) := by
      rw [loss_eq,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (hA _ (mem_image_of_mem π hk))
        (Nat.cast_nonneg (α := ℝ) B.card)
      linarith

lemma subadd (F : Finset G) (a b : G) : loss F (a*b) ≤ loss F a + loss F b := by
  let L := fun u => F.filter fun x => u*x ∉ F
  have rest : (L (a*b) \ L b).card ≤ (L a).card := by
    apply card_le_card_of_injOn (b * ·) _ (mul_right_injective b).injOn
    intro x hx
    simp [L,mul_assoc] at hx ⊢
    tauto
  have := le_card_sdiff (L b) (L (a*b))
  change (L (a*b)).card ≤ (L a).card + (L b).card
  omega

variable {I : Type*} [Finite I] (S : Group.Generators G I)
def ball (n : ℕ) : Finset G :=
  Set.Finite.toFinset (s := {g | S.wordLength g ≤ n}) (by
    apply ((List.finite_length_le (I × Bool) n).image S.wordProd).subset
    exact fun g hg => (S.wordLength_le_iff g).mp hg)

lemma inside (n : ℕ) (g : G) : g ∈ ball S n ↔ S.wordLength g ≤ n := by simp [ball]

def Slow := ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
  ((ball S (n+1)).card : ℝ) ≤ (1+δ)*(ball S n).card

lemma slowAmen (h : Slow S) : Amen G := by
  intro K ε he
  let m := K.sup S.wordLength + 1
  have pos : (0 : ℝ) < m := by unfold m; positivity
  let δ := ε / m
  obtain ⟨n,hn⟩ := h δ (div_pos he pos)
  let F := ball S n
  have one (u : G) (hu : S.wordLength u ≤ 1) :
      (loss F u : ℝ) ≤ δ * F.card := by
    have sub : F ⊆ ball S (n+1) := fun x hx =>
      (inside S _ _).mpr (Nat.le_succ_of_le ((inside S _ _).mp hx))
    have step : loss F u ≤ (ball S (n+1) \ F).card := by
      apply card_le_card_of_injOn (u * ·) _ (mul_right_injective u).injOn
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have := (inside S n x).mp hx
      exact mem_sdiff.mpr ⟨(inside S _ _).mpr ((S.wordLength_mul_le u x).trans (by omega)),hy⟩
    rw [card_sdiff_of_subset sub] at step
    have e : (loss F u : ℝ) + F.card ≤ (ball S (n+1)).card := by
      exact_mod_cast Nat.add_le_of_le_sub (card_le_card sub) step
    unfold F at *
    linarith
  have word (w : List (I × Bool)) :
      (loss F (S.wordProd w) : ℝ) ≤ w.length * (δ * F.card) := by
    induction w with
    | nil => simp [loss]
    | cons a w ih =>
      obtain ⟨i,b⟩ := a
      rw [S.wordProd_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      apply le_trans (Nat.cast_le.mpr (subadd F _ _))
      rw [Nat.cast_add]
      exact add_le_add (one _ (by simpa using S.wordLength_wordProd_le [(i,b)])) ih
  refine ⟨F,⟨1,(inside S _ _).mpr (by simp)⟩,?_⟩
  intro k hk
  obtain ⟨w,hw,rfl⟩ := S.exists_isGeodesic k
  apply (word w).trans
  have le : (w.length : ℝ) ≤ m := by
    rw [← hw.eq]
    exact_mod_cast (le_sup (f := S.wordLength) hk).trans (Nat.le_succ _)
  calc
    _ ≤ (m : ℝ) * (δ * F.card) := mul_le_mul_of_nonneg_right le (by unfold δ; positivity)
    _ = _ := by unfold δ; field_simp

open Filter Topology
lemma polynomial (C : ℝ) (d : ℕ)
    (bound : ∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C*n^d) : Slow S := by
  intro δ hd
  by_contra! h
  have lower (n : ℕ) : (1+δ)^n ≤ ((ball S n).card : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast card_pos.mpr (show (ball S 0).Nonempty from ⟨1,(inside S _ _).mpr (by simp)⟩)
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (h n).le
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d
    (show (1 : ℝ) < 1+δ by linarith)).const_mul C
  rw [mul_zero] at lim
  obtain ⟨n,h1,h2⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h2
  exact h2.not_ge ((lower n).trans (bound n h1))

lemma polynomialReal (C d : ℝ)
    (bound : ∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C*(n:ℝ)^d) : Slow S := by
  apply polynomial S (max C 0) ⌈d⌉₊
  intro n hn
  apply (bound n hn).trans
  rw [← Real.rpow_natCast]
  exact mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil d))
    (by positivity) (le_max_right _ _)

-- The standard basis and its enclosing coordinate cube.
def basis (k : ℕ) : Group.Generators (Fin k → Z) (Fin k) where
  val i := Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))
  closure_eq_top := by
    apply top_unique
    intro x _
    rw [← univ_prod_mulSingle x]
    apply Subgroup.prod_mem
    intro i _
    have e : x i = Multiplicative.ofAdd (1 : ℤ) ^ (x i).toAdd := by
      apply Multiplicative.toAdd.injective
      simp
    rw [e,Pi.mulSingle_zpow]
    apply Subgroup.zpow_mem
    exact Subgroup.subset_closure ⟨i,rfl⟩

lemma lattice (k : ℕ) : Amen (Fin k → Z) := by
  apply slowAmen (basis k)
  apply polynomial _ (3^k) k
  intro n hn
  let T := (Icc (-(n : ℤ)) n).map Multiplicative.ofAdd.toEmbedding
  have coord (i : Fin k) (w : List (Fin k × Bool)) :
      (((basis k).wordProd w i).toAdd).natAbs ≤ w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨j,b⟩ := a
      rw [Group.Generators.wordProd_cons,List.length_cons,Pi.mul_apply]
      have h : ((cond b ((basis k).val j) ((basis k).val j)⁻¹ i).toAdd).natAbs ≤ 1 := by
        cases b <;> by_cases he : i = j <;> simp [basis,he]
      exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add h ih).trans (by omega))
  have sub : ball (basis k) n ⊆ Fintype.piFinset (fun _ : Fin k => T) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := ((basis k).wordLength_le_iff x).mp ((inside _ _ _).mp hx)
    apply Fintype.mem_piFinset.mpr
    intro i
    have := coord i w
    simp [T]
    omega
  have size : T.card = 2*n+1 := by unfold T; rw [card_map,Int.card_Icc]; omega
  rw [← mul_pow]
  have h := card_le_card sub
  simp [size] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_left (show 2*n+1 ≤ 3*n by omega) k)

lemma heisenberg : Amen Heisenberg.U := by
  apply slowAmen Heisenberg.S
  apply polynomial _ 27 4
  intro n hn
  have h : ball Heisenberg.S n ⊆ Heisenberg.box n :=
    fun p hp => Heisenberg.outside n ((inside _ _ _).mp hp)
  have size := card_le_card h
  rw [Heisenberg.size] at size
  have b : (2*n+1)^2*(2*n^2+1) ≤ 27*n^4 := by
    calc
      _ ≤ (3*n)^2*(3*n^2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (by nlinarith)
      _ = _ := by ring
  exact_mod_cast size.trans b

/-- grp.geometric.amenable-closure.proof, parts (a) through (d) and applications. -/
theorem closure :
    (∀ (A : Type) [Group A] [Finite A], Amen A) ∧ Amen Z ∧
    (∀ (A : Type) [Group A], Amen A → ∀ B : Subgroup A, Amen B) ∧
    (∀ (A B : Type) [Group A] [Group B], Amen A → ∀ p : A →* B,
      Function.Surjective p → Amen B) ∧
    (∀ (A : Type) [Group A] (N : Subgroup A) [N.Normal], Amen N → Amen (A ⧸ N) → Amen A) ∧
    (∀ (A J : Type) [Group A] [Finite J] (P : Group.Generators A J),
      (Slow P → Amen A) ∧ (∀ C d : ℝ, (∀ n : ℕ, 1 ≤ n →
        ((ball P n).card : ℝ) ≤ C*(n:ℝ)^d) → Amen A)) ∧
    (∀ k : ℕ, Amen (Fin k → Z)) ∧ Amen Heisenberg.U :=
  ⟨fun _ _ _ => finiteGroup,integers,fun _ _ h B => subgroup h B.subtype B.subtype_injective,
    fun _ _ _ _ => quotient,fun _ _ N _ => extension N,
    fun _ _ _ _ P => ⟨slowAmen P,fun C d h => slowAmen P (polynomialReal P C d h)⟩,
    lattice,heisenberg⟩

end
end Arche.Lessons.Geometric.Amenable
