import Mathlib

namespace Arche.Lessons.Geometric.Amenable

open Finset
open scoped Classical
noncomputable section
variable {G H : Type*} [Group G] [Group H]

-- Count the sources of edges leaving F. Translation is injective.
def loss (F : Finset G) (k : G) : ℕ := (F.filter fun x => k*x ∉ F).card

def Amen (G : Type*) [Group G] := ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
  ∃ F : Finset G, F.Nonempty ∧ ∀ k ∈ K, (loss F k : ℝ) ≤ ε * F.card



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

lemma average {I : Type*} (K : Finset H) (ε : ℝ) (he : 0 < ε)
    (am : Amen G) (liftK : H → G)
    (pieces : ∀ F : Finset G, F.Nonempty → ∃ (J : Finset I) (P : I → Finset H),
      (∑ i ∈ J, (P i).card) = F.card ∧
      ∀ k ∈ K, ∑ i ∈ J, loss (P i) k ≤ loss F (liftK k)) :
    ∃ B : Finset H, B.Nonempty ∧ ∀ k ∈ K, (loss B k : ℝ) ≤ ε * B.card := by
  by_cases hk : K.Nonempty
  · have pos : (0 : ℝ) < K.card := by exact_mod_cast card_pos.mpr hk
    obtain ⟨F,hF,h⟩ := am (K.image liftK) _ (div_pos he pos)
    obtain ⟨J,P,size,bound⟩ := pieces F hF
    have total : ∑ i ∈ J, ∑ k ∈ K, (loss (P i) k : ℝ) ≤
        ∑ i ∈ J, ε * (P i).card := by
      rw [sum_comm, ← mul_sum, ← Nat.cast_sum, size]
      calc
        _ ≤ ∑ _k ∈ K, ε / K.card * F.card := by
          apply sum_le_sum
          intro k hK
          rw [← Nat.cast_sum]
          exact (Nat.cast_le.mpr (bound k hK)).trans (h _ (mem_image_of_mem _ hK))
        _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp
    obtain ⟨i,hi,hn⟩ : ∃ i ∈ J, (P i).Nonempty := by
      by_contra! h'
      have z := sum_eq_zero (s := J) (f := fun i => (P i).card)
        (fun i hi => card_eq_zero.mpr (h' i hi))
      exact (card_pos.mpr hF).ne (z.symm.trans size)
    by_contra! bad
    apply total.not_gt
    apply sum_lt_sum
    · intro j hj
      by_cases hj' : (P j).Nonempty
      · obtain ⟨k,hk',hlt⟩ := bad _ hj'
        exact hlt.le.trans (single_le_sum (f := fun k => (loss (P j) k : ℝ))
          (fun _ _ => by positivity) hk')
      · simp [not_nonempty_iff_eq_empty.mp hj',loss]
    · obtain ⟨k,hk',hlt⟩ := bad _ hn
      exact ⟨i,hi,hlt.trans_le (single_le_sum (f := fun k => (loss (P i) k : ℝ))
        (fun _ _ => by positivity) hk')⟩
  · exact ⟨{1},by simp,fun k h => (hk ⟨k,h⟩).elim⟩

-- Choose a representative of every right coset, and translate back.
lemma subgroup (am : Amen G) (f : H →* G) (hf : Function.Injective f) : Amen H := by
  let orbit := fun x : G => Set.range fun u : H => f u * x
  let pick := fun s : Set G => if h : s.Nonempty then h.choose else 1
  let r := fun x => pick (orbit x)
  have hr (x : G) : ∃ u, f u * r x = x := by
    have hrx : r x ∈ orbit x := by
      have hn : (orbit x).Nonempty := Set.range_nonempty _
      unfold r pick
      split
      · exact Exists.choose_spec _
      · contradiction
    obtain ⟨u,hu⟩ := hrx
    exact ⟨u⁻¹,by rw [← hu,map_inv,inv_mul_cancel_left]⟩
  choose p hp using hr
  have stable (k : H) (x : G) : r (f k*x) = r x := by
    apply congrArg pick
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u*k,by dsimp; rw [map_mul,mul_assoc]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u*k⁻¹,by dsimp; rw [map_mul,map_inv]; group⟩
  intro K ε he
  apply average (I := G) K ε he am f
  intro F _
  let D := fun i => F.filter fun x => r x = i
  let P := fun i => (D i).image p
  have back (i : G) {x} (hx : x ∈ D i) : f (p x)*i = x := by
    rw [← (mem_filter.mp hx).2,hp]
  refine ⟨F.image r,P,?_,?_⟩
  · conv => rhs; rw [card_eq_sum_card_fiberwise (f := r) (t := F.image r)
      (fun x hx => mem_image_of_mem _ hx)]
    apply sum_congr rfl
    intro i _
    apply card_image_iff.mpr
    intro x hx y hy e
    exact (back i hx).symm.trans ((congrArg (fun u => f u*i) e).trans (back i hy))
  · intro k _
    unfold loss
    conv => rhs; rw [card_eq_sum_card_fiberwise (f := r) (t := F.image r)
      (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)]
    apply sum_le_sum
    intro i _
    apply card_le_card_of_injOn (fun u => f u*i) _ (fun _ _ _ _ e => hf (mul_right_cancel e))
    intro u hu
    obtain ⟨hu,hout⟩ := mem_filter.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    dsimp only
    rw [back i hx]
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,fun h => hout ?_⟩,hi⟩
    apply mem_image.mpr
    refine ⟨f k*x,mem_filter.mpr ⟨h,(stable k x).trans hi⟩,hf ?_⟩
    apply mul_right_cancel (b := r x)
    rw [← stable k x,hp,stable,map_mul,mul_assoc,hp]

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

-- Standalone upper bound from the cited growth argument.
end
noncomputable section
namespace Heis
-- Coordinates (12,23,13) of an upper unitriangular integer matrix.
@[ext] structure U where
  a : ℤ
  b : ℤ
  c : ℤ

instance : One U := ⟨⟨0,0,0⟩⟩
instance : Mul U := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩⟩
instance : Inv U := ⟨fun p => ⟨-p.a,-p.b,-p.c+p.a*p.b⟩⟩
lemma product (p q : U) : p*q = ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩ := rfl
lemma inverse (p : U) : p⁻¹ = ⟨-p.a,-p.b,-p.c+p.a*p.b⟩ := rfl
lemma identityU : (1:U) = ⟨0,0,0⟩ := rfl
instance : Group U where
  mul_assoc := by intros; ext <;> simp only [product] <;> ring
  one_mul := by intros; ext <;> simp only [product,identityU] <;> ring
  mul_one := by intros; ext <;> simp only [product,identityU] <;> ring
  inv_mul_cancel := by intros; ext <;> simp only [product,inverse,identityU] <;> ring

def X (a : ℤ) : U := ⟨a,0,0⟩
def Y (b : ℤ) : U := ⟨0,b,0⟩
def Z (c : ℤ) : U := ⟨0,0,c⟩

lemma comm (a b : ℤ) : X a * Y b * (X a)⁻¹ * (Y b)⁻¹ = Z (a*b) := by
  ext <;> simp only [product,inverse,X,Y,Z] <;> ring

lemma decomp (p : U) : Y p.b * X p.a * Z p.c = p := by
  ext <;> simp only [product,X,Y,Z] <;> ring

lemma powers {G : Type} [Group G] (f : ℤ → G) (zero : f 0 = 1)
    (add : ∀ i j, f (i+j) = f i * f j) (i : ℤ) : f 1 ^ i = f i := by
  induction i using Int.induction_on with
  | zero => simp [zero]
  | succ i ih => rw [zpow_add,zpow_one,ih,add]
  | pred i ih =>
    rw [zpow_sub,zpow_one,ih,eq_comm,eq_mul_inv_iff_mul_eq,← add]
    congr 1
    omega

lemma powX (i : ℤ) : X 1 ^ i = X i :=
  powers X rfl (by intros; ext <;> simp only [product,X] <;> ring) i
lemma powY (i : ℤ) : Y 1 ^ i = Y i :=
  powers Y rfl (by intros; ext <;> simp only [product,Y] <;> ring) i
lemma powZ (i : ℤ) : Z 1 ^ i = Z i :=
  powers Z rfl (by intros; ext <;> simp only [product,Z] <;> ring) i
def S : Group.Generators U Bool where
  val b := if b then X 1 else Y 1
  closure_eq_top := by
    let H := Subgroup.closure (Set.range fun b : Bool => if b then X 1 else Y 1)
    have x : X 1 ∈ H := Subgroup.subset_closure ⟨true,rfl⟩
    have y : Y 1 ∈ H := Subgroup.subset_closure ⟨false,rfl⟩
    have z := H.mul_mem (H.mul_mem (H.mul_mem x y) (H.inv_mem x)) (H.inv_mem y)
    rw [comm,one_mul] at z
    apply top_unique
    intro p _
    change p ∈ H
    exact decomp p ▸ (by
      rw [← powY,← powX,← powZ]
      exact H.mul_mem (H.mul_mem (H.zpow_mem y _) (H.zpow_mem x _)) (H.zpow_mem z _) :
      Y p.b * X p.a * Z p.c ∈ H)

def box (m : ℕ) : Finset U :=
  let t (r : ℕ) := Finset.Icc (-(r:ℤ)) (r:ℤ)
  ((t m) ×ˢ ((t m) ×ˢ (t (m^2)))).map
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,by rintro ⟨a,b,c⟩ ⟨d,e,f⟩; simp⟩

lemma size (m : ℕ) : (box m).card = (2*m+1)^2*(2*m^2+1) := by
  have t (r : ℕ) : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp only [box,Finset.card_map,Finset.card_product,t]
  ring

lemma inBox (m : ℕ) (p : U) : p ∈ box m ↔
    p.a.natAbs ≤ m ∧ p.b.natAbs ≤ m ∧ p.c.natAbs ≤ m^2 := by
  obtain ⟨a,b,c⟩ := p
  have coord (x : ℤ) (r : ℕ) : x ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) ↔ x.natAbs ≤ r := by
    rw [Finset.mem_Icc]; omega
  simp only [box,Finset.mem_map,Finset.mem_product,coord]
  constructor
  · rintro ⟨⟨d,e,f⟩,h,eq⟩
    change U.mk d e f = U.mk a b c at eq
    cases eq
    exact h
  · exact fun h => ⟨(a,b,c),h,rfl⟩

def ball (n : ℕ) := {p | S.wordLength p ≤ n}

lemma outside (n : ℕ) : ball n ⊆ ↑(box n) := by
  intro p hp
  obtain ⟨w,hl,rfl⟩ := (S.wordLength_le_iff p).mp hp
  clear hp
  rw [Finset.mem_coe,inBox]
  induction w using List.reverseRecOn generalizing n with
  | nil => simp [identityU]
  | append_singleton w a ih =>
    simp only [List.length_append,List.length_singleton] at hl
    obtain ⟨ha,hb,hc⟩ := ih w.length le_rfl
    have sq : w.length^2 + w.length ≤ n^2 := by nlinarith
    obtain ⟨i,b⟩ := a
    rw [S.wordProd_append,S.wordProd_singleton]
    have x : S.val true = X 1 := rfl
    have y : S.val false = Y 1 := rfl
    cases i <;> cases b <;>
      simp [x,y,product,inverse,X,Y] <;> omega


end Heis

lemma heisenberg : Amen Heis.U := by
  apply slowAmen Heis.S
  apply polynomial _ 27 4
  intro n hn
  have h : ball Heis.S n ⊆ Heis.box n :=
    fun p hp => Heis.outside n ((inside _ _ _).mp hp)
  have size := card_le_card h
  rw [Heis.size] at size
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
    (∀ k : ℕ, Amen (Fin k → Z)) ∧ Amen Heis.U :=
  ⟨fun _ _ _ => finiteGroup,integers,fun _ _ h B => subgroup h B.subtype B.subtype_injective,
    fun _ _ _ _ => quotient,fun _ _ N _ => extension N,
    fun _ _ _ _ P => ⟨slowAmen P,fun C d h => slowAmen P (polynomialReal P C d h)⟩,
    lattice,heisenberg⟩

end
end Arche.Lessons.Geometric.Amenable
