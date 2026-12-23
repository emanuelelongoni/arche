import Mathlib
import Arche.Lessons.Designs.Design

namespace Arche.Lessons.Designs.DifferenceSets
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}

section Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The second entry of an ordered representation is forced by the first. -/
def reps (D : Finset G) (g : G) := D.filter (fun x => x-g ∈ D)

variable [Fintype G]
structure Difference (D : Finset G) (k l : ℕ) : Prop where
  size : D.card = k
  lower : 2 ≤ k
  upper : k < Fintype.card G
  pos : 1 ≤ l
  count : ∀ g, g ≠ 0 → (reps D g).card = l

/-- comb.designs.difference-sets.proof (a), the indexed family of translates. -/
theorem translates (D : Finset G) (h : Difference D k l) :
    ∃ B : Family G G 2 k l, ∀ a x, x ∈ B.block a ↔ x-a ∈ D := by
  let B (a : G) := univ.filter (fun x => x-a ∈ D)
  refine ⟨⟨B,by decide,h.lower,h.upper,h.pos,?_,?_⟩,fun a x => by simp [B]⟩
  · intro a
    refine Eq.trans ?_ h.size
    exact card_equiv (Equiv.subRight a) (by simp [B])
  · intro T ht
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ht
    refine Eq.trans ?_ (h.count _ (sub_ne_zero.mpr hxy))
    apply card_equiv (Equiv.subLeft x)
    intro a
    simp [B,reps,insert_subset_iff,show x-a-(x-y) = y-a by abel]

lemma allPairs (D : Finset G) (h : ∀ g, g ≠ 0 → (reps D g).card = l) :
    (Fintype.card G-1)*l = D.card*(D.card-1) := by
  have a : ∑ g ∈ univ.erase 0, (reps D g).card = (Fintype.card G-1)*l := by
    rw [sum_congr rfl (fun g hg => h g (mem_erase.mp hg).1)]
    simp
  rw [← a]
  unfold reps
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  have col (x) (hx : x ∈ D) : #{g ∈ univ.erase 0 | x-g ∈ D} = D.card-1 := by
    rw [← card_erase_of_mem hx]
    apply card_equiv (Equiv.subLeft x)
    intro g
    simp
  rw [sum_congr rfl col]
  simp

end Additive

section Paley
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def squares := univ.filter fun x : F => quadraticChar F x = 1

lemma negChar (hq : Fintype.card F % 4 = 3) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  have a : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr hq
  rw [← neg_one_mul x,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr a,neg_one_mul]

lemma half (hq : Fintype.card F % 4 = 3) :
    (squares F).card * 2 = Fintype.card F - 1 := by
  let N := univ.filter (fun x : F => quadraticChar F x = -1)
  have e : (squares F).card = N.card := by
    apply card_equiv (Equiv.neg F)
    intro x
    simp only [squares,N,mem_filter,Equiv.neg_apply,negChar F hq,neg_inj,mem_univ]
  have dis : Disjoint (squares F) N := by
    simp [disjoint_left,squares,N]
    grind
  have u : squares F ∪ N = univ.erase 0 := by
    ext x
    by_cases h : x = 0
    · simp [h,squares,N]
    · simp [squares,N,h]
      exact quadraticChar_dichotomy h
  rw [mul_two, e, ← e, show Fintype.card F - 1 = (univ.erase (0 : F)).card by simp,
    ← u,card_union_of_disjoint dis,e]

lemma scale (s : F) (hs : quadraticChar F s = 1) :
    (reps (squares F) s).card = (reps (squares F) 1).card := by
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  symm
  apply card_equiv (Equiv.mulLeft₀ s sn)
  intro x
  simp only [reps,squares,mem_filter,mem_univ,true_and,Equiv.mulLeft₀_apply,map_mul,hs,one_mul,show s*x-s = s*(x-1) by ring]

lemma swap (g : F) :
    (reps (squares F) g).card = (reps (squares F) (-g)).card := by
  apply card_equiv (Equiv.subRight g)
  simp [reps,and_comm]

/-- comb.designs.difference-sets.proof (b), the nonzero square differences. -/
theorem paley (hn : 7 ≤ Fintype.card F) (hq : Fintype.card F % 4 = 3) :
    (∀ x, x ∈ squares F ↔ x ≠ 0 ∧ IsSquare x) ∧
    Difference (squares F) ((Fintype.card F-1)/2) ((Fintype.card F-3)/4) := by
  have h (g : F) (hg : g ≠ 0) : (reps (squares F) g).card = (reps (squares F) 1).card := by
    rcases quadraticChar_dichotomy hg with a|a
    · exact scale F _ a
    · rw [swap]
      exact scale F _ (by rw [negChar F hq,a]; norm_num)
  have a := half F hq
  have b := allPairs (squares F) h
  have e : (reps (squares F) 1).card = (Fintype.card F-3)/4 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card F-1 by omega)
    rw [b,← a, mul_assoc]
    congr 1
    omega
  refine ⟨?_,⟨by omega,by omega,by omega,by omega,fun g hg => (h g hg).trans e⟩⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,squares]
  · simp [squares,hx]
    exact quadraticChar_one_iff_isSquare hx
end Paley


section Singer
open Module
open scoped Classical
variable {K E : Type} [Field K] [Field E] [Algebra K E]

lemma line [FiniteDimensional K E] (U : Submodule K E) (hd : finrank K E = 3) (hu : finrank K U = 2)
    (g : Eˣ) (hg : (g : E) ∉ Set.range (algebraMap K E)) :
    finrank K (U ⊓ U.map (LinearMap.mulLeft K (g : E)) : Submodule K E) = 1 := by
  let f := LinearMap.mulLeft K (g : E)
  let V := U.map f
  have inj : Function.Injective f := fun _ _ h => mul_left_cancel₀ g.ne_zero h
  have hv : finrank K V = 2 := (Submodule.equivMapOfInjective f inj U).finrank_eq.symm.trans hu
  have diff : ¬ V ≤ U := by
    intro he
    have prime : Nat.Prime (finrank K E) := by rw [hd]; decide
    have gen : Algebra.adjoin K ({(g : E)} : Set E) = ⊤ := by
      rcases (Subalgebra.isSimpleOrder_of_finrank_prime K E prime).eq_bot_or_eq_top
          (Algebra.adjoin K ({(g : E)} : Set E)) with h|h
      · have a : (g : E) ∈ Algebra.adjoin K ({(g : E)} : Set E) := Algebra.subset_adjoin (by simp)
        rw [h] at a
        exact (hg (Algebra.mem_bot.mp a)).elim
      exact h
    have stable (x : E) : ∀ y ∈ U, x*y ∈ U := by
      have hx : x ∈ Algebra.adjoin K ({(g : E)} : Set E) := by rw [gen]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem z hz =>
        have : z = g := hz
        subst z
        exact fun y hy => he ⟨y,hy,rfl⟩
      | algebraMap r => exact fun y hy => by rw [← Algebra.smul_def]; exact U.smul_mem r hy
      | add a b _ _ ha hb => exact fun y hy => by rw [add_mul]; exact U.add_mem (ha y hy) (hb y hy)
      | mul a b _ _ ha hb => exact fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy)
    obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K U by omega))
    have top : U = ⊤ := eq_top_iff.mpr fun x _ => by
      simpa [ny] using stable (x/y) y hy
    rw [top,finrank_top] at hu
    omega
  have s := Submodule.finrank_sup_add_finrank_inf_eq U V
  have ub := (U ⊔ V : Submodule K E).finrank_le
  have lb : 2 < finrank K (U ⊔ V : Submodule K E) := by
    by_contra! h
    have eq : U = U ⊔ V := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    exact diff (eq.symm ▸ (show V ≤ U ⊔ V from le_sup_right))
  change finrank K (U ⊓ V : Submodule K E) = 1
  omega

variable [Fintype K] [Fintype E] {G : Type} [AddCommGroup G] [DecidableEq G]
noncomputable def scalars (K E : Type) [Field K] [Field E] [Algebra K E] : Kˣ →* Eˣ :=
  Units.map (algebraMap K E).toMonoidHom

noncomputable def vectors (U : Submodule K E) : Finset Eˣ :=
  univ.filter (fun x => (x : E) ∈ U)

lemma vectorCount (U : Submodule K E) :
    (vectors U).card = Fintype.card K ^ finrank K U - 1 := by
  let _ := Fintype.ofFinite U
  rw [← Module.card_eq_pow_finrank,← card_univ,← card_erase_of_mem (mem_univ (0 : U))]
  apply card_bij (fun x hx => (⟨x.val,(mem_filter.mp hx).2⟩ : U))
  · intro x hx
    exact mem_erase.mpr ⟨fun h => x.ne_zero (congrArg Subtype.val h),mem_univ _⟩
  · intro x hx y hy h
    exact Units.ext (congrArg Subtype.val h)
  · intro y hy
    have h : y.val ≠ 0 := fun h => (mem_erase.mp hy).1 (Subtype.ext h)
    exact ⟨Units.mk0 y.val h,mem_filter.mpr ⟨mem_univ _,y.property⟩,rfl⟩

variable (π : Eˣ → G)
  (fiber : ∀ x y, π x = π y ↔ ∃ a : Kˣ, scalars K E a * y = x)

omit [Fintype K] [Fintype E] [AddCommGroup G] [DecidableEq G] in
include fiber in
lemma transfer (U : Submodule K E) {x y : Eˣ} (he : π x = π y) (hy : y.val ∈ U) :
    x.val ∈ U := by
  obtain ⟨a,rfl⟩ := (fiber _ _).mp he
  simpa [Algebra.smul_def,scalars] using U.smul_mem a.val hy

omit [AddCommGroup G] in
include fiber in
lemma classCount (U : Submodule K E) :
    ((vectors U).image π).card * (Fintype.card K-1) =
      Fintype.card K ^ finrank K U - 1 := by
  rw [← vectorCount,card_eq_sum_card_fiberwise (f := π) (t := (vectors U).image π)
    (fun x hx => mem_image_of_mem _ hx)]
  have row (b) (hb : b ∈ (vectors U).image π) :
      #{x ∈ vectors U | π x = b} = Fintype.card K - 1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [← Fintype.card_units,← card_univ]
    symm
    apply card_bij (fun a _ => scalars K E a * y)
    · intro a _
      have e := (fiber _ y).mpr ⟨a,rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        transfer π fiber U e (mem_filter.mp hy).2⟩,e⟩
    · intro a _ b _ h
      exact Units.ext ((algebraMap K E).injective (congrArg Units.val (mul_right_cancel h)))
    · intro x hx
      obtain ⟨a,ha⟩ := (fiber _ _).mp (mem_filter.mp hx).2
      exact ⟨a,mem_univ _,ha⟩
  rw [sum_congr rfl row]
  simp

omit [Fintype K] in
include fiber in
lemma representation (U : Submodule K E) (g : Eˣ)
    (sub : ∀ a b, π (a/b) = π a - π b) :
    reps ((vectors U).image π) (π g) =
      (vectors (U ⊓ U.map (LinearMap.mulLeft K g.val))).image π := by
  ext d
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,he⟩ := mem_image.mp b
    have hg : (x/g).val ∈ U := transfer π fiber U ((sub x g).trans he.symm) (mem_filter.mp hy).2
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,
      (x/g).val,hg,?_⟩,rfl⟩
    change g.val * (x/g).val = x.val
    rw [← Units.val_mul,mul_div_cancel]
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hu,y,hy,he⟩ := (mem_filter.mp hx).2
    change g.val * y = x.val at he
    have eq : (x/g).val = y := by
      apply mul_left_cancel₀ g.ne_zero
      rw [← Units.val_mul,mul_div_cancel,he]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩,
      mem_image.mpr ⟨x/g,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hy⟩,sub x g⟩⟩

lemma projection (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E]
    (hd : finrank K E = 3) (q : ℕ) (hq : Fintype.card K = q) :
    ∃ π : Eˣ → ZMod (q^2+q+1), Function.Surjective π ∧
      (∀ a b, π (a/b) = π a - π b) ∧
      (∀ x y, π x = π y ↔ ∃ a : Kˣ, scalars K E a * y = x) := by
  let H := (scalars K E).range
  let C := Eˣ ⧸ H
  let m := Nat.card C
  have pos : 0 < m := Nat.card_pos
  let : NeZero m := ⟨pos.ne'⟩
  let e : Multiplicative (ZMod m) ≃* C := zmodCyclicMulEquiv inferInstance
  let π (x : Eˣ) : ZMod m := (e.symm (QuotientGroup.mk' H x)).toAdd
  have sur : Function.Surjective π := by
    intro b
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective H (e (Multiplicative.ofAdd b))
    exact ⟨a,by unfold π; rw [ha,e.symm_apply_apply]; rfl⟩
  have sub (a b) : π (a/b) = π a - π b := by
    unfold π
    rw [map_div,map_div]
    rfl
  have fib (x y) : π x = π y ↔ ∃ a : Kˣ, scalars K E a * y = x := by
    change Multiplicative.toAdd _ = Multiplicative.toAdd _ ↔ _
    rw [Multiplicative.toAdd.injective.eq_iff,e.symm.injective.eq_iff,
      QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_iff_div_mem]
    change (∃ a : Kˣ, scalars K E a = x/y) ↔ _
    simp only [eq_div_iff_mul_eq']
  have c := classCount π fib (⊤ : Submodule K E)
  have all : (vectors (⊤ : Submodule K E)).image π = univ := by
    ext d
    obtain ⟨x,rfl⟩ := sur d
    exact iff_of_true (mem_image_of_mem π (by simp [vectors])) (mem_univ _)
  rw [all,card_univ,ZMod.card,finrank_top,hd,hq] at c
  have q2 : 2 ≤ q := hq ▸ Fintype.one_lt_card
  have eq : q^2+q+1 = m := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
    rw [c]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [Nat.succ_sub_one]
    exact (Nat.eq_sub_of_add_eq (by simp only [Nat.succ_eq_add_one]; ring))
  rw [eq]
  exact ⟨π,sur,sub,fib⟩

/-- comb.designs.difference-sets.proof (c), the cyclic quotient of a cubic extension. -/
theorem singer {q : ℕ} (h : IsPrimePow q) :
    ∃ D : Finset (ZMod (q^2+q+1)), Difference D (q+1) 1 := by
  obtain ⟨p,n,hp,hn,hq⟩ := (isPrimePow_nat_iff q).mp h
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p n hn.ne').trans hq
  have q2 : 2 ≤ q := size ▸ Fintype.one_lt_card
  let L := FiniteField.Extension F p 3
  let _ : Fintype L := Fintype.ofFinite L
  have hd : finrank F L = 3 := FiniteField.finrank_extension F p 3
  obtain ⟨proj,sur,sub,fib⟩ := projection F L hd q size
  obtain ⟨f,hf⟩ := exists_ne (0 : Module.Dual F L)
  let U := LinearMap.ker f
  have hu : finrank F U = 2 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    unfold U
    omega
  have pos : 0 < q-1 := by omega
  refine ⟨(vectors U).image proj,⟨?_,by omega,?_,le_rfl,?_⟩⟩
  · have c := classCount proj fib U
    rw [hu,size] at c
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [c,Nat.mul_sub_left_distrib,mul_one,sq,add_mul,one_mul]
    omega
  · rw [ZMod.card]
    nlinarith
  · intro d ne
    obtain ⟨g,rfl⟩ := sur d
    have ng : g.val ∉ Set.range (algebraMap F L) := by
      rintro ⟨a,ha⟩
      have nz : a ≠ 0 := by rintro rfl; simp at ha; exact g.ne_zero ha.symm
      have eq : proj g = proj 1 := (fib _ _).mpr
        ⟨Units.mk0 a nz,by rw [mul_one]; exact Units.ext ha⟩
      apply ne
      rw [eq,← div_self' g,sub,sub_self]
    rw [representation proj fib U g sub]
    have c := classCount proj fib (U ⊓ U.map (LinearMap.mulLeft F g.val))
    rw [line U hd hu g ng,size,pow_one] at c
    exact Nat.eq_of_mul_eq_mul_right pos (by rw [c,one_mul])
end Singer
/-- comb.designs.difference-sets.proof, the three constructions. -/
theorem differenceSets :
    (∀ {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {k l : ℕ}
      (D : Finset G), Difference D k l →
      ∃ B : Family G G 2 k l, ∀ a x, x ∈ B.block a ↔ x-a ∈ D) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      7 ≤ Fintype.card F → Fintype.card F % 4 = 3 →
      (∀ x, x ∈ squares F ↔ x ≠ 0 ∧ IsSquare x) ∧
      Difference (squares F) ((Fintype.card F-1)/2) ((Fintype.card F-3)/4)) ∧
    (∀ {q : ℕ}, IsPrimePow q → ∃ D : Finset (ZMod (q^2+q+1)), Difference D (q+1) 1) :=
  ⟨fun D => translates D,paley,fun h => singer h⟩

end Arche.Lessons.Designs.DifferenceSets
