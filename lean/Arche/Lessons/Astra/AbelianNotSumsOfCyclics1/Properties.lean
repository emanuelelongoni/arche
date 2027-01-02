import Mathlib
import Arche.Lessons.GroupSeries.IndecomposableCyclic

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Properties

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.IndecomposableCyclic
open Submodule
open scoped DirectSum Classical
noncomputable section

universe u v
variable {A : Type u} [AddCommGroup A] {ι : Type v} (x : ι → A)

abbrev line (i : ι) := ℤ ∙ x i
abbrev tors (A : Type*) [AddCommGroup A] := (AddCommGroup.torsion A).toIntSubmodule
abbrev infIdx := {i : ι // ¬ IsOfFinAddOrder (x i)}
def infGen (i : infIdx x) := x i.val
def F := span ℤ (Set.range (infGen x))
def T := ⨆ i ∈ {j | IsOfFinAddOrder (x j)}, line x i
def BasisC : Prop := (∀ i, x i ≠ 0) ∧ DirectSum.IsInternal (line x)

lemma independent (b : BasisC x) : LinearIndependent ℤ (infGen x) := by
  apply linearIndependent_iff_eq_zero_of_smul_mem_span.mpr
  intro i a ha
  have d := b.2.submodule_iSupIndep i.val
  have le : span ℤ (infGen x '' (Set.univ \ {i})) ≤ ⨆ (j) (_ : j ≠ i.val), line x j := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have ne : j.val ≠ i.val := fun e => hj.2 (Subtype.ext e)
    exact (le_iSup₂_of_le j.val ne le_rfl : line x j.val ≤ _) (mem_span_singleton_self _)
  have hz : a • infGen x i = 0 :=
    Submodule.disjoint_def.mp d _ (smul_mem _ a (mem_span_singleton_self _)) (le ha)
  exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr i.property) (hz.trans (zero_smul ℤ _).symm)

lemma halves (b : BasisC x) : IsCompl (T x) (F x) := by
  let s := {i | IsOfFinAddOrder (x i)}
  have e : F x = ⨆ i ∈ sᶜ, line x i := by
    rw [F,span_range_eq_iSup]
    rw [iSup_subtype]; rfl
  rw [e]
  refine ⟨b.2.submodule_iSupIndep.disjoint_biSup_biSup disjoint_compl_right,
    codisjoint_iff.mpr ?_⟩
  apply eq_top_iff.mpr
  rw [← b.2.submodule_iSup_eq_top]
  apply iSup_le
  intro i
  by_cases hi : i ∈ s
  · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)

lemma torsion (b : BasisC x) : tors A = T x := by
  have le : T x ≤ tors A := iSup₂_le fun i hi => (span_singleton_le_iff_mem ..).mpr hi
  have free : Module.Free ℤ (F x) := Module.Free.of_basis (Module.Basis.span (independent x b))
  refine le_antisymm (fun a ha => ?_) le
  obtain ⟨t,ht,f,hf,rfl⟩ := Submodule.mem_sup.mp
    (show a ∈ T x ⊔ F x by rw [(halves x b).sup_eq_top]; trivial)
  have h : IsOfFinAddOrder f := by
    change f ∈ tors A
    simpa using (tors A).sub_mem ha (le ht)
  have : HasUniqueDiv (F x) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have hz : IsOfFinAddOrder (⟨f,hf⟩ : F x) := by
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext he⟩
  have z : (⟨f,hf⟩ : F x) = 0 := by
    by_contra ne
    exact not_isOfFinAddOrder_of_isAddTorsionFree ne hz
  rw [show f = 0 from congrArg Subtype.val z,add_zero]
  exact ht

def DivBy (a : A) (n : ℕ) := ∃ y : A, n • y = a
def Divisible (E : Type*) [AddCommGroup E] := ∀ y : E, ∀ n : ℕ, 0 < n → DivBy y n

lemma coordinate (b : BasisC x) (a : A) (ha : a ≠ 0) :
    ∃ (i : ι) (c : ℤ), c • x i ≠ 0 ∧
      ∀ n : ℕ, DivBy a n → ∃ d : ℤ, (↑n * d : ℤ) • x i = c • x i := by
  classical
  let e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap (line x)) b.2).symm
  have h : ∃ i, e a i ≠ 0 := by
    by_contra! he
    exact ha (e.injective (by rw [map_zero]; ext i; exact congrArg Subtype.val (he i)))
  obtain ⟨i,hi⟩ := h
  let π := ((line x i).subtype.comp (DirectSum.component ℤ ι (fun j => ↥(line x j)) i)).comp
    e.toLinearMap
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (show π a ∈ line x i from (e a i).property)
  refine ⟨i,c,fun h0 => hi (Subtype.ext (hc.symm.trans h0)),?_⟩
  rintro n ⟨y,rfl⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (show π y ∈ line x i from (e y i).property)
  exact ⟨d,by rw [mul_smul,hd,natCast_zsmul,hc,map_nsmul]⟩

lemma separate (b : BasisC x) (a : A) (ha : a ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ ¬ DivBy a n) ∧
    (tors A = ⊥ → {n : ℕ | 0 < n ∧ DivBy a n}.Finite ∧
      ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧ ¬ DivBy a (p^k)) := by
  obtain ⟨i,c,hc,h⟩ := coordinate x b a ha
  by_cases fin : IsOfFinAddOrder (x i)
  · obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp fin
    refine ⟨⟨n,hn,fun hd => ?_⟩,fun t => ?_⟩
    · obtain ⟨d,hd⟩ := h n hd
      exact hc (by rw [← hd,mul_comm,mul_smul,natCast_zsmul,he,smul_zero])
    · have hx : x i ∈ tors A := fin
      rw [t,mem_bot] at hx
      exact (b.1 i hx).elim
  have pos : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro e; simp [e] at hc)
  have bound (n : ℕ) (hn : DivBy a n) : n ≤ c.natAbs := by
    obtain ⟨d,hd⟩ := h n hn
    have e := injective_zsmul_iff_not_isOfFinAddOrder.mpr fin hd
    apply Nat.le_of_dvd pos
    exact ⟨d.natAbs,by rw [← e,Int.natAbs_mul,Int.natAbs_natCast]⟩
  refine ⟨⟨c.natAbs+1,by omega,fun hd => (Nat.not_succ_le_self _) (bound _ hd)⟩,
    fun _ => ⟨(Set.finite_Iic c.natAbs).subset (fun n hn => bound n hn.2),?_⟩⟩
  intro p hp
  exact ⟨c.natAbs,pos,fun hd => (not_lt_of_ge (bound _ hd)) (Nat.lt_pow_self hp.one_lt)⟩

lemma classify (b : BasisC x) :
    Indecomposable (Multiplicative A) ↔
      Nonempty (A ≃+ ℤ) ∨ (IsAddCyclic A ∧ IsPrimePow (Nat.card A)) := by
  constructor
  · intro h
    have nt : Nontrivial A := h.1
    have ne : Nonempty ι := by
      by_contra! e
      have t := b.2.submodule_iSup_eq_top
      rw [iSup_of_empty] at t
      exact bot_ne_top t
    obtain ⟨i⟩ := ne
    let L := line x i
    let R := ⨆ (j) (_ : j ≠ i), line x j
    let e : Submodule ℤ A ≃o Subgroup (Multiplicative A) :=
      AddSubgroup.toIntSubmodule.symm.trans AddSubgroup.toSubgroup
    have ls : L ⊔ R = ⊤ := by
      apply eq_top_iff.mpr
      rw [← b.2.submodule_iSup_eq_top]
      apply iSup_le
      intro j
      by_cases hj : j = i
      · subst j; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
    have dis : L ⊓ R = ⊥ := (b.2.submodule_iSupIndep i).eq_bot
    have ln : L ≠ ⊥ := fun z => b.1 i ((mem_bot ℤ).mp (z ▸
      (show x i ∈ L from mem_span_singleton_self _)))
    have rb : R = ⊥ := by
      by_contra rn
      exact h.2 ⟨e L,e R,fun h0 => ln (e.injective (h0.trans e.map_bot.symm)),
        fun h0 => rn (e.injective (h0.trans e.map_bot.symm)),inferInstance,inferInstance,
        by rw [← e.map_sup,ls,e.map_top],by rw [← e.map_inf,dis,e.map_bot]⟩
    rw [rb,sup_bot_eq] at ls
    have cyc : IsAddCyclic A := by
      refine isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨x i,eq_top_iff.mpr ?_⟩
      intro a _
      exact AddSubgroup.mem_zmultiples_iff.mpr (mem_span_singleton.mp
        (show a ∈ L by rw [ls]; trivial))
    cases finite_or_infinite A with
    | inl fin =>
      right
      refine ⟨cyc,?_⟩
      have q := (indecomposable_iff (G := Multiplicative A) Finite.one_lt_card).mp h
      exact q
    | inr inf =>
      left
      have iso := zmodAddCyclicAddEquiv cyc
      rw [Nat.card_eq_zero_of_infinite] at iso
      exact ⟨iso.symm⟩
  · rintro (en|⟨cyc,pp⟩)
    · obtain ⟨e⟩ := en
      have : Nontrivial A := e.toEquiv.nontrivial
      apply indecomposable_multiplicative
      intro a b ha hb
      refine ⟨e b,e a,e.injective ?_,?_⟩
      · simp [mul_comm]
      · intro hz
        have hh := congrArg e hz
        rw [map_zsmul,map_zero,zsmul_eq_mul,Int.cast_id] at hh
        exact mul_ne_zero (e.map_ne_zero_iff.mpr hb) (e.map_ne_zero_iff.mpr ha) hh
    · have : Finite A := Nat.finite_of_card_ne_zero (by have := pp.one_lt; omega)
      apply indecomposable_of_isPrimePow
      exact pp

theorem obstruction :
    ((∃ a : A, a ≠ 0 ∧ ∀ n : ℕ, 0 < n → DivBy a n) →
      ¬ ∃ (ι : Type u) (x : ι → A), BasisC x) ∧
    ((∃ D : AddSubgroup A, D ≠ ⊥ ∧ Divisible D) →
      ¬ ∃ (ι : Type u) (x : ι → A), BasisC x) := by
  have h : (∃ a : A, a ≠ 0 ∧ ∀ n : ℕ, 0 < n → DivBy a n) →
      ¬ ∃ (ι : Type u) (x : ι → A), BasisC x := by
    rintro ⟨a,ha,d⟩ ⟨_,x,b⟩
    obtain ⟨n,hn,e⟩ := (separate x b a ha).1
    exact e (d n hn)
  refine ⟨h,?_⟩
  rintro ⟨D,hd,d⟩
  obtain ⟨a,ha⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hd
  apply h
  refine ⟨a.val,fun e => ha (Subtype.ext e),fun n hn => ?_⟩
  obtain ⟨y,hy⟩ := d a n hn
  exact ⟨y.val,congrArg Subtype.val hy⟩

theorem certificate (b : BasisC x) :
    tors A = T x ∧ IsCompl (tors A) (F x) ∧
    (∃ B : Module.Basis (infIdx x) ℤ (F x), ∀ i, (B i).val = infGen x i) ∧
    (tors A = ⊥ → Module.Free ℤ A) ∧
    (∀ a : A, a ≠ 0 → (∃ n : ℕ, 0 < n ∧ ¬ DivBy a n) ∧
      (tors A = ⊥ → {n : ℕ | 0 < n ∧ DivBy a n}.Finite ∧
        ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧ ¬ DivBy a (p^k))) ∧
    (∀ D : AddSubgroup A, Divisible D → D = ⊥) ∧
    (∀ (E : Type v) [AddCommGroup E], Divisible E → ∀ f : E →+ A, f = 0) ∧
    (Indecomposable (Multiplicative A) ↔
      Nonempty (A ≃+ ℤ) ∨ (IsAddCyclic A ∧ IsPrimePow (Nat.card A))) := by
  have comp : IsCompl (tors A) (F x) := by rw [torsion x b]; exact halves x b
  refine ⟨torsion x b,comp,⟨Module.Basis.span (independent x b),
    Module.Basis.coe_span_apply (independent x b)⟩,?_,separate x b,?_,?_,classify x b⟩
  · intro ht
    have eq := comp.sup_eq_top
    rw [ht,bot_sup_eq] at eq
    exact Module.Free.of_basis (Module.Basis.mk (independent x b) (le_of_eq eq.symm))
  · intro D hd
    apply eq_bot_iff.mpr
    intro a ha
    apply AddSubgroup.mem_bot.mpr
    by_contra ne
    obtain ⟨n,hn,h⟩ := (separate x b a ne).1
    obtain ⟨y,hy⟩ := hd ⟨a,ha⟩ n hn
    exact h ⟨y.val,congrArg Subtype.val hy⟩
  · intro E _ hd f
    ext a
    change f a = 0
    by_contra ne
    obtain ⟨n,hn,h⟩ := (separate x b (f a) ne).1
    obtain ⟨y,hy⟩ := hd a n hn
    exact h ⟨f y,by rw [← map_nsmul,hy]⟩

end
end Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Properties
