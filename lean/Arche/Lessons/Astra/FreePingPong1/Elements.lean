import Mathlib
import Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion

namespace Arche.Lessons.Astra.FreePingPong1.Elements
open Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion
open Monoid Monoid.CoprodI

variable {I G Ω : Type*} [Group G] [MulAction G Ω]

def Free (a : I → G) : Prop :=
  Function.Injective (FreeGroup.lift a) ∧ Function.Injective a ∧
  (∀ l, FreeGroup.IsReduced l → l ≠ [] → value a l ≠ 1) ∧
  (∃ b : FreeGroupBasis I (Subgroup.closure (Set.range a)), ∀ i, (b i : G) = a i) ∧
  ∀ i, orderOf (a i) = 0

lemma conclusions (a : I → G) (inj : Function.Injective (FreeGroup.lift a)) : Free a := by
  have nr := (injective_iff a).mp inj
  refine ⟨inj,?_,nr,exists_basis _ a rfl nr,?_⟩
  · intro i j e
    apply FreeGroup.of_injective
    apply inj
    simpa using e
  · intro i
    apply orderOf_eq_zero_iff'.mpr
    intro n hn h
    have e : FreeGroup.of i ^ n = 1 := inj (by simpa using h)
    have z := congrArg (FreeGroup.lift (fun _ : I => Multiplicative.ofAdd (1 : ℤ))) e
    have c := congrArg Multiplicative.toAdd z
    simp at c
    omega

-- A block is a nonzero integer power of a single generator.
abbrev H (_ : I) := Multiplicative ℤ

def powers (a : I → G) (i : I) : H i →* G where
  toFun n := a i ^ n.toAdd
  map_mul' m n := zpow_add (a i) m.toAdd n.toAdd
  map_one' := by simp

def splitBlocks : FreeGroup I →* CoprodI (H (I := I)) :=
  FreeGroup.lift fun i => of (M := H) (i := i) (Multiplicative.ofAdd 1)

lemma evaluation (a : I → G) : (lift (powers a)).comp splitBlocks = FreeGroup.lift a := by
  ext i
  simp [splitBlocks,powers]

lemma by_blocks (a : I → G)
    (test : ∀ i j (w : NeWord H i j), lift (powers a) w.prod ≠ 1) :
    Function.Injective (FreeGroup.lift a) := by
  classical
  have left : Function.LeftInverse (lift (powers FreeGroup.of)) (splitBlocks (I := I)) := by
    intro g
    change ((lift (powers FreeGroup.of)).comp splitBlocks) g = g
    rw [evaluation]
    have eq : FreeGroup.lift (FreeGroup.of : I → FreeGroup I) = MonoidHom.id _ := by ext; simp
    rw [eq]; rfl
  have inj : Function.Injective (lift (powers a)) := by
    apply (injective_iff_map_eq_one _).mpr
    rw [Word.equiv.forall_congr_left]
    intro w e
    by_cases hw : w = Word.empty
    · subst w; exact Word.prod_empty
    obtain ⟨i,j,v,rfl⟩ := NeWord.of_word w hw
    exact (test i j v e).elim
  rw [← evaluation]
  exact inj.comp left.injective

variable (a : I → G) (X : I → Set Ω)
  (step : ∀ i j : I, i ≠ j → ∀ n : ℤ, n ≠ 0 → ∀ x ∈ X j, (a i ^ n) • x ∈ X i)

include step

lemma pass {i j : I} (w : NeWord H i j) {k : I} (hk : j ≠ k)
    {x : Ω} (hx : x ∈ X k) : lift (powers a) w.prod • x ∈ X i := by
  induction w generalizing k x with
  | @singleton i n hn =>
    rw [NeWord.prod_singleton,lift_of]
    exact step i k hk n.toAdd (fun e => hn (congrArg Multiplicative.ofAdd e)) x hx
  | @append i j l m u ne v iu iv =>
    rw [NeWord.append_prod,map_mul,mul_smul]
    exact iu ne (iv hk hx)

lemma family [Nontrivial I] (ne : ∀ i, (X i).Nonempty)
    (disj : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    Function.Injective (FreeGroup.lift a) := by
  have move {i j : I} (w : NeWord H i j) (k : I) (hi : i ≠ k) (hj : j ≠ k) :
      lift (powers a) w.prod ≠ 1 := by
    obtain ⟨x,hx⟩ := ne k
    have h := pass a X step w hj hx
    intro e
    rw [e,one_smul] at h
    exact Set.disjoint_left.mp (disj i k hi) h hx
  apply by_blocks
  intro i j w
  by_cases other : ∃ k, i ≠ k ∧ j ≠ k
  · obtain ⟨k,hi,hj⟩ := other
    exact move w k hi hj
  obtain ⟨k,hk⟩ := exists_ne i
  have ji : j ≠ i := fun e => other ⟨k,hk.symm,e ▸ hk.symm⟩
  -- Conjugate by a power at the first index, avoiding cancellation.
  obtain ⟨t,nt,ht⟩ : ∃ t : ℤ, t ≠ 0 ∧ t + w.head.toAdd ≠ 0 := by
    by_cases e : 1 + w.head.toAdd = 0
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨1,by decide,e⟩
  let c : H i := Multiplicative.ofAdd t
  have nc : c ≠ 1 := fun e => nt (congrArg Multiplicative.toAdd e)
  have hc : c * w.head ≠ 1 := fun e => ht (congrArg Multiplicative.toAdd e)
  have nontriv := move (NeWord.append (w.mulHead c hc) ji
    (NeWord.singleton c⁻¹ (inv_ne_one.mpr nc))) k hk.symm hk.symm
  intro e
  apply nontriv
  simp [e]

omit step in
theorem two (a b : G) (A B : Set Ω) (d : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (fa : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B, (a^n) • x ∈ A)
    (fb : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ A, (b^n) • x ∈ B) :
    Function.Injective (FreeGroup.lift (fun t : Bool => if t then a else b)) := by
  apply family _ (fun t : Bool => if t then A else B)
  · intro i j h
    cases i <;> cases j
    · contradiction
    · exact fb
    · exact fa
    · contradiction
  · intro i; cases i
    · exact hb
    · exact ha
  · intro i j h
    cases i <;> cases j
    · contradiction
    · exact d.symm
    · exact d
    · contradiction

lemma outside (p : Ω) (out : ∀ i, p ∉ X i)
    (first : ∀ i, ∀ n : ℤ, n ≠ 0 → (a i ^ n) • p ∈ X i) :
    Function.Injective (FreeGroup.lift a) := by
  have land {i j : I} (w : NeWord H i j) : lift (powers a) w.prod • p ∈ X i := by
    induction w with
    | @singleton i n hn =>
      rw [NeWord.prod_singleton,lift_of]
      exact first i n.toAdd (fun e => hn (congrArg Multiplicative.ofAdd e))
    | @append i j l m u ne v _ iv =>
      rw [NeWord.append_prod,map_mul,mul_smul]
      exact pass a X step u ne iv
  apply by_blocks
  intro i j w e
  have h := land w
  rw [e,one_smul] at h
  exact out i h

omit step in
theorem certificate :
    (∀ (u v : G) (A B : Set Ω), Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ n : ℤ, n ≠ 0 → ∀ x ∈ B, (u^n) • x ∈ A) →
      (∀ n : ℤ, n ≠ 0 → ∀ x ∈ A, (v^n) • x ∈ B) →
      Free (fun t : Bool => if t then u else v)) ∧
    (∀ (a : I → G) (X : I → Set Ω), Nontrivial I → (∀ i, (X i).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∀ i j, i ≠ j → ∀ n : ℤ, n ≠ 0 → ∀ x ∈ X j, (a i ^ n) • x ∈ X i) → Free a) ∧
    (∀ (a : I → G) (X : I → Set Ω) (p : Ω), (∀ i, p ∉ X i) →
      (∀ i, ∀ n : ℤ, n ≠ 0 → (a i ^ n) • p ∈ X i) →
      (∀ i j, i ≠ j → ∀ n : ℤ, n ≠ 0 → ∀ x ∈ X j, (a i ^ n) • x ∈ X i) → Free a) :=
  ⟨fun u v A B d ha hb fu fv => conclusions _ (two u v A B d ha hb fu fv),
    fun a X _ ne d h => conclusions a (family a X h ne d),
    fun a X p out first h => conclusions a (outside a X h p out first)⟩

end Arche.Lessons.Astra.FreePingPong1.Elements
