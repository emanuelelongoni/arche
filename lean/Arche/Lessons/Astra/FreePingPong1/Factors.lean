import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

namespace Arche.Lessons.Astra.FreePingPong1.Factors

open Monoid Monoid.CoprodI
open scoped Pointwise

variable {G Ω I : Type*} [Group G] [MulAction G Ω]

section General
variable {H : I → Type*} [∀ i, Group (H i)] (f : ∀ i, H i →* G)

/-- Test the kernel on nonempty reduced sequences. -/
private theorem criterion (h : ∀ {i j}, ∀ w : NeWord H i j, lift f w.prod ≠ 1) :
    Function.Injective (lift f) := by
  classical
  apply (injective_iff_map_eq_one (lift f)).mpr
  rw [Word.equiv.forall_congr_left]
  intro w he
  by_cases hw : w = Word.empty
  · subst w
    exact Word.prod_empty
  obtain ⟨i,j,v,rfl⟩ := NeWord.of_word w hw
  exact False.elim (h v he)

/-- With an outside point, the last letter puts it in its own set. Each
preceding subword then transports it to the set of its first letter. -/
theorem outside (X : I → Set Ω)
    (ping : Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • X j ⊆ X i)
    (p : Ω) (out : ∀ i, p ∉ X i) (enter : ∀ i, ∀ h : H i, h ≠ 1 → f i h • p ∈ X i)
    {i j} (w : NeWord H i j) : lift f w.prod ≠ 1 := by
  have inside : lift f w.prod • p ∈ X i := by
    induction w with
    | singleton x hx => simpa using enter _ x hx
    | append a diff b _ hb =>
      rw [NeWord.append_prod,map_mul,mul_smul]
      exact lift_word_ping_pong f X ping a diff ⟨_,hb,rfl⟩
  intro eq
  rw [eq,one_smul] at inside
  exact out i inside

end General

section Two
variable {H : Bool → Type*} [∀ i, Group (H i)] (f : ∀ i, H i →* G)
    (big : ∃ i, 3 ≤ Cardinal.mk (H i)) (X : Bool → Set Ω)
    (ne : ∀ i, (X i).Nonempty) (dis : Pairwise fun i j => Disjoint (X i) (X j))
    (ping : Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • X j ⊆ X i)
include big ne dis ping

/-- For unlike ends, mulHead combines the first two syllables in the
conjugate. Inverting first does the same at the other end. -/
theorem two_word {i j} (w : NeWord H i j) : lift f w.prod ≠ 1 := by
  obtain ⟨k,hk⟩ := big
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i j
    exact lift_word_prod_nontrivial_of_head_eq_last f X ne dis ping w
  · subst i
    exact lift_word_prod_nontrivial_of_head_card f X ne dis ping w hk (Ne.symm hj)
  · subst j
    have h := lift_word_prod_nontrivial_of_head_card f X ne dis ping w.inv hk (Ne.symm hi)
    intro he
    exact h (by simp [he])
  · obtain ⟨a,ha,_⟩ := Cardinal.exists_ne_ne_of_three_le hk 1 1
    let c := NeWord.append (NeWord.singleton a ha) (Ne.symm hi)
      (NeWord.append w hj (NeWord.singleton a⁻¹ (inv_ne_one.mpr ha)))
    have h := lift_word_prod_nontrivial_of_head_eq_last f X ne dis ping c
    intro he
    exact h (by simp [c,he])

theorem two : Function.Injective (lift f) :=
  criterion f (two_word f big X ne dis ping)

end Two


abbrev family (H : I → Subgroup G) (i : I) := ↥(H i)
abbrev inc (H : I → Subgroup G) : ∀ i, family H i →* G := fun i => (H i).subtype

def Result (H : I → Subgroup G) : Prop :=
  Function.Injective (lift (inc H)) ∧
  (∀ {i j}, ∀ w : NeWord (family H) i j, lift (inc H) w.prod ≠ 1) ∧
  (∃ e : CoprodI (family H) ≃* Subgroup.closure (⋃ i, (H i : Set G)),
    ∀ i (x : H i), (e (of (i := i) x) : G) = x) ∧
  Pairwise (fun i j => Disjoint (H i) (H j))

private theorem conclude (H : I → Subgroup G)
    (test : ∀ {i j}, ∀ w : NeWord (family H) i j, lift (inc H) w.prod ≠ 1) : Result H := by
  have inj := criterion (inc H) test
  refine ⟨inj,test,?_,?_⟩
  · have eq : (lift (inc H)).range = Subgroup.closure (⋃ i, (H i : Set G)) := by
      rw [range_eq_iSup,← Subgroup.iSup_eq_closure]
      simp only [inc,Subgroup.range_subtype]
    refine ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq),?_⟩
    exact fun i x => lift_of (inc H) (i := i) x
  · intro i j ij
    apply Subgroup.disjoint_def.mpr
    intro x hx hy
    by_contra x1
    let a : family H i := ⟨x,hx⟩
    let b : family H j := ⟨x,hy⟩
    have ha : a ≠ 1 := fun e => x1 (congrArg Subtype.val e)
    have hb : b ≠ 1 := fun e => x1 (congrArg Subtype.val e)
    apply test (NeWord.append (NeWord.singleton a ha) ij (NeWord.singleton b⁻¹ (inv_ne_one.mpr hb)))
    rw [NeWord.append_prod,NeWord.prod_singleton,NeWord.prod_singleton,map_mul,lift_of,lift_of]
    exact mul_inv_cancel x

theorem pair (H : Bool → Subgroup G) (big : ∃ i, 3 ≤ Cardinal.mk (H i))
    (X : Bool → Set Ω) (ne : ∀ i, (X i).Nonempty)
    (dis : Pairwise fun i j => Disjoint (X i) (X j))
    (ping : Pairwise fun i j => ∀ h : H i, h ≠ 1 → (h : G) • X j ⊆ X i) : Result H :=
  conclude H (two_word (inc H) big X ne dis ping)

theorem pointed (H : I → Subgroup G) (X : I → Set Ω)
    (ping : Pairwise fun i j => ∀ h : H i, h ≠ 1 → (h : G) • X j ⊆ X i)
    (p : Ω) (out : ∀ i, p ∉ X i) (enter : ∀ i, ∀ h : H i, h ≠ 1 → (h : G) • p ∈ X i) :
    Result H :=
  conclude H (outside (inc H) X ping p out enter)

theorem many (H : I → Subgroup G) (big : 3 ≤ Cardinal.mk I)
    (X : I → Set Ω) (ne : ∀ i, (X i).Nonempty)
    (dis : Pairwise fun i j => Disjoint (X i) (X j))
    (ping : Pairwise fun i j => ∀ h : H i, h ≠ 1 → (h : G) • X j ⊆ X i) : Result H := by
  apply conclude
  intro i j w
  obtain ⟨k,ki,kj⟩ := Cardinal.exists_ne_ne_of_three_le big i j
  exact lift_word_prod_nontrivial_of_other_i (inc H) X ne dis ping w ki kj


/-- The order-two obstruction on a two-point set. Both factors are the
whole permutation group, and the two copies of the swap cancel. -/
theorem warning :
    ∃ (H : Bool → Subgroup (Equiv.Perm Bool)) (X : Bool → Set Bool),
      (∀ i, Nat.card (H i) = 2) ∧ (∀ i, (X i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (X i) (X j)) ∧
      (Pairwise fun i j => ∀ h : H i, h ≠ 1 → (h.val : Equiv.Perm Bool) • X j ⊆ X i) ∧
      ¬Function.Injective (lift (inc H)) := by
  classical
  let H : Bool → Subgroup (Equiv.Perm Bool) := fun _ => ⊤
  refine ⟨H,fun i => {i},fun _ => ?_,fun i => ⟨i,rfl⟩,fun i j h => by simpa,?_,?_⟩
  · change Nat.card (⊤ : Subgroup (Equiv.Perm Bool)) = 2
    rw [Subgroup.card_top,Nat.card_perm,Nat.card_eq_fintype_card]; rfl
  · intro i j ij h hn
    rintro _ ⟨x,hx,rfl⟩
    change x = j at hx
    subst x
    change h.val j = i
    have either (b : Bool) : b = i ∨ b = j := by cases i <;> cases j <;> cases b <;> simp_all
    by_contra diff
    have same := (either (h.val j)).resolve_left diff
    have fixed := (either (h.val i)).resolve_right
      (fun e => ij (h.val.injective (e.trans same.symm)))
    apply hn
    apply Subtype.ext
    ext b
    rcases either b with rfl|rfl
    · exact fixed
    · exact same
  · let a : family H false := ⟨Equiv.swap false true,Subgroup.mem_top _⟩
    let b : family H true := ⟨Equiv.swap false true,Subgroup.mem_top _⟩
    have ha : a ≠ 1 := fun e => Bool.false_ne_true (by
      simpa [a] using (congrArg (fun z : family H false => z.val false) e).symm)
    have hb : b ≠ 1 := fun e => Bool.false_ne_true (by
      simpa [b] using (congrArg (fun z : family H true => z.val false) e).symm)
    let w : NeWord (family H) false true :=
      NeWord.append (.singleton a ha) (by decide) (.singleton b hb)
    intro inj
    have eq : w.prod = 1 := by
      apply inj
      simp only [w,NeWord.append_prod,NeWord.prod_singleton,map_mul,lift_of,map_one]
      exact Equiv.swap_mul_self _ _
    have nil : w.toWord = Word.empty := Word.equiv.symm.injective eq
    exact w.toList_ne_nil (congrArg Word.toList nil)

theorem certificate :
    (type_of% (@pair)) ∧ (type_of% (@pointed)) ∧ (type_of% (@many)) ∧ (type_of% warning) :=
  ⟨@pair,@pointed,@many,warning⟩

end Arche.Lessons.Astra.FreePingPong1.Factors
