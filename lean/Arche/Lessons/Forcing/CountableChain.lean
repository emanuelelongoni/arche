import Arche.Lessons.Forcing.FiniteFunctions
import Arche.Lessons.InfiniteSets.DeltaSystem

/-! Finite partial functions with countably many values satisfy the countable chain condition. -/

namespace Arche.Lessons.Forcing.CountableChain

open Set FiniteFunctions

universe u v
variable {I : Type u} {J : Type v}

/-- A finite set has only countably many functions into a countable set. -/
lemma countable_functions [Countable J] {s : Set I} (hs : s.Finite) : Countable (s → Option J) :=
  have := hs.to_subtype
  inferInstance

/-- For a finite `s` only countably many conditions have the domain `s`. -/
lemma countable_dom [Countable J] {s : Set I} (hs : s.Finite) :
    {p : Fn I J | p.dom = s}.Countable := by
  have := countable_functions (J := J) hs
  apply MapsTo.countable_of_injOn (t := univ) (f := fun p : Fn I J => fun i : s => p.val i)
    (fun _ _ => trivial) _ countable_univ
  intro p hp q hq e
  apply Fn.ext
  funext i
  by_cases h : i ∈ s
  · exact congrFun e ⟨i, h⟩
  · have hp' : i ∉ p.dom := by rw [show p.dom = s from hp]; exact h
    have hq' : i ∉ q.dom := by rw [show q.dom = s from hq]; exact h
    have none_of {r : Fn I J} (hr : i ∉ r.dom) : r.val i = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun j hj => hr ⟨j, hj⟩
    rw [none_of hp', none_of hq']

/-- Step 1. Uncountably many members of `A` whose domains meet exactly in a finite set `R`. -/
lemma domains [Countable J] {A : Set (Fn I J)} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Set I, R.Finite ∧
      ∀ p ∈ B, ∀ q ∈ B, p ≠ q → p.dom ∩ q.dom = R := by
  have many : ¬ (Fn.dom '' A).Countable := by
    intro c
    apply hA
    have all : (⋃ s ∈ Fn.dom '' A, {p : Fn I J | p.dom = s}).Countable := by
      apply c.biUnion
      rintro _ ⟨p, -, rfl⟩
      exact countable_dom p.finite
    exact all.mono fun p hp => mem_iUnion₂.mpr ⟨p.dom, mem_image_of_mem _ hp, rfl⟩
  obtain ⟨F, hF, large, R, hR, pw⟩ := InfiniteSets.DeltaSystem.deltaSystem _ many (by
    rintro _ ⟨p, -, rfl⟩
    exact p.finite)
  have ex : ∀ s ∈ F, ∃ p, p ∈ A ∧ p.dom = s := fun s hs => hF hs
  choose! c hc using ex
  refine ⟨c '' F, ?_, ?_, R, hR, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hc s hs).1
  · intro h
    apply large
    apply (h.image Fn.dom).mono
    intro s hs
    exact ⟨c s, mem_image_of_mem _ hs, (hc s hs).2⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ ne
    rw [(hc s hs).2, (hc t ht).2]
    exact pw hs ht fun e => ne (congrArg c e)

/-- Step 2. Uncountably many of them have the same restriction to `R`; those are compatible. -/
lemma values [Countable J] {B : Set (Fn I J)} (hB : ¬ B.Countable) {R : Set I} (hR : R.Finite)
    (pw : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → p.dom ∩ q.dom = R) :
    ∃ C ⊆ B, ¬ C.Countable ∧ ∀ p ∈ C, ∀ q ∈ C, Compatible p q := by
  have := countable_functions (J := J) hR
  have ex : ∃ g : R → Option J, ¬ {p ∈ B | (fun i : R => p.val i) = g}.Countable := by
    by_contra! h
    apply hB
    apply (countable_iUnion h).mono
    intro p hp
    exact mem_iUnion.mpr ⟨_, hp, rfl⟩
  obtain ⟨g, hg⟩ := ex
  refine ⟨_, sep_subset _ _, hg, ?_⟩
  rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
  by_cases ne : p = q
  · exact ⟨p, le_rfl, ne.le⟩
  apply Fn.compatible_of_agree
  intro i j k hj hk
  have hi : i ∈ R := by
    rw [← pw p hp q hq ne]
    exact ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  have e : p.val i = q.val i := congrFun (ep.trans eq.symm) ⟨i, hi⟩
  exact Option.some.inj (hj.symm.trans (e.trans hk))

/-- Every uncountable set of conditions has an uncountable pairwise compatible subset. -/
lemma linked [Countable J] (A : Set (Fn I J)) (hA : ¬ A.Countable) :
    ∃ C ⊆ A, ¬ C.Countable ∧ ∀ p ∈ C, ∀ q ∈ C, Compatible p q := by
  obtain ⟨B, hBA, hB, R, hR, pw⟩ := domains hA
  obtain ⟨C, hCB, hC, h⟩ := values hB hR pw
  exact ⟨C, hCB.trans hBA, hC, h⟩

/-- In particular an antichain is countable. -/
lemma chainCondition [Countable J] : CCC (Fn I J) := by
  intro A hA
  by_contra h
  obtain ⟨C, hCA, hC, comp⟩ := linked A h
  apply hC
  apply Subsingleton.countable
  intro p hp q hq
  by_contra ne
  exact hA p (hCA hp) q (hCA hq) ne (comp p hp q hq)

/-- The conditions defined only at the point `i`. -/
def atPoint (I : Type u) (J : Type v) (i : I) : Set (Fn I J) := {p | p.dom = {i}}

/-- Two different values at one point contradict each other. -/
lemma atPoint_incompatible (i : I) : Incompatible (atPoint I J i) := by
  intro p hp q hq ne comp
  apply ne
  obtain ⟨j, hj⟩ : i ∈ p.dom := by rw [show p.dom = {i} from hp]; rfl
  obtain ⟨k, hk⟩ : i ∈ q.dom := by rw [show q.dom = {i} from hq]; rfl
  have e := Fn.agree comp hj hk
  apply le_antisymm
  · intro l m hm
    have : l ∈ ({i} : Set I) := hq ▸ (⟨m, hm⟩ : l ∈ q.dom)
    obtain rfl : l = i := this
    rw [hj, e, ← hk, hm]
  · intro l m hm
    have : l ∈ ({i} : Set I) := hp ▸ (⟨m, hm⟩ : l ∈ p.dom)
    obtain rfl : l = i := this
    rw [hk, ← e, ← hj, hm]

lemma atPoint_uncountable [Uncountable J] (i : I) : ¬ (atPoint I J i).Countable := by
  intro c
  have inj : Function.Injective fun j : J => (Fn.empty : Fn I J).extend i j := by
    intro j k h
    have h : (Fn.empty : Fn I J).extend i j = (Fn.empty : Fn I J).extend i k := h
    exact Option.some.inj ((Fn.extend_self _ i j).symm.trans (h ▸ Fn.extend_self _ i k))
  have maps : ∀ j : J, (Fn.empty : Fn I J).extend i j ∈ atPoint I J i := by
    intro j
    ext l
    constructor
    · rintro ⟨m, hm⟩
      by_contra ne
      rw [Fn.extend_of_ne _ _ ne] at hm
      simp [Fn.empty] at hm
    · rintro rfl
      exact ⟨j, Fn.extend_self ..⟩
  have := (c.preimage inj).mono fun j (_ : j ∈ univ) => maps j
  exact not_countable (countable_univ_iff.mp this)

/-- logic.forcing.ccc.proof. The uncountable compatible subsets, the countable chain condition, and
the uncountable antichain when `J` is uncountable. -/
theorem ccc (I : Type u) (J : Type v) :
    (Countable J → (∀ A : Set (Fn I J), ¬ A.Countable →
        ∃ C ⊆ A, ¬ C.Countable ∧ ∀ p ∈ C, ∀ q ∈ C, Compatible p q) ∧ CCC (Fn I J)) ∧
    (Uncountable J → ∀ i : I, ¬ (atPoint I J i).Countable ∧ Incompatible (atPoint I J i) ∧
      ¬ CCC (Fn I J) ∧ ¬ ∀ A : Set (Fn I J), ¬ A.Countable →
        ∃ C ⊆ A, ¬ C.Countable ∧ ∀ p ∈ C, ∀ q ∈ C, Compatible p q) := by
  refine ⟨fun _ => ⟨linked, chainCondition⟩, fun _ i => ?_⟩
  have unc := atPoint_uncountable (J := J) i
  have inc := atPoint_incompatible (J := J) i
  refine ⟨unc, inc, fun h => unc (h _ inc), fun h => ?_⟩
  obtain ⟨C, hC, hu, comp⟩ := h _ unc
  exact hu (Subsingleton.countable fun p hp q hq => by
    by_contra ne
    exact inc p (hC hp) q (hC hq) ne (comp p hp q hq))

end Arche.Lessons.Forcing.CountableChain
