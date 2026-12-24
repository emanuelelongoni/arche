import Arche.Lessons.TypesOfModels.Ultrapower
import Mathlib.ModelTheory.Order
import Mathlib.Order.Filter.FilterProduct

/-! `x.logic.types.gaps.solution`: an ultrapower of `ℚ` has no countable gaps. -/

namespace Arche.Lessons.TypesOfModels.Gaps
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal Filter
universe w
variable (U : Ultrafilter ℕ)

/-- The ultrapower of `ℚ`, with the order that holds in almost all components. -/
abbrev Power := (U : Filter ℕ).Germ ℚ

noncomputable local instance : Language.order.Structure ℚ := orderStructure ℚ

local instance : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩

/-- The same set with the structure for which the theorem of Łoś is stated. -/
noncomputable local instance : Language.order.Structure (Power U) :=
  inferInstanceAs (Language.order.Structure ((U : Filter ℕ).Product fun _ => ℚ))

local instance : Language.order.OrderedStructure (Power U) := ⟨fun x => by
  choose r hr using fun i => Quotient.exists_rep (x i)
  obtain rfl : (fun i => Quotient.mk _ (r i)) = x := funext hr
  rfl⟩

/-- By the theorem of Łoś, `M` is a dense order without ends. -/
lemma dense : Power U ⊨ Language.order.dlo := ⟨fun σ hσ =>
  (Ultraproduct.sentence_realize (u := U) (M := fun _ => ℚ) σ).mpr
    (Eventually.of_forall fun _ => (inferInstance : ℚ ⊨ Language.order.dlo).realize_of_mem σ hσ)⟩

variable {U}

/-- x.logic.types.gaps.solution, step 1: there is something between countable sets. -/
theorem between (free : ∀ s : Set ℕ, s.Finite → s ∉ U) {A B : Set (Power U)} (hA : A.Countable)
    (hB : B.Countable) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : ∃ c, (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b := by
  classical
  have := dense U
  have : DenselyOrdered (Power U) := denselyOrdered_of_dlo Language.order _
  have : NoTopOrder (Power U) := noTopOrder_of_dlo Language.order _
  have : NoBotOrder (Power U) := noBotOrder_of_dlo Language.order _
  let C := A ∪ B
  -- the formulas `a < x` and `x < b`
  let low (c : C) : Language.order.Formula (C ⊕ Fin 1) :=
    Term.lt (.var (.inl (.inl c))) (.var (.inl (.inr 0)))
  let high (c : C) : Language.order.Formula (C ⊕ Fin 1) :=
    Term.lt (.var (.inl (.inr 0))) (.var (.inl (.inl c)))
  have low_iff (c : C) (x : Fin 1 → Power U) :
      (low c).Realize (Sum.elim (↑) x) ↔ c < x 0 := by
    simp [low, Formula.Realize]
  have high_iff (c : C) (x : Fin 1 → Power U) :
      (high c).Realize (Sum.elim (↑) x) ↔ x 0 < c := by
    simp [high, Formula.Realize]
  let p : Set (Language.order[[C]].Formula (Fin 1)) :=
    {φ | (∃ c : C, c.val ∈ A ∧ vars φ = low c) ∨ ∃ c : C, c.val ∈ B ∧ vars φ = high c}
  have type : IsType (theoryOver Language.order C) p := by
    refine Realising.over_iff.mpr fun s hs => ?_
    -- only finitely many elements of `A` and of `B` occur
    have occ (φ : s) : ∃ S : Finset (Power U), (∃ a ∈ S, ∃ h : a ∈ A, vars φ.val = low ⟨a,.inl h⟩) ∨
        ∃ b ∈ S, ∃ h : b ∈ B, vars φ.val = high ⟨b,.inr h⟩ := by
      rcases hs φ.property with ⟨c,hc,e⟩|⟨c,hc,e⟩
      · exact ⟨{c.val},.inl ⟨c,by simp,hc,e⟩⟩
      · exact ⟨{c.val},.inr ⟨c,by simp,hc,e⟩⟩
    choose S hS using occ
    let V := Finset.univ.biUnion S
    obtain ⟨c,h1,h2⟩ := Order.exists_between_finsets (V.filter (· ∈ A)) (V.filter (· ∈ B))
      fun a ha b hb => h a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2
    refine ⟨fun _ => c,fun φ hφ => (vars_set _ _).mpr ?_⟩
    have inV {z} (hz : z ∈ S ⟨φ,hφ⟩) : z ∈ V := Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩
    rcases hS ⟨φ,hφ⟩ with ⟨a,m,ha,e⟩|⟨b,m,hb,e⟩
    · dsimp only at e
      rw [e, low_iff]; exact h1 a (Finset.mem_filter.mpr ⟨inV m,ha⟩)
    · dsimp only at e
      rw [e, high_iff]; exact h2 b (Finset.mem_filter.mpr ⟨inV m,hb⟩)
  obtain ⟨x,hx⟩ := Ultrapower.realised (L := Language.order) (by simp [one_le_aleph0])
    (fun _ => ℚ) U free C (hA.union hB) p type
  refine ⟨x 0,fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨φ,e⟩ := vars_surjective (low ⟨a,.inl ha⟩)
    have := (vars_set φ x).mp (hx φ (.inl ⟨_,ha,e⟩))
    rw [e] at this
    exact (low_iff _ _).mp this
  · obtain ⟨φ,e⟩ := vars_surjective (high ⟨b,.inr hb⟩)
    have := (vars_set φ x).mp (hx φ (.inr ⟨_,hb,e⟩))
    rw [e] at this
    exact (high_iff _ _).mp this

/-- x.logic.types.gaps.solution, step 2. -/
theorem noSup (free : ∀ s : Set ℕ, s.Finite → s ∉ U) (a : ℕ → Power U) (ha : StrictMono a) :
    ¬ ∃ s, IsLUB (Set.range a) s := by
  rintro ⟨s,hs⟩
  have above (n) : a n < s := (ha n.lt_succ_self).trans_le (hs.1 ⟨_,rfl⟩)
  obtain ⟨c,h1,h2⟩ := between free (Set.countable_range a) (Set.countable_singleton s) (by
    rintro _ ⟨n,rfl⟩ _ rfl; exact above n)
  exact absurd (hs.2 (by rintro _ ⟨n,rfl⟩; exact (h1 _ ⟨n,rfl⟩).le)) (not_le.mpr (h2 s rfl))

/-- x.logic.types.gaps.solution, step 3: define the embedding by recursion. -/
theorem embeds (free : ∀ s : Set ℕ, s.Finite → s ∉ U) (X : Type w) [LinearOrder X]
    (size : #X ≤ aleph 1) : Nonempty (X ↪o Power U) := by
  classical
  -- the elements are numbered by the ordinals below an ordinal at most `ω₁`
  let W := (#X).ord.ToType
  obtain ⟨x⟩ : Nonempty (W ≃ X) := Cardinal.eq.mp (mk_ord_toType _)
  have pred (α : W) : (Set.Iio α).Countable := by
    have : #(Set.Iio α) < aleph 1 := ((Ordinal.card_typein (α := (#X).ord.ToType)
      (r := (· < ·)) α).trans_lt (lt_ord.mp (Ordinal.typein_lt_self α))).trans_le size
    exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp this)
  let Fits (α : W) (f : ∀ β : W, β < α → Power U) (c : Power U) : Prop :=
    (∀ β (h : β < α), x β < x α → f β h < c) ∧ ∀ β (h : β < α), x α < x β → c < f β h
  let e : W → Power U := WellFounded.fix (wellFounded_lt (α := W)) fun α f =>
    if h : ∃ c, Fits α f c then h.choose else 0
  have rule (α : W) (h : ∃ c, Fits α (fun β _ => e β) c) : Fits α (fun β _ => e β) (e α) := by
    have : e α = h.choose := by
      rw [show e α = _ from WellFounded.fix_eq _ _ α]
      exact dite_eq_left h
    rw [this]; exact h.choose_spec
  have ok (α : W) : Fits α (fun β _ => e β) (e α) := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      apply rule
      obtain ⟨c,h1,h2⟩ := between free (A := e '' {β | β < α ∧ x β < x α})
        (B := e '' {β | β < α ∧ x α < x β}) (((pred α).mono (Set.sep_subset _ _)).image e)
        (((pred α).mono (Set.sep_subset _ _)).image e) (by
          rintro _ ⟨β,⟨hβ,lβ⟩,rfl⟩ _ ⟨γ,⟨hγ,lγ⟩,rfl⟩
          have l := lβ.trans lγ
          rcases lt_trichotomy β γ with o|rfl|o
          · exact (ih γ hγ).1 β o l
          · exact (lt_irrefl _ l).elim
          · exact (ih β hβ).2 γ o l)
      exact ⟨c,fun β h l => h1 _ ⟨β,⟨h,l⟩,rfl⟩,fun β h l => h2 _ ⟨β,⟨h,l⟩,rfl⟩⟩
  have mono : StrictMono (e ∘ x.symm) := by
    intro a b l
    have l' : x (x.symm a) < x (x.symm b) := by simpa using l
    rcases lt_trichotomy (x.symm a) (x.symm b) with o|o|o
    · exact (ok _).1 _ o l'
    · rw [o] at l'; exact (lt_irrefl _ l').elim
    · exact (ok _).2 _ o l'
  exact ⟨OrderEmbedding.ofStrictMono _ mono⟩

/-- x.logic.types.gaps.solution: the answer and both claims of the problem. -/
theorem solution (free : ∀ s : Set ℕ, s.Finite → s ∉ U) :
    (∀ A B : Set (Power U), A.Countable → B.Countable → (∀ a ∈ A, ∀ b ∈ B, a < b) →
      ∃ c, (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b) ∧
    (∀ a : ℕ → Power U, StrictMono a → ¬ ∃ s, IsLUB (Set.range a) s) ∧
    ∀ (X : Type w) [LinearOrder X], #X ≤ aleph 1 → Nonempty (X ↪o Power U) :=
  ⟨fun _ _ a b h => between free a b h,noSup free,fun X _ h => embeds free X h⟩

end Arche.Lessons.TypesOfModels.Gaps
