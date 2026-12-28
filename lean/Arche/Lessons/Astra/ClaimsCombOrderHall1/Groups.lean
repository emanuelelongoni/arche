import Mathlib
namespace Arche.Lessons.Astra.ClaimsCombOrderHall1.Groups
open Finset
variable {A B : Type*} [DecidableEq B]

def Plan (N : A → Finset B) := ∃ f : A → B, Function.Injective f ∧ ∀ x, f x ∈ N x
def Enough (N : A → Finset B) := ∀ S : Finset A, S.card ≤ (S.biUnion N).card

/-- Count readings from both ends, then apply Hall. -/
theorem fourAndThree [Fintype A] (N : A → Finset B) (four : ∀ a, (N a).card = 4)
    (three : ∀ b, (univ.filter (fun a => b ∈ N a)).card ≤ 3) :
    (∀ S : Finset A, 4*S.card ≤ 3*(S.biUnion N).card) ∧ Plan N := by
  have count (S : Finset A) : 4*S.card ≤ 3*(S.biUnion N).card := by
    rw [mul_comm,mul_comm 3]
    apply card_mul_le_card_mul (fun a b => b ∈ N a)
    · intro a ha
      have e : (S.biUnion N).bipartiteAbove (fun x y => y ∈ N x) a = N a := by
        ext b
        rw [mem_bipartiteAbove]
        exact ⟨And.right,fun hb => ⟨mem_biUnion.mpr ⟨a,ha,hb⟩,hb⟩⟩
      rw [e,four]
    intro b _
    apply le_trans _ (three b)
    apply card_le_card
    intro a ha
    rw [mem_bipartiteBelow] at ha
    exact mem_filter.mpr ⟨mem_univ _,ha.2⟩
  exact ⟨count,(all_card_le_biUnion_card_iff_existsInjective' N).mp
    (fun S => by have := count S; omega)⟩

theorem othersTight (N : A → Finset B) (f : A → B) (inj : Function.Injective f)
    (ok : ∀ a, f a ∈ N a) (S : Finset A) (tight : (S.biUnion N).card = S.card) :
    S.image f = S.biUnion N ∧ ∀ a ∉ S, f a ∉ S.biUnion N := by
  have eq : S.image f = S.biUnion N := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact mem_biUnion.mpr ⟨a,ha,ok a⟩
    rw [tight,card_image_of_injective _ inj]
  refine ⟨eq,fun a ha => ?_⟩
  rw [← eq]
  intro hx
  obtain ⟨x,hx,e⟩ := mem_image.mp hx
  exact ha (inj e ▸ hx)

def remaining (N : A → Finset B) (a : A) (b : B) (x : {i // i ≠ a}) := (N x.val).erase b

/-- The nonempty induction step permits any first person and guarantees a
suitable item. Removing it loses at most one possible item for each group.
The last inference is valid conditionally on Hall's condition surviving. -/
lemma step [Finite A] [Nonempty A] (N : A → Finset B) (h : Enough N) :
    (∃ a : A, (N a).Nonempty) ∧
    ∀ a, (N a).Nonempty ∧ ∀ b ∈ N a,
      (∀ S : Finset {i // i ≠ a},
        let T := S.biUnion fun i => N i.val
        S.biUnion (remaining N a b) = T.erase b ∧
        T.card ≤ (S.biUnion (remaining N a b)).card + 1) ∧
      (Enough (remaining N a b) → Plan (remaining N a b) ∧
        ∃ f : A → B, Function.Injective f ∧ (∀ i, f i ∈ N i) ∧ f a = b) := by
  classical
  have pick (a : A) : (N a).Nonempty := card_pos.mp (by simpa using h {a})
  refine ⟨⟨Classical.arbitrary A,pick _⟩,fun a => ⟨pick a,fun b hb => ⟨?_,?_⟩⟩⟩
  · intro S T
    have e : S.biUnion (remaining N a b) = T.erase b := by
      ext c
      simp [T,remaining,mem_biUnion]
      grind
    rw [e]
    by_cases hm : b ∈ T
    · exact ⟨rfl,by rw [card_erase_of_mem hm]; omega⟩
    exact ⟨rfl,by rw [erase_eq_of_notMem hm]; omega⟩
  intro valid
  have plan : Plan (remaining N a b) :=
    (all_card_le_biUnion_card_iff_existsInjective' _).mp valid
  refine ⟨plan,?_⟩
  obtain ⟨g,inj,ok⟩ := plan
  let f (i : A) := if hi : i = a then b else g ⟨i,hi⟩
  have ne (i) := (mem_erase.mp (ok i)).1
  refine ⟨f,?_,?_,by simp [f]⟩
  · intro i j e
    unfold f at e
    split_ifs at e with hi hj hj
    · exact hi.trans hj.symm
    · exact (ne _ e.symm).elim
    · exact (ne _ e).elim
    exact congrArg Subtype.val (inj e)
  intro i
  unfold f
  split
  · subst i; exact hb
  · exact (mem_erase.mp (ok _)).2

/-- True denotes Ada, false Bruno. False as a day denotes Monday. -/
def wishes (a : Bool) : Finset Bool := if a then {false,true} else {false}

/-- Line four fails after assigning Monday to Ada. -/
theorem greedy :
    (∀ {A B : Type} [Finite A] [Nonempty A] [DecidableEq B] (N : A → Finset B),
      Enough N → (∃ i, (N i).Nonempty) ∧ ∀ a, (N a).Nonempty ∧ ∀ b ∈ N a,
        (∀ S : Finset {i // i ≠ a}, let T := S.biUnion fun i => N i.val
          S.biUnion (remaining N a b) = T.erase b ∧
          T.card ≤ (S.biUnion (remaining N a b)).card + 1) ∧
        (Enough (remaining N a b) → Plan (remaining N a b) ∧
          ∃ f : A → B, Function.Injective f ∧ (∀ i, f i ∈ N i) ∧ f a = b)) ∧
    Enough wishes ∧ false ∈ wishes true ∧
    ¬ Enough (remaining wishes true false) ∧ ¬ Plan (remaining wishes true false) := by
  have h : Enough wishes := (all_card_le_biUnion_card_iff_existsInjective' _).mpr
    ⟨id,Function.injective_id,by decide⟩
  have fail : ¬ Enough (remaining wishes true false) := by
    intro keep
    have k := keep {⟨false,by decide⟩}
    simp [remaining,wishes] at k
  exact ⟨fun N good => step N good,h,by decide,fail,
    fun p => fail ((all_card_le_biUnion_card_iff_existsInjective' _).mpr p)⟩

end Arche.Lessons.Astra.ClaimsCombOrderHall1.Groups
