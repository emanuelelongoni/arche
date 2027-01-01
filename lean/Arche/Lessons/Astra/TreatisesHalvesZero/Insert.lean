import Arche.Lessons.Astra.TreatisesHalvesZero.Steps

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Insert

open Shared Steps Finset
variable {α : Type*} [DecidableEq α]

theorem splitFace (M : Surface α) (a b c z : α) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (abc : {a,b,c} ∈ M.F) (fresh : z ∉ M.V) :
    moves M {{a,b,c}} {{a,b,z},{a,c,z},{b,c,z}} 1 := by
  let A : Mesh α := {{a,b,c}}
  let B : Mesh α := {{a,b,z},{a,c,z},{b,c,z}}
  have notin (t : Finset α) (ht : t ∈ M.F) : z ∉ t := fun h => fresh (M.vertex ht h)
  have az : a ≠ z := by have := notin _ abc; grind
  have bz : b ≠ z := by have := notin _ abc; grind
  have cz : c ≠ z := by have := notin _ abc; grind
  have d₁ : ({a,b,z} : Finset α) ≠ {a,c,z} := fun e => by
    have := congrArg (fun t => b ∈ t) e
    simp [ab.symm,bc,bz] at this
  have d₂ : ({a,b,z} : Finset α) ≠ {b,c,z} := fun e => by
    have := congrArg (fun t => a ∈ t) e
    simp [ab,ac,az] at this
  have d₃ : ({a,c,z} : Finset α) ≠ {b,c,z} := fun e => by
    have := congrArg (fun t => a ∈ t) e
    simp [ab,ac,az] at this
  have center (t) (ht : t ∈ B) : z ∈ t := by
    simp [B] at ht
    grind
  have carry (r : Option α) (x : α) (hx : nodes r A x) : nodes r B x := by
    cases r <;> simp [nodes,hit,A,B] at hx ⊢ <;> grind
  apply surgery M A B 1
  · exact singleton_subset_iff.mpr abc
  · exact ⟨{a,b,z}, by simp [B]⟩
  · intro t ht
    simp [B] at ht
    rcases ht with rfl|rfl|rfl <;> simp [ab,ac,bc,az,bz,cz]
  · exact disjoint_left.mpr fun t ht hb => notin _ (mem_sdiff.mp ht).1 (center _ hb)
  · simp [A,B,d₁,d₂,d₃]
  · have eq : ((M.F \ A) ∪ B).biUnion id = insert z M.V := by
      ext x
      simp only [mem_biUnion,id_eq,mem_union,mem_sdiff,mem_insert,Surface.memV]
      constructor
      · rintro ⟨t,⟨ht,_⟩|ht,xt⟩
        · exact .inr ⟨t,ht,xt⟩
        · by_cases e : x = z
          · exact .inl e
          refine .inr ⟨_,abc,?_⟩
          simp [B] at ht
          grind
      · rintro (rfl|⟨t,ht,xt⟩)
        · exact ⟨{a,b,x},.inr (by simp [B]),by simp⟩
        by_cases ta : t ∈ A
        · obtain ⟨s,hs,xs⟩ := carry none x ⟨t,ta,xt,trivial⟩
          exact ⟨s,.inr hs,xs.1⟩
        · exact ⟨t,.inl ⟨ht,ta⟩,xt⟩
    rw [eq,card_insert_of_notMem fresh]
  · intro e he
    have nz : z ∈ e → deg M.F e = 0 := by
      intro hz
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht sub => notin _ ht (sub hz))
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp he
    suffices deg A {x,y} = deg B {x,y} ∨ (deg B {x,y} = 2 ∧ z ∈ ({x,y} : Finset α)) by
      exact this.imp_right fun h => Or.inr ⟨h.1,nz h.2⟩
    simp [A,B,deg,card_filter,-sum_boole,d₁,d₂,d₃,insert_subset_iff]
    grind
  · rintro r p hp x ⟨t,ht,xt⟩ y ⟨s,hs,ys⟩
    suffices ∃ w, hit r t w ∧ hit r s w by
      obtain ⟨w,wt,ws⟩ := this
      exact (hp t ht x xt w wt).trans (hp s hs w ws y ys)
    by_cases hz : r = some z
    · subst r
      simp [B] at ht hs
      rcases ht with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl <;>
        first | (refine ⟨a,?_⟩; simp [hit,az]; done) | (refine ⟨b,?_⟩; simp [hit,bz]; done) | (refine ⟨c,?_⟩; simp [hit,cz])
    · refine ⟨z,⟨center _ ht,?_⟩,⟨center _ hs,?_⟩⟩ <;>
        cases r <;> simp [hit] at xt ys hz ⊢ <;> grind
  · exact fun r x hx _ => carry r x hx
  · rintro r x hx y ⟨s,hs,ys⟩
    suffices ∃ w, nodes r A w by
      obtain ⟨w,hw⟩ := this
      exact ⟨w,hw,carry _ _ hw⟩
    cases r with
    | none => exact ⟨a,by simp [nodes,A,hit]⟩
    | some v =>
      have vz : v ≠ z := fun e => notin _ (mem_sdiff.mp hs).1 (e ▸ ys.2.1)
      simp [nodes,B,hit] at hx
      by_cases va : v = a
      · exact ⟨b,by simp [nodes,A,hit,va,ab.symm]⟩
      · exact ⟨a,by simp [nodes,A,hit]; grind⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Insert
