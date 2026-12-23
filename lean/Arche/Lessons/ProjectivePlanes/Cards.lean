import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Cards
open Configuration Configuration.ProjectivePlane
open scoped LinearAlgebra.Projectivization
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Plane := ℙ (ZMod 7) (Fin 3 → ZMod 7)
variable {C P : Type*}
def Game (I : C → P → Prop) : Prop :=
  (∀ c, Finite {p // I c p} ∧ Nat.card {p // I c p} = 8) ∧
  (∀ c d, c ≠ d → ∃! p, I c p ∧ I d p) ∧ ∀ p, ∃ c, ¬ I c p

lemma construction : Nat.card Plane = 57 ∧ Game (fun c p : Plane => p ∈ c) := by
  classical
  let := Fintype.ofFinite Plane
  have size : Nat.card Plane = 57 := by
    rw [Projectivization.card_of_finrank (ZMod 7) _ (n := 3) (by simp)]
    norm_num [Finset.sum_range_succ, Nat.card_eq_fintype_card, ZMod.card]
  have count := card_points Plane Plane
  rw [← Nat.card_eq_fintype_card, size] at count
  have ord : order Plane Plane = 7 := by
    generalize order Plane Plane = n at *
    nlinarith [Nat.zero_le n]
  refine ⟨size,fun c => ⟨inferInstance, (pointCount_eq Plane c).trans (by rw [ord])⟩,
    fun c d h => HasPoints.existsUnique_point Plane Plane c d h, fun p => ?_⟩
  by_contra! h
  have e : {c : Plane // p ∈ c} ≃ Plane := Equiv.subtypeUnivEquiv h
  have t : Nat.card {c : Plane // p ∈ c} = 8 := (lineCount_eq Plane p).trans (by rw [ord])
  rw [Nat.card_congr e,size] at t
  contradiction

lemma bound (I : C → P → Prop) (g : Game I) : Finite C ∧ Nat.card C ≤ 57 := by
  classical
  obtain ⟨eight,meet,missing⟩ := g
  have degree (p : P) : Finite {c // I c p} ∧ Nat.card {c // I c p} ≤ 8 := by
    obtain ⟨d,hd⟩ := missing p
    have common (c : {c // I c p}) := meet c d (by rintro e; exact hd (e ▸ c.property))
    let f : {c // I c p} → {q // I d q} :=
      fun c => ⟨(common c).exists.choose,(common c).exists.choose_spec.2⟩
    have inj : Function.Injective f := by
      intro c b e
      by_contra ne
      have h := meet c b (fun eq => ne (Subtype.ext eq))
      have hc : I c (f c) := (common c).exists.choose_spec.1
      have hb : I b (f b) := (common b).exists.choose_spec.1
      rw [← e] at hb
      exact hd ((h.unique ⟨hc,hb⟩ ⟨c.property,b.property⟩) ▸ (f c).property)
    let := (eight d).1
    exact ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans_eq (eight d).2⟩
  cases isEmpty_or_nonempty C with
  | inl h => exact ⟨inferInstance,by simp⟩
  | inr h =>
    let d := h.some
    let S := {p // I d p}
    let T (p : S) := {c : {c // I c p.val} // c.val ≠ d}
    let : Finite S := (eight d).1
    let (p : P) : Finite {c // I c p} := (degree p).1
    let := Fintype.ofFinite S
    let (p : S) := Fintype.ofFinite (T p)
    have seven (p : S) : Fintype.card (T p) ≤ 7 := by
      let := Fintype.ofFinite {c // I c p.val}
      have k := (degree p.val).2
      rw [Nat.card_eq_fintype_card] at k
      let a : {c // I c p.val} := ⟨d,p.property⟩
      rw [← Nat.card_eq_fintype_card]
      have e : T p = {c : {c // I c p.val} // c ≠ a} := by simp [T,a,Subtype.ext_iff]
      rw [e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      omega
    let f : Option (Σ p : S, T p) → C
      | none => d
      | some x => x.2.val.val
    have onto : Function.Surjective f := by
      intro c
      by_cases e : c = d
      · exact ⟨none,e.symm⟩
      obtain ⟨p,⟨hc,hd⟩,_⟩ := meet c d e
      exact ⟨some ⟨⟨p,hd⟩,⟨⟨c,hc⟩,e⟩⟩,rfl⟩
    refine ⟨Finite.of_surjective f onto,(Nat.card_le_card_of_surjective f onto).trans ?_⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
    have k : Fintype.card S = 8 := by rw [← Nat.card_eq_fintype_card]; exact (eight d).2
    have b := Finset.sum_le_sum (s := Finset.univ) (fun p _ => seven p)
    simp [k] at b
    omega

/-- x.geo.projective.cards.solution, including a bound for initially arbitrary decks. -/
theorem certificate : (Nat.card Plane = 57 ∧ Game (fun c p : Plane => p ∈ c)) ∧
    (∀ I : C → P → Prop, Game I → Finite C ∧ Nat.card C ≤ 57) :=
  ⟨construction,bound⟩
end Arche.Lessons.ProjectivePlanes.Cards
