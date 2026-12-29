import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

theorem fin (a : Tour G P) : {Q | Tour G Q}.Finite := by
  apply P.permutations.finite_toSet.subset
  intro Q hQ
  change Tour G Q at hQ
  exact List.mem_permutations.mpr
    ((List.perm_ext_iff_of_nodup hQ.simple a.simple).mpr fun x => iff_of_true (hQ.all x) (a.all x))

theorem even_involution {T : Type} [Fintype T] (f : T → T)
    (inv : Involutive f) (move : ∀ x, f x ≠ x) : Even (Fintype.card T) := by
  have t : ∑ _x : T, (1:ZMod 2) = 0 := Finset.sum_involution (fun y _ => f y)
    (fun _ _ => by decide) (fun y _ _ => move y) (fun _ _ => Finset.mem_univ _)
    (fun y _ => inv y)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at t
  exact even_iff_two_dvd.mpr t

/-- Count the two ends of each door in the reachable component. Reversing
a door pairs the two directed incidences, so a second odd room is reachable. -/
theorem corridor [Finite V] (a : Root G u P) (ne : P ≠ Q)
    (odd : ∀ L, Root G u L → (Odd (choices G L).ncard ↔ L=P ∨ L=Q)) :
    ∃ L n, Local G P L Q n := by
  let S := {L | Root G u L ∧ Reach G L P}
  have sf : S.Finite := (fin a.1).subset (fun _ h => h.1.1)
  let : Fintype S := sf.fintype
  let i : S := ⟨P,a,[],0,.nil _⟩
  let := Fintype.ofFinite V
  let darts := Σ L : S, ↥(choices G L.val)
  have pick (d : darts) : ∃ T : S, Jump G d.1.val d.2.val T.val := by
    obtain ⟨B,hB⟩ := d.2.property
    have r := d.1.property.1
    have t := jump_tour r.1 hB
    exact ⟨⟨B,⟨t,(jump_head hB).trans r.2⟩, prepend t (jump_rev r.1 hB) d.1.property.2⟩,hB⟩
  choose t ht using pick
  let flip (d : darts) : darts :=
    ⟨t d, d.2.val, d.1.val, jump_rev d.1.property.1.1 (ht d)⟩
  have inv : Involutive flip := by
    intro d
    have eq : t (flip d) = d.1 := Subtype.ext (jump_uniq (t d).property.1.1.simple
      (ht (flip d)) (jump_rev d.1.property.1.1 (ht d)))
    apply Sigma.ext eq
    exact Subtype.heq_iff_coe_eq (by change ∀ x, x ∈ choices G (t (flip d)).val ↔ _; rw [eq]; intro; rfl) |>.mpr rfl
  have move (d) : flip d ≠ d := by
    intro h
    exact jump_ne d.1.property.1.1.simple (ht d)
      (congrArg (fun z : darts => z.1.val) h.symm)
  have par : Even (∑ z : S, (choices G z.val).ncard) := by
    have h := even_involution flip inv move
    unfold darts at h
    rw [Fintype.card_sigma] at h
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h
  have key := (Finset.even_sum_iff_even_card_odd _).mp par
  by_contra no
  have lone : Finset.univ.filter (fun z : S => Odd (choices G z.val).ncard) = {i} := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,odd _ z.property.1,Finset.mem_singleton]
    refine ⟨?_,fun e => .inl (congrArg Subtype.val e)⟩
    rintro (e|e)
    · exact Subtype.ext e
    · obtain ⟨L,n,w⟩ := z.property.2
      have h := back z.property.1.1 w
      rw [e] at h
      exact (no ⟨_,_,h⟩).elim
  rw [lone,Finset.card_singleton] at key
  exact Nat.not_even_one key
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor

