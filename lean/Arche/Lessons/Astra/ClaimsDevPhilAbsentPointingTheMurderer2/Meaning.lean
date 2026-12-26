import Arche.Lessons.Descriptions

namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer2.Meaning
open Arche.Lessons.Descriptions
variable {M : Type*}

theorem tired (Ann Bob Carl : M) (ab : Ann ≠ Bob) (ac : Ann ≠ Carl) (bc : Bob ≠ Carl)
    (key : M → Prop) (hk : ∀ x, key x ↔ x = Ann) :
    let works := fun G : M → Prop => The key G ∧ ¬ G Bob
    (∀ G, works G ↔ G Ann ∧ ¬ G Bob) ∧
    works (fun x => x = Ann) ∧ works (fun x => x = Ann ∨ x = Carl) ∧
    ¬ works (fun x => x = Bob) ∧ ¬ works (fun x => x = Ann ∨ x = Bob) := by
  intro works
  have eq (G) : works G ↔ G Ann ∧ ¬ G Bob :=
    and_congr_left' (the_iff_of_only ((hk Ann).mpr rfl) (fun y => (hk y).mp) G)
  refine ⟨eq,?_,?_,?_,?_⟩ <;> simp only [eq] <;> simp [ab,ab.symm,ac,bc]

theorem always_together :
    (∀ (F : M → Prop) (a : M), (∀ G, The F G ↔ G a) ↔ F a ∧ ∀ x, F x → x = a) ∧
    ∃ (F : Bool → Prop) (a : Bool), (∀ G, The F G ↔ G a) ∧
      ¬ (∀ G : Bool → Prop, G a) ∧ ¬ (∀ y, F y) := by
  constructor
  · intro F a
    constructor
    · intro h
      obtain ⟨b,hb,u,rfl⟩ := (h (fun x => x = a)).mpr rfl
      exact ⟨hb,u⟩
    · exact fun ⟨ha,u⟩ => the_iff_of_only ha u
  · exact ⟨fun x => x = true, true, the_iff_of_only rfl (fun _ h => h),
      fun h => h (fun _ => False),fun h => Bool.false_ne_true (h false)⟩

theorem said_or_meant (Dan Eve : M) (thief tall : M → Prop)
    (innocent : ¬ thief Dan) (short : ¬ tall Dan)
    (only : ∀ x, thief x ↔ x = Eve) (height : tall Eve) :
    Dan ≠ Eve ∧ The thief tall ∧ ¬ tall Dan :=
  ⟨fun e => innocent ((only Dan).mpr e),
    ⟨Eve,(only Eve).mpr rfl,fun x => (only x).mp,height⟩,short⟩

theorem what_refutes (uses meanings : M → ℕ) :
    (¬ (∀ w, uses w = 2 → meanings w = 2) ↔ ∃ w, uses w = 2 ∧ meanings w ≠ 2) ∧
    let agrees := fun u m : ℕ => u = 2 → m = 2
    agrees 1 2 ∧ ¬ agrees 2 1 ∧ agrees 1 1 ∧ agrees 2 2 := by
  constructor
  · simp
  · decide

end Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer2.Meaning
