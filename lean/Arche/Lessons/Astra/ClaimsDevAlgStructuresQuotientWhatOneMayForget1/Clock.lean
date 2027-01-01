import Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Hours
import Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Max

namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Clock
open Hours

theorem certificate (r : Hour → Hour → Prop) (h : Equivalence r) :
    ((∀ a b c e, r a b → r c e → r (a + c) (b + e)) ↔
      ∃ d : ℕ, d ∣ 12 ∧ ∀ a b, r a b ↔ a.val % d = b.val % d) ∧
    (∀ d : ℕ, d ∣ 12 → (∀ a b, r a b ↔ a.val % d = b.val % d) →
      (Set.range fun a => {b | r a b}).ncard = d ∧
      ∀ a, {b | r a b}.ncard = 12 / d) ∧
    ((∀ a b c e, r a b → r c e → r (max a c) (max b e)) ↔
      ∀ a b c, a ≤ b → b ≤ c → r a c → r a b) := by
  refine ⟨addition r h, ?_, Max.maximum r h⟩
  intro d hd p
  have eq (a : Hour) : {b | r a b} = (heap d a : Set Hour) := by
    ext b
    simp [heap, p]
  obtain ⟨num,size⟩ := counts d hd
  constructor
  · have er : (Set.range fun a => {b | r a b}) =
        (fun s : Finset Hour => (s : Set Hour)) '' (↑(Finset.univ.image (heap d)) : Set (Finset Hour)) := by
      ext s
      simp [Set.mem_range, eq]
    rw [er, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, num]
  · intro a
    rw [eq, Set.ncard_coe_finset, size]

end Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Clock
