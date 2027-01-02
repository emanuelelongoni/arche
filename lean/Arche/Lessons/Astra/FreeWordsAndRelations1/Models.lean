import Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
import Arche.Lessons.Astra.FreeWordsAndRelations1.Direct
import Arche.Lessons.Astra.FreeWordsAndRelations1.Semi
import Arche.Lessons.Astra.FreeWordsAndRelations1.Maps

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Models
open Shared

universe u v
variable (m n : ℕ) [NeZero m] [NeZero n] (t : ℤ)

def ExistsModel : Prop := ∃ (G : Type) (_ : Group G) (a b : G), Model m n t a b

omit [NeZero m] [NeZero n] in
lemma residue (h : t ^ n ≡ 1 [ZMOD (m : ℤ)]) : (t : ZMod m) ^ n = 1 := by
  simpa using (ZMod.intCast_eq_intCast_iff _ _ m).mpr h

theorem direct (h : t ^ n ≡ 1 [ZMOD (m : ℤ)]) : ExistsModel m n t := by
  obtain ⟨G,inst,a,b,ha,hb,hab,bij⟩ := Direct.construction m n t (residue m n t h)
  exact ⟨G,inst,a,b,model ((iff_forms (Rel.mk ha hb hab)).mpr bij)⟩

theorem semi (h : t ^ n ≡ 1 [ZMOD (m : ℤ)]) : ExistsModel m n t := by
  obtain ⟨G,inst,a,b,ha,hb,hab,bij⟩ := Semi.construction m n t (residue m n t h)
  exact ⟨G,inst,a,b,model ((iff_forms (Rel.mk ha hb hab)).mpr bij)⟩

theorem maps :
    (∀ (G : Type u) [Group G] (a b : G), Fits m n t a b →
      t ^ n ≡ 1 [ZMOD (m : ℤ)] ∧ Model m n t a b ∧
      (∀ (H : Type v) [Group H] (c d : H), Rel m n t c d →
        ∃! f : G →* H, f a = c ∧ f b = d) ∧
      (∀ (H : Type v) [Group H] (c d : H), Fits m n t c d →
        ∃ e : G ≃* H, e a = c ∧ e b = d)) ∧
    (t ^ n ≡ 1 [ZMOD (m : ℤ)] → ExistsModel m n t ∧
      ∀ j l : ℕ, j ≡ l [MOD n] → t ^ j ≡ t ^ l [ZMOD (m : ℤ)]) := by
  refine ⟨fun _ _ _ _ h => ⟨necessary h,model h,fun _ _ _ _ => universal h,
    fun _ _ _ _ => Shared.unique h⟩,?_⟩
  intro h
  have res := residue m n t h
  obtain ⟨G,inst,a,b,ha,hb,hab,inj,gen⟩ := Maps.construction m n t res
  have r : Rel m n t a b := ⟨ha,hb,hab⟩
  have sur : Function.Surjective (form (m := m) (n := n) a b) :=
    fun g => collect r g (by rw [gen]; trivial)
  refine ⟨⟨G,inst,a,b,model ((iff_forms r).mpr ⟨inj,sur⟩)⟩,?_⟩
  intro j l e
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rw [Int.cast_pow,Int.cast_pow]
  exact pow_eq_pow_of_modEq e res

end Arche.Lessons.Astra.FreeWordsAndRelations1.Models
