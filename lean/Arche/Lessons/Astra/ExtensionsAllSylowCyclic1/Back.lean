import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure
open Filter Topology
namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Back
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {G : Type*} [Group G] [Finite G]
open Shared Converse Arche.Lessons.Astra.FreeWordsAndRelations1.Models
variable {m n : ℕ} [NeZero m] [NeZero n] {r : ℤ} {a b : G}

lemma full (h : Fits m n r a b) (free : Int.gcd m (r-1) = 1) :
    commutator G = zpowers a ∧ Nat.card (commutator G) = m ∧
    IsCyclic (G ⧸ commutator G) ∧ (commutator G).index = n := by
  have oa := (model h).2.1
  have ca := (Nat.card_zpowers a).trans oa
  have eq : commutator G = zpowers a := by
    rw [derived h]
    apply eq_of_le_of_card_ge (zpowers_le_of_mem (zpow_mem (mem_zpowers a) _))
    have g : Nat.gcd m (r-1).natAbs = 1 := by simpa [Int.gcd] using free
    rw [ca,Nat.card_zpowers,orderOf_zpow,oa,g,Nat.div_one]
  refine ⟨eq,by rw [eq,ca],?_,?_⟩
  · let f := QuotientGroup.mk' (commutator G)
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨f b, eq_top_iff.mpr ?_⟩
    intro g _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator G) g
    obtain ⟨z,rfl⟩ := ((iff_forms h.1).mp h).2 x
    have e : f a = 1 := (QuotientGroup.eq_one_iff a).mpr (eq.symm ▸ mem_zpowers a)
    change f _ ∈ _
    simp only [form,map_mul,map_pow,e,one_pow,one_mul]
    exact pow_mem (mem_zpowers (f b)) _
  · apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
    calc
      _ = Nat.card G := by simpa only [eq,ca] using (commutator G).card_mul_index
      _ = _ := h.2.2

theorem criterion (G : Type*) [Group G] [Finite G] :
    IsZGroup G ↔ IsCyclic (commutator G) ∧ IsCyclic (G ⧸ commutator G) ∧
      Nat.Coprime (Nat.card (commutator G)) (commutator G).index := by
  constructor
  · intro h
    exact ⟨(Derived.certificate G).2,(Derived.certificate G).1,Structure.hall G⟩
  · rintro ⟨hc,hq,cp⟩
    obtain ⟨B,c⟩ := exists_right_complement'_of_coprime cp
    have cb := isCyclic_of_surjective _ c.symm.QuotientMulEquiv.surjective
    exact two _ _ c (c.symm.index_eq_card ▸ cp)

theorem certificate (G : Type*) [Group G] [Finite G] :
    (∀ (m n : ℕ) [NeZero m] [NeZero n] (r : ℤ), Valid m n r → ExistsModel m n r ∧
    ∀ a b : G, Fits m n r a b → Nat.card G = m*n ∧ IsZGroup G ∧
      commutator G = zpowers a ∧ Nat.card (commutator G) = m ∧
      IsCyclic (G ⧸ commutator G) ∧ Nat.card (G ⧸ commutator G) = n) ∧
    (IsZGroup G ↔ IsCyclic (commutator G) ∧ IsCyclic (G ⧸ commutator G) ∧
      Nat.Coprime (Nat.card (commutator G)) (commutator G).index) ∧
    (∀ (m n : ℕ) [NeZero m] [NeZero n], Nat.Coprime m n → ∀ s : ℤ, ∀ a b : G, Fits m n s a b → IsZGroup G ∧
      (Int.gcd m (s-1) ≠ 1 → commutator G < zpowers a)) ∧
    (∃ (F : Type) (_ : Group F) (_ : Finite F),
      IsCyclic (commutator F) ∧ IsCyclic (F ⧸ commutator F) ∧ ¬ IsZGroup F) := by
  refine ⟨fun m n _ _ r v => ⟨direct m n r v.rel,fun a b h => ⟨h.2.2,(basic v h).2.2.2,full h v.free⟩⟩,
    criterion G,?_,?_⟩
  · intro m n im inn cop s a b h
    have oa := (model h).2.1
    have A := (Nat.card_zpowers a).trans oa
    have B := (Nat.card_zpowers b).trans (model h).2.2.1
    have cp : Nat.Coprime (Nat.card (zpowers a)) (Nat.card (zpowers b)) := by
      rw [A,B]; exact cop
    refine ⟨two _ _ (isComplement'_of_coprime (by rw [A,B,h.2.2]) cp) cp,?_⟩
    intro e
    rw [derived h]
    refine lt_of_le_of_ne (zpowers_le_of_mem (zpow_mem (mem_zpowers a) _)) ?_
    intro he
    have c := congrArg (fun H : Subgroup G => Nat.card H) he
    simp only [Nat.card_zpowers,orderOf_zpow,oa] at c
    exact e (by simpa [Int.gcd] using (Nat.div_eq_self.mp c).resolve_left (NeZero.ne m))
  · obtain ⟨F,i,a,b,h⟩ := direct 3 6 2 (by decide)
    have fin : Finite F := Nat.finite_of_card_ne_zero (h.1.2.2.symm ▸ (by decide : 3*6 ≠ (0:ℕ)))
    obtain ⟨e,c,q,j⟩ := full h.1 (by decide)
    refine ⟨F,i,fin,by rw [e];infer_instance,q,fun z => ?_⟩
    have bad := Structure.hall F
    rw [c,j] at bad
    exact (by decide : ¬ Nat.Coprime 3 6) bad

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Back
