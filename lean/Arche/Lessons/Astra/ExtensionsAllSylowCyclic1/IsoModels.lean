import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoNumbers
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoModels
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup Shared IsoNumbers
variable {m n : ℕ} [NeZero m] [NeZero n] {r s : ℤ}
variable {G H : Type*} [Group G] [Group H] {a b : G} {c d : H}

noncomputable def unitOf (v : Valid m n r) : (ZMod m)ˣ :=
  (IsUnit.of_pow_eq_one (FreeWordsAndRelations1.Models.residue m n r v.rel) (NeZero.ne n)).unit

def Occurs (G : Type*) [Group G] (t : ℤ) : Prop :=
  ∃ g : G, ∀ x ∈ commutator G, g * x * g⁻¹ = x ^ t

lemma transfer (e : G ≃* H) (o : Occurs G r) : Occurs H r := by
  obtain ⟨g,hg⟩ := o
  refine ⟨e g, fun y hy => ?_⟩
  rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  simpa using congrArg e (hg x hx)

omit [NeZero m] [NeZero n] in
lemma occurs (h : Fits m n r a b) (der : commutator G = zpowers a) : Occurs G r := by
  refine ⟨b, fun x hx => ?_⟩
  rw [der] at hx
  obtain ⟨i,rfl⟩ := hx
  rw [← conj_zpow,h.1.act,← zpow_mul,← zpow_mul,mul_comm]

lemma power_iff (h : Fits m n r a b) (v : Valid m n r) (w : Valid m n s) (j : ℕ) :
    a ^ (r ^ j) = a ^ s ↔ unitOf v ^ j = unitOf w := by
  rw [zpow_eq_zpow_iff_modEq, (model h).2.1, ← ZMod.intCast_eq_intCast_iff,
    Int.cast_pow, ← Units.val_inj, Units.val_pow_eq_pow_val]
  rfl

lemma belongs (h : Fits m n r a b) (v : Valid m n r) (w : Valid m n s)
    (der : commutator G = zpowers a) (o : Occurs G s) : unitOf w ∈ zpowers (unitOf v) := by
  obtain ⟨g,hg⟩ := o
  obtain ⟨⟨u,j⟩,rfl⟩ := ((iff_forms h.1).mp h).2 g
  have eq := hg a (by rw [der]; exact mem_zpowers _)
  simp only [form] at eq
  apply mem_powers_iff_mem_zpowers.mp
  refine ⟨j.val, (power_iff h v w j.val).mp ?_⟩
  rw [← eq, mul_inv_rev,← mul_assoc, mul_assoc (a ^ u.val),mul_assoc (a ^ u.val),
    conjugate h.1,← zpow_natCast, eq_comm, mul_inv_eq_iff_eq_mul,← zpow_add,← zpow_add,add_comm]

lemma invariant (h : Fits m n r a b) (h' : Fits m n s c d) (v : Valid m n r) (w : Valid m n s)
    (der : commutator G = zpowers a) (der' : commutator H = zpowers c) (e : G ≃* H) :
    zpowers (unitOf v) = zpowers (unitOf w) :=
  le_antisymm (zpowers_le.mpr (belongs h' w v der' (transfer e (occurs h der))))
    (zpowers_le.mpr (belongs h v w der (transfer e.symm (occurs h' der'))))

lemma construct (h : Fits m n r a b) (h' : Fits m n s c d) (v : Valid m n r) (w : Valid m n s)
    (he : zpowers (unitOf v) = zpowers (unitOf w)) :
    ∃ (k : ℕ) (e : H ≃* G), k.Coprime n ∧ e c = a ∧ e d = b ^ k := by
  obtain ⟨k,hk,eq⟩ := IsoNumbers.change (n := n) he
  have hb : b ∈ zpowers (b ^ k) := mem_zpowers_pow_iff.mpr (by rw [(model h).2.2.1]; exact hk)
  have rel : Rel m n s a (b ^ k) :=
    ⟨h.1.left, by rw [← pow_mul,pow_mul',h.1.right,one_pow],
      (conjugate h.1 k).trans ((power_iff h v w k).mpr eq)⟩
  have gen : closure {a,b ^ k} = ⊤ := by
    apply top_unique
    rw [← h.2.1]
    rw [closure_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨subset_closure (by simp), (zpowers_le.mpr (subset_closure (by simp))) hb⟩
  obtain ⟨e,ec,ed⟩ := FreeWordsAndRelations1.Shared.unique h' ⟨rel,gen,h.2.2⟩
  exact ⟨k,e,hk,ec,ed⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.IsoModels
