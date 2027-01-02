import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Mathlib
namespace Arche.Lessons.Astra.PgroupsAutomorphisms1.Tuples
open Equiv Subgroup Arche.Lessons.PGroups.AutOnFrattiniQuotient
open scoped MatrixGroups
variable {G : Type*} [Group G] {d p n : ℕ}
def Generating (G : Type*) [Group G] (d : ℕ) :=
  {x : Fin d → G // closure (Set.range x) = ⊤}

instance [Finite G] : Finite (Generating G d) := by unfold Generating; infer_instance

instance : MulAction (MulAut G) (Generating G d) where
  smul α x := ⟨fun i => α (x.1 i), by
    have h := congrArg (Subgroup.map α.toMonoidHom) x.2
    rw [MonoidHom.map_closure, ← Set.range_comp, map_top_of_surjective _ α.surjective] at h
    exact h⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem free (x : Generating G d) : MulAction.stabilizer (MulAut G) x = ⊥ := by
  refine (eq_bot_iff_forall _).2 fun α h => MulEquiv.toMonoidHom_injective ?_
  refine MonoidHom.eq_of_eqOn_dense x.2 ?_
  rintro _ ⟨i,rfl⟩
  exact congrArg (fun t : Generating G d => t.1 i) (show α • x = x from h)

variable [Finite G]
theorem bases [Fact p.Prime] (c : G ≃* Multiplicative (Fin d → ZMod p)) :
    Nat.card (Generating G d) = Nat.card (GL (Fin d) (ZMod p)) := by
  let x : Generating G d := ⟨_,closure_unit_vectors c⟩
  obtain ⟨e,_⟩ := linear c
  let f : MulAut G → Generating G d := fun α => α • x
  have bi : Function.Bijective f := by
    constructor
    · intro a b h
      apply MulEquiv.toMonoidHom_injective
      refine MonoidHom.eq_of_eqOn_dense x.2 ?_
      rintro _ ⟨i,rfl⟩
      exact congrArg (fun y : Generating G d => y.1 i) h
    intro y
    let v := fun i => (c (y.1 i)).toAdd
    let L := (Pi.basisFun (ZMod p) (Fin d)).constr (ZMod p) v
    let T := c.symm.toMonoidHom.comp
      ((AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp c.toMonoidHom)
    have onX (i : Fin d) : T (x.1 i) = y.1 i := by
      change c.symm (.ofAdd (L (c (c.symm (.ofAdd (Pi.single i 1)))).toAdd)) = _
      rw [c.apply_symm_apply]
      change c.symm (.ofAdd (L (Pi.single i 1))) = _
      rw [← Pi.basisFun_apply,show L ((Pi.basisFun (ZMod p) (Fin d)) i) = v i from
        Module.Basis.constr_basis _ _ _ i]
      exact c.symm_apply_apply _
    have sur : Function.Surjective T := by
      apply MonoidHom.range_eq_top.mp
      rw [← top_le_iff,← y.2,closure_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨_,onX i⟩
    exact ⟨MulEquiv.ofBijective T ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,
      Subtype.ext (funext onX)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bi)).symm.trans (Nat.card_congr e.toEquiv)

def project (x : Generating G d) : Generating (G ⧸ frattini G) d :=
  ⟨fun i => (x.1 i : G ⧸ frattini G), by
    have h := congrArg (Subgroup.map (QuotientGroup.mk' (frattini G))) x.2
    rw [MonoidHom.map_closure, ← Set.range_comp, map_top_of_surjective _
      (QuotientGroup.mk'_surjective _)] at h
    exact h⟩

theorem fiber (y : Generating (G ⧸ frattini G) d) :
    Nat.card {x : Generating G d // project x = y} = Nat.card (frattini G) ^ d := by
  choose z hz using fun i => QuotientGroup.mk_surjective (y.1 i)
  let e : {x : Generating G d // project x = y} ≃ Lifts z :=
    { toFun := fun x => ⟨x.1.1,fun i =>
        (congrArg (fun w : Generating (G ⧸ frattini G) d => w.1 i) x.2).trans (hz i).symm⟩
      invFun := fun t => by
        have h : (fun i => (t.1 i : G ⧸ frattini G)) = y.1 :=
          funext fun i => (t.2 i).trans (hz i)
        exact ⟨⟨t.1,generate t.1 (by rw [h]; exact y.2)⟩,Subtype.ext h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (card_lifts z)

theorem count [Fact p.Prime] (hn : Nat.card G = p^n) (hd : Group.rank G = d) :
    Nat.card (Generating G d) = p^(d*(n-d)) * Nat.card (GL (Fin d) (ZMod p)) := by
  subst d
  obtain ⟨c⟩ := exists_basis (IsPGroup.of_card hn)
  let := Fintype.ofFinite (Generating (G ⧸ frattini G) (Group.rank G))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (project (G := G) (d := Group.rank G))),
    Nat.card_sigma]
  simp_rw [fiber,card_frattini_pow hn]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,bases c,mul_comm]

abbrev Orbits (G : Type*) [Group G] (d : ℕ) :=
  Quotient (MulAction.orbitRel (MulAut G) (Generating G d))

omit [Finite G] in
theorem transitive [Nonempty (Generating G d)] :
    Nat.card (Orbits G d) = 1 ↔
      ∀ x y : Generating G d, ∃ α : MulAut G, α • x = y := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨s,_⟩ x y
    exact MulAction.orbitRel_apply.mp (Quotient.exact
      (s.elim (Quotient.mk _ y) (Quotient.mk _ x)))
  intro h
  refine ⟨⟨?_⟩,⟨Quotient.mk _ (Classical.arbitrary (Generating G d))⟩⟩
  rintro ⟨x⟩ ⟨y⟩
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (h y x))

theorem primes {q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p)
    (h : q ∣ p^(d*(n-d)) * (∏ i : Fin d, (p^d - p^i.val))) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ q ∣ p^i - 1 := by
  have no (k : ℕ) : ¬ q ∣ p^k := fun t =>
    ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow t))
  obtain ⟨i,_,hi⟩ := hq.prime.exists_mem_finset_dvd ((hq.dvd_mul.mp h).resolve_left (no _))
  refine ⟨d-i.val,by omega,by omega,?_⟩
  apply Or.resolve_left _ (no i.val)
  apply hq.dvd_mul.mp
  rwa [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le i.isLt.le]

theorem certificate (hp : p.Prime) (hn : Nat.card G = p^n) (hd : Group.rank G = d) :
    let N := p^(d*(n-d)) * Nat.card (GL (Fin d) (ZMod p))
    Nat.card (Generating G d) = N ∧
    Nat.card (GL (Fin d) (ZMod p)) = (∏ i : Fin d, (p^d - p^i.val)) ∧
    (∀ (α : MulAut G) (x : Generating G d) i, (α • x).1 i = α (x.1 i)) ∧
    (∀ x : Generating G d, MulAction.stabilizer (MulAut G) x = ⊥) ∧
    Nat.card (MulAut G) ∣ N ∧ N / Nat.card (MulAut G) = Nat.card (Orbits G d) ∧
    (Nat.card (MulAut G) = N ↔ ∀ x y : Generating G d, ∃ α : MulAut G, α • x = y) ∧
    (∀ q : ℕ, q.Prime → q ≠ p → q ∣ Nat.card (MulAut G) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ q ∣ p^i - 1) ∧
    (d = 0 → Nat.card (Generating G d) = 1 ∧ Nat.card (MulAut G) = 1) := by
  intro N
  let := Fact.mk hp
  have c := count hn hd
  have gl : Nat.card (GL (Fin d) (ZMod p)) = ∏ i : Fin d, (p^d - p^i.val) := by
    rw [Matrix.card_GL_field]; simp
  have pos : 0 < N := Nat.mul_pos (pow_pos hp.pos _) Nat.card_pos
  have : Nonempty (Generating G d) := Nat.card_pos_iff.mp (c.symm ▸ pos) |>.1
  have action : N = Nat.card (Orbits G d) * Nat.card (MulAut G) :=
    c.symm.trans ((Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd
      (free (G := G) (d := d)))).trans (Nat.card_prod _ _))
  have dvd : Nat.card (MulAut G) ∣ N := action.symm ▸ dvd_mul_left _ _
  refine ⟨c,gl,fun _ _ _ => rfl,free,dvd,?_,?_,?_,?_⟩
  · rw [action,Nat.mul_div_cancel _ Nat.card_pos]
  · rw [← transitive,action]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (h.symm.trans (one_mul _).symm),fun h => by rw [h,one_mul]⟩
  · intro q hq ne h
    apply primes (d := d) (n := n) hp hq ne
    rw [← gl]
    exact h.trans dvd
  · intro z
    have one : N = 1 := by unfold N; rw [gl,z]; simp
    exact ⟨c.trans one,Nat.eq_one_of_dvd_one (one ▸ dvd)⟩


end Arche.Lessons.Astra.PgroupsAutomorphisms1.Tuples
