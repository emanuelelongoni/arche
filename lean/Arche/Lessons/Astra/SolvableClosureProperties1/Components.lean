import Arche.Lessons.Solvable.DerivedSeries

namespace Arche.Lessons.Astra.SolvableClosureProperties1.Components
open Subgroup Arche.Lessons.Solvable.DerivedSeries
open scoped Pointwise

variable {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ i, Group (D i)]

/-- The commutator formula uses coordinate inclusions for the reverse inequality. -/
lemma coordinates (k : ℕ) :
    Subgroup.derivedSeries (∀ i, D i) k =
      Subgroup.pi Set.univ (fun i => Subgroup.derivedSeries (D i) k) := by
  induction k with
  | zero => simp only [Subgroup.derivedSeries_zero,Subgroup.pi_top]
  | succ k ih =>
    simp_rw [Subgroup.derivedSeries_succ,ih,commutator_pi_pi_of_finite]

lemma dies {G : Type*} [Group G] (h : Group.IsSolvable G) (i : ℕ) :
    Subgroup.derivedSeries G i = ⊥ ↔ derivedLength G ≤ i := by
  constructor
  · exact fun hi => Nat.sInf_le (s := {k | Subgroup.derivedSeries G k = ⊥}) hi
  · intro le
    exact eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone G le).trans_eq
      ((series_conventions _).2.2 h.solvable).1)

lemma product (sol : ∀ i, Group.IsSolvable (D i)) :
    Group.IsSolvable (∀ i, D i) ∧
    derivedLength (∀ i, D i) = Finset.univ.sup (fun i => derivedLength (D i)) := by
  let m := Finset.univ.sup (fun i => derivedLength (D i))
  have iff (k : ℕ) : Subgroup.derivedSeries (∀ i, D i) k = ⊥ ↔ m ≤ k := by
    rw [coordinates,pi_eq_bot_iff]
    simp only [m, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    exact forall_congr' fun i => dies (sol i) k
  have h : Group.IsSolvable (∀ i, D i) := ⟨m,(iff m).mpr le_rfl⟩
  exact ⟨h,le_antisymm ((dies h m).mp ((iff m).mpr le_rfl))
    ((iff _).mp ((dies h _).mpr le_rfl))⟩

lemma via_equiv {G L : Type*} [Group G] [Group L] (e : G ≃* L)
    (h : Group.IsSolvable G) : Group.IsSolvable L ∧ derivedLength L ≤ derivedLength G := by
  have hit := Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective (derivedLength G)
  rw [(dies h _).mpr le_rfl,Subgroup.map_bot] at hit
  have hl : Group.IsSolvable L := ⟨_, hit.symm⟩
  exact ⟨hl,(dies hl _).mp hit.symm⟩

variable {G : Type*} [Group G]

lemma hk (H K : Subgroup G) [K.Normal] (hH : Group.IsSolvable H) (hK : Group.IsSolvable K) :
    Group.IsSolvable (H ⊔ K : Subgroup G) ∧
    derivedLength (H ⊔ K : Subgroup G) ≤ derivedLength H + derivedLength K := by
  obtain ⟨q,dq⟩ := (closure_properties.{_,0} H).2.1.2 (K.subgroupOf H) hH.solvable
  obtain ⟨r,dr⟩ := via_equiv (QuotientGroup.quotientInfEquivProdNormalQuotient H K) ⟨q⟩
  obtain ⟨s,ds⟩ := via_equiv (subgroupOfEquivOfLe (show K ≤ H ⊔ K from le_sup_right)).symm hK
  obtain ⟨p,dp⟩ := (closure_properties.{_,0} (H ⊔ K : Subgroup G)).2.2.1
    (K.subgroupOf (H ⊔ K)) s.solvable r.solvable
  exact ⟨⟨p⟩,dp.trans ((Nat.add_le_add ds (dr.trans dq)).trans_eq (Nat.add_comm _ _))⟩

lemma normal (H K : Subgroup G) [hK : K.Normal] (hH : H.Normal) : (H ⊔ K).Normal := by
  constructor
  intro x hx g
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
  exact mem_sup_of_normal_right.mpr ⟨_, hH.conj_mem a ha g, _, hK.conj_mem b hb g, by group⟩

theorem certificate :
    ((∀ i, Group.IsSolvable (D i)) →
      Group.IsSolvable (∀ i, D i) ∧
      derivedLength (∀ i, D i) = Finset.univ.sup (fun i => derivedLength (D i))) ∧
    (∀ H K : Subgroup G, [K.Normal] → Group.IsSolvable H → Group.IsSolvable K →
      (↑(H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ∧
      Group.IsSolvable (H ⊔ K : Subgroup G) ∧
      derivedLength (H ⊔ K : Subgroup G) ≤ derivedLength H + derivedLength K ∧
      (H.Normal → (H ⊔ K).Normal)) := by
  refine ⟨product D,?_⟩
  intro H K _ hH hK
  obtain ⟨sol,le⟩ := hk H K hH hK
  exact ⟨Set.ext fun _ => mem_sup_of_normal_right,sol,le,normal H K⟩

end Arche.Lessons.Astra.SolvableClosureProperties1.Components
