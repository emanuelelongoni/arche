import Mathlib

namespace Arche.Lessons.CommutativeRings.FractionIdeals

open IsLocalization
variable {R : Type*} [CommRing R] (S : Submonoid R)
local notation "L" => Localization S
local notation "ι" => algebraMap R (Localization S)

private lemma recover (J : Ideal L) : Ideal.map ι (Ideal.comap ι J) = J := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
  intro z hz
  obtain ⟨a, s, rfl⟩ := exists_mk'_eq S z
  exact mk'_mem_iff.mpr (Ideal.mem_map_of_mem ι (show a ∈ Ideal.comap ι J from
    mk'_mem_iff.mp hz))

private lemma contract (J : Ideal L) (h : J.IsPrime) :
    (Ideal.comap ι J).IsPrime ∧ Disjoint (S : Set R) (Ideal.comap ι J : Set R) := by
  refine ⟨h.comap _, Set.disjoint_left.mpr fun a ha hj => ?_⟩
  exact h.ne_top (Ideal.eq_top_of_isUnit_mem J hj (map_units L (⟨a, ha⟩ : S)))

private lemma extend (Q : Ideal R) (h : Q.IsPrime) (d : Disjoint (S : Set R) (Q : Set R)) :
    (Ideal.map ι Q).IsPrime ∧ Ideal.comap ι (Ideal.map ι Q) = Q := by
  have num (a : R) (s : S) : mk' L a s ∈ Ideal.map ι Q ↔ a ∈ Q := by
    rw [mk'_mem_map_algebraMap_iff]
    refine ⟨?_, fun ha => ⟨1, S.one_mem, by simpa⟩⟩
    rintro ⟨u, hu, hua⟩
    exact (h.mem_or_mem hua).resolve_left (Set.disjoint_left.mp d hu)
  have inv : Ideal.comap ι (Ideal.map ι Q) = Q := by
    ext a
    rw [Ideal.mem_comap, ← mk'_one (M := S), num]
  refine ⟨⟨?_, ?_⟩, inv⟩
  · intro e
    exact h.ne_top (by rw [← inv, e, Ideal.comap_top])
  · intro x y
    obtain ⟨a, s, rfl⟩ := exists_mk'_eq S x
    obtain ⟨b, t, rfl⟩ := exists_mk'_eq S y
    rw [← mk'_mul, num, num, num]
    exact h.mem_or_mem

/-- ring.comm.fraction-ideals.proof (a), (b). The two monotone inverse maps. -/
theorem correspondence :
    (∀ J : Ideal L, Ideal.map ι (Ideal.comap ι J) = J) ∧
    (IsNoetherianRing R → IsNoetherianRing L) ∧
    (∀ J : Ideal L, J.IsPrime → (Ideal.comap ι J).IsPrime ∧
      Disjoint (S : Set R) (Ideal.comap ι J : Set R)) ∧
    (∀ Q : Ideal R, Q.IsPrime → Disjoint (S : Set R) (Q : Set R) →
      (Ideal.map ι Q).IsPrime ∧ Ideal.comap ι (Ideal.map ι Q) = Q) ∧
    Monotone (Ideal.map ι) ∧ Monotone (Ideal.comap ι) := by
  refine ⟨recover S, ?_, contract S, extend S, fun _ _ h => Ideal.map_mono h,
    fun _ _ h => Ideal.comap_mono h⟩
  intro noeth
  apply monotone_stabilizes_iff_noetherian.mp
  intro J
  let chain : ℕ →o Ideal R := ⟨fun n => Ideal.comap ι (J n),
    fun _ _ h => Ideal.comap_mono (J.monotone h)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr noeth chain
  refine ⟨n, fun m hm => ?_⟩
  exact (recover S (J n)).symm.trans ((congrArg (Ideal.map ι) (hn m hm)).trans (recover S (J m)))

/-- ring.comm.fraction-ideals.proof (c). -/
theorem unique (P : Ideal R) [hp : P.IsPrime] :
    ∀ J : Ideal (Localization P.primeCompl), J.IsMaximal ↔
      J = Ideal.map (algebraMap R (Localization P.primeCompl)) P := by
  let T := P.primeCompl
  let f := algebraMap R (Localization T)
  have proper := (extend T P hp (Set.disjoint_left.mpr fun _ h h' => h h')).1.ne_top
  have largest (J : Ideal (Localization T)) (hj : J.IsMaximal) : J = Ideal.map f P := by
    have d := (contract T J hj.isPrime).2
    have le : Ideal.comap f J ≤ P := fun a ha => by
      by_contra hn
      exact Set.disjoint_left.mp d hn ha
    exact hj.eq_of_le proper ((recover T J).symm.le.trans (Ideal.map_mono le))
  intro J
  refine ⟨largest J, fun e => ?_⟩
  obtain ⟨K, hk, _⟩ := Ideal.exists_le_maximal _ proper
  rw [e, ← largest K hk]
  exact hk

/-- ring.comm.fraction-ideals.proof, all three clauses. -/
theorem ideals :
    ((∀ J : Ideal L, Ideal.map ι (Ideal.comap ι J) = J) ∧
    (IsNoetherianRing R → IsNoetherianRing L) ∧
    (∀ J : Ideal L, J.IsPrime → (Ideal.comap ι J).IsPrime ∧
      Disjoint (S : Set R) (Ideal.comap ι J : Set R)) ∧
    (∀ Q : Ideal R, Q.IsPrime → Disjoint (S : Set R) (Q : Set R) →
      (Ideal.map ι Q).IsPrime ∧ Ideal.comap ι (Ideal.map ι Q) = Q) ∧
    Monotone (Ideal.map ι) ∧ Monotone (Ideal.comap ι)) ∧
    ∀ (P : Ideal R) [P.IsPrime], ∀ J : Ideal (Localization P.primeCompl), J.IsMaximal ↔
      J = Ideal.map (algebraMap R (Localization P.primeCompl)) P :=
  ⟨correspondence S, fun P _ => unique P⟩

end Arche.Lessons.CommutativeRings.FractionIdeals
