import Arche.Lessons.Astra.SolvableHallTheorems1.Shared
import Arche.Lessons.Astra.SolvableHallTheorems1.Products

namespace Arche.Lessons.Astra.SolvableHallTheorems1.Systems
open scoped Pointwise
open Arche.Lessons.Solvable ClimbAChiefSeries HallFromComplements Shared
noncomputable section
variable {G : Type*} [Group G] [Finite G]

lemma pair {H : ℕ → Subgroup G} (h : Family H) {i j : ℕ}
    (hi : i ∈ primes G) (hj : j ∈ primes G) (ne : i ≠ j) :
    (forward H i : Set G) * (forward H j : Set G) = ↑(meet H {i,j}) := by
  have hs : ({i,j} : Finset ℕ) ⊆ primes G :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (meet H {i,j}).mul_mem (included hi (by simp) hx) (included hj (by simp) hy)
  · have hc : (Nat.card (forward H i)).Coprime (Nat.card (forward H j)) := by
      rw [forward_card h hi,forward_card h hj]
      exact cop hi hj ne
    apply le_of_eq
    change Nat.card (meet H {i,j}) = Nat.card ↥((forward H i : Set G) * (forward H j : Set G))
    rw [Products.pair_card _ _ hc,forward_card h hi,forward_card h hj,meet_card h hs,
      Finset.prod_insert (by simpa using ne),Finset.prod_singleton]
  · exact Set.toFinite _

lemma makeSystem {H : ℕ → Subgroup G} (h : Family H) : System (forward H) := by
  refine ⟨fun _ hi => forward_card h hi,fun _ hi => ite_eq_right hi,?_⟩
  intro i hi j hj ne
  rw [pair h hi hj ne,pair h hj hi ne.symm,Finset.pair_comm]

lemma product_formula {S : ℕ → Subgroup G} (h : System S) {s : Finset ℕ}
    (hs : s ⊆ primes G) (l : List ℕ) (nd : l.Nodup) (e : l.toFinset = s) :
    (l.map (fun i => (S i : Set G))).prod = ↑(joinOf S s) ∧
      Nat.card (joinOf S s) = ∏ i ∈ s, part G i := by
  subst s
  have lift (i) (hi : i ∈ l) := hs (List.mem_toFinset.mpr hi)
  refine (Products.products S l nd (fun i hi j hj => h.2.2 i (lift i hi) j (lift j hj))
    (fun i hi j hj ne => ?_)).imp_right fun eq => eq.trans (Finset.prod_congr rfl
      fun i hi => h.1 i (hs hi))
  rw [h.1 i (lift i hi),h.1 j (lift j hj)]
  exact cop (lift i hi) (lift j hj) ne

lemma order_join {S : ℕ → Subgroup G} (h : System S) {s : Finset ℕ}
    (hs : s ⊆ primes G) : Nat.card (joinOf S s) = ∏ i ∈ s, part G i :=
  (product_formula h hs s.toList s.nodup_toList s.toList_toFinset).2

lemma join_meet {H : ℕ → Subgroup G} (h : Family H) {s : Finset ℕ} (hs : s ⊆ primes G) :
    joinOf (forward H) s = meet H s := by
  apply Subgroup.eq_of_le_of_card_ge
  · exact iSup₂_le fun i hi => included (hs hi) hi
  · rw [order_join (makeSystem h) hs,meet_card h hs]

lemma makeFamily {S : ℕ → Subgroup G} (h : System S) : Family (backward S) := by
  refine ⟨?_,fun _ hi => ite_eq_right hi⟩
  intro i hi
  have hp := Nat.prime_of_mem_primeFactors hi
  have hc : Nat.card (backward S i) = ∏ j ∈ primes G \ {i}, part G j := by
    rw [backward,ite_eq_left hi,order_join h Finset.sdiff_subset]
  have idx : (backward S i).index = part G i := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := backward S i))
    rw [Subgroup.card_mul_index,hc, ← total G]
    simpa using (Finset.prod_sdiff (f := part G) (Finset.singleton_subset_iff.mpr hi)).symm
  refine ⟨fun q hq hd eq => ?_,fun q hq hd hn => ?_⟩
  · rw [hc] at hd
    obtain ⟨j,hj,hdiv⟩ := ((Nat.Prime.prime hq).dvd_finsetProd_iff _).mp hd
    have hjp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1
    have e := (Nat.prime_dvd_prime_iff_eq hq hjp).mp (hq.dvd_of_dvd_pow hdiv)
    exact (Finset.mem_sdiff.mp hj).2 (e ▸ (show q ∈ ({i} : Finset ℕ) from Finset.mem_singleton.mpr eq))
  · rw [idx] at hd
    exact hn ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))

lemma left_inv {H : ℕ → Subgroup G} (h : Family H) : backward (forward H) = H := by
  funext i
  by_cases hi : i ∈ primes G
  · rw [backward,ite_eq_left hi,join_meet h Finset.sdiff_subset,meet]
    have eq : primes G \ (primes G \ {i}) = {i} := by
      ext j
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      aesop
    rw [eq,Finset.iInf_singleton]
  · rw [backward,ite_eq_right hi,h.2 i hi]

lemma right_inv {S : ℕ → Subgroup G} (h : System S) : forward (backward S) = S := by
  funext i
  by_cases hi : i ∈ primes G
  · symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [forward,ite_eq_left hi,meet]
      refine le_iInf fun j => le_iInf fun hj => ?_
      rw [backward,ite_eq_left (Finset.mem_sdiff.mp hj).1, joinOf]
      exact le_iSup_of_le i (le_iSup_of_le (show i ∈ primes G \ {j} from Finset.mem_sdiff.mpr ⟨hi,by
        simpa [ne_comm] using (Finset.mem_sdiff.mp hj).2⟩) le_rfl)
    · rw [forward_card (makeFamily h) hi,h.1 i hi]
  · rw [forward,ite_eq_right hi,h.2.1 i hi]

def bijection (G : Type*) [Group G] [Finite G] :
    {H : ℕ → Subgroup G // Family H} ≃ {S : ℕ → Subgroup G // System S} where
  toFun H := ⟨forward H.val,makeSystem H.property⟩
  invFun S := ⟨backward S.val,makeFamily S.property⟩
  left_inv H := Subtype.ext (left_inv H.property)
  right_inv S := Subtype.ext (right_inv S.property)

def move (g : G) (S : ℕ → Subgroup G) := fun i => ClimbAChiefSeries.conj g (S i)

omit [Finite G] in
lemma equivariant (g : G) (S : ℕ → Subgroup G) :
    forward (move g S) = move g (forward S) ∧ backward (move g S) = move g (backward S) := by
  constructor <;> funext i <;> by_cases hi : i ∈ primes G
  · simp only [forward,move,ClimbAChiefSeries.conj,hi,ite_true,meet,
      Subgroup.map_equiv_eq_comap_symm',Subgroup.comap_iInf]
  · simp [move,forward,hi,ClimbAChiefSeries.conj]
  · simp only [backward,move,ClimbAChiefSeries.conj,hi,ite_true,joinOf,Subgroup.map_iSup]
  · simp [move,backward,hi,ClimbAChiefSeries.conj]

lemma sylow {S : ℕ → Subgroup G} (h : System S) {p : ℕ} (hp : p ∈ primes G) :
    ∃ Q : Sylow p G, Q.toSubgroup = S p := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact ⟨Sylow.ofCard _ (h.1 p hp),rfl⟩

end
end Arche.Lessons.Astra.SolvableHallTheorems1.Systems

