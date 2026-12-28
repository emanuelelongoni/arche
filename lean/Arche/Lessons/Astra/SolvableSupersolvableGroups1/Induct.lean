import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Largest
import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Shared

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Induct
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.Solvable.SupersolvableClosure
open Subgroup QuotientGroup Shared
universe u
variable {G : Type u} [Group G]

private lemma pull (N : Subgroup G) [N.Normal] {A B : Subgroup (G ⧸ N)}
    {l : List ℕ} (h : Chain A B l) :
    Chain (A.comap (mk' N)) (B.comap (mk' N)) l := by
  induction h with
  | nil ha => exact .nil (ha.comap _)
  | cons ha le idx hp _ ih =>
    exact .cons (ha.comap _) (comap_mono le) (by
      rw [relIndex_comap, map_comap_eq, MonoidHom.range_eq_top.mpr (mk'_surjective N), inf_eq_right.mpr le_top,idx]) hp ih

private lemma sorted {m : List ℕ} {p : ℕ} (h : ∀ q ∈ m, q = p) :
    m.Pairwise (· ≤ ·) := by
  induction m with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact .cons (fun b hb => le_of_eq (h.1.trans (h.2 b hb).symm)) (ih h.2)

theorem tower (G : Type u) [Group G] [Finite G] (hG : IsSupersolvable G) :
    ∃ l : List ℕ, Chain (⊤ : Subgroup G) ⊥ l ∧ l.Pairwise (· ≤ ·) := by
  induction eq : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst n
    by_cases ht : Nat.card G = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp ht).1
      exact ⟨[],by rw [Subsingleton.elim (⊤ : Subgroup G) ⊥]; exact .nil inferInstance,.nil⟩
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd ht
    let M := (Nat.card G).primeFactors
    have hM : M.Nonempty := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,dr,Nat.card_pos.ne'⟩⟩
    let p := M.max' hM
    obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp (M.max'_mem hM)
    have : Fact p.Prime := ⟨hp⟩
    have big : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p := fun q hq dq =>
      M.le_max' q (Nat.mem_primeFactors.mpr ⟨hq,dq,Nat.card_pos.ne'⟩)
    let P : Sylow p G := default
    have normal : P.Normal := Largest.normal G hG p dp big P
    let N := (P : Subgroup G)
    have smaller : Nat.card (G ⧸ N) < Nat.card G := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr
        (P.ne_bot_of_dvd_card dp))
    obtain ⟨l,above,order⟩ := ih _ smaller (G ⧸ N)
      (isSupersolvable_of_surjective hG _ (mk'_surjective N)) rfl
    have up := pull N above
    rw [comap_top,MonoidHom.comap_bot,ker_mk'] at up
    obtain ⟨S,hs,i,hi⟩ := exists_chief_through N
    have hf : S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
      factorsHave_iff.2 fun j hj => prime_of_isChiefFactor hG ((isChief_iff.1 hs).2 j hj)
    obtain ⟨m,down⟩ := below hs.1 hf i
    rw [hi] at down
    obtain ⟨a,ha⟩ := P.isPGroup.exists_card_eq
    have same : ∀ q ∈ m, q = p := by
      intro q hq
      have h := Chain.primes down q hq
      apply (Nat.prime_dvd_prime_iff_eq h hp).mp
      apply h.dvd_of_dvd_pow (n := a)
      rw [← ha]
      simpa only [Chain.prod down,relIndex_bot_left] using List.dvd_prod hq
    refine ⟨l ++ m,Chain.append up down,List.pairwise_append.mpr ⟨order,sorted same,?_⟩⟩
    intro q hq s hs
    rw [same s hs]
    have dv : q ∣ N.index := by
      rw [← relIndex_top_right,← Chain.prod up]
      exact List.dvd_prod hq
    exact (lt_of_le_of_ne (big q (Chain.primes up q hq) (dv.trans N.index_dvd_card))
      (fun e => P.not_dvd_index (e ▸ dv))).le

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Induct
