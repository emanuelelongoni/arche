import Arche.Lessons.Fusion.HuppertConverse
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-!
# The theorems on supersolvable groups that are cited for `grp.layers.every-divisor`

Closure under subgroups and images, maximal subgroups of prime index, subgroups of every order,
the normal Sylow subgroup for the largest prime, layers of prime order, and finite `p`-groups.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Solvable.EveryDivisorSupersolvable

open Subgroup Arche.Lessons.Fusion Supersolvable

variable {G H : Type*} [Group G] [Group H]

/-- A group that embeds into a supersolvable group is supersolvable. -/
theorem of_injective (f : H →* G) (hf : Function.Injective f) (h : IsSupersolvable G) :
    IsSupersolvable H := by
  obtain ⟨n, N, h0, hn, hN⟩ := h
  refine ⟨n, fun i => (N i).comap f, ?_, ?_, fun i hi => ?_⟩
  · simp only [h0, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff f).2 hf
  · simp only [hn, comap_top]
  · obtain ⟨a, b, c, d⟩ := hN i hi
    have c' : ((N i).comap f).Normal := c.comap f
    refine ⟨a.comap f, comap_mono b, c', ?_⟩
    let g : (N (i + 1)).comap f →* N (i + 1) ⧸ (N i).subgroupOf (N (i + 1)) :=
      (QuotientGroup.mk' _).comp (f.subgroupComap (N (i + 1)))
    have hg (x : (N (i + 1)).comap f) : g x = 1 ↔ f x ∈ N i :=
      (QuotientGroup.eq_one_iff (f.subgroupComap (N (i + 1)) x)).trans mem_subgroupOf
    refine isCyclic_of_injective (QuotientGroup.lift
      (((N i).comap f).subgroupOf ((N (i + 1)).comap f)) g fun x hx => (hg x).2 hx) ?_
    refine (injective_iff_map_eq_one _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff x).2 ((hg x).1 hx)

/-- The image of a supersolvable group is supersolvable. -/
theorem of_surjective (f : G →* H) (hf : Function.Surjective f) (h : IsSupersolvable G) :
    IsSupersolvable H := by
  obtain ⟨n, N, h0, hn, hN⟩ := h
  refine ⟨n, fun i => (N i).map f, ?_, ?_, fun i hi => ?_⟩
  · simp only [h0, Subgroup.map_bot]
  · simp only [hn]
    exact map_top_of_surjective f hf
  · obtain ⟨a, b, c, d⟩ := hN i hi
    have c' : ((N i).map f).Normal := c.map f hf
    refine ⟨a.map f hf, map_mono b, c', isCyclic_factor.2 ?_⟩
    obtain ⟨g, hg, h⟩ := isCyclic_factor.1 d
    refine ⟨f g, mem_map_of_mem f hg, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := h x hx
    exact ⟨m, by simpa using mem_map_of_mem f hm⟩

/-- If `P` is normal and `PM = G`, then `[G : M] = [P : P ∩ M]`. -/
theorem index_eq_relIndex [Finite G] (P M : Subgroup G) [P.Normal] (h : P ⊔ M = ⊤) :
    M.index = M.relIndex P := by
  have e1 : P.relIndex M = P.index := by
    rw [← relIndex_top_right P, ← h, sup_comm, relIndex_sup_right]
  have e2 := relIndex_mul_index (inf_le_left : P ⊓ M ≤ P)
  have e3 := relIndex_mul_index (inf_le_right : P ⊓ M ≤ M)
  rw [inf_relIndex_left] at e2
  rw [inf_relIndex_right, e1, ← e2, mul_comm] at e3
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) e3

/-- If `A ≤ M` is normal in `G` and `M` is maximal, then `M/A` is maximal in `G/A`, with the same
index. -/
theorem coatom_map (A M : Subgroup G) [A.Normal] (hle : A ≤ M) (hM : IsCoatom M) :
    IsCoatom (M.map (QuotientGroup.mk' A)) ∧ (M.map (QuotientGroup.mk' A)).index = M.index := by
  let π := QuotientGroup.mk' A
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective A
  have hk : π.ker ≤ M := by rwa [QuotientGroup.ker_mk']
  have hc : (M.map π).comap π = M := comap_map_eq_self hk
  refine ⟨⟨fun e => hM.1 ?_, fun K hK => ?_⟩, index_map_eq M hπ hk⟩
  · rw [← hc, e, comap_top]
  · have := hM.2 (K.comap π) (by rw [← hc]; exact (comap_lt_comap_of_surjective hπ).2 hK)
    exact comap_injective hπ (this.trans (comap_top π).symm)

/-- The maximal subgroups of a finite supersolvable group have prime index. -/
theorem index_prime (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    IsSupersolvable G → ∀ M : Subgroup G, IsCoatom M → M.index.Prime := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn h M hM
  have ht : (⊤ : Subgroup G) ≠ ⊥ := fun e => hM.1 (top_le_iff.1 (e ▸ bot_le))
  obtain ⟨A, hA, -, hAp⟩ := exists_prime_normal h ht
  by_cases hle : A ≤ M
  · obtain ⟨h1, h2⟩ := coatom_map A M hle hM
    have hlt : Nat.card (G ⧸ A) < n := by
      rw [← hn, ← index_eq_card, ← A.card_mul_index]
      exact lt_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) hAp.one_lt
    exact h2 ▸ ih _ hlt (G ⧸ A) rfl (of_surjective _ (QuotientGroup.mk'_surjective A) h) _ h1
  · have hs : A ⊔ M = ⊤ := hM.2 _ (right_lt_sup.2 hle)
    have e := index_eq_relIndex A M hs
    rcases (Nat.dvd_prime hAp).1 (e ▸ M.relIndex_dvd_card A) with h1 | h1
    · exact absurd (index_eq_one.1 h1) hM.1
    · rwa [h1]

/-- In a finite supersolvable group the Sylow subgroups for the largest prime are normal. -/
theorem sylow_normal [Finite G] (h : IsSupersolvable G) {p : ℕ} [Fact p.Prime]
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) :
    (P : Subgroup G).Normal :=
  HuppertConverse.sylow_normal (index_prime _ G rfl h) hmax P

theorem card_comap (A : Subgroup G) [A.Normal] (K : Subgroup (G ⧸ A)) :
    Nat.card (K.comap (QuotientGroup.mk' A)) = Nat.card A * Nat.card K := by
  have h1 : A ≤ K.comap (QuotientGroup.mk' A) := fun a ha => by
    have : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).2 ha
    exact mem_comap.2 (this ▸ one_mem K)
  have h2 := relIndex_mul_relIndex ⊥ A _ bot_le h1
  have h3 := relIndex_ker (K.comap (QuotientGroup.mk' A)) (QuotientGroup.mk' A)
  rw [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A)] at h3
  rw [relIndex_bot_left, relIndex_bot_left, h3] at h2
  exact h2.symm

/-- A finite supersolvable group has a subgroup of every order that divides its order. -/
theorem exists_card (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    IsSupersolvable G → ∀ d, d ∣ Nat.card G → ∃ K : Subgroup G, Nat.card K = d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn h d hd
  by_cases ht : (⊤ : Subgroup G) = ⊥
  · have h1 : Nat.card G = 1 := by rw [← card_top, ht, card_bot]
    rw [h1, Nat.dvd_one] at hd
    exact ⟨⊥, by rw [card_bot, hd]⟩
  obtain ⟨A, hA, -, hAp⟩ := exists_prime_normal h ht
  have hc := A.card_mul_index
  have hlt : Nat.card (G ⧸ A) < n := by
    rw [← hn, ← index_eq_card, ← hc]
    exact lt_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) hAp.one_lt
  have ih' := ih _ hlt (G ⧸ A) rfl (of_surjective _ (QuotientGroup.mk'_surjective A) h)
  rw [← index_eq_card] at ih'
  by_cases hr : Nat.card A ∣ d
  · obtain ⟨e, rfl⟩ := hr
    obtain ⟨K, hK⟩ := ih' e (Nat.dvd_of_mul_dvd_mul_left hAp.pos (hc ▸ hd))
    exact ⟨_, (card_comap A K).trans (by rw [hK])⟩
  · have hco : Nat.Coprime (Nat.card A) d := (Nat.Prime.coprime_iff_not_dvd hAp).2 hr
    obtain ⟨K, hK⟩ := ih' d (hco.symm.dvd_of_dvd_mul_left (hc ▸ hd))
    let L := K.comap (QuotientGroup.mk' A)
    have hL : Nat.card L = Nat.card A * d := (card_comap A K).trans (by rw [hK])
    have hAL : A ≤ L := fun a ha => by
      have : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).2 ha
      exact mem_comap.2 (this ▸ one_mem K)
    have c1 : Nat.card (A.subgroupOf L) = Nat.card A := Nat.card_congr (subgroupOfEquivOfLe hAL).toEquiv
    have c2 := (A.subgroupOf L).card_mul_index
    rw [c1, hL] at c2
    have c3 := Nat.eq_of_mul_eq_mul_left hAp.pos c2
    obtain ⟨T, hT⟩ := exists_right_complement'_of_coprime (N := A.subgroupOf L) (by rwa [c1, c3])
    have c4 := hT.card_mul_card
    rw [c1, hL] at c4
    refine ⟨T.map L.subtype, ?_⟩
    rw [card_map_of_injective L.subtype_injective]
    exact Nat.eq_of_mul_eq_mul_left hAp.pos c4

/-- A layer `W/F` of a finite supersolvable group that contains no smaller normal layer has prime
order. -/
theorem layer_prime [Finite G] (h : IsSupersolvable G) (F W : Subgroup G) [F.Normal] [W.Normal]
    (hlt : F < W) (hno : ∀ L : Subgroup G, L.Normal → F ≤ L → L ≤ W → L = F ∨ L = W) :
    (F.relIndex W).Prime := by
  let π := QuotientGroup.mk' F
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective F
  have hker : π.ker = F := QuotientGroup.ker_mk' F
  have hWn : (W.map π).Normal := Normal.map inferInstance π hπ
  have hW : (W.map π).comap π = W := comap_map_eq_self (hker.trans_le hlt.le)
  have hne : W.map π ≠ ⊥ := fun e => hlt.not_ge ((map_eq_bot_iff W).1 e |>.trans hker.le)
  obtain ⟨A, hA, hAW, hAp⟩ := exists_prime_normal (of_surjective π hπ h) hne
  have hFA : F ≤ A.comap π := hker.ge.trans (MonoidHom.ker_le_comap π A)
  have e : Nat.card A = F.relIndex W := by
    have e1 := relIndex_ker W π
    rw [hker] at e1
    rw [e1]
    rcases hno (A.comap π) (hA.comap π) hFA ((comap_mono hAW).trans hW.le) with e | e
    · exfalso
      have : A = ⊥ := comap_injective hπ (e.trans (hker.symm.trans (MonoidHom.comap_bot π).symm))
      rw [this, card_bot] at hAp
      exact Nat.not_prime_one hAp
    · rw [← map_comap_eq_self_of_surjective hπ A, e]
  exact e ▸ hAp

/-- A finite `p`-group is supersolvable: central subgroups of order `p` give layers of prime
order. -/
theorem of_pGroup {p : ℕ} [hp : Fact p.Prime] (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G],
    Nat.card G = n → IsPGroup p G → IsSupersolvable G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hG
  rcases subsingleton_or_nontrivial G with hs | hs
  · exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i hi => absurd hi (by omega)⟩
  have := hG.center_nontrivial
  obtain ⟨k, hk, hc⟩ := (hG.to_subgroup (center G)).nontrivial_iff_card.1 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center G) p
    (hc ▸ dvd_pow_self p hk.ne')
  have hn' : (zpowers (z : G)).Normal := ⟨fun y hy g => by
    have hy' : y ∈ center G := (zpowers_le.2 z.2) hy
    rw [mem_center_iff.1 hy' g, mul_inv_cancel_right]; exact hy⟩
  have hcard : Nat.card (zpowers (z : G)) = p := by rw [Nat.card_zpowers, orderOf_coe, hz]
  refine of_cyclic_normal (zpowers (z : G)) inferInstance (ih _ ?_ _ rfl (hG.to_quotient _))
  rw [← hn, ← index_eq_card, ← (zpowers (z : G)).card_mul_index, hcard]
  exact lt_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) hp.out.one_lt

end Arche.Lessons.Next.N2Solvable.EveryDivisorSupersolvable
