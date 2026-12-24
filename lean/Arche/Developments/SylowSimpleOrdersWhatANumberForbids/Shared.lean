import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! Lemmas on Sylow counts shared by the certificates of the readings on simple orders,
on products of Sylow subgroups and on order sixty. -/

set_option linter.unusedSectionVars false

namespace Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- The number of Sylow subgroups divides the order and is one modulo the prime. -/
lemma allowed : Nat.card (Sylow p G) ∣ Nat.card G ∧ Nat.card (Sylow p G) % p = 1 := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  refine ⟨P.card_dvd_index.trans (index_dvd_card _), ?_⟩
  have h : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  rwa [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h

/-- The order of a Sylow subgroup. -/
lemma sylowCard {n m : ℕ} (hg : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ n :=
  (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hg hm).1 P

/-- The number of Sylow subgroups is the index of the normaliser of one. -/
lemma normaliserCard (P : Sylow p G) :
    Nat.card (Sylow p G) * Nat.card (normalizer (P : Set G)) = Nat.card G := by
  rw [P.card_eq_index_normalizer, index_mul_card]

/-- A single Sylow subgroup is normal. -/
lemma normalOfOne (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact P.normal_of_subsingleton

/-- In a simple group a prime divisor whose power is not the whole order has several
Sylow subgroups. -/
lemma severalOfSimple [IsSimpleGroup G] (hp : p ∣ Nat.card G)
    (hne : ∀ P : Sylow p G, Nat.card P ≠ Nat.card G) : 1 < Nat.card (Sylow p G) := by
  have pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  by_contra h
  have one : Nat.card (Sylow p G) = 1 := by omega
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have := normalOfOne one P
  rcases (normalOfOne one P).eq_bot_or_eq_top with e | e
  · exact P.ne_bot_of_dvd_card hp e
  · exact hne P (by
      have := congrArg (fun H : Subgroup G => Nat.card H) e
      simpa using this)

/-- An element whose order is a power of `p` lies in some Sylow subgroup. -/
lemma memSome {g : G} {k : ℕ} (hg : orderOf g = p ^ k) : ∃ P : Sylow p G, g ∈ P := by
  have hz : IsPGroup p (zpowers g) := IsPGroup.of_card (by rw [Nat.card_zpowers, hg])
  obtain ⟨P, hP⟩ := hz.exists_le_sylow
  exact ⟨P, hP (mem_zpowers g)⟩

/-- If there is one Sylow subgroup, it contains every element whose order is a power of `p`. -/
lemma memOnly (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) {g : G} {k : ℕ}
    (hg : orderOf g = p ^ k) : g ∈ P := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨Q, hQ⟩ := memSome hg
  rwa [Subsingleton.elim P Q]

/-- Sylow subgroups of prime order share only the identity, so they hold `n_p (p - 1)`
elements of order `p`. -/
lemma elementsOfOrder (hc : ∀ P : Sylow p G, Nat.card P = p) :
    {g : G | orderOf g = p}.ncard = Nat.card (Sylow p G) * (p - 1) := by
  classical
  have hp : p.Prime := Fact.out
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Sylow p G)
  have ord : ∀ (P : Sylow p G) (x : P), x ≠ 1 → orderOf (x : G) = p := by
    intro P x hx
    have d : orderOf x ∣ p := (orderOf_dvd_natCard x).trans (dvd_of_eq (hc P))
    rw [Subgroup.orderOf_coe]
    exact (hp.eq_one_or_self_of_dvd _ d).resolve_left (by simpa [orderOf_eq_one_iff] using hx)
  have gen : ∀ (P : Sylow p G) (g : G), g ∈ P → orderOf g = p → zpowers g = P := by
    intro P g hg ho
    apply Subgroup.eq_of_le_of_card_ge
    · exact zpowers_le.mpr hg
    · rw [Nat.card_zpowers, ho]; exact (hc P).le
  let f : (Σ P : Sylow p G, {x : P // x ≠ 1}) → {g : G | orderOf g = p} :=
    fun s => ⟨s.2.1, ord s.1 s.2.1 s.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨P, ⟨⟨x, hx⟩, hx1⟩⟩ ⟨Q, ⟨⟨y, hy⟩, hy1⟩⟩ h
      have e : x = y := congrArg (fun s : {g : G | orderOf g = p} => (s : G)) h
      subst e
      have ho : orderOf x = p := ord P ⟨x, hx⟩ hx1
      have PQ : P = Q := Sylow.ext ((gen P x hx ho).symm.trans (gen Q x hy ho))
      subst PQ
      rfl
    · rintro ⟨g, hg⟩
      have hg' : orderOf g = p := hg
      obtain ⟨P, hP⟩ := memSome (p := p) (k := 1) (by simpa using hg')
      refine ⟨⟨P, ⟨⟨g, hP⟩, ?_⟩⟩, rfl⟩
      intro h
      have : g = 1 := congrArg Subtype.val h
      rw [this, orderOf_one] at hg'
      exact hp.one_lt.ne hg'
  have each : ∀ P : Sylow p G, Nat.card {x : P // x ≠ 1} = p - 1 := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hc P)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma,
    Finset.sum_congr rfl (fun P _ => each P), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- A simple group loses nothing when it moves the cosets of a proper subgroup. -/
lemma cosetsFaithful [IsSimpleGroup G] (H : Subgroup G) (h : 1 < H.index) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← normalCore_eq_ker]
  refine H.normalCore_normal.eq_bot_or_eq_top.resolve_right fun e => ?_
  have : H = ⊤ := top_le_iff.mp (e ▸ H.normalCore_le)
  rw [this, index_top] at h
  exact lt_irrefl _ h

/-- So its order divides the number of permutations of these cosets. -/
lemma dvdFactorial [IsSimpleGroup G] (H : Subgroup G) (h : 1 < H.index) :
    Nat.card G ∣ H.index.factorial := by
  have d := Subgroup.card_dvd_of_injective _ (cosetsFaithful H h)
  rwa [Nat.card_perm, ← index_eq_card] at d

/-- The same for the Sylow subgroups, moved by conjugation. -/
lemma sylowDvdFactorial [IsSimpleGroup G] (h : 1 < Nat.card (Sylow p G)) :
    Nat.card G ∣ (Nat.card (Sylow p G)).factorial := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  rw [P.card_eq_index_normalizer] at h ⊢
  exact dvdFactorial _ h

/-- A simple group with more than two elements acts on cosets by even permutations. -/
lemma cosetsEven [IsSimpleGroup G] (h2 : 2 < Nat.card G) (H : Subgroup G)
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (g : G) :
    MulAction.toPermHom G (G ⧸ H) g ∈ alternatingGroup (G ⧸ H) := by
  let s := (Equiv.Perm.sign (α := G ⧸ H)).comp (MulAction.toPermHom G (G ⧸ H))
  rcases (inferInstance : s.ker.Normal).eq_bot_or_eq_top with e | e
  · have d := Subgroup.card_dvd_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp e)
    have c : Nat.card ℤˣ = 2 := by simp
    rw [c] at d
    exact absurd (Nat.le_of_dvd two_pos d) (by omega)
  · have : g ∈ s.ker := e ▸ mem_top g
    exact Equiv.Perm.mem_alternatingGroup.mpr this

end Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
