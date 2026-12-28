import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A simple group acts by even permutations

The action of a non-abelian simple group on the cosets of a subgroup of finite index greater than
one, or on its Sylow subgroups, is faithful and consists of even permutations. The two proofs differ
in the reason why every homomorphism to `{1, -1}` is trivial.
-/

namespace Arche.Lessons.Catalogue.Sylow.SimpleInAlternating

open Subgroup Equiv
open scoped commutatorElement

/-- The action of `G` on the `n` elements of `X` is faithful; for every numbering of `X` it is a
homomorphism to `S_n` that is injective and whose values are even; and `|G|` divides `n!/2`. -/
def EvenAction (G X : Type*) [Group G] [MulAction G X] (n : ℕ) : Prop :=
  Function.Injective (MulAction.toPermHom G X) ∧ Nonempty (X ≃ Fin n) ∧
  (∀ e : X ≃ Fin n, ∃ f : G →* alternatingGroup (Fin n), Function.Injective f ∧
    ∀ g x, (f g : Perm (Fin n)) (e x) = e (g • x)) ∧
  Nat.card G ∣ n.factorial / 2

variable {G : Type*} [Group G]

/-- A non-trivial action of a simple group is faithful, because the kernel is normal and not `G`. -/
lemma faithful [IsSimpleGroup G] {X : Type*} [MulAction G X] (move : ∃ (g : G) (x : X), g • x ≠ x) :
    Function.Injective (MulAction.toPermHom G X) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun h => ?_
  obtain ⟨g, x, hx⟩ := move
  have hg : g ∈ (MulAction.toPermHom G X).ker := h ▸ mem_top g
  exact hx (Equiv.congr_fun (MonoidHom.mem_ker.1 hg) x)

/-- If every homomorphism to `{1, -1}` is trivial, the composite with the sign is. -/
lemma evenAction [IsSimpleGroup G] (triv : ∀ (s : G →* ℤˣ) (g : G), s g = 1) {X : Type*}
    [MulAction G X] {n : ℕ} (hn : 1 < n) (hX : Nat.card X = n)
    (move : ∃ (g : G) (x : X), g • x ≠ x) : EvenAction G X n := by
  have inj := faithful move
  have all : ∀ e : X ≃ Fin n, ∃ f : G →* alternatingGroup (Fin n), Function.Injective f ∧
      ∀ g x, (f g : Perm (Fin n)) (e x) = e (g • x) := by
    intro e
    let p : G →* Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
    have hp : ∀ g x, p g (e x) = e (g • x) := by
      intro g x
      change e (g • e.symm (e x)) = _
      rw [e.symm_apply_apply]
    refine ⟨p.codRestrict _ fun g => Perm.mem_alternatingGroup.2 (triv (Perm.sign.comp p) g),
      fun g h hgh => inj (Equiv.ext fun x => e.injective ?_), hp⟩
    have := congrArg (fun u : alternatingGroup (Fin n) => (u : Perm (Fin n)) (e x)) hgh
    change p g (e x) = p h (e x) at this
    rw [hp, hp] at this
    exact this
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  let e : X ≃ Fin n := Finite.equivFinOfCardEq hX
  refine ⟨inj, ⟨e⟩, all, ?_⟩
  obtain ⟨f, hf, -⟩ := all e
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have d := card_dvd_of_injective f hf
  rwa [nat_card_alternatingGroup, Nat.card_fin] at d

/-- Some element moves some coset of a proper subgroup. -/
lemma moves_cosets (H : Subgroup G) (h : 1 < H.index) : ∃ (g : G) (x : G ⧸ H), g • x ≠ x := by
  have hne : H ≠ ⊤ := by rintro rfl; rw [index_top] at h; omega
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra! a
    exact hne ((eq_top_iff' H).2 a)
  refine ⟨g, ((1 : G) : G ⧸ H), fun e => hg ?_⟩
  have e : ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := e
  rw [mul_one] at e
  have := QuotientGroup.eq.1 e.symm
  simpa using this

/-- If there are several Sylow subgroups, some element moves one, because they are conjugate. -/
lemma moves_sylow {p : ℕ} [Fact p.Prime] (h : 1 < Nat.card (Sylow p G)) :
    ∃ (g : G) (P : Sylow p G), g • P ≠ P := by
  have : Finite (Sylow p G) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨P, Q, hPQ⟩ := (Finite.one_lt_card_iff_nontrivial.1 h).exists_pair_ne
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  exact ⟨g, P, fun e => hPQ (e.symm.trans hg)⟩

/-- In a finite non-abelian simple group there are several Sylow `p`-subgroups for every prime
divisor `p` of the order. -/
lemma several [IsSimpleGroup G] [Finite G] (nonab : ∃ a b : G, a * b ≠ b * a) (p : ℕ)
    [hp : Fact p.Prime] (hd : p ∣ Nat.card G) : 1 < Nat.card (Sylow p G) := by
  by_contra h
  have pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have one : Nat.card (Sylow p G) = 1 := by omega
  have P : Sylow p G := default
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 one).1
  have nP : (P : Subgroup G).Normal := P.normal_of_subsingleton
  rcases nP.eq_bot_or_eq_top with e | e
  · exact P.ne_bot_of_dvd_card hd e
  · -- a group of prime power order has a centre, and a simple one would then be abelian
    have pG : IsPGroup p G := by
      have := P.isPGroup
      rw [e] at this
      exact this.of_equiv topEquiv
    have : Nontrivial (center G) := pG.center_nontrivial
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with c | c
    · exact (nontrivial_iff_ne_bot _).1 this c
    · obtain ⟨a, b, hab⟩ := nonab
      exact hab ((mem_center_iff.1 (c ▸ mem_top b) a))

/-- The statement: parts 1 and 2, the remark that all Sylow numbers exceed `1`, the test for an
order `p ^ a * m`. -/
def Claim (G : Type*) [Group G] : Prop :=
  (∀ H : Subgroup G, 1 < H.index → EvenAction G (G ⧸ H) H.index) ∧
  (∀ p : ℕ, p.Prime → 1 < Nat.card (Sylow p G) →
    EvenAction G (Sylow p G) (Nat.card (Sylow p G))) ∧
  (Finite G → ∀ p : ℕ, p.Prime → p ∣ Nat.card G → 1 < Nat.card (Sylow p G)) ∧
  (∀ p a m : ℕ, p.Prime → 0 < a → ¬ p ∣ m →
    (∀ k, 1 < k → k ∣ m → k % p = 1 → ¬ p ^ a * m ∣ k.factorial / 2) → Nat.card G ≠ p ^ a * m)

lemma claim [IsSimpleGroup G] (nonab : ∃ a b : G, a * b ≠ b * a)
    (triv : ∀ (s : G →* ℤˣ) (g : G), s g = 1) : Claim G := by
  have part2 : ∀ p : ℕ, p.Prime → 1 < Nat.card (Sylow p G) →
      EvenAction G (Sylow p G) (Nat.card (Sylow p G)) := by
    intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    exact evenAction triv h rfl (moves_sylow h)
  refine ⟨fun H h => evenAction triv h (index_eq_card H).symm (moves_cosets H h), part2,
    fun _ p hp hd => ?_, fun p a m hp ha hm test hG => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact several nonab p hd
  · have : Fact p.Prime := ⟨hp⟩
    have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
    have : Finite G := Nat.finite_of_card_ne_zero
      (by rw [hG]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) m0)
    have sev := several nonab p (hG ▸ dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') m)
    have P : Sylow p G := default
    have cP : Nat.card (P : Subgroup G) = p ^ a := by
      have h := P.card_eq_multiplicity
      rw [hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0] at h
      simpa [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm] using h
    have iP : (P : Subgroup G).index = m := by
      have h := (P : Subgroup G).card_mul_index
      rw [cP, hG] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h
    have c : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
    rw [Nat.mod_eq_of_lt hp.one_lt] at c
    exact test _ sev (iP ▸ P.card_dvd_index) c (hG ▸ (part2 p hp sev).2.2.2)

/-- The word "non-abelian" cannot be dropped: the group of order `2` is simple, its trivial subgroup
has index `2`, and `2` does not divide `2!/2`. -/
theorem nonabelian_needed : ∃ (G : Type) (_ : Group G) (_ : IsSimpleGroup G) (H : Subgroup G),
    1 < H.index ∧ ¬ Nat.card G ∣ H.index.factorial / 2 := by
  have c : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Multiplicative (ZMod 2), inferInstance, isSimpleGroup_of_prime_card c, ⊥, ?_⟩
  rw [index_bot, c]
  decide

/-- Every homomorphism from `G` to `{1, -1}` is trivial, by the index of its kernel. -/
lemma trivial_by_kernel [IsSimpleGroup G] (nonab : ∃ a b : G, a * b ≠ b * a) (s : G →* ℤˣ)
    (g : G) : s g = 1 := by
  have d : s.ker.index ∣ 2 := by
    rw [index_ker]
    have := card_subgroup_dvd_card s.range
    rwa [show Nat.card ℤˣ = 2 by simp] at this
  have top : s.ker = ⊤ := by
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · exact index_eq_one.1 h
    · refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker).resolve_left fun e => ?_
      -- then `G` would have two elements and be abelian
      rw [e, index_bot] at h
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have cyc : IsCyclic G := isCyclic_of_prime_card h
      obtain ⟨a, b, hab⟩ := nonab
      exact hab ((IsCyclic.commGroup (α := G)).mul_comm a b)
  exact MonoidHom.mem_ker.1 (top ▸ mem_top g)

/-- Every homomorphism from `G` to `{1, -1}` is trivial, because `G` is its own derived subgroup. -/
lemma trivial_by_commutators [IsSimpleGroup G] (nonab : ∃ a b : G, a * b ≠ b * a) (s : G →* ℤˣ)
    (g : G) : s g = 1 := by
  have perfect : commutator G = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G)).resolve_left
      fun e => ?_
    obtain ⟨a, b, hab⟩ := nonab
    have h : ⁅a, b⁆ ∈ commutator G := commutator_mem_commutator (mem_top a) (mem_top b)
    rw [e, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact hab h
  have le : commutator G ≤ s.ker := Group.Abelianization.commutator_le_ker s
  exact MonoidHom.mem_ker.1 (le (perfect ▸ mem_top g))

/-- Atom: `grp.sylow.simple-embeds-in-alternating.proof-sign-of-the-action`. -/
theorem signOfTheAction [IsSimpleGroup G] (nonab : ∃ a b : G, a * b ≠ b * a) : Claim G :=
  claim nonab (trivial_by_kernel nonab)

/-- Atom: `grp.sylow.simple-embeds-in-alternating.proof-perfect-group`. -/
theorem perfectGroup [IsSimpleGroup G] (nonab : ∃ a b : G, a * b ≠ b * a) : Claim G :=
  claim nonab (trivial_by_commutators nonab)

end Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
