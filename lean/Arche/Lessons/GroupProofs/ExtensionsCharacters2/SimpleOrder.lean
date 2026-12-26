import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.SimpleOrder
open Subgroup Module

/-- The automorphisms of an abelian group of exponent `p` are the invertible linear maps over `𝔽_p`. -/
def autEquiv (p : ℕ) (A : Type*) [CommGroup A] [Module (ZMod p) (Additive A)] :
    MulAut A ≃ (Additive A →ₗ[ZMod p] Additive A)ˣ where
  toFun f :=
    ⟨(MulEquiv.toAdditive f).toAddMonoidHom.toZModLinearMap p,
      (MulEquiv.toAdditive f⁻¹).toAddMonoidHom.toZModLinearMap p,
      LinearMap.ext fun x => f.apply_symm_apply x, LinearMap.ext fun x => f.symm_apply_apply x⟩
  invFun u := MulEquiv.toAdditive.symm
    { toFun := u.1
      invFun := u.2
      left_inv := fun x => LinearMap.congr_fun u.inv_mul x
      right_inv := fun x => LinearMap.congr_fun u.mul_inv x
      map_add' := u.1.map_add }
  left_inv _ := rfl
  right_inv _ := Units.ext rfl

/-- The invertible linear maps of a space with `p²` elements over `𝔽_p`: a basis has two elements, and
`|GL₂(𝔽_p)| = (p² - 1)(p² - p)`. -/
lemma card_plane (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    (hV : Nat.card V = p ^ 2) : Nat.card (V →ₗ[ZMod p] V)ˣ = p * (p - 1) ^ 2 * (p + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
  have dim : finrank (ZMod p) V = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [Nat.card_zmod, hV] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  let b := finBasisOfFinrankEq (ZMod p) V dim
  rw [Nat.card_congr (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toEquiv]
  have card := Matrix.card_GL_field (𝔽 := ZMod p) 2
  rw [Fin.prod_univ_two, ZMod.card] at card
  refine card.trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have e1 : (m + 1) ^ 2 - (m + 1) ^ ((0 : Fin 2) : ℕ) = m * (m + 2) := by
    simp only [Fin.val_zero, pow_zero]
    exact Nat.sub_eq_of_eq_add (by ring)
  have e2 : (m + 1) ^ 2 - (m + 1) ^ ((1 : Fin 2) : ℕ) = (m + 1) * m := by
    simp only [Fin.val_one, pow_one]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, Nat.add_sub_cancel]
  ring

/-- An abelian group of order `p²` that is not cyclic is a plane over `𝔽_p`, and its automorphism group has
the order of `GL₂(𝔽_p)`. -/
lemma card_aut (p : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] (hA : Nat.card A = p ^ 2)
    (nc : ¬IsCyclic A) : Nat.card (MulAut A) = p * (p - 1) ^ 2 * (p + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  -- by Lagrange every element has order `1`, `p` or `p²`, and `p²` would make `A` cyclic
  have kill (a : A) : a ^ p = 1 := by
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp (hA ▸ orderOf_dvd_natCard a)
    have : k ≠ 2 := by
      rintro rfl
      exact nc (isCyclic_of_orderOf_eq_card a (e.trans hA.symm))
    rw [← orderOf_dvd_iff_pow_eq_one, e]
    exact (pow_dvd_pow p (by omega : k ≤ 1)).trans (by rw [pow_one])
  let mod : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule fun a => kill a.toMul
  exact (Nat.card_congr (autEquiv p A)).trans (card_plane p (Additive A) hA)

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Step 1: a non-abelian simple group whose order is divisible by `p` has no normal `p`-complement. -/
lemma no_complement [IsSimpleGroup G] (nonab : ¬∀ a b : G, a * b = b * a) (hp : p ∣ Nat.card G)
    (P : Sylow p G) (K : Subgroup G) [K.Normal] : ¬IsComplement' K P := by
  intro compl
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with rfl | rfl
  · -- `G` is a `p`-group, so its centre is not trivial and is everything
    have top : (P : Subgroup G) = ⊤ := isComplement'_bot_left.mp compl
    have pG : IsPGroup p G := by
      have := P.isPGroup
      rw [top] at this
      exact this.of_equiv Subgroup.topEquiv
    have := pG.center_nontrivial
    have all : center G = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_left
      fun h => (Subgroup.nontrivial_iff_ne_bot _).mp this h
    exact nonab fun a b => ((mem_center_iff.mp (all ▸ mem_top a : a ∈ center G)) b).symm
  · have bot : (P : Subgroup G) = ⊥ := isComplement'_top_left.mp compl
    have := P.dvd_card_of_dvd_card hp
    rw [bot, Subgroup.card_bot] at this
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp this)

/-- Step 3: if the Sylow subgroup for the smallest prime `p` has order `p²`, then `p = 2` and `3 ∣ |G|`. -/
lemma square [IsSimpleGroup G] (nonab : ¬∀ a b : G, a * b = b * a) (hp : p ∣ Nat.card G)
    (least : ∀ q, q.Prime → q ∣ Nat.card G → p ≤ q) (P : Sylow p G) (nc : ¬IsCyclic P)
    (hP : Nat.card P = p ^ 2) : p = 2 ∧ 3 ∣ Nat.card G := by
  have pp : p.Prime := Fact.out
  have comm := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have PC : (P : Subgroup G) ≤ C := le_centralizer (P : Subgroup G)
  have PN : (P : Subgroup G) ≤ N := le_normalizer
  -- `[N : C] > 1` by Burnside's theorem
  have ne : C.relIndex N ≠ 1 := fun h =>
    no_complement nonab hp P _ (MonoidHom.ker_transferSylow_isComplement' P (relIndex_eq_one.mp h))
  obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd ne
  -- `N/C` embeds in `Aut(P)`
  have embeds : C.relIndex N ∣ Nat.card (MulAut P) := by
    have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (P : Subgroup G).normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at key
  let grp : CommGroup P := { (inferInstance : Group P) with mul_comm := comm.is_comm.comm }
  have order : Nat.card (MulAut P) = p * (p - 1) ^ 2 * (p + 1) := card_aut p P hP nc
  -- `[N : C]` divides `[N : P]`, which divides `[G : P]`
  have index : C.relIndex N ∣ (P : Subgroup G).index :=
    (relIndex_dvd_of_le_left N PC).trans (relIndex_dvd_index_of_le PN)
  have qp : q ≠ p := by
    rintro rfl
    exact P.not_dvd_index (dvd.trans index)
  have qG : q ∣ Nat.card G := (dvd.trans index).trans (index_dvd_card _)
  have lt : p < q := lt_of_le_of_ne (least q hq qG) qp.symm
  have succ : q ∣ p + 1 := by
    have h := dvd.trans (order ▸ embeds)
    rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq pp).mp h) qp
      · have := Nat.le_of_dvd (by have := pp.two_le; omega) (hq.dvd_of_dvd_pow h)
        omega
    · exact h
  have eq : q = p + 1 := by
    have := Nat.le_of_dvd (by omega) succ
    omega
  -- one of the primes `p` and `p + 1` is even
  have two : p = 2 := by
    rcases Nat.even_or_odd p with h | h
    · exact (Nat.Prime.even_iff pp).mp h
    · have := (Nat.Prime.even_iff hq).mp (eq ▸ h.add_one)
      have := pp.two_le
      omega
  exact ⟨two, by rw [eq, two] at qG; exact qG⟩

/-- Certifies `grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2`. The last clause is the
remark that for `p = 2` the order is divisible by `8` or by `12`. -/
theorem order_restriction (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (nonab : ¬∀ a b : G, a * b = b * a) (p : ℕ) (pp : p.Prime) (hp : p ∣ Nat.card G)
    (least : ∀ q, q.Prime → q ∣ Nat.card G → p ≤ q) :
    (p ^ 3 ∣ Nat.card G ∨ (p = 2 ∧ 12 ∣ Nat.card G)) ∧ (12 ∣ Nat.card G ∨ p ^ 3 ∣ Nat.card G) ∧
    (p = 2 → 8 ∣ Nat.card G ∨ 12 ∣ Nat.card G) := by
  have main : p ^ 3 ∣ Nat.card G ∨ (p = 2 ∧ 12 ∣ Nat.card G) := by
    have : Fact p.Prime := ⟨pp⟩
    let P : Sylow p G := default
    obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
    have PG : p ^ a ∣ Nat.card G := ha ▸ card_subgroup_dvd_card (P : Subgroup G)
    -- Step 2: `P` is not cyclic
    have minFac : (Nat.card G).minFac = p :=
      le_antisymm (Nat.minFac_le_of_dvd pp.two_le hp)
        (least _ (Nat.minFac_prime fun h => pp.one_lt.ne' (Nat.dvd_one.mp (h ▸ hp))) (Nat.minFac_dvd _))
    have nc : ¬IsCyclic P := fun h => no_complement nonab hp P _ (h.isComplement' minFac)
    have a0 : a ≠ 0 := by
      rintro rfl
      have := P.dvd_card_of_dvd_card hp
      rw [ha, pow_zero] at this
      exact pp.one_lt.ne' (Nat.dvd_one.mp this)
    have a1 : a ≠ 1 := by
      rintro rfl
      exact nc (isCyclic_of_prime_card (p := p) (by rw [ha, pow_one]))
    by_cases a2 : a = 2
    · subst a2
      obtain ⟨rfl, three⟩ := square nonab hp least P nc ha
      exact .inr ⟨rfl, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) PG three⟩
    · exact .inl ((pow_dvd_pow p (by omega)).trans PG)
  refine ⟨main, main.symm.imp_left And.right, ?_⟩
  rintro rfl
  exact main.imp id And.right

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.SimpleOrder
