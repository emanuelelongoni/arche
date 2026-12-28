import Arche.Lessons.Astra.ClaimsSmallGroups1.Clock

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Thirty

open Clock

variable {m : ℕ} {G : Type*} [Group G]

/-- The semidirect action has order dividing both n and φ(n). -/
theorem calm [Finite G] (sf : Squarefree (Nat.card G))
    (cp : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  obtain ⟨N, H, φ, e, hH, hN, cop⟩ :=
    isZGroup_iff_exists_mulEquiv.mp (IsZGroup.of_squarefree sf)
  have he : φ = 1 := by
    apply MonoidHom.range_eq_bot_iff.mp
    apply Subgroup.card_eq_one.mp
    apply Nat.eq_one_of_dvd_coprimes cp
    · exact (Subgroup.card_range_dvd φ).trans H.card_subgroup_dvd_card
    · have h := φ.range.card_subgroup_dvd_card
      rw [hN.card_mulAut] at h
      exact h.trans (Nat.totient_dvd_of_dvd N.card_subgroup_dvd_card)
  subst φ
  have : IsCyclic (N × H) := Group.isCyclic_prod_iff.mpr ⟨hN, hH, cop⟩
  let f := (e.trans SemidirectProduct.mulEquivProd).symm
  exact isCyclic_of_surjective f f.surjective

abbrev Choice (m : ℕ) := {u : ZMod m // u ^ 2 = 1}

def rule (t : Choice m) : Rule m := ⟨t.val, 0, by rw [← pow_two]; exact t.property, mul_zero _⟩

abbrev Model (t : Choice m) := Pair (rule t)

def Realizes (a b : G) (t : Choice m) : Prop :=
  orderOf a = m ∧ orderOf b = 2 ∧ b * a * b⁻¹ = a ^ t.val.val

variable [NeZero m]

theorem model_realizes (t : Choice m) : Realizes (Pair.a (rule t)) (Pair.b (rule t)) t := by
  refine ⟨Pair.a_order _, orderOf_eq_prime ?_ ?_, Pair.conjugate _⟩
  · rw [Pair.square]
    simp [rule]
  · intro h
    apply Pair.outside (rule t)
    rw [h]
    exact Subgroup.one_mem _

theorem realizes [Finite G] (size : Nat.card G = 2 * m)
    (odd : Odd m) (sf : Squarefree m) (cp : m.Coprime m.totient) :
    ∃ (t : Choice m) (a b : G), Realizes a b t := by
  obtain ⟨H, hN, _, hH⟩ := half_of_a_group size odd
  have : IsCyclic H := calm (by rwa [hH]) (by rwa [hH])
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := H)
  let a := (u : G)
  have ha : orderOf a = m := (Subgroup.orderOf_coe u).trans
    ((orderOf_eq_card_of_forall_mem_zpowers hu).trans hH)
  have he : Subgroup.zpowers a = H :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.property)
      (by rw [Nat.card_zpowers, ha, hH])
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [size]; exact dvd_mul_right _ _)
  have conj : b * a * b⁻¹ ∈ Subgroup.zpowers a := by
    rw [he]
    exact hN.conj_mem a u.property b
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at conj
  obtain ⟨n, hn⟩ := conj
  have hc : b * a * b⁻¹ = a ^ (n : ZMod m).val := by
    rw [← hn, pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hs : b ^ 2 = a ^ (0 : ZMod m).val := by
    rw [ZMod.val_zero, pow_zero, ← hb, pow_orderOf_eq_one]
  exact ⟨⟨n, (necessary a b n 0 ha hc hs).1⟩, a, b, ha, hb, hc⟩

#check Fintype.card_subtype
#check Finite.equivFinOfCardEq
