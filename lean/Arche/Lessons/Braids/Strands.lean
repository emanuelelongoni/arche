import Arche.Lessons.Braids.Centre
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic

/-! # Can the number of strands be read off? -/

namespace Arche.Lessons.Braids.Strands

open Garside Centre Simple

variable {n : ℕ}

/-! ### Step 1: small cases -/

lemma commutative_one_two (h : n ≤ 2) (a b : Braid n) : a * b = b * a := by
  interval_cases n
  · have t (b : Braid 0) : b = 1 := by
      induction b using braid_induction with
      | one => rfl
      | gen i => exact i.elim0
      | inv i => exact i.elim0
      | mul a b ha hb => rw [ha, hb, one_mul]
    rw [t a, t b]
  · have := centre.2.2.1
    exact Subsingleton.elim _ _
  · rw [gen_two a, gen_two b]
    exact (Commute.refl _).zpow_zpow _ _

/-- `B_n` is not abelian for `n ≥ 3`: the permutations of `σ₁` and `σ₂` do not commute. -/
lemma not_commutative (hn : 3 ≤ n) : ∃ a b : Braid n, a * b ≠ b * a := by
  refine ⟨σ ⟨0, by omega⟩, σ ⟨1, by omega⟩, fun h => ?_⟩
  have h := congrArg (p n) h
  rw [map_mul, map_mul, p_σ, p_σ] at h
  have h := congrArg Fin.val (congrArg (fun f : Equiv.Perm (Fin n) => f ⟨0, by omega⟩) h)
  simp [s_val] at h

lemma not_subsingleton (hn : 2 ≤ n) : ¬ Subsingleton (Braid n) := by
  intro h
  have := congrArg e (Subsingleton.elim (σ (n := n) ⟨0, by omega⟩) 1)
  simp at this

/-! ### Step 2: homomorphisms to abelian groups -/

lemma to_abelian {A : Type*} [CommGroup A] (f : Braid n →* A) : ∃ g : A, ∀ b, f b = g ^ e b := by
  -- all generators have the same image
  obtain ⟨g, hg⟩ : ∃ g : A, ∀ i, f (σ i) = g := by
    by_cases h : 0 < n - 1
    · refine ⟨f (σ ⟨0, h⟩), fun i => reach (fun i => f (σ i) = f (σ ⟨0, h⟩)) ⟨0, h⟩ rfl ?_ i⟩
      have near (i j : Fin (n - 1)) (c : i.val + 1 = j.val) : f (σ i) = f (σ j) := by
        have := congrArg f (σ_near i j c)
        simp only [map_mul] at this
        rw [mul_comm (f (σ j)) (f (σ i)), mul_assoc, mul_assoc] at this
        exact mul_left_cancel (mul_left_cancel this)
      rintro i j (c | c) hi
      · rw [← near i j c]; exact hi
      · rw [near j i c]; exact hi
    · exact ⟨1, fun i => absurd i.isLt (by omega)⟩
  refine ⟨g, fun b => ?_⟩
  induction b using braid_induction with
  | one => simp
  | gen i => simp [hg]
  | inv i => simp [hg]
  | mul a b ha hb => rw [map_mul, ha, hb, e_mul, zpow_add]

/-! ### Step 3: division by the centre -/

/-- The exponent sum modulo `n(n-1)` on `B_n/Z(B_n)`. -/
def eMod (hn : 3 ≤ n) :
    Braid n ⧸ Subgroup.center (Braid n) →* Multiplicative (ZMod (n * (n - 1))) :=
  QuotientGroup.lift _ ((AddMonoidHom.toMultiplicative (Int.castAddHom _)).comp (eHom n)) (by
    intro z hz
    rw [centre_eq hn] at hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [MonoidHom.mem_ker, map_zpow]
    have : (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (n * (n - 1))))).comp (eHom n)
        (Δ n ^ 2) = 1 := by
      change Multiplicative.ofAdd (((e (Δ n ^ 2) : ℤ)) : ZMod (n * (n - 1))) = 1
      rw [e_full, ← Nat.cast_mul, Int.cast_natCast, ZMod.natCast_self]; rfl
    rw [this, one_zpow])

lemma eMod_mk (hn : 3 ≤ n) (b : Braid n) :
    eMod hn (b : Braid n ⧸ Subgroup.center (Braid n)) = Multiplicative.ofAdd ((e b : ℤ) : ZMod _) :=
  rfl

/-- For `n ≥ 3` the largest abelian quotient of `B_n/Z(B_n)` is cyclic of the order `n(n-1)`; the
isomorphism is induced by the exponent sum. -/
lemma abelian_quotient (hn : 3 ≤ n) :
    Function.Bijective (Group.Abelianization.lift (eMod hn)) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    let f : Braid n →* Group.Abelianization (Braid n ⧸ Subgroup.center (Braid n)) :=
      Group.Abelianization.of.comp (QuotientGroup.mk' _)
    change f b = 1
    obtain ⟨g, hg⟩ := to_abelian f
    have h1 : g ^ ((n * (n - 1) : ℕ) : ℤ) = 1 := by
      have h2 : f (Δ n ^ 2) = 1 := by
        have : (QuotientGroup.mk' (Subgroup.center (Braid n))) (Δ n ^ 2) = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, centre_eq hn]
          exact Subgroup.mem_zpowers _
        change Group.Abelianization.of _ = 1
        rw [this, map_one]
      rw [hg, e_full] at h2
      exact_mod_cast h2
    have h3 : ((e b : ℤ) : ZMod (n * (n - 1))) = 0 := hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
    rw [hg, hk, zpow_mul, h1, one_zpow]
  · intro c
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective c.toAdd
    refine ⟨Group.Abelianization.of ((σ (n := n) ⟨0, by omega⟩ ^ k : Braid n) : _ ⧸ _), ?_⟩
    rw [Group.Abelianization.lift_apply_of, eMod_mk, e_zpow, e_σ, mul_one, hk]; rfl

lemma card_quotient (hn : 3 ≤ n) :
    Nat.card (Group.Abelianization (Braid n ⧸ Subgroup.center (Braid n))) = n * (n - 1) := by
  rw [Nat.card_eq_of_bijective _ (abelian_quotient hn)]
  exact Nat.card_zmod _

/-- `x.grp.braids.number-of-strands.solution`: isomorphic braid groups have the same number of
strands. -/
theorem numberOfStrands (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (φ : Braid m ≃* Braid n) : m = n := by
  have comm {m n : ℕ} (φ : Braid m ≃* Braid n) (hm : m ≤ 2) (hn : 3 ≤ n) : False := by
    obtain ⟨a, b, ne⟩ := not_commutative hn
    apply ne
    rw [← φ.apply_symm_apply a, ← φ.apply_symm_apply b, ← map_mul, commutative_one_two hm, map_mul]
  have triv {m n : ℕ} (φ : Braid m ≃* Braid n) (hm : m = 1) (hn : n = 2) : False := by
    subst hm
    have := centre.2.2.1
    exact not_subsingleton hn.ge φ.symm.injective.subsingleton
  rcases Nat.lt_or_ge 2 m with h1 | h1 <;> rcases Nat.lt_or_ge 2 n with h2 | h2
  · -- an isomorphism maps the centre to the centre
    have hc : (Subgroup.center (Braid m)).map φ = Subgroup.center (Braid n) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy := Subgroup.mem_center_iff.1 hy
        refine Subgroup.mem_center_iff.2 fun b => ?_
        have := congrArg φ (hy (φ.symm b))
        simpa using this
      · intro h
        have h := Subgroup.mem_center_iff.1 h
        refine ⟨φ.symm z, Subgroup.mem_center_iff.2 fun b => φ.injective ?_, φ.apply_symm_apply z⟩
        have := h (φ b)
        simpa using this
    have ψ := (QuotientGroup.congr _ _ φ hc).abelianizationCongr
    have := Nat.card_congr ψ.toEquiv
    rw [card_quotient h1, card_quotient h2] at this
    -- `x(x-1)` increases
    rcases lt_trichotomy m n with c | c | c
    · have := Nat.mul_lt_mul'' c (show m - 1 < n - 1 by omega); omega
    · exact c
    · have := Nat.mul_lt_mul'' c (show n - 1 < m - 1 by omega); omega
  · exact (comm φ.symm h2 h1).elim
  · exact (comm φ h1 h2).elim
  · by_contra ne
    rcases (by omega : (m = 1 ∧ n = 2) ∨ (n = 1 ∧ m = 2)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact triv φ a b
    · exact triv φ.symm a b

end Arche.Lessons.Braids.Strands
