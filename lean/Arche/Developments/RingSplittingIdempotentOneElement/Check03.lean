import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.Finite

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check03

/-- The multiples of `d` in `ℤ/42`. -/
def multiples (d : ZMod 42) : Ideal (ZMod 42) := Ideal.span {d}

theorem mem_multiples (d x : ZMod 42) : x ∈ multiples d ↔ ∃ k, k * d = x :=
  Ideal.mem_span_singleton'

/-- One row of the table: `e` is the only element of `I` that is an identity on `I`,
`I` has a complement, and every complement of `I` has `n` elements. -/
def Row (I : Ideal (ZMod 42)) (e : ZMod 42) (n : ℕ) : Prop :=
  (e ∈ I ∧ ∀ x ∈ I, e * x = x) ∧
  (∀ e' ∈ I, (∀ x ∈ I, e' * x = x) → e' = e) ∧
  (∃ J : Ideal (ZMod 42), I ⊔ J = ⊤ ∧ I ⊓ J = ⊥) ∧
  (∀ J : Ideal (ZMod 42), I ⊔ J = ⊤ → I ⊓ J = ⊥ → Nat.card J = n)

theorem row (d e : ZMod 42) (n : ℕ) (hmem : ∃ k, k * d = e) (hid : e * d = d)
    (hcard : Fintype.card {r : ZMod 42 // r * e = 0} = n) :
    Row (multiples d) e n := by
  have he : e ∈ multiples d := (mem_multiples d e).mpr hmem
  have act : ∀ x ∈ multiples d, e * x = x := by
    intro x hx
    obtain ⟨k, rfl⟩ := (mem_multiples d x).mp hx
    rw [mul_left_comm, hid]
  have idem : e * e = e := act e he
  refine ⟨⟨he, act⟩, fun e' he' act' => ?_, ?_, ?_⟩
  · calc e' = e * e' := (act e' he').symm
      _ = e' * e := mul_comm _ _
      _ = e := act' e he
  · refine ⟨Ideal.span {1 - e}, ?_, ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have h : e + (1 - e) ∈ multiples d ⊔ Ideal.span {1 - e} :=
        Submodule.add_mem_sup he (Ideal.mem_span_singleton_self _)
      rwa [add_sub_cancel] at h
    · rw [eq_bot_iff]
      intro x hx
      obtain ⟨hI, hJ⟩ := Submodule.mem_inf.mp hx
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hJ
      rw [Ideal.mem_bot, ← act x hI, ← ha, mul_left_comm, mul_sub, mul_one, idem, sub_self,
        mul_zero]
  · intro J hsup hinf
    have zero : ∀ z : ZMod 42, z ∈ multiples d → z ∈ J → z = 0 := by
      intro z hzI hzJ
      have : z ∈ multiples d ⊓ J := ⟨hzI, hzJ⟩
      rwa [hinf, Ideal.mem_bot] at this
    have memJ : ∀ r : ZMod 42, r ∈ J ↔ r * e = 0 := by
      intro r
      constructor
      · intro hr
        exact zero _ (Ideal.mul_mem_left _ r he) (J.mul_mem_right e hr)
      · intro hr
        have h1 : (1 : ZMod 42) ∈ multiples d ⊔ J := by rw [hsup]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
        have hbe : b * e = 0 := zero _ (Ideal.mul_mem_left _ b he) (J.mul_mem_right e hb)
        have hae : a = e := by
          have : e * (a + b) = e := by rw [hab, mul_one]
          rwa [mul_add, act a ha, mul_comm e b, hbe, add_zero] at this
        have : r * (a + b) = r := by rw [hab, mul_one]
        rw [mul_add, hae, hr, zero_add] at this
        rw [← this]
        exact J.mul_mem_left r hb
    rw [Nat.card_congr (Equiv.subtypeEquivRight memJ), Nat.card_eq_fintype_card, hcard]

/-- The four rows of the table: for the multiples of `2, 6, 7, 14` the identity is
`22, 36, 7, 28` and the complement has `2, 6, 7, 14` elements. -/
theorem certificate :
    Row (multiples 2) 22 2 ∧ Row (multiples 6) 36 6 ∧
    Row (multiples 7) 7 7 ∧ Row (multiples 14) 28 14 :=
  ⟨row 2 22 2 (by decide) (by decide) (by decide),
    row 6 36 6 (by decide) (by decide) (by decide),
    row 7 7 7 (by decide) (by decide) (by decide),
    row 14 28 14 (by decide) (by decide) (by decide)⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Check03
