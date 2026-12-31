import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup

abbrev S3 := Perm (Fin 3)
abbrev C2 := Multiplicative (ZMod 2)

def σ : S3 := c[0, 1, 2]
def aC : C2 := Multiplicative.ofAdd 1
def xGen : S3 × C2 := (σ, 1)
def yGen : S3 × C2 := (1, aC)
def gGen : S3 × C2 := (σ, aC)
def M : Subgroup (S3 × C2) := closure {xGen, yGen}
def listed : Set (S3 × C2) := {1, (σ, 1), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)}

lemma isThreeCycle_σ : IsThreeCycle σ := by decide

lemma σ_mem_A3 : σ ∈ alternatingGroup (Fin 3) :=
  IsThreeCycle.mem_alternatingGroup isThreeCycle_σ

lemma orderOf_σ : orderOf σ = 3 := isThreeCycle_σ.orderOf

lemma orderOf_aC : orderOf aC = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm hmpos
    interval_cases m <;> decide

lemma aC_ne_one : aC ≠ 1 := fun h => by
  have := congrArg orderOf h
  simp [orderOf_aC] at this

lemma σ_ne_one : σ ≠ 1 := isThreeCycle_σ.ne_one

lemma σ_pow_two_ne_one : σ ^ 2 ≠ 1 := by
  intro h
  have := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_σ] at this
  omega

lemma σ_ne_σ_pow_two : σ ≠ σ ^ 2 := by
  intro h
  have : σ ^ 2 = σ ^ 1 := by simpa using h.symm
  have : σ ^ (2 - 1) = 1 := pow_injective_of_lt_orderOf (by omega) (by simp [orderOf_σ]) this
  simp at this

lemma commute_gens : Commute xGen yGen := by
  unfold xGen yGen Commute Semiconj
  simp

lemma xGen_pow (i : ℕ) : xGen ^ i = (σ ^ i, 1) := by
  simp [xGen]

lemma yGen_pow (j : ℕ) : yGen ^ j = (1, aC ^ j) := by
  simp [yGen]

lemma xGen_mul_yGen : xGen * yGen = gGen := by
  simp [xGen, yGen, gGen]

lemma gGen_eq : gGen = xGen * yGen := xGen_mul_yGen.symm

lemma listed_distinct : listed.ncard = 6 := by
  unfold listed
  -- six explicit pairs; first components are the three distinct powers of σ, second are 1 and aC
  have hσ : ({1, σ, σ ^ 2} : Finset S3).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [σ_pow_two_ne_one]
    · simp [σ_ne_one, σ_ne_σ_pow_two]
  -- evaluate the set by decide on the finite type
  native? -- placeholder, will replace
  sorry

end Trial
