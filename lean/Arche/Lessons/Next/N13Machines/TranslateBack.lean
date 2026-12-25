import Arche.Lessons.Next.N13Machines.Naming

/-! When a translation of names by a program can be turned round. -/
namespace Arche.Lessons.Next.N13Machines.TranslateBack
open Naming (chi chi_eq_one Dec dec_iff K_undec)
open Arche.Lessons.Undecidable.Halting (K)

/-- A search that ends for every `m` gives a total computable function, and it finds the least
number. -/
lemma search {h : ℕ → ℕ} (hc : Computable h) (hs : ∀ m, ∃ n, h n = m) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ m, IsLeast {n | h n = m} (g m) := by
  classical
  refine ⟨fun m => Nat.find (hs m), ?_, fun m =>
    ⟨Nat.find_spec (hs m), fun n hn => Nat.find_min' (hs m) hn⟩⟩
  have ht : Computable₂ fun m n : ℕ => decide (h n = m) :=
    Primrec.eq.decide.to_comp.comp (hc.comp Computable.snd) Computable.fst
  refine (Partrec.rfind ht.partrec₂).of_eq fun m => ?_
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, fun {k} hk => ?_⟩)
  · simpa using Nat.find_spec (hs m)
  · simpa using Nat.find_min (hs m) hk

/-- Step 1. If `μ` is bijective, the least `n` with `h n = m` exists for every `m`, and it is a
computable translation back. -/
theorem back {X : Type*} {ν μ : ℕ → X} (hν : ν.Surjective) (hμ : μ.Bijective) {h : ℕ → ℕ}
    (hc : Computable h) (hh : ∀ n, μ (h n) = ν n) :
    ∃ g : ℕ → ℕ, Computable g ∧ (∀ m, IsLeast {n | h n = m} (g m)) ∧ ∀ m, ν (g m) = μ m := by
  have hs : ∀ m, ∃ n, h n = m := fun m => by
    obtain ⟨n, hn⟩ := hν (μ m)
    exact ⟨n, hμ.injective ((hh n).trans hn)⟩
  obtain ⟨g, gc, gl⟩ := search hc hs
  refine ⟨g, gc, gl, fun m => ?_⟩
  have e : h (g m) = m := (gl m).1
  rw [← hh, e]

/-- The remainder modulo `2`, as a name of `0` or `1`. -/
def parity (n : ℕ) : Fin 2 := Fin.ofNat 2 n

open Classical in
/-- `1` on `S` and `0` elsewhere, as a name of `0` or `1`. -/
noncomputable def member (S : Set ℕ) (m : ℕ) : Fin 2 := if m ∈ S then 1 else 0

lemma member_eq_one {S : Set ℕ} {m : ℕ} : member S m = 1 ↔ m ∈ S := by
  unfold member; split_ifs with h <;> simp [h]

lemma member_eq_zero {S : Set ℕ} {m : ℕ} : member S m = 0 ↔ m ∉ S := by
  unfold member; split_ifs with h <;> simp [h]

lemma parity_eq_one {n : ℕ} : parity n = 1 ↔ n % 2 = 1 := by
  simp [parity, Fin.ext_iff]

lemma parity_eq_zero {n : ℕ} : parity n = 0 ↔ n % 2 = 0 := by
  simp [parity, Fin.ext_iff]

/-- A set that is not decidable is neither empty nor everything. -/
lemma proper {S : Set ℕ} (hS : ¬ Dec S) : (∃ a, a ∉ S) ∧ ∃ b, b ∈ S := by
  constructor
  · by_contra k
    push Not at k
    exact hS ((Computable.const 1).of_eq fun n => (chi_eq_one.mpr (k n)).symm)
  · by_contra k
    push Not at k
    exact hS ((Computable.const 0).of_eq fun n => by simp [chi, k n])

/-- Step 2, for any set `S` that is not decidable. -/
theorem no_way_back {S : Set ℕ} (hS : ¬ Dec S) :
    parity.Surjective ∧ (member S).Surjective ∧
    (∃ a b, a ∉ S ∧ b ∈ S ∧ Computable (fun n : ℕ => if n % 2 = 0 then a else b) ∧
      ∀ n : ℕ, member S (if n % 2 = 0 then a else b) = parity n) ∧
    ¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ m, parity (g m) = member S m := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := proper hS
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨fun i => ?_, fun i => ?_, ⟨a, b, ha, hb, ?_, fun n => ?_⟩, ?_⟩
  · rcases two i with rfl | rfl
    · exact ⟨0, parity_eq_zero.mpr rfl⟩
    · exact ⟨1, parity_eq_one.mpr rfl⟩
  · rcases two i with rfl | rfl
    · exact ⟨a, member_eq_zero.mpr ha⟩
    · exact ⟨b, member_eq_one.mpr hb⟩
  · exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const a) (Primrec.const b)).to_comp
  · split_ifs with h
    · rw [member_eq_zero.mpr ha, parity_eq_zero.mpr h]
    · rw [member_eq_one.mpr hb, parity_eq_one.mpr (by omega)]
  · rintro ⟨g, gc, hg⟩
    have hm : ∀ m, g m % 2 = 1 ↔ m ∈ S := fun m => by
      rw [← parity_eq_one, hg, member_eq_one]
    refine hS ((dec_iff S).mpr (ComputablePred.of_eq (p := fun m => g m % 2 = 1) ?_ hm))
    exact (Primrec.eq.decide.to_comp.comp ((Primrec.nat_mod.comp Primrec.id
      (Primrec.const 2)).to_comp.comp gc) (Computable.const 1)).computablePred

/-- x.logic.machines.translate-back.solution. Part (a) for all namings, with the least `n` found by
the search, and part (b) with the parity and the set `K` of the programs that stop on their own
number. -/
theorem solution :
    (∀ (X : Type*) (ν μ : ℕ → X) (h : ℕ → ℕ), ν.Surjective → μ.Bijective → Computable h →
      (∀ n, μ (h n) = ν n) →
      ∃ g : ℕ → ℕ, Computable g ∧ (∀ m, IsLeast {n | h n = m} (g m)) ∧ ∀ m, ν (g m) = μ m) ∧
    parity.Surjective ∧ (member {e | K e}).Surjective ∧
    (∃ h : ℕ → ℕ, Computable h ∧ ∀ n, member {e | K e} (h n) = parity n) ∧
    ¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ m, parity (g m) = member {e | K e} m := by
  obtain ⟨h1, h2, ⟨a, b, -, -, hc, hh⟩, h4⟩ := no_way_back K_undec
  exact ⟨fun _ _ _ _ hν hμ hc hh => back hν hμ hc hh, h1, h2, ⟨_, hc, hh⟩, h4⟩

end Arche.Lessons.Next.N13Machines.TranslateBack
