import Arche.Lessons.Undecidable.Halting

/-! Names of things, and what can be decided from them. -/
namespace Arche.Lessons.Next.N13Machines.Naming
open Arche.Lessons.Undecidable.Universal (φ)
open Arche.Lessons.Undecidable.Halting (K diagonal finiteDec DecSet)

open Classical in
/-- The function that is `1` on `S` and `0` elsewhere. -/
noncomputable def chi (S : Set ℕ) (n : ℕ) : ℕ := if n ∈ S then 1 else 0

lemma chi_eq_one {S : Set ℕ} {n : ℕ} : chi S n = 1 ↔ n ∈ S := by
  unfold chi; split_ifs with h <;> simp [h]

/-- logic.diagonal.computable. A set is decidable if its function `chi` is computable. -/
def Dec (S : Set ℕ) : Prop := Computable (chi S)

/-- The same in the words of Mathlib. -/
lemma dec_iff (S : Set ℕ) : Dec S ↔ DecSet S := by
  classical
  constructor
  · intro h
    refine ComputablePred.of_eq (p := fun n => chi S n = 1) ?_ fun n => chi_eq_one
    exact (Primrec.eq.decide.to_comp.comp h (Computable.const 1)).computablePred
  · intro h
    exact (ComputablePred.ite (Computable.const 1) (Computable.const 0)
      (show ComputablePred (· ∈ S) from h)).of_eq fun n => by simp [chi]

/-- `A` is decidable for the naming `ν`. -/
def DecFor {X : Type*} (ν : ℕ → X) (A : Set X) : Prop := Dec (ν ⁻¹' A)

/-- Step 1. Compose with the translation: `χ ∘ h` is the function of `ν⁻¹(A)`. -/
theorem translate {X : Type*} {ν μ : ℕ → X} {h : ℕ → ℕ} (hc : Computable h)
    (hh : ∀ n, μ (h n) = ν n) {A : Set X} (hA : DecFor μ A) : DecFor ν A := by
  have hn : ∀ n, n ∈ ν ⁻¹' A ↔ h n ∈ μ ⁻¹' A := fun n => by
    rw [Set.mem_preimage, Set.mem_preimage, hh]
  have e : chi (ν ⁻¹' A) = chi (μ ⁻¹' A) ∘ h := by
    funext n
    by_cases k : n ∈ ν ⁻¹' A
    · rw [Function.comp_apply, chi_eq_one.mpr k, chi_eq_one.mpr ((hn n).mp k)]
    · simp only [chi, Function.comp_apply, k, mt (hn n).mpr k, ite_false]
  unfold DecFor Dec at hA ⊢
  rw [e]
  exact Computable.comp (f := chi (μ ⁻¹' A)) (g := h) hA hc

/-- logic.machines.naming.proof. Parts (a) and (b). -/
theorem naming {X : Type*} (ν μ : ℕ → X) (_ : ν.Surjective) (_ : μ.Surjective) :
    ((∃ h, Computable h ∧ ∀ n, μ (h n) = ν n) → ∀ A : Set X, DecFor μ A → DecFor ν A) ∧
    ((∃ h, Computable h ∧ ∀ n, μ (h n) = ν n) → (∃ h, Computable h ∧ ∀ n, ν (h n) = μ n) →
      ∀ A : Set X, DecFor ν A ↔ DecFor μ A) :=
  ⟨fun ⟨_, hc, hh⟩ _ => translate hc hh, fun ⟨_, hc, hh⟩ ⟨_, kc, kh⟩ _ =>
    ⟨translate kc kh, translate hc hh⟩⟩

/-! ### The clever numbering -/

lemma K_undec : ¬ Dec {e | K e} := fun h => diagonal ((dec_iff _).mp h)

lemma compl_dec {S : Set ℕ} (h : Dec Sᶜ) : Dec S := by
  rw [dec_iff] at h ⊢
  exact (ComputablePred.not h).of_eq fun n => not_not

/-- `K` and its complement are infinite, since finite sets are decidable. -/
lemma K_infinite : {e | K e}.Infinite ∧ {e | ¬ K e}.Infinite :=
  ⟨fun h => K_undec ((dec_iff _).mpr (finiteDec _ h)),
    fun h => K_undec (compl_dec ((dec_iff _).mpr (finiteDec _ h)))⟩

open Classical in
/-- The `i`-th element of `K` gets the number `2i`, the `i`-th element of the complement
`2i + 1`. -/
noncomputable def μ (e : ℕ) : ℕ :=
  if K e then 2 * Nat.count K e else 2 * Nat.count (fun e => ¬ K e) e + 1

lemma μ_K (i : ℕ) : μ (Nat.nth K i) = 2 * i := by
  classical
  rw [μ, ite_eq_left (Nat.nth_mem_of_infinite K_infinite.1 i),
    Nat.count_nth_of_infinite K_infinite.1]

lemma μ_compl (i : ℕ) : μ (Nat.nth (fun e => ¬ K e) i) = 2 * i + 1 := by
  classical
  rw [μ, ite_eq_right (Nat.nth_mem_of_infinite (p := fun e => ¬ K e) K_infinite.2 i),
    Nat.count_nth_of_infinite (p := fun e => ¬ K e) K_infinite.2]

lemma μ_even (e : ℕ) : Even (μ e) ↔ K e := by
  classical
  unfold μ
  split_ifs with h
  · simp [h]
  · simp [h]

lemma μ_bijective : μ.Bijective := by
  classical
  constructor
  · intro a b h
    have hk : K a ↔ K b := by rw [← μ_even, ← μ_even, h]
    by_cases ha : K a
    · have hb := hk.mp ha
      rw [μ, μ, ite_eq_left ha, ite_eq_left hb] at h
      exact Nat.count_injective ha hb (by omega)
    · have hb := fun hb => ha (hk.mpr hb)
      rw [μ, μ, ite_eq_right ha, ite_eq_right hb] at h
      exact Nat.count_injective (p := fun e => ¬ K e) ha hb (by omega)
  · intro n
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact ⟨_, μ_K i⟩
    · exact ⟨_, μ_compl i⟩

/-- logic.machines.false-naming.witness. The identity and `μ` are bijective namings of `ℕ`. The
even numbers are decidable for the first, but not for the second. -/
theorem witness :
    ({e | K e}.Infinite ∧ {e | ¬ K e}.Infinite) ∧
    (∀ i, μ (Nat.nth K i) = 2 * i ∧ μ (Nat.nth (fun e => ¬ K e) i) = 2 * i + 1) ∧
    (id : ℕ → ℕ).Bijective ∧ μ.Bijective ∧
    DecFor id {n : ℕ | Even n} ∧ μ ⁻¹' {n | Even n} = {e | (φ e e).Dom} ∧
    ¬ DecFor μ {n | Even n} ∧ ¬ Computable μ := by
  have hd : DecFor id {n : ℕ | Even n} := by
    refine (dec_iff _).mpr (ComputablePred.of_eq (p := fun n : ℕ => n % 2 = 0) ?_ fun n =>
      Nat.even_iff.symm)
    exact (Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.comp Primrec.id
      (Primrec.const 2)).to_comp (Computable.const 0)).computablePred
  have hp : μ ⁻¹' {n | Even n} = {e | (φ e e).Dom} := Set.ext μ_even
  have hn : ¬ DecFor μ {n | Even n} := by
    unfold DecFor
    rw [hp]
    exact K_undec
  exact ⟨K_infinite, fun i => ⟨μ_K i, μ_compl i⟩, Function.bijective_id, μ_bijective, hd, hp, hn,
    fun hc => hn (translate (ν := μ) (μ := id) hc (fun _ => rfl) hd)⟩

/-- logic.machines.false-naming.witness. The claim is false. -/
theorem refuted : ¬ ∀ (ν μ : ℕ → ℕ) (A : Set ℕ), ν.Bijective → μ.Bijective →
    DecFor ν A → DecFor μ A := fun h =>
  witness.2.2.2.2.2.2.1 (h id μ _ witness.2.2.1 witness.2.2.2.1 witness.2.2.2.2.1)

end Arche.Lessons.Next.N13Machines.Naming
