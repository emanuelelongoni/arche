import Arche.Lessons.Ulm.Extension

/-!
# Ulm's theorem
-/

namespace Arche.Lessons.Ulm.Theorem

open Shared Extension

universe u

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The roles of `A` and `B` are exchanged. -/
def swap (Γ : AddSubgroup (A × B)) : AddSubgroup (B × A) :=
  Γ.map (AddEquiv.prodComm : A × B ≃+ B × A).toAddMonoidHom

omit hp in
theorem mem_swap {Γ : AddSubgroup (A × B)} {a : A} {b : B} : (b, a) ∈ swap Γ ↔ (a, b) ∈ Γ :=
  ⟨by rintro ⟨⟨a', b'⟩, h, h'⟩; cases h'; exact h, fun h => ⟨(a, b), h, rfl⟩⟩

omit hp in
theorem good_swap {Γ : AddSubgroup (A × B)} (h : Good p Γ) : Good p (swap Γ) :=
  fun γ hγ σ => (h (γ.2, γ.1) (mem_swap.1 hγ) σ).symm

/-- Given an element `a`, the elements `p^(k-1)a, …, pa, a` are adjoined one after the other,
omitting those that are already in the subgroup. -/
theorem adjoin (hA : ∀ a : A, ∃ n, p ^ n • a = 0) (hB : ∀ b : B, ∃ n, p ^ n • b = 0)
    (hrA : Reduced A) (hf : ∀ σ, ulm p A σ = ulm p B σ) (Γ : AddSubgroup (A × B)) (hfin : Finite Γ)
    (hΓ : Good p Γ) (a : A) :
    ∃ Γ' : AddSubgroup (A × B), Finite Γ' ∧ Good p Γ' ∧ Γ ≤ Γ' ∧ ∃ b, (a, b) ∈ Γ' := by
  obtain ⟨k, hk⟩ := hA a
  induction k generalizing a with
  | zero => exact ⟨Γ, hfin, hΓ, le_rfl, 0, by
      rw [show a = 0 by simpa using hk]; exact Γ.zero_mem⟩
  | succ k ih =>
    obtain ⟨Γ₁, hfin₁, hΓ₁, hle, hpa⟩ := ih (p • a) (by rw [← mul_smul, ← pow_succ, hk])
    by_cases ha : ∃ b, (a, b) ∈ Γ₁
    · exact ⟨Γ₁, hfin₁, hΓ₁, hle, ha⟩
    push Not at ha
    obtain ⟨γ, σ, w, hx, hw, hpw⟩ := step2 hA hrA hf Γ₁ hΓ₁ ha hpa
    refine ⟨Γ₁ ⊔ AddSubgroup.zmultiples (a + fst Γ₁ γ, w), ?_, step3 hA hB Γ₁ hΓ₁ hx hw hpw,
      hle.trans le_sup_left, w - snd Γ₁ γ, ?_⟩
    · -- the new subgroup is finite
      have hz : Finite (AddSubgroup.zmultiples (a + fst Γ₁ γ, w)) := by
        obtain ⟨n, hn⟩ := hA (a + fst Γ₁ γ)
        obtain ⟨m, hm⟩ := hB w
        refine finite_zmultiples.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n * p ^ m,
          mul_pos (pow_pos hp.out.pos _) (pow_pos hp.out.pos _), Prod.ext ?_ ?_⟩)
        · change (p ^ n * p ^ m) • (a + fst Γ₁ γ) = 0
          rw [mul_comm, mul_smul, hn, smul_zero]
        · change (p ^ n * p ^ m) • w = 0
          rw [mul_smul, hm, smul_zero]
      have h1 : ((Γ₁ ⊔ AddSubgroup.zmultiples (a + fst Γ₁ γ, w) : AddSubgroup (A × B)) :
          Set (A × B)).Finite := by
        rw [AddSubgroup.add_normal]
        exact Set.Finite.add (Set.toFinite _) (Set.toFinite _)
      exact h1.to_subtype
    · have h1 := AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_right (S := Γ₁)
        (AddSubgroup.mem_zmultiples (a + fst Γ₁ γ, w))) (AddSubgroup.mem_sup_left γ.2)
      rwa [show (a + fst Γ₁ γ, w) - (γ : A × B) = (a, w - snd Γ₁ γ) from
        Prod.ext (add_sub_cancel_right _ _) rfl] at h1

/-- Step 4, back and forth: groups with the same Ulm invariants are isomorphic. -/
theorem back_and_forth [Countable A] [Countable B] (hA : ∀ a : A, ∃ n, p ^ n • a = 0)
    (hB : ∀ b : B, ∃ n, p ^ n • b = 0) (hrA : Reduced A) (hrB : Reduced B)
    (hf : ∀ σ, ulm p A σ = ulm p B σ) : Nonempty (A ≃+ B) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat A
  obtain ⟨b, hb⟩ := exists_surjective_nat B
  let G := {Γ : AddSubgroup (A × B) // Finite Γ ∧ Good p Γ}
  have hstep (n : ℕ) (Γ : G) : ∃ Γ' : G, Γ.1 ≤ Γ'.1 ∧ (∃ y, (a n, y) ∈ Γ'.1) ∧
      ∃ x, (x, b n) ∈ Γ'.1 := by
    obtain ⟨Γ₁, hfin₁, h₁, hle₁, y, hy⟩ := adjoin hA hB hrA hf Γ.1 Γ.2.1 Γ.2.2 (a n)
    have : Finite (swap Γ₁) := Set.Finite.to_subtype ((Set.toFinite (Γ₁ : Set (A × B))).image _)
    obtain ⟨Γ₂, hfin₂, h₂, hle₂, x, hx⟩ := adjoin hB hA hrB (fun σ => (hf σ).symm) (swap Γ₁) this
      (good_swap h₁) (b n)
    have hle : Γ₁ ≤ swap Γ₂ := fun γ hγ => mem_swap.2 (hle₂ (mem_swap.2 hγ))
    exact ⟨⟨swap Γ₂, Set.Finite.to_subtype ((Set.toFinite (Γ₂ : Set (B × A))).image _), good_swap h₂⟩,
      hle₁.trans hle, ⟨y, hle hy⟩, x, mem_swap.2 hx⟩
  choose next hle hya hxb using hstep
  let V : ℕ → G := fun n => Nat.rec ⟨⊥, inferInstance, by
    rintro γ hγ σ
    rw [AddSubgroup.mem_bot] at hγ
    rw [hγ]
    exact iff_of_true (zero_mem _) (zero_mem _)⟩ (fun n Γ => next n Γ) n
  have hV (n : ℕ) : V (n + 1) = next n (V n) := rfl
  have hmono : Monotone fun n => (V n).1 := monotone_nat_of_le_succ fun n => hle n (V n)
  -- the union of the graphs
  let Γ : AddSubgroup (A × B) := ⨆ n, (V n).1
  have hmem (γ : A × B) : γ ∈ Γ ↔ ∃ n, γ ∈ (V n).1 :=
    AddSubgroup.mem_iSup_of_directed hmono.directed_le
  have hgood (γ : A × B) (hγ : γ ∈ Γ) (σ : Ordinal.{u}) : γ.1 ∈ D p A σ ↔ γ.2 ∈ D p B σ := by
    obtain ⟨n, hn⟩ := (hmem γ).1 hγ
    exact (V n).2.2 γ hn σ
  have h1 : Function.Bijective (fst Γ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun x => ?_⟩
    · have h0 : (γ : A × B).1 = 0 := hγ
      refine Subtype.ext (Prod.ext h0 (eq_zero_of_forall hB hrB fun σ => ?_))
      rw [← hgood γ γ.2, h0]; exact zero_mem _
    · obtain ⟨n, rfl⟩ := ha x
      obtain ⟨y, hy⟩ := hya n (V n)
      exact ⟨⟨(a n, y), (hmem _).2 ⟨n + 1, hy⟩⟩, rfl⟩
  have h2 : Function.Bijective (snd Γ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun y => ?_⟩
    · have h0 : (γ : A × B).2 = 0 := hγ
      refine Subtype.ext (Prod.ext (eq_zero_of_forall hA hrA fun σ => ?_) h0)
      rw [hgood γ γ.2, h0]; exact zero_mem _
    · obtain ⟨n, rfl⟩ := hb y
      obtain ⟨x, hx⟩ := hxb n (V n)
      exact ⟨⟨(x, b n), (hmem _).2 ⟨n + 1, hx⟩⟩, rfl⟩
  exact ⟨(AddEquiv.ofBijective (fst Γ) h1).symm.trans (AddEquiv.ofBijective (snd Γ) h2)⟩

/-- Certificate for `grp.abelian.ulm.proof`. Two countable reduced abelian `p`-groups are
isomorphic if and only if they have the same Ulm invariants `f_σ` for all ordinals `σ`. -/
theorem ulm_theorem [Countable A] [Countable B] (hA : ∀ a : A, ∃ n, p ^ n • a = 0)
    (hB : ∀ b : B, ∃ n, p ^ n • b = 0) (hrA : Reduced A) (hrB : Reduced B) :
    Nonempty (A ≃+ B) ↔ ∀ σ : Ordinal.{u}, ulm p A σ = ulm p B σ :=
  ⟨fun ⟨e⟩ σ => ulm_congr e σ, back_and_forth hA hB hrA hrB⟩

end Arche.Lessons.Ulm.Theorem
