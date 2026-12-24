import Arche.Lessons.Fusion.Shared
import Mathlib.GroupTheory.Nilpotent

namespace Arche.Lessons.Fusion.Alperin

open Shared
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `partialProduct x k = x_{k-1} ⋯ x_1 x_0`. -/
def partialProduct (x : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => x k * partialProduct x k

/-- A pair `(A, g)` is good if `g` is a product of steps that normalise subgroups `Q` of `P` as in
the theorem: the first `Q` contains `A`, and the rest is good for the image of `A`. -/
inductive Good (p : ℕ) (P : Subgroup G) : Subgroup G → G → Prop
  | step {A Q : Subgroup G} {x : G} (h : A ≤ Q) (hQ : Q ≤ P) (hx : x ∈ Subgroup.normalizer (Q : Set G))
      (full : Full p P Q) : Good p P A x
  | cons {A Q : Subgroup G} {x y : G} (h : A ≤ Q) (hQ : Q ≤ P)
      (hx : x ∈ Subgroup.normalizer (Q : Set G)) (full : Full p P Q)
      (t : Good p P (MulAut.conj x • A) y) : Good p P A (y * x)

namespace Good
variable {p : ℕ} {P : Subgroup G}

/-- If `(A, g)` and `(gAg⁻¹, h)` are good, then `(A, hg)` is good. -/
theorem trans {A : Subgroup G} {g h : G} (a : Good p P A g) (b : Good p P (MulAut.conj g • A) h) :
    Good p P A (h * g) := by
  induction a with
  | step h1 h2 h3 h4 => exact .cons h1 h2 h3 h4 b
  | cons h1 h2 h3 h4 _ ih =>
    rw [← mul_assoc]
    exact .cons h1 h2 h3 h4 (ih (by rw [conj_conj]; exact b))

/-- If `(A', g)` is good and `A ≤ A'`, then `(A, g)` is good. -/
theorem mono {A A' : Subgroup G} {g : G} (a : Good p P A' g) (l : A ≤ A') : Good p P A g := by
  induction a generalizing A with
  | step h1 h2 h3 h4 => exact .step (l.trans h1) h2 h3 h4
  | cons h1 h2 h3 h4 _ ih => exact .cons (l.trans h1) h2 h3 h4 (ih (conj_mono l _))

/-- If `(A, g)` is good, then `(gAg⁻¹, g⁻¹)` is good. -/
theorem symm {A : Subgroup G} {g : G} (a : Good p P A g) : Good p P (MulAut.conj g • A) g⁻¹ := by
  induction a with
  | step h1 h2 h3 h4 =>
    exact .step ((conj_mono h1 _).trans (conj_normalizer h3).le) h2 (Subgroup.inv_mem _ h3) h4
  | @cons A Q x y h1 h2 h3 h4 _ ih =>
    rw [mul_inv_rev, ← conj_conj]
    refine ih.trans ?_
    rw [conj_conj, inv_mul_cancel, conj_one]
    exact .step ((conj_mono h1 _).trans (conj_normalizer h3).le) h2 (Subgroup.inv_mem _ h3) h4

/-- A good pair, with the subgroups and the elements written as sequences. -/
theorem sequences {A : Subgroup G} {g : G} (a : Good p P A g) :
    ∃ (n : ℕ) (Q : ℕ → Subgroup G) (x : ℕ → G), 1 ≤ n ∧ g = partialProduct x n ∧
      A ≤ Q 0 ∧ (∀ i, i + 1 < n → MulAut.conj (partialProduct x (i + 1)) • A ≤ Q (i + 1)) ∧
      ∀ i < n, Q i ≤ P ∧ x i ∈ Subgroup.normalizer (Q i : Set G) ∧ Full p P (Q i) := by
  induction a with
  | @step A Q x h1 h2 h3 h4 =>
    exact ⟨1, fun _ => Q, fun _ => x, le_rfl, by simp [partialProduct], h1, fun i hi => by omega,
      fun _ _ => ⟨h2, h3, h4⟩⟩
  | @cons A Q x y h1 h2 h3 h4 _ ih =>
    obtain ⟨n, R, z, hn, e, hA, hs, hi⟩ := ih
    let z' : ℕ → G := fun k => Nat.casesOn k x z
    have hp (k : ℕ) : partialProduct z' (k + 1) = partialProduct z k * x := by
      induction k with
      | zero => simp [partialProduct, z']
      | succ k ih => rw [partialProduct, ih, partialProduct, mul_assoc]
    refine ⟨n + 1, fun k => Nat.casesOn k Q R, z', by omega, by rw [hp, e], h1, fun i hin => ?_,
      fun i hin => ?_⟩
    · rw [hp, ← conj_conj]
      rcases i with _ | i
      · simpa [partialProduct] using hA
      · exact hs i (by omega)
    · rcases i with _ | i
      · exact ⟨h2, h3, h4⟩
      · exact hi i (by omega)
end Good

variable [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)

/-- Step 2. If `N_P(C)` is a Sylow subgroup of `N_G(C)` and `B = y⁻¹Cy ≤ P`, then some `h` moves `B`
to `C` and `N_P(B)` into `P`. -/
theorem carry {B C : Subgroup G} (hC : Full p P C) {y : G} (hy : MulAut.conj y • B = C) :
    ∃ h : G, MulAut.conj h • B = C ∧
      MulAut.conj h • ((P : Subgroup G) ⊓ Subgroup.normalizer (B : Set G)) ≤ P := by
  have hR : IsPGroup p (MulAut.conj y • ((P : Subgroup G) ⊓ Subgroup.normalizer (B : Set G)) :
      Subgroup G) := (P.isPGroup.to_le inf_le_left).of_equiv (Subgroup.equivSMul _ _)
  obtain ⟨z, hz, hz'⟩ := hC.conj_mem hR (by
    refine conj_le.2 fun r hr => mem_normalizer_of_conj ?_
    rw [← hy, conj_conj, inv_mul_cancel_right, ← conj_conj, conj_normalizer hr.2])
  refine ⟨z * y, by rw [← conj_conj, hy, conj_normalizer hz], ?_⟩
  rw [← conj_conj]
  exact conj_le.2 hz'

/-- `N_P(A)` is larger than `A` if `A < P`. -/
theorem lt_normalizer {A : Subgroup G} (hA : A < P) :
    A < (P : Subgroup G) ⊓ Subgroup.normalizer (A : Set G) := by
  have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  have h : A.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]; exact not_le_of_gt hA
  have := Group.normalizerCondition_of_isNilpotent (G := P) _ h
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt this
  refine lt_of_le_of_ne (le_inf hA.le Subgroup.le_normalizer) fun e => hx' ?_
  have : (x : G) ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (A : Set G) := by
    refine ⟨x.2, Subgroup.mem_normalizer_iff.2 fun a => ?_⟩
    have hx := Subgroup.mem_normalizer_iff.1 hx
    constructor
    · intro ha; exact (hx ⟨a, hA.le ha⟩).1 ha
    · intro ha
      have hP : a ∈ (P : Subgroup G) := by
        have := (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem
          ((P : Subgroup G).inv_mem x.2) (hA.le ha)) x.2
        simpa [mul_assoc] using this
      exact (hx ⟨a, hP⟩).2 ha
  rw [← e] at this
  exact this

/-- Step 3. Every pair is good, by induction on the index of `A` in `P`. -/
theorem good : ∀ (n : ℕ) (A : Subgroup G) (g : G), Nat.card P - Nat.card A = n → A ≤ P →
    MulAut.conj g • A ≤ P → Good p P A g := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro A g hn hA hg
  have cc (g : G) (A : Subgroup G) : Nat.card (MulAut.conj g • A : Subgroup G) = Nat.card A :=
    (Nat.card_congr (Subgroup.equivSMul _ _).toEquiv).symm
  rcases hA.eq_or_lt with e | lt
  · have hN : g ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) :=
      mem_normalizer_of_conj (Subgroup.eq_of_le_of_card_ge (e ▸ hg) (cc g _).ge)
    exact .step hA le_rfl hN ⟨P.subtype Subgroup.le_normalizer, rfl⟩
  · set B := MulAut.conj g • A with hB
    have ltB : B < P := lt_of_le_of_ne hg fun e => by
      have := Set.Finite.card_lt_card (Set.toFinite _) lt
      have h2 := cc g A
      rw [← hB, e] at h2
      have h3 : Nat.card A < Nat.card P := this
      exact absurd h2 (ne_of_gt h3)
    obtain ⟨x, hx, full⟩ := exists_full P hA
    set C := MulAut.conj x • A with hC
    obtain ⟨h, h1, h2⟩ := carry P full (B := A) (y := x) rfl
    obtain ⟨k, k1, k2⟩ := carry P full (B := B) (y := x * g⁻¹) (by
      rw [hB, conj_conj, inv_mul_cancel_right])
    have larger {A : Subgroup G} (lt : A < P) (hn : Nat.card P - Nat.card A = n) {h : G}
        (h2 : MulAut.conj h • ((P : Subgroup G) ⊓ Subgroup.normalizer (A : Set G)) ≤ P) :
        Good p P A h := by
      have l := lt_normalizer P lt
      have l1 : Nat.card A < Nat.card ((P : Subgroup G) ⊓ Subgroup.normalizer (A : Set G) :
        Subgroup G) := Set.Finite.card_lt_card (Set.toFinite _) l
      have l2 : Nat.card ((P : Subgroup G) ⊓ Subgroup.normalizer (A : Set G) :
        Subgroup G) ≤ Nat.card P := Subgroup.card_le_of_le inf_le_left
      exact (ih _ (by omega) _ h rfl inf_le_left h2).mono l.le
    have gh : Good p P A h := larger lt hn h2
    have gk : Good p P B k := larger ltB (by rw [hB, cc]; exact hn) k2
    have gk' : Good p P C k⁻¹ := by have := gk.symm; rwa [k1] at this
    have m1 : MulAut.conj (k * g * h⁻¹) • C = C := by
      rw [← conj_conj, ← h1, conj_conj h⁻¹ h, inv_mul_cancel, conj_one, ← conj_conj, ← hB, k1, h1]
    have gm : Good p P C (k * g * h⁻¹) := .step le_rfl hx (mem_normalizer_of_conj m1) full
    have := gh.trans (h1.symm ▸ gm.trans (m1.symm ▸ gk'))
    have e : k⁻¹ * (k * g * h⁻¹) * h = g := by group
    rwa [e] at this

/-- **`grp.fusion.alperin.proof`.** Alperin's fusion theorem; the subgroups and elements are numbered
from `0`, and `partialProduct x k` is the product of the first `k` elements, the first on the right. -/
theorem alperin (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    (∀ (A : Subgroup G) (g : G), A ≤ P → MulAut.conj g • A ≤ P →
      ∃ (n : ℕ) (Q : ℕ → Subgroup G) (x : ℕ → G), 1 ≤ n ∧
        (∀ i < n, Q i ≤ P ∧ x i ∈ Subgroup.normalizer (Q i : Set G)) ∧
        -- (a)
        g = partialProduct x n ∧
        -- (b)
        (A ≤ Q 0 ∧ ∀ i, i + 1 < n → MulAut.conj (partialProduct x (i + 1)) • A ≤ Q (i + 1)) ∧
        -- (c)
        ∀ i < n, ∃ S : Sylow p (Subgroup.normalizer (Q i : Set G)),
          (S : Subgroup (Subgroup.normalizer (Q i : Set G))) =
            (P : Subgroup G).subgroupOf (Subgroup.normalizer (Q i : Set G))) ∧
    -- the same for a subset
    ∀ (A : Set G) (g : G), A ⊆ P → (∀ a ∈ A, g * a * g⁻¹ ∈ P) →
      ∃ (n : ℕ) (Q : ℕ → Subgroup G) (x : ℕ → G), 1 ≤ n ∧
        (∀ i < n, Q i ≤ P ∧ x i ∈ Subgroup.normalizer (Q i : Set G)) ∧
        g = partialProduct x n ∧
        (A ⊆ Q 0 ∧ ∀ i, i + 1 < n →
          ∀ a ∈ A, partialProduct x (i + 1) * a * (partialProduct x (i + 1))⁻¹ ∈ Q (i + 1)) ∧
        ∀ i < n, ∃ S : Sylow p (Subgroup.normalizer (Q i : Set G)),
          (S : Subgroup (Subgroup.normalizer (Q i : Set G))) =
            (P : Subgroup G).subgroupOf (Subgroup.normalizer (Q i : Set G)) := by
  have main (A : Subgroup G) (g : G) (hA : A ≤ P) (hg : MulAut.conj g • A ≤ P) :=
    (good P _ A g rfl hA hg).sequences
  constructor
  · intro A g hA hg
    obtain ⟨n, Q, x, hn, e, h0, hs, hi⟩ := main A g hA hg
    exact ⟨n, Q, x, hn, fun i h => ⟨(hi i h).1, (hi i h).2.1⟩, e, ⟨h0, hs⟩, fun i h => (hi i h).2.2⟩
  · intro A g hA hg
    obtain ⟨n, Q, x, hn, e, h0, hs, hi⟩ := main (Subgroup.closure A) g
      ((Subgroup.closure_le _).2 hA) (conj_le.2 fun a ha => by
        have : Subgroup.closure A ≤ (P : Subgroup G).comap (MulAut.conj g).toMonoidHom :=
          (Subgroup.closure_le _).2 fun a ha => hg a ha
        exact this ha)
    exact ⟨n, Q, x, hn, fun i h => ⟨(hi i h).1, (hi i h).2.1⟩, e,
      ⟨fun a ha => h0 (Subgroup.subset_closure ha),
        fun i h a ha => conj_le.1 (hs i h) a (Subgroup.subset_closure ha)⟩, fun i h => (hi i h).2.2⟩

end Arche.Lessons.Fusion.Alperin
