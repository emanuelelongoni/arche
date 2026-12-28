import Mathlib
import Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors

/-!
Certificates for worked solutions of exercises in the cluster `order`
(lattices, and the first exercise of the mixed sheet).
-/

namespace Arche.Lessons.Sol.L2.B19

open Subgroup
open scoped Pointwise commutatorElement
open Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup Arche.Lessons.GroupProofs.Order

set_option linter.unusedSectionVars false

/-! ### x.grp.order.lattice.10 -/

/-- The positive integers in `(ℕ, ∣)`: every set of naturals has a greatest lower bound and a
least upper bound for divisibility. -/
private lemma dvd_glb (S : Set ℕ) :
    ∃ d : ℕ, (∀ s ∈ S, d ∣ s) ∧ ∀ e, (∀ s ∈ S, e ∣ s) → e ∣ d := by
  let I : Ideal ℤ := Ideal.span ((fun n : ℕ => (n : ℤ)) '' S)
  obtain ⟨g, hg⟩ : ∃ g : ℤ, I = Ideal.span {g} :=
    ⟨_, (Ideal.span_singleton_generator I).symm⟩
  refine ⟨g.natAbs, fun s hs => ?_, fun e he => ?_⟩
  · have : (s : ℤ) ∈ I := Ideal.subset_span ⟨s, hs, rfl⟩
    rw [hg, Ideal.mem_span_singleton] at this
    exact Int.natAbs_dvd_natAbs.2 this
  · have : I ≤ Ideal.span {(e : ℤ)} := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      exact Ideal.mem_span_singleton.2 (Int.natCast_dvd_natCast.2 (he s hs))
    rw [hg, Ideal.span_singleton_le_span_singleton] at this
    exact Int.natCast_dvd.1 this

private lemma dvd_lub (S : Set ℕ) :
    ∃ m : ℕ, (∀ s ∈ S, s ∣ m) ∧ ∀ e, (∀ s ∈ S, s ∣ e) → m ∣ e := by
  obtain ⟨d, h1, h2⟩ := dvd_glb {m | ∀ s ∈ S, s ∣ m}
  exact ⟨d, fun s hs => h2 s (fun m hm => hm s hs), fun e he => h1 e he⟩

/-- x.grp.order.lattice.10.solution -/
theorem lattice10 :
    (∀ (α : Type*) [LinearOrder α] (x y : α), IsGLB {x, y} (min x y) ∧ IsLUB {x, y} (max x y)) ∧
    (¬ ∃ a : ℤ, ∀ b : ℤ, a ≤ b) ∧
    ((∀ S : Set ℕ, (∃ d : ℕ, (∀ s ∈ S, d ∣ s) ∧ ∀ e, (∀ s ∈ S, e ∣ s) → e ∣ d) ∧
        (∃ m : ℕ, (∀ s ∈ S, s ∣ m) ∧ ∀ e, (∀ s ∈ S, s ∣ e) → m ∣ e)) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → 0 < Nat.gcd a b ∧ 0 < Nat.lcm a b) ∧
      ¬ ∃ u : ℕ, 0 < u ∧ (∀ s : ℕ, 0 < s → s ∣ u) ∧
        ∀ v : ℕ, 0 < v → (∀ s : ℕ, 0 < s → s ∣ v) → u ∣ v) ∧
    (∀ (L M : Type*) [Lattice L] [Lattice M] (f : LatticeHom L M), IsSublattice (Set.range f)) ∧
    (∀ (α : Type*) [LinearOrder α] (Q : Set α), IsSublattice Q) ∧
    (∀ (L : Type*) [CompleteLattice L] (S T : Set L),
      (∀ s ∈ S, ∀ t ∈ T, s ≤ t) ↔ sSup S ≤ sInf T) ∧
    (∀ (P : Type*) [PartialOrder P] (S T : Set P),
      (∀ s ∈ S, ∀ t ∈ T, s ≤ t) → (S ∩ T).Subsingleton) := by
  refine ⟨?_, ?_, ⟨fun S => ⟨dvd_glb S, dvd_lub S⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro α _ x y
    exact ⟨isGLB_pair, isLUB_pair⟩
  · rintro ⟨a, ha⟩
    have := ha (a - 1)
    omega
  · intro a b ha hb
    exact ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.lcm_pos ha hb⟩
  · rintro ⟨u, hu, h, -⟩
    have := Nat.le_of_dvd hu (h (u + 1) (Nat.succ_pos _))
    omega
  · intro L M _ _ f
    constructor
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨x ⊔ y, map_sup f x y⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨x ⊓ y, map_inf f x y⟩
  · intro α _ Q
    constructor
    · intro x hx y hy
      rcases le_total x y with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro x hx y hy
      rcases le_total x y with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  · intro L _ S T
    constructor
    · intro h
      exact sSup_le fun s hs => le_sInf fun t ht => h s hs t ht
    · intro h s hs t ht
      exact (le_sSup hs).trans (h.trans (sInf_le ht))
  · intro P _ S T h x hx y hy
    exact le_antisymm (h x hx.1 y hy.2) (h y hy.1 x hx.2)

/-! ### x.grp.order.lattice.11 -/

abbrev C12 := ZMod 12

private def dbl : C12 →+ C12 := AddMonoidHom.mulLeft 2

private lemma mem_z (a x : C12) : x ∈ AddSubgroup.zmultiples a ↔ ∃ k : C12, k * a = x := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k.val : ℤ), by rw [zsmul_eq_mul, ← hk]; simp⟩

private lemma z_eq (a b : C12) (h : ∀ x : C12, (∃ k : C12, k * a = x) ↔ (∃ k : C12, k * b = x)) :
    AddSubgroup.zmultiples a = AddSubgroup.zmultiples b := by
  ext x; rw [mem_z, mem_z]; exact h x

private lemma six (H : AddSubgroup C12) :
    ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), H = AddSubgroup.zmultiples ((12 / d : ℕ) : C12) := by
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).1 inferInstance
  have key : ∀ a : C12, ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      ∀ x : C12, (∃ k : C12, k * a = x) ↔ (∃ k : C12, k * ((12 / d : ℕ) : C12) = x) := by
    decide +kernel
  obtain ⟨d, hd, h⟩ := key a
  exact ⟨d, hd, ha.symm.trans (z_eq _ _ h)⟩

private lemma card_z (d : ℕ) (hd : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) :
    Nat.card (AddSubgroup.zmultiples ((12 / d : ℕ) : C12)) = d := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by norm_num)]
  revert d; decide

private lemma map_z (a b : C12) (h : ∀ x : C12, (∃ k : C12, k * (2 * a) = x) ↔ ∃ k : C12, k * b = x) :
    (AddSubgroup.zmultiples a).map dbl = AddSubgroup.zmultiples b := by
  rw [AddMonoidHom.map_zmultiples]
  exact z_eq _ _ h

private lemma comap_z (a b : C12) (h : ∀ x : C12, (∃ k : C12, k * a = 2 * x) ↔ ∃ k : C12, k * b = x) :
    (AddSubgroup.zmultiples a).comap dbl = AddSubgroup.zmultiples b := by
  ext x
  rw [AddSubgroup.mem_comap, mem_z, mem_z]
  exact h x

/-- x.grp.order.lattice.11.solution -/
theorem lattice11 :
    let Z : ℕ → AddSubgroup C12 := fun d => AddSubgroup.zmultiples ((12 / d : ℕ) : C12)
    let φ : AddSubgroup C12 → AddSubgroup C12 := fun H => H.map dbl
    let ψ : AddSubgroup C12 → AddSubgroup C12 := fun H => H.comap dbl
    (∀ H, ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), H = Z d) ∧
    (∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), Nat.card (Z d) = d) ∧
    (φ (Z 1) = Z 1 ∧ φ (Z 2) = Z 1 ∧ φ (Z 3) = Z 3 ∧ φ (Z 4) = Z 2 ∧ φ (Z 6) = Z 3 ∧
      φ (Z 12) = Z 6) ∧
    (ψ (Z 1) = Z 2 ∧ ψ (Z 2) = Z 4 ∧ ψ (Z 3) = Z 6 ∧ ψ (Z 4) = Z 4 ∧ ψ (Z 6) = Z 12 ∧
      ψ (Z 12) = Z 12) ∧
    (∀ H, φ H = H ↔ H = Z 1 ∨ H = Z 3) ∧ (∀ H, ψ H = H ↔ H = Z 4 ∨ H = Z 12) ∧
    (Z 1 = ⊥ ∧ Z 12 = ⊤ ∧ Z 1 ≤ Z 3 ∧ Z 4 ≤ Z 12) ∧
    ((Z 3 : Set C12) = {0, 4, 8} ∧ (Z 4 : Set C12) = {0, 3, 6, 9}) ∧
    (∀ H, φ H = H ↔ Odd (Nat.card H)) ∧
    (∀ n : ℕ, Set.range (fun x : C12 => 2 ^ (n + 2) * x) = (Z 3 : Set C12)) ∧
    (∀ x : C12, (∃ n : ℕ, 2 ^ n * x = 0) ↔ x ∈ Z 4) := by
  intro Z φ ψ
  have hφ : φ (Z 1) = Z 1 ∧ φ (Z 2) = Z 1 ∧ φ (Z 3) = Z 3 ∧ φ (Z 4) = Z 2 ∧ φ (Z 6) = Z 3 ∧
      φ (Z 12) = Z 6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact map_z _ _ (by decide +kernel)
  have hψ : ψ (Z 1) = Z 2 ∧ ψ (Z 2) = Z 4 ∧ ψ (Z 3) = Z 6 ∧ ψ (Z 4) = Z 4 ∧ ψ (Z 6) = Z 12 ∧
      ψ (Z 12) = Z 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact comap_z _ _ (by decide +kernel)
  have hc : ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), Nat.card (Z d) = d := card_z
  have ne : ∀ d e : ℕ, d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
      e ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → Z d = Z e → d = e := by
    intro d e hd he h
    rw [← hc d hd, ← hc e he, h]
  have fφ : ∀ H, φ H = H ↔ H = Z 1 ∨ H = Z 3 := by
    intro H
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := six H
      change φ (Z d) = Z d at h
      change Z d = Z 1 ∨ Z d = Z 3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [hφ.2.1] at h; exact absurd (ne 1 2 (by decide) (by decide) h) (by decide)
      · exact Or.inr rfl
      · rw [hφ.2.2.2.1] at h; exact absurd (ne 2 4 (by decide) (by decide) h) (by decide)
      · rw [hφ.2.2.2.2.1] at h; exact absurd (ne 3 6 (by decide) (by decide) h) (by decide)
      · rw [hφ.2.2.2.2.2] at h; exact absurd (ne 6 12 (by decide) (by decide) h) (by decide)
    · rintro (rfl | rfl)
      exacts [hφ.1, hφ.2.2.1]
  have fψ : ∀ H, ψ H = H ↔ H = Z 4 ∨ H = Z 12 := by
    intro H
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := six H
      change ψ (Z d) = Z d at h
      change Z d = Z 4 ∨ Z d = Z 12
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hψ.1] at h; exact absurd (ne 2 1 (by decide) (by decide) h) (by decide)
      · rw [hψ.2.1] at h; exact absurd (ne 4 2 (by decide) (by decide) h) (by decide)
      · rw [hψ.2.2.1] at h; exact absurd (ne 6 3 (by decide) (by decide) h) (by decide)
      · exact Or.inl rfl
      · rw [hψ.2.2.2.2.1] at h; exact absurd (ne 12 6 (by decide) (by decide) h) (by decide)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      exacts [hψ.2.2.2.1, hψ.2.2.2.2.2]
  have m3 : ∀ x : C12, x ∈ Z 3 ↔ x = 0 ∨ x = 4 ∨ x = 8 := by
    intro x
    refine (mem_z _ _).trans ?_
    revert x; decide +kernel
  have m4 : ∀ x : C12, x ∈ Z 4 ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9 := by
    intro x
    refine (mem_z _ _).trans ?_
    revert x; decide +kernel
  refine ⟨six, hc, hφ, hψ, fφ, fψ, ?_, ?_, ?_, ?_, ?_⟩
  · have top : Z 12 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact (mem_z _ _).2 ⟨x, by simp⟩
    refine ⟨?_, top, ?_, top ▸ le_top⟩
    · simp only [Z]
      exact AddSubgroup.zmultiples_eq_bot.2 (by decide)
    · have : Z 1 = ⊥ := AddSubgroup.zmultiples_eq_bot.2 (by decide)
      rw [this]; exact bot_le
  · constructor
    · ext x; simp [m3]
    · ext x; simp [m4]
  · intro H
    rw [fφ]
    obtain ⟨d, hd, rfl⟩ := six H
    change Z d = Z 1 ∨ Z d = Z 3 ↔ Odd (Nat.card (Z d))
    rw [hc d hd]
    constructor
    · rintro (h | h)
      · rw [ne d 1 hd (by decide) h]; decide
      · rw [ne d 3 hd (by decide) h]; decide
    · intro ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ho (by decide)
      · exact Or.inr rfl
      all_goals exact absurd ho (by decide)
  · intro n
    have img : ∀ y : C12, (∃ x : C12, 2 ^ (n + 2) * x = y) ↔ y = 0 ∨ y = 4 ∨ y = 8 := by
      induction n with
      | zero => decide +kernel
      | succ n ih =>
        intro y
        have step : (∃ x : C12, 2 ^ (n + 1 + 2) * x = y) ↔
            ∃ z : C12, (z = 0 ∨ z = 4 ∨ z = 8) ∧ 2 * z = y := by
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨2 ^ (n + 2) * x, (ih _).1 ⟨x, rfl⟩, by ring⟩
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨x, hx⟩ := (ih z).2 hz
            exact ⟨x, by rw [← hx]; ring⟩
        rw [step]
        clear step ih
        revert y; decide +kernel
    ext y
    rw [SetLike.mem_coe, m3]
    exact img y
  · intro x
    have inv : ∀ y : C12, 2 * y ∈ Z 4 ↔ y ∈ Z 4 := by
      intro y; rw [m4, m4]; revert y; decide +kernel
    have pw : ∀ (n : ℕ) (y : C12), 2 ^ n * y ∈ Z 4 → y ∈ Z 4 := by
      intro n
      induction n with
      | zero => intro y h; simpa using h
      | succ n ih =>
        intro y h
        rw [pow_succ, mul_assoc] at h
        exact (inv y).1 (ih _ h)
    constructor
    · rintro ⟨n, hn⟩
      exact pw n x (hn ▸ zero_mem _)
    · intro h
      refine ⟨2, ?_⟩
      rw [m4] at h
      revert h; revert x; decide +kernel

/-! ### x.grp.order.lattice.12 -/

abbrev S4 := Equiv.Perm (Fin 4)

private def V4sub : Subgroup S4 where
  carrier := {σ | σ * σ = 1 ∧ Equiv.Perm.sign σ = 1 ∧
    (σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ = Equiv.swap 0 3 * Equiv.swap 1 2)}
  one_mem' := by
    show (1 : S4) * 1 = 1 ∧ _
    decide
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : S4,
        (a * a = 1 ∧ Equiv.Perm.sign a = 1 ∧
          (a = 1 ∨ a = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ a = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
            a = Equiv.swap 0 3 * Equiv.swap 1 2)) →
        (b * b = 1 ∧ Equiv.Perm.sign b = 1 ∧
          (b = 1 ∨ b = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ b = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
            b = Equiv.swap 0 3 * Equiv.swap 1 2)) →
        ((a * b) * (a * b) = 1 ∧ Equiv.Perm.sign (a * b) = 1 ∧
          (a * b = 1 ∨ a * b = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
            a * b = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
            a * b = Equiv.swap 0 3 * Equiv.swap 1 2)) := by decide +kernel
    exact key a b ha hb
  inv_mem' := by
    intro a ha
    have h : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha.1
    rw [h]; exact ha

private instance : DecidablePred (· ∈ V4sub) := fun σ => by
  change Decidable (σ * σ = 1 ∧ Equiv.Perm.sign σ = 1 ∧
    (σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ = Equiv.swap 0 3 * Equiv.swap 1 2))
  infer_instance

private lemma s4_top : ⁅(⊤ : Subgroup S4), ⊤⁆ = alternatingGroup (Fin 4) := by
  apply le_antisymm
  · rw [commutator_le]
    intro a _ b _
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [commutatorElement_def, mul_comm, mul_left_comm, Int.units_mul_self]
  · intro σ hσ
    have key : ∀ σ : S4, Equiv.Perm.sign σ = 1 → ∃ a b : S4, ⁅a, b⁆ = σ := by decide +kernel
    obtain ⟨a, b, rfl⟩ := key σ (Equiv.Perm.mem_alternatingGroup.1 hσ)
    exact commutator_mem_commutator (mem_top _) (mem_top _)

private lemma s4_alt : ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ = V4sub := by
  apply le_antisymm
  · rw [commutator_le]
    intro a ha b hb
    have key : ∀ a b : S4, Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → ⁅a, b⁆ ∈ V4sub := by
      decide +kernel
    exact key a b (Equiv.Perm.mem_alternatingGroup.1 ha) (Equiv.Perm.mem_alternatingGroup.1 hb)
  · intro σ hσ
    have key : ∀ σ : S4, σ ∈ V4sub → ∃ a b : S4, Equiv.Perm.sign a = 1 ∧
        Equiv.Perm.sign b = 1 ∧ ⁅a, b⁆ = σ := by decide +kernel
    obtain ⟨a, b, ha, hb, rfl⟩ := key σ hσ
    exact commutator_mem_commutator (Equiv.Perm.mem_alternatingGroup.2 ha)
      (Equiv.Perm.mem_alternatingGroup.2 hb)

private lemma s4_V : ⁅V4sub, V4sub⁆ = ⊥ := by
  rw [eq_bot_iff, commutator_le]
  intro a ha b hb
  have key : ∀ a b : S4, a ∈ V4sub → b ∈ V4sub → ⁅a, b⁆ = 1 := by decide +kernel
  exact mem_bot.2 (key a b ha hb)

private lemma s4_perfect (H : Subgroup S4) (h : ⁅H, H⁆ = H) : H = ⊥ := by
  have step : ∀ K : Subgroup S4, H ≤ K → H ≤ ⁅K, K⁆ := fun K hK =>
    h.ge.trans (commutator_mono hK hK)
  have h1 := step ⊤ le_top
  rw [s4_top] at h1
  have h2 := step _ h1
  rw [s4_alt] at h2
  have h3 := step _ h2
  rw [s4_V] at h3
  exact le_bot_iff.1 h3

/-- A finite group of order at most `12` which equals its derived subgroup is trivial. -/
private lemma small_perfect (H : Type) [Group H] [Finite H]
    (hc : Nat.card H ∈ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ)) (h : _root_.commutator H = ⊤) :
    Nat.card H = 1 := by
  have solv : Group.IsSolvable H → Nat.card H = 1 := by
    intro hs
    by_contra h1
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1
      (lt_of_le_of_ne Nat.card_pos (Ne.symm h1))
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial H).ne h
  have sq : Squarefree (Nat.card H) → Nat.card H = 1 := by
    intro hs
    have : IsZGroup H := IsZGroup.of_squarefree hs
    exact solv inferInstance
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h1 | h2 | h3 | h4 | h5 | h6 | h10 | h12
  · exact h1
  · exact sq (h2 ▸ Nat.prime_two.squarefree)
  · exact sq (h3 ▸ Nat.prime_three.squarefree)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have p : IsPGroup 2 H := IsPGroup.of_card (n := 2) (by rw [h4]; norm_num)
    have : Group.IsNilpotent H := p.isNilpotent
    exact solv inferInstance
  · exact sq (h5 ▸ (by norm_num : Nat.Prime 5).squarefree)
  · exact sq (h6 ▸ (Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_two.squarefree,
      Nat.prime_three.squarefree⟩ : Squarefree (2 * 3)))
  · exact sq (h10 ▸ (Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_two.squarefree,
      (by norm_num : Nat.Prime 5).squarefree⟩ : Squarefree (2 * 5)))
  · exfalso
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have P : Sylow 3 H := default
    have f12 : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 4 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num),
        Nat.Prime.factorization_self Nat.prime_three]
    have cP : Nat.card (P : Subgroup H) = 3 := by
      rw [P.card_eq_multiplicity, h12, f12, pow_one]
    have idx : (P : Subgroup H).index = 4 := by
      have := (P : Subgroup H).card_mul_index
      rw [cP, h12] at this
      omega
    have hdvd : Nat.card (Sylow 3 H) ∣ 4 := idx ▸ P.card_dvd_index
    have hmod := card_sylow_modEq_one 3 H
    have h14 : Nat.card (Sylow 3 H) = 1 ∨ Nat.card (Sylow 3 H) = 4 := by
      have := Nat.le_of_dvd (by norm_num) hdvd
      unfold Nat.ModEq at hmod
      interval_cases h : Nat.card (Sylow 3 H) <;> omega
    rcases h14 with h1 | h4
    · have : Subsingleton (Sylow 3 H) := (Nat.card_eq_one_iff_unique.1 h1).1
      have : (P : Subgroup H).Normal := Sylow.normal_of_subsingleton P
      have q : Nat.card (H ⧸ (P : Subgroup H)) = 2 ^ 2 := idx
      have : IsMulCommutative (H ⧸ (P : Subgroup H)) :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq q
      have le : _root_.commutator H ≤ (P : Subgroup H) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.1 this
      rw [h, top_le_iff] at le
      rw [le, Subgroup.card_top, h12] at cP
      omega
    · have : Finite (Sylow 3 H) := inferInstance
      have e : Sylow 3 H ≃ Fin 4 := Finite.equivFinOfCardEq h4
      let ρ : H →* S4 := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (Sylow 3 H))
      have perf : ⁅ρ.range, ρ.range⁆ = ρ.range := by
        rw [MonoidHom.range_eq_map, ← map_commutator, ← _root_.commutator_def H, h]
      have triv := s4_perfect _ perf
      rw [MonoidHom.range_eq_bot_iff] at triv
      have fix : ∀ (g : H) (Q : Sylow 3 H), g • Q = Q := by
        intro g Q
        have h1 : e.permCongrHom (MulAction.toPermHom H (Sylow 3 H) g) = 1 :=
          DFunLike.congr_fun triv g
        have h2 : MulAction.toPermHom H (Sylow 3 H) g = 1 :=
          e.permCongrHom.injective (h1.trans (map_one _).symm)
        exact DFunLike.congr_fun h2 Q
      have : Subsingleton (Sylow 3 H) := ⟨fun Q R => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q R
        rw [← hg, fix g Q]⟩
      have := Finite.card_le_one_iff_subsingleton.2 this
      omega

abbrev A5 := alternatingGroup (Fin 5)

private lemma a5_card : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup]
  simp [Nat.factorial]

private lemma a5_proper (H : Subgroup A5) (hH : H ≠ ⊤) :
    Nat.card H ∈ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ) := by
  have hs : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hmul := H.card_mul_index
  rw [a5_card] at hmul
  have hi : 5 ≤ H.index := by
    by_contra hlt
    push_neg at hlt
    let ρ := MulAction.toPermHom A5 (A5 ⧸ H)
    have ker : ρ.ker = ⊥ := by
      rcases ρ.normal_ker.eq_bot_or_eq_top with h | h
      · exact h
      · refine absurd (eq_top_iff.2 fun g _ => ?_) hH
        have hg : g ∈ ρ.ker := h ▸ mem_top g
        rw [← normalCore_eq_ker] at hg
        exact normalCore_le H hg
    have inj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).1 ker
    have d := Subgroup.card_dvd_of_injective ρ inj
    rw [a5_card, Nat.card_perm] at d
    change 60 ∣ (H.index).factorial at d
    have : H.index ≠ 0 := index_ne_zero_of_finite
    interval_cases h : H.index <;> simp [Nat.factorial] at d
  have h12 : Nat.card H ≤ 12 := by
    have : Nat.card H * 5 ≤ 60 := hmul ▸ Nat.mul_le_mul_left _ hi
    omega
  have hd : Nat.card H ∣ 60 := ⟨_, hmul.symm⟩
  interval_cases h : Nat.card H <;> first | decide | omega

private lemma a5_perfect_proper (H : Subgroup A5) (h : ⁅H, H⁆ = H) (hH : H ≠ ⊤) : H = ⊥ := by
  have hc : _root_.commutator H = ⊤ := by
    apply map_injective H.subtype_injective
    rw [_root_.commutator_def H, map_commutator, ← MonoidHom.range_eq_map, range_subtype, h]
  exact card_eq_one.1 (small_perfect H (a5_proper H hH) hc)

private lemma a5_top : ⁅(⊤ : Subgroup A5), (⊤ : Subgroup A5)⁆ = (⊤ : Subgroup A5) := by
  have hs : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have n : (_root_.commutator A5).Normal := inferInstance
  rcases n.eq_bot_or_eq_top with h | h
  · exfalso
    have key : ∃ a b : A5, a * b ≠ b * a := by decide +kernel
    obtain ⟨a, b, hab⟩ := key
    have : ⁅a, b⁆ ∈ _root_.commutator A5 := commutator_mem_commutator (mem_top _) (mem_top _)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact hab this
  · exact h

/-- x.grp.order.lattice.12.solution -/
theorem lattice12 :
    (∀ (G : Type*) [Group G], (∀ H : Subgroup G, ⁅H, H⁆ ≤ H) ∧
      Monotone (fun H : Subgroup G => ⁅H, H⁆) ∧
      ⁅(⊥ : Subgroup G), (⊥ : Subgroup G)⁆ = (⊥ : Subgroup G) ∧
      (∀ H : Subgroup G, H ≤ ⁅H, H⁆ ↔ ⁅H, H⁆ = H) ∧
      ⁅sSup {H : Subgroup G | ⁅H, H⁆ = H}, sSup {H : Subgroup G | ⁅H, H⁆ = H}⁆ =
        sSup {H : Subgroup G | ⁅H, H⁆ = H}) ∧
    (⁅(⊤ : Subgroup S4), ⊤⁆ = alternatingGroup (Fin 4) ∧
      (∃ V : Subgroup S4, ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ = V ∧
        Nat.card V = 4 ∧ V.Normal ∧ ⁅V, V⁆ = ⊥)) ∧
    (∀ H : Subgroup S4, ⁅H, H⁆ = H ↔ H = ⊥) ∧
    (∀ H : Subgroup A5, ⁅H, H⁆ = H ↔ H = ⊥ ∨ H = ⊤) := by
  refine ⟨?_, ⟨s4_top, V4sub, s4_alt, ?_, ?_, s4_V⟩, ?_, ?_⟩
  · intro G _
    have le : ∀ H : Subgroup G, ⁅H, H⁆ ≤ H := fun H => commutator_le_self H
    refine ⟨le, fun H K h => commutator_mono h h, commutator_bot_left _,
      fun H => ⟨fun h => le_antisymm (le H) h, fun h => h.ge⟩, le_antisymm (le _) ?_⟩
    refine sSup_le fun H hH => ?_
    have : H ≤ sSup {H : Subgroup G | ⁅H, H⁆ = H} := le_sSup hH
    exact hH.ge.trans (commutator_mono this this)
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [← s4_alt]
    infer_instance
  · intro H
    exact ⟨s4_perfect H, fun h => h ▸ commutator_bot_left _⟩
  · intro H
    constructor
    · intro h
      by_cases hH : H = ⊤
      · exact Or.inr hH
      · exact Or.inl (a5_perfect_proper H h hH)
    · rintro (rfl | rfl)
      exacts [commutator_bot_left _, a5_top]

/-! ### x.grp.order.lattice.13 -/

/-- x.grp.order.lattice.13.solution -/
theorem lattice13 (A B : Type*) (f : A → B) (g : B → A) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ h : A → B, Function.Bijective h := by
  let Φ : Set A →o Set A := ⟨fun X => (g '' (f '' X)ᶜ)ᶜ, fun X Y h =>
    Set.compl_subset_compl.2 (Set.image_mono
      (Set.compl_subset_compl.2 (Set.image_mono h)))⟩
  set X := Φ.lfp with hXdef
  have hX : (g '' (f '' X)ᶜ)ᶜ = X := Φ.map_lfp
  have hc : Xᶜ = g '' (f '' X)ᶜ := by
    conv_lhs => rw [← hX]
    rw [compl_compl]
  have hk : ∀ a, a ∉ X → ∃ b, b ∉ f '' X ∧ g b = a := by
    intro a ha
    have : a ∈ g '' (f '' X)ᶜ := hc ▸ ha
    exact this
  classical
  let h : A → B := fun a => if ha : a ∈ X then f a else (hk a ha).choose
  have h1 : ∀ a ∈ X, h a = f a := fun a ha => dif_pos ha
  have h2 : ∀ a, a ∉ X → h a ∉ f '' X ∧ g (h a) = a := by
    intro a ha
    have e : h a = (hk a ha).choose := dif_neg ha
    rw [e]; exact (hk a ha).choose_spec
  refine ⟨h, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · rw [h1 a ha, h1 b hb] at hab; exact hf hab
    · exact absurd ⟨a, ha, (h1 a ha).symm.trans hab⟩ (h2 b hb).1
    · exact absurd ⟨b, hb, (h1 b hb).symm.trans hab.symm⟩ (h2 a ha).1
    · rw [← (h2 a ha).2, ← (h2 b hb).2, hab]
  · intro b
    by_cases hb : b ∈ f '' X
    · obtain ⟨a, ha, rfl⟩ := hb
      exact ⟨a, h1 a ha⟩
    · have : g b ∉ X := by
        have : g b ∈ Xᶜ := hc ▸ ⟨b, hb, rfl⟩
        exact this
      exact ⟨g b, hg (h2 _ this).2⟩

/-! ### x.grp.order.lattice.14 -/

/-- x.grp.order.lattice.14.solution -/
theorem lattice14 :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), IsAtom H ↔ (Nat.card H).Prime) ∧
    (∀ H : AddSubgroup ℤ, ¬ IsAtom H) ∧
    (∀ H : AddSubgroup ℤ, IsCoatom H ↔ ∃ p : ℕ, p.Prime ∧ H = AddSubgroup.zmultiples (p : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ H
    constructor
    · intro hH
      obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.1 hH.1
      obtain ⟨h, hh, hne⟩ : ∃ g : G, g ∈ H ∧ g ≠ 1 :=
        ⟨x, x.2, fun e => hx (Subtype.ext e)⟩
      have eq : ∀ g : G, g ∈ H → g ≠ 1 → zpowers g = H := by
        intro g hg hg1
        have le : zpowers g ≤ H := zpowers_le.2 hg
        rcases le.lt_or_eq with l | e
        · exact absurd (hH.2 _ l) (by simpa using hg1)
        · exact e
      have e1 := eq h hh hne
      have n1 : orderOf h ≠ 1 := by simpa using hne
      have n0 : orderOf h ≠ 0 := (orderOf_pos h).ne'
      set p := (orderOf h).minFac with hp
      have pp : p.Prime := Nat.minFac_prime n1
      have pd : p ∣ orderOf h := Nat.minFac_dvd _
      have o : orderOf (h ^ (orderOf h / p)) = p := by
        rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) pd)
          pp.pos).ne' (Nat.div_dvd_of_dvd pd), Nat.div_div_self pd n0]
      have e2 : zpowers (h ^ (orderOf h / p)) = H := by
        refine eq _ (pow_mem hh _) fun c => ?_
        rw [c, orderOf_one] at o
        exact pp.one_lt.ne o
      rw [← e2, Nat.card_zpowers, o]; exact pp
    · intro hp
      refine ⟨fun c => ?_, fun K hK => ?_⟩
      · rw [c, card_bot] at hp
        exact Nat.not_prime_one hp
      · rcases (Nat.dvd_prime hp).1 (card_dvd_of_le hK.le) with h | h
        · exact card_eq_one.1 h
        · exact absurd (eq_of_le_of_card_ge hK.le h.ge) hK.ne
  · intro H hH
    obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    subst ha
    have a0 : a ≠ 0 := fun e => hH.1 (AddSubgroup.zmultiples_eq_bot.2 e)
    have le : AddSubgroup.zmultiples (2 * a) ≤ AddSubgroup.zmultiples a := by
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
      exact Dvd.intro_left _ rfl
    have lt : AddSubgroup.zmultiples (2 * a) < AddSubgroup.zmultiples a := by
      refine lt_of_le_not_ge le fun c => ?_
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff] at c
      have : (2 : ℤ) ∣ 1 := (mul_dvd_mul_iff_right a0).1 (by simpa using c)
      omega
    have := hH.2 _ lt
    rw [AddSubgroup.zmultiples_eq_bot] at this
    omega
  · have le : ∀ a b : ℤ, AddSubgroup.zmultiples a ≤ AddSubgroup.zmultiples b ↔ b ∣ a := by
      intro a b
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
    have top : ∀ a : ℤ, AddSubgroup.zmultiples a = ⊤ ↔ a ∣ 1 := by
      intro a
      constructor
      · intro h
        exact Int.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (1 : ℤ))
      · intro h
        rw [eq_top_iff]
        intro x _
        exact Int.mem_zmultiples_iff.2 (h.trans (one_dvd x))
    have key : ∀ n : ℕ, IsCoatom (AddSubgroup.zmultiples (n : ℤ)) ↔ n.Prime := by
      intro n
      have top' : ∀ m : ℕ, AddSubgroup.zmultiples (m : ℤ) = ⊤ ↔ m = 1 := by
        intro m
        rw [top, ← Nat.cast_one, Int.natCast_dvd_natCast, Nat.dvd_one]
      constructor
      · intro h
        have n1 : n ≠ 1 := fun e => h.1 ((top' n).2 e)
        have n0 : n ≠ 0 := by
          rintro rfl
          have l : AddSubgroup.zmultiples ((0 : ℕ) : ℤ) < AddSubgroup.zmultiples ((2 : ℕ) : ℤ) := by
            refine lt_of_le_not_ge ((le _ _).2 (by simp)) fun c => ?_
            rw [le] at c
            norm_num at c
          have := (top' 2).1 (h.2 _ l)
          omega
        refine Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩
        have l : AddSubgroup.zmultiples (n : ℤ) ≤ AddSubgroup.zmultiples (m : ℤ) :=
          (le _ _).2 (Int.natCast_dvd_natCast.2 hm)
        rcases l.lt_or_eq with l | e
        · exact Or.inl ((top' m).1 (h.2 _ l))
        · have := (le _ _).1 e.ge
          exact Or.inr (Nat.dvd_antisymm hm (Int.natCast_dvd_natCast.1 this))
      · intro hp
        refine ⟨fun e => hp.one_lt.ne' ((top' n).1 e), fun K hK => ?_⟩
        obtain ⟨b, hb⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq K).1 inferInstance
        subst hb
        rw [← Int.zmultiples_natAbs b] at hK ⊢
        have d := Int.natCast_dvd_natCast.1 ((le _ _).1 hK.le)
        rcases (Nat.dvd_prime hp).1 d with h | h
        · exact (top' _).2 h
        · rw [h] at hK; exact absurd hK (lt_irrefl _)
    intro H
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
      rw [← Int.zmultiples_natAbs] at ha
      subst ha
      exact ⟨_, (key _).1 h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (key p).2 hp

/-! ### x.grp.order.lattice.15 -/

abbrev S3 := Equiv.Perm (Fin 3)

abbrev t12 : S3 := Equiv.swap 0 1
abbrev t13 : S3 := Equiv.swap 0 2
abbrev t23 : S3 := Equiv.swap 1 2

private def T (t : S3) : Subgroup S3 := zpowers t
abbrev A3 : Subgroup S3 := alternatingGroup (Fin 3)

private lemma mem_zp_sq {G : Type*} [Group G] (g x : G) (h : g * g = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact h
    change g ^ k = 1 ∨ g ^ k = g
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    exacts [one_mem _, mem_zpowers _]

private lemma mem_T (t x : S3) (h : t * t = 1) : x ∈ T t ↔ x = 1 ∨ x = t := mem_zp_sq t x h

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma s3_finsets : ∀ s : Finset S3, (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
      (∀ x, x ∈ s ↔ x = 1) ∨ (∀ x, x ∈ s ↔ x = 1 ∨ x = t12) ∨
      (∀ x, x ∈ s ↔ x = 1 ∨ x = t13) ∨ (∀ x, x ∈ s ↔ x = 1 ∨ x = t23) ∨
      (∀ x, x ∈ s ↔ Equiv.Perm.sign x = 1) ∨ (∀ x, x ∈ s) := by decide +kernel

private lemma s3_classify (K : Subgroup S3) :
    K = ⊥ ∨ K = T t12 ∨ K = T t13 ∨ K = T t23 ∨ K = A3 ∨ K = ⊤ := by
  classical
  have hs : ∀ x, x ∈ (Finset.univ.filter (· ∈ K)) ↔ x ∈ K := by simp
  rcases s3_finsets (Finset.univ.filter (· ∈ K)) ⟨(hs 1).2 (one_mem K),
    fun a ha b hb => (hs _).2 (mul_mem ((hs a).1 ha) ((hs b).1 hb))⟩ with h | h | h | h | h | h
  · left; ext x; rw [← hs, h, mem_bot]
  · right; left; ext x; rw [← hs, h, mem_T _ _ (by decide)]
  · right; right; left; ext x; rw [← hs, h, mem_T _ _ (by decide)]
  · right; right; right; left; ext x; rw [← hs, h, mem_T _ _ (by decide)]
  · right; right; right; right; left; ext x
    rw [← hs, h, Equiv.Perm.mem_alternatingGroup]
  · right; right; right; right; right; rw [eq_top_iff]; intro x _; exact (hs x).1 (h x)

private lemma s3_sup (H K : Subgroup S3) (a b : S3) (ha : a ∈ H) (hb : b ∈ K)
    (h : (a = t12 ∧ (b = t13 ∨ b = t23 ∨ b = finRotate 3)) ) : H ⊔ K = ⊤ := by
  have ha' : a ∈ H ⊔ K := Subgroup.mem_sup_left ha
  have hb' : b ∈ H ⊔ K := Subgroup.mem_sup_right hb
  obtain ⟨rfl, hb''⟩ := h
  rcases s3_classify (H ⊔ K) with e | e | e | e | e | e
  · rw [e, mem_bot] at ha'; exact absurd ha' (by decide)
  · rw [e, mem_T _ _ (by decide)] at hb'
    rcases hb'' with rfl | rfl | rfl <;> exact absurd hb' (by decide)
  · rw [e, mem_T _ _ (by decide)] at ha'; exact absurd ha' (by decide)
  · rw [e, mem_T _ _ (by decide)] at ha'; exact absurd ha' (by decide)
  · rw [e, Equiv.Perm.mem_alternatingGroup] at ha'; exact absurd ha' (by decide)
  · exact e

private lemma coe_T (t : S3) (h : t * t = 1) : (T t : Set S3) = (({1, t} : Finset S3) : Set S3) := by
  ext x; simp [mem_T t x h]

private lemma coe_A3 : (A3 : Set S3) =
    ((Finset.univ.filter fun x : S3 => Equiv.Perm.sign x = 1) : Set S3) := by
  ext x; simp [Equiv.Perm.mem_alternatingGroup]

private lemma s3_complements (K : Subgroup S3) :
    IsCompl (T t12) K ↔ K = T t13 ∨ K = T t23 ∨ K = A3 := by
  have m12 : t12 ∈ T t12 := mem_zpowers _
  constructor
  · intro h
    rcases s3_classify K with rfl | rfl | rfl | rfl | rfl | rfl
    · have := h.codisjoint.eq_top
      rw [sup_bot_eq] at this
      have : t13 ∈ T t12 := this ▸ mem_top _
      rw [mem_T _ _ (by decide)] at this
      exact absurd this (by decide)
    · have := h.disjoint.eq_bot
      rw [inf_idem] at this
      rw [this, mem_bot] at m12
      exact absurd m12 (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have := h.disjoint.eq_bot
      rw [inf_top_eq] at this
      rw [this, mem_bot] at m12
      exact absurd m12 (by decide)
  · intro h
    have dis : t12 ∉ K → Disjoint (T t12) K := by
      intro hk
      rw [disjoint_def]
      intro x hx hxK
      rw [mem_T _ _ (by decide)] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact absurd hxK hk
    rcases h with rfl | rfl | rfl
    · refine ⟨dis (by rw [mem_T _ _ (by decide)]; decide), codisjoint_iff.2 ?_⟩
      exact s3_sup _ _ t12 t13 m12 (mem_zpowers _) ⟨rfl, Or.inl rfl⟩
    · refine ⟨dis (by rw [mem_T _ _ (by decide)]; decide), codisjoint_iff.2 ?_⟩
      exact s3_sup _ _ t12 t23 m12 (mem_zpowers _) ⟨rfl, Or.inr (Or.inl rfl)⟩
    · refine ⟨dis (by rw [Equiv.Perm.mem_alternatingGroup]; decide), codisjoint_iff.2 ?_⟩
      refine s3_sup _ _ t12 (finRotate 3) m12 ?_ ⟨rfl, Or.inr (Or.inr rfl)⟩
      rw [Equiv.Perm.mem_alternatingGroup]; decide

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

abbrev va : V4 := Multiplicative.ofAdd (1, 0)
abbrev vb : V4 := Multiplicative.ofAdd (0, 1)

private lemma mem_V (t x : V4) : x ∈ zpowers t ↔ x = 1 ∨ x = t :=
  mem_zp_sq t x (by revert t; decide)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma v4_finsets : ∀ s : Finset V4, (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
      (∀ x, x ∈ s ↔ x = 1) ∨ (∀ x, x ∈ s ↔ x = 1 ∨ x = va) ∨
      (∀ x, x ∈ s ↔ x = 1 ∨ x = vb) ∨ (∀ x, x ∈ s ↔ x = 1 ∨ x = va * vb) ∨
      (∀ x, x ∈ s) := by decide +kernel

private lemma v4_classify (K : Subgroup V4) :
    K = ⊥ ∨ K = zpowers va ∨ K = zpowers vb ∨ K = zpowers (va * vb) ∨ K = ⊤ := by
  classical
  have hs : ∀ x, x ∈ (Finset.univ.filter (· ∈ K)) ↔ x ∈ K := by simp
  rcases v4_finsets (Finset.univ.filter (· ∈ K)) ⟨(hs 1).2 (one_mem K),
    fun a ha b hb => (hs _).2 (mul_mem ((hs a).1 ha) ((hs b).1 hb))⟩ with h | h | h | h | h
  · left; ext x; rw [← hs, h, mem_bot]
  · right; left; ext x; rw [← hs, h, mem_V]
  · right; right; left; ext x; rw [← hs, h, mem_V]
  · right; right; right; left; ext x; rw [← hs, h, mem_V]
  · right; right; right; right; rw [eq_top_iff]; intro x _; exact (hs x).1 (h x)

private lemma v4_complements (K : Subgroup V4) :
    IsCompl (zpowers va) K ↔ K = zpowers vb ∨ K = zpowers (va * vb) := by
  have ma : va ∈ zpowers va := mem_zpowers _
  constructor
  · intro h
    rcases v4_classify K with rfl | rfl | rfl | rfl | rfl
    · have := h.codisjoint.eq_top
      rw [sup_bot_eq] at this
      have : vb ∈ zpowers va := this ▸ mem_top _
      rw [mem_V] at this
      exact absurd this (by decide)
    · have := h.disjoint.eq_bot
      rw [inf_idem] at this
      rw [this, mem_bot] at ma
      exact absurd ma (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have := h.disjoint.eq_bot
      rw [inf_top_eq] at this
      rw [this, mem_bot] at ma
      exact absurd ma (by decide)
  · intro h
    have key : ∀ t : V4, t ≠ 1 → t ≠ va → IsCompl (zpowers va) (zpowers t) := by
      intro t h1 h2
      refine ⟨?_, codisjoint_iff.2 ?_⟩
      · rw [disjoint_def]
        intro x hx hxK
        rw [mem_V] at hx hxK
        rcases hx with rfl | rfl
        · rfl
        · rcases hxK with h | h
          · exact h
          · exact absurd h.symm h2
      · rw [eq_top_iff]
        intro x _
        have : ∀ t x : V4, t ≠ 1 → t ≠ va → x = 1 ∨ x = va ∨ x = t ∨ x = va * t := by decide
        rcases this t x h1 h2 with rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_sup_left ma
        · exact Subgroup.mem_sup_right (mem_zpowers _)
        · exact mul_mem (Subgroup.mem_sup_left ma) (Subgroup.mem_sup_right (mem_zpowers _))
    rcases h with rfl | rfl
    · exact key _ (by decide) (by decide)
    · exact key _ (by decide) (by decide)

private lemma compl_iff_mul (G : Type*) [Group G] (H K : Subgroup G) (h : IsCompl H K) :
    IsComplement' H K ↔ (H : Set G) * (K : Set G) = Set.univ :=
  ⟨fun c => c.mul_eq, fun c => isComplement'_of_disjoint_and_mul_eq_univ h.disjoint c⟩

private lemma compl_of_normal (G : Type*) [Group G] (H K : Subgroup G) (h : IsCompl H K)
    (n : K.Normal ∨ H.Normal) : IsComplement' H K := by
  refine isComplement'_of_disjoint_and_mul_eq_univ h.disjoint ?_
  have t := h.codisjoint.eq_top
  rcases n with n | n
  · rw [← mul_normal, t, coe_top]
  · rw [← normal_mul, t, coe_top]

/-- x.grp.order.lattice.15.solution -/
theorem lattice15 :
    (∀ K : Subgroup S3, IsCompl (zpowers t12) K ↔ K = zpowers t13 ∨ K = zpowers t23 ∨ K = A3) ∧
    (∀ K : Subgroup S3, IsCompl (zpowers t12) K →
      ((∀ g : S3, ∃ h ∈ zpowers t12, ∃ k ∈ K, g = h * k) ↔ K = A3)) ∧
    (((zpowers t12 : Set S3) * (zpowers t13 : Set S3)).ncard = 4 ∧
      ((zpowers t12 : Set S3) * (zpowers t23 : Set S3)).ncard = 4 ∧
      ((zpowers t12 : Set S3) * (A3 : Set S3)).ncard = 6) ∧
    (¬ ∃ M : Subgroup S3, (M : Set S3) = (zpowers t12 : Set S3) * (zpowers t13 : Set S3)) ∧
    (∀ K : Subgroup V4, IsCompl (zpowers va) K ↔ K = zpowers vb ∨ K = zpowers (va * vb)) ∧
    (∀ K : Subgroup V4, IsCompl (zpowers va) K →
      ∀ g : V4, ∃ h ∈ zpowers va, ∃ k ∈ K, g = h * k) ∧
    (∀ (K : Subgroup V4), K.Normal ∧ ((zpowers va ⊔ K : Subgroup V4) : Set V4) =
      (zpowers va : Set V4) * (K : Set V4)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), IsCompl H K →
      (IsComplement' H K ↔ (H : Set G) * (K : Set G) = Set.univ)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), IsCompl H K → K.Normal ∨ H.Normal →
      IsComplement' H K) := by
  have c12 : ((zpowers t12 : Set S3) * (zpowers t13 : Set S3)).ncard = 4 ∧
      ((zpowers t12 : Set S3) * (zpowers t23 : Set S3)).ncard = 4 ∧
      ((zpowers t12 : Set S3) * (A3 : Set S3)).ncard = 6 := by
    have h1 : (zpowers t12 : Set S3) = (({1, t12} : Finset S3) : Set S3) := coe_T _ (by decide)
    have h2 : (zpowers t13 : Set S3) = (({1, t13} : Finset S3) : Set S3) := coe_T _ (by decide)
    have h3 : (zpowers t23 : Set S3) = (({1, t23} : Finset S3) : Set S3) := coe_T _ (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2, ← Finset.coe_mul, Set.ncard_coe_finset]; decide
    · rw [h1, h3, ← Finset.coe_mul, Set.ncard_coe_finset]; decide
    · rw [h1, coe_A3, ← Finset.coe_mul, Set.ncard_coe_finset]; decide
  have mp : ∀ (G : Type) [Group G] (H K : Subgroup G),
      (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) → (H : Set G) * (K : Set G) = Set.univ := by
    intro G _ H K h
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := h g
    exact Set.mul_mem_mul ha hb
  have v : ∀ (K : Subgroup V4), K.Normal ∧ ((zpowers va ⊔ K : Subgroup V4) : Set V4) =
      (zpowers va : Set V4) * (K : Set V4) := by
    intro K
    have : K.Normal := inferInstance
    exact ⟨this, mul_normal _ _⟩
  refine ⟨s3_complements, ?_, c12, ?_, v4_complements, ?_, v,
    fun G _ => compl_iff_mul G, fun G _ => compl_of_normal G⟩
  · intro K hK
    constructor
    · intro h
      have u := mp _ _ _ h
      rcases (s3_complements K).1 hK with rfl | rfl | rfl
      · have := c12.1
        change ((zpowers t12 : Set S3) * (zpowers t13 : Set S3)) = Set.univ at u
        rw [u, Set.ncard_univ, Nat.card_perm, Nat.card_fin] at this
        exact absurd this (by decide)
      · have := c12.2.1
        change ((zpowers t12 : Set S3) * (zpowers t23 : Set S3)) = Set.univ at u
        rw [u, Set.ncard_univ, Nat.card_perm, Nat.card_fin] at this
        exact absurd this (by decide)
      · rfl
    · rintro rfl g
      have key : ∀ g : S3, ∃ h : S3, (h = 1 ∨ h = t12) ∧
          ∃ k : S3, Equiv.Perm.sign k = 1 ∧ g = h * k := by decide
      obtain ⟨h, hh, k, hk, e⟩ := key g
      exact ⟨h, (mem_T t12 h (by decide)).2 hh, k, Equiv.Perm.mem_alternatingGroup.2 hk, e⟩
  · rintro ⟨M, hM⟩
    have d : Nat.card M ∣ Nat.card S3 := card_subgroup_dvd_card M
    have : Nat.card M = 4 := by
      change Nat.card (M : Set S3) = 4
      rw [hM, Nat.card_coe_set_eq]; exact c12.1
    rw [this, Nat.card_perm, Nat.card_fin] at d
    exact absurd d (by decide)
  · intro K hK g
    have c := (compl_of_normal _ _ _ hK (Or.inl (v K).1)).mul_eq
    have : g ∈ (zpowers va : Set V4) * (K : Set V4) := c ▸ Set.mem_univ g
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 this
    exact ⟨a, ha, b, hb, e.symm⟩

/-! ### x.grp.order.lattice.16 -/

/-- The order on `Fin (k+1)` with `0` at the bottom, the last element on top, and the strict
relations `R` between the others. -/
def le (k : ℕ) (R : List (Fin (k+1) × Fin (k+1))) (i j : Fin (k+1)) : Prop :=
  i = j ∨ i = 0 ∨ j = Fin.last k ∨ (i, j) ∈ R

instance (k R) : DecidableRel (le k R) := fun i j => by unfold le; infer_instance

/-- `le k R` is a partial order in which any two elements have a join and a meet. -/
def IsLat (k : ℕ) (R : List (Fin (k+1) × Fin (k+1))) : Prop :=
  (∀ a, le k R a a) ∧ (∀ a b, le k R a b → le k R b a → a = b) ∧
  (∀ a b c, le k R a b → le k R b c → le k R a c) ∧
  (∀ a b, ∃ u, le k R a u ∧ le k R b u ∧ ∀ v, le k R a v → le k R b v → le k R u v) ∧
  (∀ a b, ∃ u, le k R u a ∧ le k R u b ∧ ∀ v, le k R v a → le k R v b → le k R v u)

instance (k R) : Decidable (IsLat k R) := by unfold IsLat; infer_instance

def Trans' (k : ℕ) (R : List (Fin (k+1) × Fin (k+1))) : Prop :=
  ∀ a b c, le k R a b → le k R b c → le k R a c

instance (k R) : Decidable (Trans' k R) := by unfold Trans'; infer_instance

/-- The lattice `L` is isomorphic to `le k R`. -/
def IsoTo (L : Type*) [LE L] (k : ℕ) (R : List (Fin (k+1) × Fin (k+1))) : Prop :=
  ∃ f : L ≃ Fin (k+1), ∀ x y, x ≤ y ↔ le k R (f x) (f y)

def mids (k : ℕ) : List (Fin (k+1) × Fin (k+1)) :=
  ((List.finRange (k+1)).product (List.finRange (k+1))).filter
    fun p => decide (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Fin.last k)

private lemma normal_form_po (k : ℕ) (L : Type*) [PartialOrder L] [BoundedOrder L] [Finite L]
    (hc : Nat.card L = k + 1) :
    ∃ R ∈ (mids k).sublists, Trans' k R ∧ IsoTo L k R := by
  classical
  have := Fintype.ofFinite L
  have : Fintype (LinearExtension L) := inferInstanceAs (Fintype L)
  have hc' : Fintype.card (LinearExtension L) = k + 1 := by
    rw [← hc, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  let e : Fin (k+1) ≃o LinearExtension L := monoEquivOfFin (LinearExtension L) hc'
  let f : L ≃ Fin (k+1) := e.symm.toEquiv
  have mono : ∀ x y : L, x ≤ y → f x ≤ f y := fun x y h =>
    e.symm.monotone (toLinearExtension.monotone h)
  have bot : f ⊥ = 0 := by
    have := mono ⊥ (f.symm 0) bot_le
    rw [f.apply_symm_apply] at this
    exact le_antisymm this (Fin.zero_le _)
  have top : f ⊤ = Fin.last k := by
    have := mono (f.symm (Fin.last k)) ⊤ le_top
    rw [f.apply_symm_apply] at this
    exact le_antisymm (Fin.le_last _) this
  let R := (mids k).filter fun p => decide (f.symm p.1 ≤ f.symm p.2)
  have iso : ∀ i j : Fin (k+1), f.symm i ≤ f.symm j ↔ le k R i j := by
    intro i j
    constructor
    · intro h
      by_cases h1 : i = j
      · exact Or.inl h1
      by_cases h2 : i = 0
      · exact Or.inr (Or.inl h2)
      by_cases h3 : j = Fin.last k
      · exact Or.inr (Or.inr (Or.inl h3))
      refine Or.inr (Or.inr (Or.inr (List.mem_filter.2 ⟨?_, decide_eq_true h⟩)))
      refine List.mem_filter.2 ⟨List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩,
        decide_eq_true ⟨Fin.pos_of_ne_zero h2, ?_, lt_of_le_of_ne (Fin.le_last _) h3⟩⟩
      have := mono _ _ h
      rw [f.apply_symm_apply, f.apply_symm_apply] at this
      exact lt_of_le_of_ne this h1
    · rintro (rfl | rfl | rfl | h)
      · exact le_rfl
      · rw [← bot, f.symm_apply_apply]; exact bot_le
      · rw [← top, f.symm_apply_apply]; exact le_top
      · exact of_decide_eq_true (List.mem_filter.1 h).2
  refine ⟨R, List.mem_sublists.2 List.filter_sublist, ?_, f, fun x y => ?_⟩
  · intro a b c h1 h2
    exact (iso _ _).1 (((iso _ _).2 h1).trans ((iso _ _).2 h2))
  · rw [← iso, f.symm_apply_apply, f.symm_apply_apply]

private lemma normal_form (k : ℕ) (L : Type*) [Lattice L] [Finite L] (hc : Nat.card L = k + 1) :
    ∃ R ∈ (mids k).sublists, Trans' k R ∧ IsoTo L k R := by
  have := Fintype.ofFinite L
  have : Nonempty L := (Nat.card_pos_iff.1 (by omega)).1
  have : BoundedOrder L := Fintype.toBoundedOrder L
  exact normal_form_po k L hc

private lemma IsoTo_of (k : ℕ) (L : Type*) [LE L] (R S : List (Fin (k+1) × Fin (k+1)))
    (h : IsoTo L k R) (p : Fin (k+1) → Fin (k+1)) (hp : Function.Bijective p)
    (hps : ∀ i j, le k R i j ↔ le k S (p i) (p j)) : IsoTo L k S := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans (Equiv.ofBijective p hp), fun x y => (hf x y).trans (hps _ _)⟩

def reps1 : List (List (Fin 1 × Fin 1)) := [[]]
def reps2 : List (List (Fin 2 × Fin 2)) := [[]]
def reps3 : List (List (Fin 3 × Fin 3)) := [[]]
/-- The square and the chain. -/
def reps4 : List (List (Fin 4 × Fin 4)) := [[], [(1,2)]]
/-- `M₃`, `N₅`, the two squares with an extra element, the chain. -/
def reps5 : List (List (Fin 5 × Fin 5)) :=
  [[], [(1,2)], [(1,2),(1,3)], [(1,3),(2,3)], [(1,2),(1,3),(2,3)]]
def reps6 : List (List (Fin 6 × Fin 6)) :=
  [[], [(1,2)], [(1,2),(1,3)], [(1,2),(3,4)], [(1,3),(2,3)], [(1,2),(1,3),(1,4)],
   [(1,2),(1,3),(2,3)], [(1,2),(1,4),(3,4)], [(1,4),(2,4),(3,4)],
   [(1,2),(1,3),(1,4),(2,3)], [(1,2),(1,4),(2,4),(3,4)],
   [(1,2),(1,3),(1,4),(2,3),(2,4)], [(1,2),(1,3),(1,4),(2,4),(3,4)],
   [(1,3),(1,4),(2,3),(2,4),(3,4)], [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]]
/-- `1, 2` both below `3, 4`. -/
def bfly : List (Fin 6 × Fin 6) := [(1,3),(1,4),(2,3),(2,4)]

/-- No two entries of `reps` are isomorphic. -/
private def Distinct (k : ℕ) (reps : List (List (Fin (k+1) × Fin (k+1)))) : Prop :=
  reps.Pairwise fun R S => ∀ p : Equiv.Perm (Fin (k+1)), ¬ ∀ i j, le k R i j ↔ le k S (p i) (p j)

private instance (k reps) : Decidable (Distinct k reps) := by unfold Distinct; infer_instance

private def Count (k : ℕ) (reps : List (List (Fin (k+1) × Fin (k+1)))) : Prop :=
  (∀ R ∈ reps, IsLat k R) ∧ Distinct k reps ∧
  ∀ (L : Type) [Lattice L] [Finite L], Nat.card L = k + 1 → ∃ R ∈ reps, IsoTo L k R

private lemma count_small (k : ℕ) (reps : List (List (Fin (k+1) × Fin (k+1))))
    (h1 : ∀ R ∈ reps, IsLat k R) (h2 : Distinct k reps)
    (h3 : ∀ R ∈ (mids k).sublists, Trans' k R → ∃ S ∈ reps, ∃ p : Equiv.Perm (Fin (k+1)),
      ∀ i j, le k R i j ↔ le k S (p i) (p j)) : Count k reps := by
  refine ⟨h1, h2, fun L _ _ hc => ?_⟩
  obtain ⟨R, hR, ht, hi⟩ := normal_form k L hc
  obtain ⟨S, hS, p, hp⟩ := h3 R hR ht
  exact ⟨S, hS, IsoTo_of k L R S hi p p.bijective hp⟩

private lemma c1 : Count 0 reps1 :=
  count_small _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma c2 : Count 1 reps2 :=
  count_small _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma c3 : Count 2 reps3 :=
  count_small _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma c4 : Count 3 reps4 :=
  count_small _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma c5 : Count 4 reps5 :=
  count_small _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Extend a map of the four middle elements to one fixing bottom and top. -/
private def lift (p : Fin 4 → Fin 4) (i : Fin 6) : Fin 6 :=
  if h : i = 0 ∨ i = 5 then i else
    ⟨(p ⟨i.val - 1, by
      have := i.isLt
      have h0 : i.val ≠ 0 := fun e => h (Or.inl (Fin.ext e))
      have h5 : i.val ≠ 5 := fun e => h (Or.inr (Fin.ext e))
      omega⟩).val + 1, by omega⟩

private lemma lift_bij (p : Equiv.Perm (Fin 4)) : Function.Bijective (lift p) := by
  refine Finite.injective_iff_bijective.1 ?_
  revert p
  unfold Function.Injective
  decide +kernel

private lemma six_sur : ∀ R ∈ (mids 5).sublists, Trans' 5 R →
    ∃ S ∈ reps6 ++ [bfly], ∃ p : Equiv.Perm (Fin 4),
      ∀ i j, le 5 R i j ↔ le 5 S (lift p i) (lift p j) := by decide +kernel

private lemma six_lat : ∀ R ∈ reps6, IsLat 5 R := by decide +kernel

private lemma six_lift_distinct : (reps6 ++ [bfly]).Pairwise fun R S =>
    ∀ p : Equiv.Perm (Fin 4), ¬ ∀ i j, le 5 R i j ↔ le 5 S (lift p i) (lift p j) := by
  decide +kernel

/-- An isomorphism of bounded orders on six elements fixes bottom and top. -/
private lemma lift_of_iso (R S : List (Fin 6 × Fin 6)) (e : Equiv.Perm (Fin 6))
    (h : ∀ i j, le 5 R i j ↔ le 5 S (e i) (e j))
    (hS : ∀ x, le 5 S x 0 → x = 0) (hS' : ∀ x, le 5 S 5 x → x = 5) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i j, le 5 R i j ↔ le 5 S (lift p i) (lift p j) := by
  have e0 : e 0 = 0 := by
    have := (h 0 (e.symm 0)).1 (Or.inr (Or.inl rfl))
    rw [e.apply_symm_apply] at this
    exact hS _ this
  have e5 : e 5 = 5 := by
    have := (h (e.symm 5) 5).1 (Or.inr (Or.inr (Or.inl rfl)))
    rw [e.apply_symm_apply] at this
    exact hS' _ this
  have key : ∀ e : Equiv.Perm (Fin 6), e 0 = 0 → e 5 = 5 →
      ∃ p : Equiv.Perm (Fin 4), ∀ i, lift p i = e i := by
    intro e e0 e5
    have mid : ∀ i : Fin 4, (e ⟨i.val + 1, by omega⟩).val ≠ 0 ∧
        (e ⟨i.val + 1, by omega⟩).val ≠ 5 := by
      intro i
      constructor
      · intro c
        have : e ⟨i.val + 1, by omega⟩ = e 0 := by rw [e0]; exact Fin.ext c
        have := congrArg Fin.val (e.injective this)
        simp at this
      · intro c
        have : e ⟨i.val + 1, by omega⟩ = e 5 := by rw [e5]; exact Fin.ext c
        have := congrArg Fin.val (e.injective this)
        have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
        simp only [h5] at this
        omega
    let q : Fin 4 → Fin 4 := fun i => ⟨(e ⟨i.val + 1, by omega⟩).val - 1, by
      have := (e ⟨i.val + 1, by omega⟩).isLt
      have := mid i
      omega⟩
    have qi : Function.Injective q := by
      intro a b hab
      have h1 := congrArg Fin.val hab
      simp only [q] at h1
      have h2 := mid a
      have h3 := mid b
      have : e ⟨a.val + 1, by omega⟩ = e ⟨b.val + 1, by omega⟩ := Fin.ext (by omega)
      have := congrArg Fin.val (e.injective this)
      simp at this
      exact Fin.ext this
    refine ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.1 qi), fun i => ?_⟩
    unfold lift
    split_ifs with hi
    · rcases hi with rfl | rfl
      exacts [e0.symm, e5.symm]
    · have h0 : i.val ≠ 0 := fun c => hi (Or.inl (Fin.ext c))
      have h5 : i.val ≠ 5 := fun c => hi (Or.inr (Fin.ext c))
      have := i.isLt
      have ii : (⟨i.val - 1 + 1, by omega⟩ : Fin 6) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
      refine Fin.ext ?_
      show (e ⟨i.val - 1 + 1, _⟩).val - 1 + 1 = (e i).val
      rw [ii]
      have : (e i).val ≠ 0 := fun c => by
        have : e i = e 0 := by rw [e0]; exact Fin.ext c
        exact hi (Or.inl (e.injective this))
      omega
  obtain ⟨p, hp⟩ := key e e0 e5
  exact ⟨p, fun i j => by rw [hp, hp]; exact h i j⟩

private lemma six_distinct : Distinct 5 (reps6 ++ [bfly]) := by
  have bnd : ∀ S ∈ reps6 ++ [bfly], (∀ x, le 5 S x 0 → x = 0) ∧ (∀ x, le 5 S 5 x → x = 5) := by
    decide +kernel
  exact six_lift_distinct.imp_of_mem fun {R S} _ hS h e he => by
    obtain ⟨p, hp⟩ := lift_of_iso R S e he (bnd S hS).1 (bnd S hS).2
    exact h p hp

private lemma c6 : Count 5 reps6 := by
  refine ⟨six_lat, (List.pairwise_append.1 six_distinct).1, fun L _ _ hc => ?_⟩
  obtain ⟨R, hR, ht, f, hf⟩ := normal_form 5 L hc
  obtain ⟨S, hS, p, hp⟩ := six_sur R hR ht
  have hi : IsoTo L 5 S := IsoTo_of 5 L R S ⟨f, hf⟩ (lift p) (lift_bij p) hp
  rcases List.mem_append.1 hS with h | h
  · exact ⟨S, h, hi⟩
  · exfalso
    rw [List.mem_singleton] at h
    subst h
    obtain ⟨g, hg⟩ := hi
    have key : ¬ ∃ u : Fin 6, le 5 bfly 1 u ∧ le 5 bfly 2 u ∧
        ∀ v, le 5 bfly 1 v → le 5 bfly 2 v → le 5 bfly u v := by decide
    apply key
    refine ⟨g (g.symm 1 ⊔ g.symm 2), ?_, ?_, fun v h1 h2 => ?_⟩
    · have := (hg _ _).1 (le_sup_left : g.symm 1 ≤ g.symm 1 ⊔ g.symm 2)
      rwa [g.apply_symm_apply] at this
    · have := (hg _ _).1 (le_sup_right : g.symm 2 ≤ g.symm 1 ⊔ g.symm 2)
      rwa [g.apply_symm_apply] at this
    · have a : g.symm 1 ≤ g.symm v := (hg _ _).2 (by simpa using h1)
      have b : g.symm 2 ≤ g.symm v := (hg _ _).2 (by simpa using h2)
      have := (hg _ _).1 (sup_le a b)
      rwa [g.apply_symm_apply] at this

/-! #### Posets with `n - 2` elements -/

private lemma card_bounds (Q : Type*) [Finite Q] : Nat.card (WithBot (WithTop Q)) = Nat.card Q + 2 := by
  change Nat.card (Option (Option Q)) = _
  rw [Finite.card_option, Finite.card_option]

/-- An isomorphism of the bounded posets restricts to one of the posets. -/
private lemma unbounded_iso (Q Q' : Type) [PartialOrder Q] [PartialOrder Q']
    (e : WithBot (WithTop Q) ≃o WithBot (WithTop Q')) : Nonempty (Q ≃o Q') := by
  have key : ∀ (A B : Type) [PartialOrder A] [PartialOrder B]
      (e : WithBot (WithTop A) ≃o WithBot (WithTop B)) (a : A),
      ∃ b : B, e ((a : WithTop A) : WithBot (WithTop A)) = ((b : WithTop B) : WithBot (WithTop B)) := by
    intro A B _ _ e a
    have nb : e ((a : WithTop A) : WithBot (WithTop A)) ≠ ⊥ := by
      intro h
      rw [← e.map_bot] at h
      exact WithBot.coe_ne_bot (e.injective h)
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 nb
    have nt : x ≠ ⊤ := by
      intro h
      rw [h] at hx
      have : e ((a : WithTop A) : WithBot (WithTop A)) = e ⊤ := by
        rw [e.map_top, ← hx]; rfl
      exact WithTop.coe_ne_top (WithBot.coe_injective (e.injective this))
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 nt
    exact ⟨b, by rw [hb, hx]⟩
  choose f hf using key Q Q' e
  choose g hg using key Q' Q e.symm
  have gf : ∀ a, g (f a) = a := by
    intro a
    have h := hg (f a)
    rw [← hf a, e.symm_apply_apply] at h
    exact (WithTop.coe_injective (WithBot.coe_injective h)).symm
  have fg : ∀ b, f (g b) = b := by
    intro b
    have h := hf (g b)
    rw [← hg b, e.apply_symm_apply] at h
    exact (WithTop.coe_injective (WithBot.coe_injective h)).symm
  refine ⟨⟨⟨f, g, gf, fg⟩, ?_⟩⟩
  intro a b
  change f a ≤ f b ↔ a ≤ b
  rw [← WithTop.coe_le_coe, ← WithBot.coe_le_coe, ← hf, ← hf, e.le_iff_le,
    WithBot.coe_le_coe, WithTop.coe_le_coe]

/-- The elements other than bottom and top, without the order of `Fin`. -/
private structure Mid (k : ℕ) where
  val : Fin (k+1)
  ne0 : val ≠ 0
  nel : val ≠ Fin.last k

/-- Every partial order `le k R` is a poset with `k - 1` elements between a new bottom and top. -/
private lemma realised (k : ℕ) (hk : 0 < k) (R : List (Fin (k+1) × Fin (k+1)))
    (anti : ∀ a b, le k R a b → le k R b a → a = b) (tr : Trans' k R) :
    ∃ (Q : Type) (_ : PartialOrder Q), Nat.card Q = k - 1 ∧ IsoTo (WithBot (WithTop Q)) k R := by
  let Q := Mid k
  letI o : PartialOrder Q :=
    { le := fun a b => le k R a.val b.val
      le_refl := fun _ => Or.inl rfl
      le_trans := fun a b c h h' => tr _ _ _ h h'
      le_antisymm := fun a b h h' => by
        have := anti _ _ h h'
        cases a; cases b; subst this; rfl }
  have l0 : (Fin.last k : Fin (k+1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have bot : ∀ i, le k R 0 i := fun _ => Or.inr (Or.inl rfl)
  have top : ∀ i, le k R i (Fin.last k) := fun _ => Or.inr (Or.inr (Or.inl rfl))
  have nb : ∀ i, i ≠ 0 → ¬ le k R i 0 := fun i h c => h (anti _ _ c (bot i))
  have nt : ∀ i, i ≠ Fin.last k → ¬ le k R (Fin.last k) i := fun i h c => h (anti _ _ (top i) c)
  let g : WithTop Q → Fin (k+1) := WithTop.recTopCoe (Fin.last k) (fun a => a.val)
  let f : WithBot (WithTop Q) → Fin (k+1) := WithBot.recBotCoe 0 g
  have g0 : ∀ x, g x ≠ 0 := by
    intro x
    induction x using WithTop.recTopCoe with
    | top => exact l0
    | coe a => exact a.ne0
  have gle : ∀ x y : WithTop Q, x ≤ y ↔ le k R (g x) (g y) := by
    intro x y
    induction y using WithTop.recTopCoe with
    | top => exact iff_of_true le_top (top _)
    | coe b =>
      induction x using WithTop.recTopCoe with
      | top => exact iff_of_false (WithTop.not_top_le_coe b) (nt _ b.nel)
      | coe a => exact WithTop.coe_le_coe
  have fle : ∀ x y, x ≤ y ↔ le k R (f x) (f y) := by
    intro x y
    induction x using WithBot.recBotCoe with
    | bot => exact iff_of_true bot_le (bot _)
    | coe a =>
      induction y using WithBot.recBotCoe with
      | bot => exact iff_of_false (WithBot.not_coe_le_bot a) (nb _ (g0 a))
      | coe b => exact WithBot.coe_le_coe.trans (gle a b)
  have inj : Function.Injective f := fun x y h =>
    le_antisymm ((fle x y).2 (h ▸ Or.inl rfl)) ((fle y x).2 (h ▸ Or.inl rfl))
  have sur : Function.Surjective f := by
    intro i
    by_cases h0 : i = 0
    · exact ⟨⊥, h0.symm⟩
    by_cases h1 : i = Fin.last k
    · exact ⟨((⊤ : WithTop Q) : WithBot (WithTop Q)), h1.symm⟩
    exact ⟨(((⟨i, h0, h1⟩ : Mid k) : WithTop Q) : WithBot (WithTop Q)), rfl⟩
  refine ⟨Q, o, ?_, Equiv.ofBijective f ⟨inj, sur⟩, fle⟩
  have : Finite Q := Finite.of_injective Mid.val fun a b h => by
    cases a; cases b; subst h; rfl
  have h := Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)
  rw [card_bounds, Nat.card_fin] at h
  omega

/-- `reps` lists, once each, the posets with `k - 1` elements (with bottom and top added). -/
private def Posets (k : ℕ) (reps : List (List (Fin (k+1) × Fin (k+1)))) : Prop :=
  (∀ R ∈ reps, ∃ (Q : Type) (_ : PartialOrder Q), Nat.card Q = k - 1 ∧
      IsoTo (WithBot (WithTop Q)) k R) ∧
  ∀ (Q : Type) [PartialOrder Q] [Finite Q], Nat.card Q = k - 1 →
    ∃! R, R ∈ reps ∧ IsoTo (WithBot (WithTop Q)) k R

private lemma posets_of (k : ℕ) (hk : 0 < k) (reps : List (List (Fin (k+1) × Fin (k+1))))
    (po : ∀ R ∈ reps, (∀ a b, le k R a b → le k R b a → a = b) ∧ Trans' k R)
    (dist : Distinct k reps)
    (sur : ∀ R ∈ (mids k).sublists, Trans' k R → ∃ S ∈ reps, ∃ p : Fin (k+1) → Fin (k+1),
      Function.Bijective p ∧ ∀ i j, le k R i j ↔ le k S (p i) (p j)) : Posets k reps := by
  refine ⟨fun R hR => realised k hk R (po R hR).1 (po R hR).2, fun Q _ _ hQ => ?_⟩
  obtain ⟨R, hR, ht, hi⟩ := normal_form_po k (WithBot (WithTop Q)) (by rw [card_bounds]; omega)
  obtain ⟨S, hS, p, hp, h⟩ := sur R hR ht
  have hiS := IsoTo_of k _ R S hi p hp h
  refine ⟨S, ⟨hS, hiS⟩, fun T ⟨hT, f, hf⟩ => ?_⟩
  by_contra ne
  obtain ⟨g, hg⟩ := hiS
  have sym : Std.Symm (fun R S : List (Fin (k+1) × Fin (k+1)) =>
      ∀ p : Equiv.Perm (Fin (k+1)), ¬ ∀ i j, le k R i j ↔ le k S (p i) (p j)) :=
    ⟨fun A B h p c => h p.symm fun i j => by
      have := c (p.symm i) (p.symm j)
      rw [p.apply_symm_apply, p.apply_symm_apply] at this
      exact this.symm⟩
  refine dist.forall hT hS ne (f.symm.trans g) fun i j => ?_
  have a := hf (f.symm i) (f.symm j)
  rw [f.apply_symm_apply, f.apply_symm_apply] at a
  exact a.symm.trans (hg _ _)

private lemma posets_small (k : ℕ) (hk : 0 < k) (reps : List (List (Fin (k+1) × Fin (k+1))))
    (c : Count k reps)
    (h3 : ∀ R ∈ (mids k).sublists, Trans' k R → ∃ S ∈ reps, ∃ p : Equiv.Perm (Fin (k+1)),
      ∀ i j, le k R i j ↔ le k S (p i) (p j)) : Posets k reps :=
  posets_of k hk reps (fun R hR => ⟨(c.1 R hR).2.1, (c.1 R hR).2.2.1⟩) c.2.1 fun R hR ht => by
    obtain ⟨S, hS, p, hp⟩ := h3 R hR ht
    exact ⟨S, hS, p, p.bijective, hp⟩

private lemma p2 : Posets 1 reps2 := posets_small 1 (by omega) _ c2 (by decide +kernel)
private lemma p3 : Posets 2 reps3 := posets_small 2 (by omega) _ c3 (by decide +kernel)
private lemma p4 : Posets 3 reps4 := posets_small 3 (by omega) _ c4 (by decide +kernel)
private lemma p5 : Posets 4 reps5 := posets_small 4 (by omega) _ c5 (by decide +kernel)

private lemma p6 : Posets 5 (reps6 ++ [bfly]) := by
  have po : ∀ R ∈ reps6 ++ [bfly], (∀ a b, le 5 R a b → le 5 R b a → a = b) ∧ Trans' 5 R := by
    unfold Trans'; decide +kernel
  refine posets_of 5 (by omega) _ po six_distinct fun R hR ht => ?_
  obtain ⟨S, hS, p, hp⟩ := six_sur R hR ht
  exact ⟨S, hS, lift p, lift_bij p, hp⟩

/-- `le k R` is realised by the divisors of `m` under divisibility. -/
private lemma to_divisors (k m : ℕ) (R : List (Fin (k+1) × Fin (k+1))) (v : Fin (k+1) → ℕ)
    (hv : ∀ i, v i ∣ m) (hinj : Function.Injective v)
    (hsur : ∀ d ∈ m.divisors, ∃ i, v i = d) (hm : m ≠ 0)
    (hle : ∀ i j, le k R i j ↔ v i ∣ v j) :
    ∃ f : Fin (k+1) ≃ DivisorsOf m, ∀ i j, le k R i j ↔ (f i).val ∣ (f j).val := by
  let g : Fin (k+1) → DivisorsOf m := fun i => ⟨v i, hv i⟩
  have : Function.Bijective g := by
    refine ⟨fun a b h => hinj (congrArg DivisorsOf.val h), fun d => ?_⟩
    obtain ⟨i, hi⟩ := hsur d.val (Nat.mem_divisors.2 ⟨d.dvd, hm⟩)
    exact ⟨i, DivisorsOf.ext hi⟩
  exact ⟨Equiv.ofBijective g this, hle⟩

/-- A number with exactly five divisors is the fourth power of a prime. -/
private lemma five (m : ℕ) (hm : m ≠ 0) (h : m.divisors.card = 5) :
    ∀ a b, a ∣ m → b ∣ m → a ∣ b ∨ b ∣ a := by
  have m1 : m ≠ 1 := by rintro rfl; simp at h
  obtain ⟨p, hp, pm⟩ := Nat.exists_prime_and_dvd m1
  have mem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, pm, hm⟩
  have e1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm pm
  have d : m.factorization p + 1 ∣ 5 := by
    rw [← h, Nat.card_divisors hm]
    exact Finset.dvd_prod_of_mem (fun q => m.factorization q + 1) mem
  have e4 : m.factorization p = 4 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 d with h | h <;> omega
  have p4 : p ^ 4 ∣ m := e4 ▸ Nat.ordProj_dvd m p
  have eq : (p ^ 4).divisors = m.divisors := by
    refine Finset.eq_of_subset_of_card_le (Nat.divisors_subset_of_dvd hm p4) ?_
    rw [h, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  intro a b ha hb
  have ha' : a ∈ (p ^ 4).divisors := eq ▸ Nat.mem_divisors.2 ⟨ha, hm⟩
  have hb' : b ∈ (p ^ 4).divisors := eq ▸ Nat.mem_divisors.2 ⟨hb, hm⟩
  obtain ⟨i, -, rfl⟩ := (Nat.mem_divisors_prime_pow hp _).1 ha'
  obtain ⟨j, -, rfl⟩ := (Nat.mem_divisors_prime_pow hp _).1 hb'
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

private lemma not_divisors (R : List (Fin 5 × Fin 5)) (a b : Fin 5) (h1 : ¬ le 4 R a b)
    (h2 : ¬ le 4 R b a) (m : ℕ) :
    ¬ ∃ f : Fin 5 ≃ DivisorsOf m, ∀ i j, le 4 R i j ↔ (f i).val ∣ (f j).val := by
  rintro ⟨f, hf⟩
  by_cases hm : m = 0
  · subst hm
    have : Finite (DivisorsOf 0) := Finite.of_equiv _ f
    have : Finite ℕ := Finite.of_injective (fun n => (⟨n, dvd_zero n⟩ : DivisorsOf 0))
      (fun a b h => congrArg DivisorsOf.val h)
    exact not_finite ℕ
  have c : m.divisors.card = 5 := by
    have e : DivisorsOf m ≃ m.divisors :=
      { toFun := fun d => ⟨d.val, Nat.mem_divisors.2 ⟨d.dvd, hm⟩⟩
        invFun := fun d => ⟨d.1, (Nat.mem_divisors.1 d.2).1⟩
        left_inv := fun _ => DivisorsOf.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have := Nat.card_congr (f.trans e)
    rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at this
    exact this.symm
  rcases five m hm c _ _ (f a).dvd (f b).dvd with h | h
  · exact h1 ((hf _ _).2 h)
  · exact h2 ((hf _ _).2 h)

private def DivIso (k : ℕ) (R : List (Fin (k+1) × Fin (k+1))) (m : ℕ) : Prop :=
  ∃ f : Fin (k+1) ≃ DivisorsOf m, ∀ i j, le k R i j ↔ (f i).val ∣ (f j).val

/-- x.grp.order.lattice.16.solution -/
theorem lattice16 :
    let Count : (k : ℕ) → List (List (Fin (k+1) × Fin (k+1))) → Prop := fun k reps =>
      (∀ R ∈ reps, IsLat k R) ∧
      (reps.Pairwise fun R S => ∀ p : Equiv.Perm (Fin (k+1)),
        ¬ ∀ i j, le k R i j ↔ le k S (p i) (p j)) ∧
      ∀ (L : Type) [Lattice L] [Finite L], Nat.card L = k + 1 → ∃ R ∈ reps, IsoTo L k R
    let DivIso : (k : ℕ) → List (Fin (k+1) × Fin (k+1)) → ℕ → Prop := fun k R m =>
      ∃ f : Fin (k+1) ≃ DivisorsOf m, ∀ i j, le k R i j ↔ (f i).val ∣ (f j).val
    (Count 0 reps1 ∧ Count 1 reps2 ∧ Count 2 reps3 ∧ Count 3 reps4 ∧ Count 4 reps5 ∧
      Count 5 reps6) ∧
    (reps1.length = 1 ∧ reps2.length = 1 ∧ reps3.length = 1 ∧ reps4.length = 2 ∧
      reps5.length = 5 ∧ reps6.length = 15) ∧
    ((reps6 ++ [bfly]).length = 16 ∧ Count 5 reps6 ∧ Trans' 5 bfly ∧ ¬ IsLat 5 bfly ∧
      (reps6 ++ [bfly]).Pairwise (fun R S => ∀ p : Equiv.Perm (Fin 6),
        ¬ ∀ i j, le 5 R i j ↔ le 5 S (p i) (p j)) ∧
      ∀ R ∈ (mids 5).sublists, Trans' 5 R → ∃ S ∈ reps6 ++ [bfly], ∃ p : Fin 6 → Fin 6,
        Function.Bijective p ∧ ∀ i j, le 5 R i j ↔ le 5 S (p i) (p j)) ∧
    (DivIso 0 [] 1 ∧ DivIso 1 [] 2 ∧ DivIso 2 [] 4 ∧ DivIso 3 [(1,2)] 8 ∧ DivIso 3 [] 6 ∧
      DivIso 4 [(1,2),(1,3),(2,3)] 16 ∧
      (∀ R ∈ [[], [(1,2)], [(1,2),(1,3)], [(1,3),(2,3)]], ∀ m, ¬ DivIso 4 R m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (G : Type) [Group G] [IsCyclic G], Nat.card G = m →
      ∃ φ : DivisorsOf m ≃o Subgroup G, ∀ d, Nat.card (φ d) = d.val) ∧
    (∃ f : Fin 5 ≃ Subgroup V4, ∀ i j, le 4 [] i j ↔ f i ≤ f j) ∧
    (∀ k ∈ [1, 2, 3, 4], ∀ R ∈ (mids k).sublists, Trans' k R → IsLat k R) ∧
    -- the posets with `n - 2` elements, `n = 2, …, 6`, are listed once each
    (let Pos : (k : ℕ) → List (List (Fin (k+1) × Fin (k+1))) → Prop := fun k reps =>
      (∀ R ∈ reps, ∃ (Q : Type) (_ : PartialOrder Q), Nat.card Q = k - 1 ∧
        IsoTo (WithBot (WithTop Q)) k R) ∧
      ∀ (Q : Type) [PartialOrder Q] [Finite Q], Nat.card Q = k - 1 →
        ∃! R, R ∈ reps ∧ IsoTo (WithBot (WithTop Q)) k R
     Pos 1 reps2 ∧ Pos 2 reps3 ∧ Pos 3 reps4 ∧ Pos 4 reps5 ∧ Pos 5 (reps6 ++ [bfly])) ∧
    (∀ (Q Q' : Type) [PartialOrder Q] [PartialOrder Q'],
      (WithBot (WithTop Q) ≃o WithBot (WithTop Q')) → Nonempty (Q ≃o Q')) := by
  intro Cnt Dv
  have small : ∀ k ∈ [1, 2, 3, 4], ∀ R ∈ (mids k).sublists, Trans' k R → IsLat k R := by
    have a : ∀ R ∈ (mids 1).sublists, Trans' 1 R → IsLat 1 R := by decide +kernel
    have b : ∀ R ∈ (mids 2).sublists, Trans' 2 R → IsLat 2 R := by decide +kernel
    have c : ∀ R ∈ (mids 3).sublists, Trans' 3 R → IsLat 3 R := by decide +kernel
    have d : ∀ R ∈ (mids 4).sublists, Trans' 4 R → IsLat 4 R := by decide +kernel
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    exacts [a, b, c, d]
  refine ⟨⟨c1, c2, c3, c4, c5, c6⟩, by decide, ⟨by decide, c6, by unfold Trans'; decide +kernel,
    by decide +kernel, six_distinct, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, small,
    ⟨p2, p3, p4, p5, p6⟩, fun Q Q' _ _ e => unbounded_iso Q Q' e⟩
  · intro R hR ht
    obtain ⟨S, hS, p, hp⟩ := six_sur R hR ht
    exact ⟨S, hS, lift p, lift_bij p, hp⟩
  · exact to_divisors 0 1 [] ![1] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact to_divisors 1 2 [] ![1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact to_divisors 2 4 [] ![1, 2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact to_divisors 3 8 _ ![1, 2, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact to_divisors 3 6 _ ![1, 2, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact to_divisors 4 16 _ ![1, 2, 4, 8, 16] (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · intro R hR m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact not_divisors _ 1 2 (by decide) (by decide) m
    · exact not_divisors _ 1 3 (by decide) (by decide) m
    · exact not_divisors _ 2 3 (by decide) (by decide) m
    · exact not_divisors _ 1 2 (by decide) (by decide) m
  · intro m hm G _ _ hG
    obtain ⟨φ, hφ, -⟩ := CyclicSubgroupsAsDivisors.subgroups_as_divisors.{0,0,0}.1 G m hm hG
    exact ⟨φ, fun d => (hφ d).1⟩
  · let g : Fin 5 → Subgroup V4 := ![⊥, zpowers va, zpowers vb, zpowers (va * vb), ⊤]
    have nle : ∀ s t : V4, s ≠ 1 → s ≠ t → ¬ zpowers s ≤ zpowers t := by
      intro s t h1 h2 h
      have := h (mem_zpowers s)
      rw [mem_V] at this
      exact this.elim h1 h2
    have nb : ∀ s : V4, s ≠ 1 → ¬ zpowers s ≤ ⊥ := by
      intro s h1 h
      exact h1 (mem_bot.1 (h (mem_zpowers s)))
    have nt : ∀ t : V4, ¬ (⊤ : Subgroup V4) ≤ zpowers t := by
      intro t h
      have : ∀ t : V4, ∃ x : V4, x ≠ 1 ∧ x ≠ t := by decide
      obtain ⟨x, h1, h2⟩ := this t
      have := h (mem_top x)
      rw [mem_V] at this
      exact this.elim h1 h2
    have ntb : ¬ (⊤ : Subgroup V4) ≤ ⊥ := by
      intro h
      exact absurd (mem_bot.1 (h (mem_top va))) (by decide)
    have ord : ∀ i j, le 4 [] i j ↔ g i ≤ g j := by
      intro i j
      have L : ∀ i j : Fin 5, le 4 [] i j ↔ i = j ∨ i = 0 ∨ j = 4 := by decide
      rw [L]
      fin_cases i <;> fin_cases j <;> simp [g, -zpowers_le, -le_bot_iff, -top_le_iff] <;>
        first
        | exact nle _ _ (by decide) (by decide)
        | exact nb _ (by decide)
        | exact nt _
        | exact ntb
    have inj : Function.Injective g := by
      intro i j h
      have a := (ord i j).2 h.le
      have b := (ord j i).2 h.ge
      have : ∀ i j : Fin 5, le 4 [] i j → le 4 [] j i → i = j := by decide
      exact this i j a b
    have sur : Function.Surjective g := by
      intro K
      rcases v4_classify K with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
    exact ⟨Equiv.ofBijective g ⟨inj, sur⟩, ord⟩

/-! ### x.grp.order.mixed-sheet.01 -/

/-- Each element of `A` lies below some element of `B`. -/
def Below {P : Type*} [LE P] (A B : Set P) : Prop := ∀ a ∈ A, ∃ b ∈ B, a ≤ b

private lemma two_subgroups : {H : Subgroup S3 | Nat.card H = 2} = {T t12, T t13, T t23} := by
  have cT : ∀ t : S3, t * t = 1 → t ≠ 1 → Nat.card (T t) = 2 := by
    intro t h h1
    change Nat.card (zpowers t) = 2
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [sq]; exact h) h1
  have cA : Nat.card A3 = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  ext H
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases s3_classify H with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
    · rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin] at h
      exact absurd h (by decide)
  · rintro (rfl | rfl | rfl) <;> exact cT _ (by decide) (by decide)

/-- x.grp.order.mixed-sheet.01.solution -/
theorem mixed01 :
    (Below ({1, 5, 9} : Set ℕ) {2, 11} ∧ ¬ Below ({2, 11} : Set ℕ) {1, 5, 9} ∧
      ¬ Below ({1, 5, 12} : Set ℕ) {2, 11}) ∧
    (let 𝒜 : Set (Subgroup S3) := {H | Nat.card H = 2}
     𝒜.ncard = 3 ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      ¬ Below 𝒜 {alternatingGroup (Fin 3)} ∧ ¬ Below {alternatingGroup (Fin 3)} 𝒜 ∧
      Below 𝒜 {(⊤ : Subgroup S3)}) := by
  have cA : Nat.card A3 = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, cA, ?_, ?_, ?_⟩
  · simp [Below]
  · simp [Below]
  · simp [Below]
  · rw [two_subgroups]
    have ne : ∀ s t : S3, t * t = 1 → s ≠ 1 → s ≠ t → s * s = 1 → T s ≠ T t := by
      intro s t ht h1 h2 _ e
      have : s ∈ T t := e ▸ mem_zpowers s
      rw [mem_T _ _ ht] at this
      exact this.elim h1 h2
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact ne _ _ (by decide) (by decide) (by decide) (by decide)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by decide) (by decide) (by decide) (by decide),
        ne _ _ (by decide) (by decide) (by decide) (by decide)⟩
  · intro h
    obtain ⟨b, hb, le⟩ := h (T t12) (by rw [two_subgroups]; exact Or.inl rfl)
    rw [Set.mem_singleton_iff] at hb
    subst hb
    have := le (mem_zpowers t12)
    rw [Equiv.Perm.mem_alternatingGroup] at this
    exact absurd this (by decide)
  · intro h
    obtain ⟨b, hb, le⟩ := h A3 rfl
    have d := card_dvd_of_le le
    rw [cA, show Nat.card b = 2 from hb] at d
    exact absurd d (by decide)
  · intro a _
    exact ⟨⊤, rfl, le_top⟩

end Arche.Lessons.Sol.L2.B19
