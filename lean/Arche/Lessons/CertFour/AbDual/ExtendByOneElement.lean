import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.ExtendByOneElement

/-- Source: `grp.abelian.extend-by-one-element.proof-check-the-formula`. -/
theorem extendByOneElement {G B : Type*} [AddCommGroup G] [AddCommGroup B] (K : AddSubgroup G)
    (g : K →+ B) (x : G) :
    ∃ I : AddSubgroup ℤ, (∀ m : ℤ, m ∈ I ↔ m • x ∈ K) ∧
      (∃! n : ℕ, I = AddSubgroup.zmultiples (n : ℤ)) ∧
      ∀ n : ℕ, I = AddSubgroup.zmultiples (n : ℤ) → ∀ hn : (n : ℤ) • x ∈ K,
        (∀ d : B,
          ((∃ g' : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) →+ B,
              (∀ k (hk : k ∈ K) (hk' : k ∈ K ⊔ AddSubgroup.zmultiples x),
                g' ⟨k, hk'⟩ = g ⟨k, hk⟩) ∧
              ∀ hx : x ∈ K ⊔ AddSubgroup.zmultiples x, g' ⟨x, hx⟩ = d) ↔
            (n : ℤ) • d = g ⟨(n : ℤ) • x, hn⟩) ∧
          ((n : ℤ) • d = g ⟨(n : ℤ) • x, hn⟩ →
            ∃! g' : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) →+ B,
              (∀ k (hk : k ∈ K) (hk' : k ∈ K ⊔ AddSubgroup.zmultiples x),
                g' ⟨k, hk'⟩ = g ⟨k, hk⟩) ∧
              ∀ hx : x ∈ K ⊔ AddSubgroup.zmultiples x, g' ⟨x, hx⟩ = d) ∧
          ∀ g' : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) →+ B,
            (∀ k (hk : k ∈ K) (hk' : k ∈ K ⊔ AddSubgroup.zmultiples x),
              g' ⟨k, hk'⟩ = g ⟨k, hk⟩) →
            (∀ hx : x ∈ K ⊔ AddSubgroup.zmultiples x, g' ⟨x, hx⟩ = d) →
            ∀ (k : K) (m : ℤ) (h : (k : G) + m • x ∈ K ⊔ AddSubgroup.zmultiples x),
              g' ⟨(k : G) + m • x, h⟩ = g k + m • d) ∧
        (n = 0 → ∀ d : B, (n : ℤ) • d = g ⟨(n : ℤ) • x, hn⟩) := by
  set M := K ⊔ AddSubgroup.zmultiples x with hM
  have memK : ∀ k ∈ K, k ∈ M := fun k hk => (le_sup_left : K ≤ M) hk
  have memx : x ∈ M := (le_sup_right : _ ≤ M) (AddSubgroup.mem_zmultiples x)
  -- the integers that carry `x` into `K` form a subgroup
  let I : AddSubgroup ℤ := K.comap (zmultiplesHom G x)
  have hI : ∀ m : ℤ, m ∈ I ↔ m • x ∈ K := fun m => Iff.rfl
  -- necessity of the formula
  have formula : ∀ (d : B) (g' : M →+ B), (∀ k (hk : k ∈ K) (hk' : k ∈ M), g' ⟨k, hk'⟩ = g ⟨k, hk⟩) →
      (∀ hx : x ∈ M, g' ⟨x, hx⟩ = d) → ∀ (k : K) (m : ℤ) (h : (k : G) + m • x ∈ M),
        g' ⟨(k : G) + m • x, h⟩ = g k + m • d := by
    intro d g' h1 h2 k m h
    have : (⟨(k : G) + m • x, h⟩ : M) = ⟨k, memK k k.2⟩ + m • ⟨x, memx⟩ := Subtype.ext rfl
    rw [this, map_add, map_zsmul, h1 k k.2, h2]
  refine ⟨I, hI, ?_, fun n hIn hn => ⟨fun d => ?_, ?_⟩⟩
  · -- every subgroup of `ℤ` is cyclic
    obtain ⟨⟨a, haI⟩, ha⟩ := (AddSubgroup.isAddCyclic I).exists_zsmul_surjective
    have ha' : I = AddSubgroup.zmultiples a := by
      apply le_antisymm
      · intro m hm
        obtain ⟨t, ht⟩ := ha ⟨m, hm⟩
        exact ⟨t, congrArg Subtype.val ht⟩
      · exact AddSubgroup.zmultiples_le_of_mem haI
    refine ⟨a.natAbs, by simp [ha'], fun n hn => ?_⟩
    have h1 : AddSubgroup.zmultiples (n : ℤ) = AddSubgroup.zmultiples a := by
      rw [← hn, ha']
    have h2 := Int.zmultiples_natAbs a
    have h3 : (n : ℤ) ∣ a := Int.mem_zmultiples_iff.1 (h1 ▸ AddSubgroup.mem_zmultiples a)
    have h4 : a ∣ (n : ℤ) := Int.mem_zmultiples_iff.1 (h1 ▸ AddSubgroup.mem_zmultiples (n : ℤ))
    exact Nat.dvd_antisymm (Int.natCast_dvd.1 h3) (Int.dvd_natCast.1 h4)
  · -- sufficiency: the formula does not depend on the expression chosen
    have suff : (n : ℤ) • d = g ⟨(n : ℤ) • x, hn⟩ → ∃ g' : M →+ B,
        ∀ (k : K) (m : ℤ) (h : (k : G) + m • x ∈ M), g' ⟨(k : G) + m • x, h⟩ = g k + m • d := by
      intro hd
      have wd : ∀ (k k' : K) (m m' : ℤ), (k : G) + m • x = k' + m' • x →
          g k + m • d = g k' + m' • d := by
        intro k k' m m' h
        have h1 : (m - m') • x = ((k' - k : K) : G) := by
          rw [sub_smul, AddSubgroup.coe_sub, sub_eq_sub_iff_add_eq_add, add_comm, h]
        have h2 : m - m' ∈ I := by rw [hI, h1]; exact (k' - k).2
        rw [hIn] at h2
        obtain ⟨t, ht⟩ := Int.mem_zmultiples_iff.1 h2
        have h3 : k' - k = t • (⟨(n : ℤ) • x, hn⟩ : K) := by
          apply Subtype.ext
          rw [← h1, ht, mul_comm, mul_smul]
          rfl
        have h4 : g k' - g k = (m - m') • d := by
          rw [← map_sub, h3, map_zsmul, ← hd, ht, mul_comm, mul_smul]
        rw [sub_smul, sub_eq_sub_iff_add_eq_add] at h4
        rw [add_comm (g k), ← h4]
      have ex : ∀ y : M, ∃ (k : K) (m : ℤ), (k : G) + m • x = y := by
        rintro ⟨y, hy⟩
        obtain ⟨k, hk, _, ⟨m, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 hy
        exact ⟨⟨k, hk⟩, m, h⟩
      choose κ μ hκμ using ex
      refine ⟨AddMonoidHom.mk' (fun y => g (κ y) + μ y • d) fun y z => ?_,
        fun k m h => wd _ _ _ _ (hκμ _)⟩
      have h1 := wd (κ (y + z)) (κ y + κ z) (μ (y + z)) (μ y + μ z) (by
        rw [hκμ, AddSubgroup.coe_add, AddSubgroup.coe_add, ← hκμ y, ← hκμ z, add_smul]
        abel)
      rw [h1, map_add, add_smul]
      abel
    have suff' : (n : ℤ) • d = g ⟨(n : ℤ) • x, hn⟩ → ∃ g' : M →+ B,
        (∀ k (hk : k ∈ K) (hk' : k ∈ M), g' ⟨k, hk'⟩ = g ⟨k, hk⟩) ∧
          ∀ hx : x ∈ M, g' ⟨x, hx⟩ = d := by
      intro hd
      obtain ⟨g', h'⟩ := suff hd
      refine ⟨g', fun k hk hk' => ?_, fun hx => ?_⟩
      · have := h' ⟨k, hk⟩ 0 (by simpa using hk')
        simpa using this
      · have := h' 0 1 (by simpa using hx)
        simpa using this
    refine ⟨⟨?_, suff'⟩, fun hd => ?_, formula d⟩
    · rintro ⟨g', h1, h2⟩
      have := formula d g' h1 h2 0 n (by simpa using memK _ hn)
      have e : g 0 + (n : ℤ) • d = (n : ℤ) • d := by rw [map_zero, zero_add]
      exact (this.trans e).symm.trans ((congrArg g' (Subtype.ext (by simp))).trans (h1 _ hn (memK _ hn)))
    · obtain ⟨g', h1, h2⟩ := suff' hd
      refine ⟨g', ⟨h1, h2⟩, fun g'' h => ?_⟩
      ext ⟨y, hy⟩
      obtain ⟨k, hk, _, ⟨m, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hy
      exact (formula d g'' h.1 h.2 ⟨k, hk⟩ m hy).trans (formula d g' h1 h2 ⟨k, hk⟩ m hy).symm
  · rintro rfl d
    have : (⟨((0 : ℕ) : ℤ) • x, hn⟩ : K) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
    simp

end Arche.Lessons.CertFour.AbDual.ExtendByOneElement
