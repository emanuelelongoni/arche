import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.Dichotomy

open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem fullOrder (a : G) (h : orderOf a = Nat.card G) :
    zpowers a = ⊤ ∧ IsCyclic G ∧ Nonempty (G ≃* Multiplicative (ZMod (Nat.card G))) := by
  have ha := (card_eq_iff_eq_top (zpowers a)).mp ((Nat.card_zpowers a).trans h)
  have hc := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a,ha⟩
  exact ⟨ha,hc,⟨(zmodCyclicMulEquiv hc).symm⟩⟩

lemma involutions (hm : ∀ g : G, orderOf g ≤ 2) :
    (∀ g : G, g ≠ 1 → orderOf g = 2) ∧ (∀ g : G, g ^ 2 = 1) ∧ IsMulCommutative G := by
  have hi (g : G) (hg : g ≠ 1) : orderOf g = 2 := by
    have := mt orderOf_eq_one_iff.mp hg
    have := orderOf_pos g
    specialize hm g
    omega
  have hs (g : G) : g ^ 2 = 1 := by
    by_cases h : g = 1
    · simp [h]
    · rw [← hi g h, pow_orderOf_eq_one]
  have hinv (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rw [← sq,hs])
  refine ⟨hi,hs,IsMulCommutative.of_comm fun x y => ?_⟩
  calc
    x*y = (x*y)⁻¹ := (hinv _).symm
    _ = y*x := by rw [mul_inv_rev,hinv,hinv]

/-- At each step adjoin exactly one disjoint left coset. -/
theorem double (hs : ∀ g : G, g ^ 2 = 1) (hc : IsMulCommutative G)
    (H : Subgroup G) (g : G) (hg : g ∉ H) :
    ∃ K : Subgroup G, (K : Set G) = (H : Set G) ∪ (g * ·) '' (H : Set G) ∧
      H < K ∧ Nat.card K = 2 * Nat.card H := by
  have dis : Disjoint (H : Set G) ((g * ·) '' (H : Set G)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    exact hg (by simpa using H.mul_mem h (H.inv_mem hx))
  let K : Subgroup G := {
    carrier := (H : Set G) ∪ (g * ·) '' (H : Set G)
    one_mem' := Or.inl H.one_mem
    inv_mem' := by
      intro x hx
      rwa [show x⁻¹ = x from inv_eq_of_mul_eq_one_right (by rw [← sq,hs])]
    mul_mem' := by
      rintro x y (hx|⟨z,hz,rfl⟩) (hy|⟨w,hw,rfl⟩)
      · exact Or.inl (H.mul_mem hx hy)
      · exact Or.inr ⟨x*w,H.mul_mem hx hw,by exact (mul_assoc g x w).symm.trans ((congrArg (· * w) (mul_comm' g x)).trans (mul_assoc _ _ _))⟩
      · exact Or.inr ⟨z*y,H.mul_mem hz hy,(mul_assoc _ _ _).symm⟩
      · left
        change g*z*(g*w) ∈ H
        rw [mul_assoc, ← mul_assoc z g, mul_comm' z g, mul_assoc g z, ← mul_assoc, ← sq,hs,one_mul]
        exact H.mul_mem hz hw }
  refine ⟨K,rfl,?_,?_⟩
  · have hgK : g ∈ K := Or.inr ⟨1,H.one_mem,mul_one _⟩
    exact lt_of_le_not_ge (fun _ hx => Or.inl hx) (fun h => hg (h hgK))
  · change ((H : Set G) ∪ (g * ·) '' (H : Set G)).ncard = 2 * (H : Set G).ncard
    rw [Set.ncard_union_eq dis, Set.ncard_image_of_injective _ (mul_right_injective g),two_mul]

/-- Successive doublings, with the original subgroup as the first term. -/
inductive Chain : Subgroup G → ℕ → Prop
  | done : Chain ⊤ 0
  | step {H K : Subgroup G} {g : G} {n : ℕ} (hg : g ∉ H)
      (hK : (K : Set G) = (H : Set G) ∪ (g * ·) '' (H : Set G))
      (hlt : H < K) (hcard : Nat.card K = 2 * Nat.card H) (tail : Chain K n) :
      Chain H (n+1)

lemma reachesTop (hm : ∀ g : G, orderOf g ≤ 2) (H : Subgroup G) :
    ∃ n, Chain H n ∧ Nat.card G = 2 ^ n * Nat.card H := by
  by_cases h : H = ⊤
  · subst H
    exact ⟨0,.done,by simp⟩
  obtain ⟨g,hg⟩ := not_forall.mp (mt (eq_top_iff' H).mpr h)
  obtain ⟨_,hs,hc⟩ := involutions hm
  obtain ⟨K,hK,hlt,hcard⟩ := double hs hc H g hg
  obtain ⟨n,tail,hn⟩ := reachesTop hm K
  exact ⟨n+1,.step hg hK hlt hcard tail,by rw [hn,hcard,pow_succ,mul_assoc]⟩
termination_by Nat.card G - Nat.card H
decreasing_by
  have := K.card_le_card_group
  have : 0 < Nat.card H := Nat.card_pos
  omega

theorem powerTwo (hm : ∀ g : G, orderOf g ≤ 2) : ∃ k : ℕ, Nat.card G = 2 ^ k := by
  obtain ⟨n,_,hn⟩ := reachesTop hm ⊥
  exact ⟨n, by simpa [card_bot] using hn⟩

/-- No maximality assumption is needed in this branch. -/
theorem indexTwo (a : G) (h : Nat.card G = 2 * orderOf a) :
    (zpowers a).Normal ∧ (zpowers a).index = 2 ∧
    ∀ b : G, b ∉ zpowers a → b ^ 2 ∈ zpowers a ∧
      ∃ t : ℕ, b * a * b⁻¹ = a ^ t ∧ t ^ 2 ≡ 1 [MOD orderOf a] := by
  have hi : (zpowers a).index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (orderOf_pos a)
    rw [← Nat.card_zpowers, index_mul_card, Nat.card_zpowers, h]
  have hn := normal_of_index_eq_two hi
  refine ⟨hn,hi,fun b _ => ?_⟩
  have hb := sq_mem_of_index_two hi b
  obtain ⟨t,ht⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hn.conj_mem a (mem_zpowers a) b))
  refine ⟨hb,t,ht.symm,pow_eq_pow_iff_modEq.mp ?_⟩
  have comm : Commute (b^2) a := by
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hb
    rw [← hj]
    exact (Commute.refl a).zpow_left _
  change a^t = MulAut.conj b a at ht
  calc
    a ^ (t^2) = MulAut.conj b (MulAut.conj b a) := by
      rw [sq,pow_mul,← ht,map_pow,← ht]
    _ = (b^2) * a * (b^2)⁻¹ := by simp [MulAut.conj_apply, sq, mul_assoc]
    _ = a ^ 1 := by rw [comm.eq,mul_inv_cancel_right,pow_one]

theorem certificate (a : G) (hm : ∀ g : G, orderOf g ≤ orderOf a) :
    (orderOf a = Nat.card G →
      zpowers a = ⊤ ∧ IsCyclic G ∧ Nonempty (G ≃* Multiplicative (ZMod (Nat.card G)))) ∧
    (orderOf a = 2 →
      (∀ g : G, g ≠ 1 → orderOf g = 2) ∧ (∀ g : G, g ^ 2 = 1) ∧ IsMulCommutative G ∧
      ∃ k, Chain (⊥ : Subgroup G) k ∧ Nat.card G = 2 ^ k) ∧
    (∀ x : G, Nat.card G = 2 * orderOf x →
      (zpowers x).Normal ∧ (zpowers x).index = 2 ∧
      ∀ b : G, b ∉ zpowers x → b ^ 2 ∈ zpowers x ∧
        ∃ t : ℕ, b * x * b⁻¹ = x ^ t ∧ t ^ 2 ≡ 1 [MOD orderOf x]) := by
  refine ⟨fullOrder a,?_,indexTwo⟩
  intro h
  rw [h] at hm
  obtain ⟨h1,h2,h3⟩ := involutions hm
  obtain ⟨k,chain,hk⟩ := reachesTop hm ⊥
  exact ⟨h1,h2,h3,k,chain,by simpa [card_bot] using hk⟩

end Arche.Lessons.Astra.ClassificationOrdersUpTo1.Dichotomy
