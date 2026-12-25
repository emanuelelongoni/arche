import Arche.Lessons.First.G1Affine.Determined
import Arche.Lessons.First.G1Affine.LinesWitnesses
import Mathlib.LinearAlgebra.Projectivization.Cardinality

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim6

open Arche.Lessons.First.G1Affine Lines LinesConverse LinesWitnesses

/-!
Certificate for the claim `m6` of `dev.geo.affine.lines.where-did-it-go`, the section "Why more than
two numbers?" with its pause.

`line K P v` is the line `P + K v`, so `line K P (Q -ᵥ P)` is the line `PQ`. Two different parallel
lines are written `ℓ = P + K v` and `m = Q + K v`. Their plane is `plane K P v (Q -ᵥ P)`.
-/

/-- The set `n` meets `s` and `t` in two different points. -/
def MeetsInTwo {X : Type*} (n s t : Set X) : Prop :=
  ∃ A B : X, A ≠ B ∧ A ∈ n ∧ A ∈ s ∧ B ∈ n ∧ B ∈ t

section Caught
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem not_mem_of_ne {P Q : X} {v : V} (h : line K P v ≠ line K Q v) : Q ∉ line K P v :=
  fun hQ => h (line_rebase hQ)

/-- Different parallel lines `P + K v`, `Q + K v`: the vectors `v` and `Q - P` are independent. -/
theorem indep_of_not_mem {P Q : X} {v : V} (hv : v ≠ 0) (h : Q ∉ line K P v) :
    LinearIndependent K ![v, Q -ᵥ P] :=
  (LinearIndependent.pair_iff' hv).2 fun a ha => h ⟨a, by rw [ha, vsub_vadd]⟩

/-- In a plane every point has only one pair of coordinates. -/
theorem coords {v w : V} (h : LinearIndependent K ![v, w]) {P : X} {a b a' b' : K}
    (e : (a • v + b • w) +ᵥ P = (a' • v + b' • w) +ᵥ P) : a = a' ∧ b = b' :=
  h.eq_of_pair (vadd_right_cancel _ e)

/-- The heart of the matter in coordinates: `R = P + x v + w` with `x ≠ 0`, and a line `R + K e`
with `e = a v + b w`. It meets `P + K v` and `P + K w` in two different points iff `b ≠ 0`, `a ≠ 0`
and `a ≠ b x`. -/
theorem meets_iff {v w : V} (h : LinearIndependent K ![v, w]) (P : X) {x : K} (hx : x ≠ 0)
    (a b : K) : MeetsInTwo (line K ((x • v + (1 : K) • w) +ᵥ P) (a • v + b • w))
      (line K P v) (line K P w) ↔ b ≠ 0 ∧ a ≠ 0 ∧ a ≠ b * x := by
  have hpt : ∀ t : K, (t • (a • v + b • w)) +ᵥ (x • v + (1 : K) • w) +ᵥ P
      = ((x + t * a) • v + (1 + t * b) • w) +ᵥ P := by
    intro t
    rw [vadd_vadd]
    congr 1
    module
  have hl : ∀ s : K, (s • v) +ᵥ P = (s • v + (0 : K) • w) +ᵥ P := by intro s; simp
  have hk : ∀ s : K, (s • w) +ᵥ P = ((0 : K) • v + s • w) +ᵥ P := by intro s; simp
  constructor
  · rintro ⟨A, B, hAB, ⟨t, ht⟩, ⟨s, hs⟩, ⟨t', ht'⟩, ⟨s', hs'⟩⟩
    rw [hpt] at ht ht'
    rw [hl] at hs
    rw [hk] at hs'
    obtain ⟨h1, h2⟩ := coords h (ht.symm.trans hs)
    obtain ⟨h3, h4⟩ := coords h (ht'.symm.trans hs')
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp at h2
    · rintro rfl
      exact hx (by simpa using h3)
    · rintro rfl
      -- then both points are `P`
      have h5 : s = 0 := by rw [← h1]; linear_combination x * h2
      have h6 : s' = 0 := by
        rw [← h4]
        have h7 : x * (1 + t' * b) = 0 := by linear_combination h3
        exact (mul_eq_zero.1 h7).resolve_left hx
      exact hAB (by rw [hs, hs', h5, h6])
  · rintro ⟨hb, ha, hab⟩
    have h1 : 1 + -b⁻¹ * b = 0 := by rw [neg_mul, inv_mul_cancel₀ hb, add_neg_cancel]
    have h2 : x + -(x / a) * a = 0 := by rw [neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]
    refine ⟨_, _, fun e => ?_, ⟨-b⁻¹, rfl⟩, ⟨x + -b⁻¹ * a, ?_⟩, ⟨-(x / a), rfl⟩,
      ⟨1 + -(x / a) * b, ?_⟩⟩
    · rw [hpt, hpt] at e
      have h3 := (coords h e).1
      rw [h2] at h3
      apply hab
      field_simp at h3
      linear_combination -h3
    · rw [hpt, h1, hl]
    · rw [hpt, h2, hk]

/-- For `R` on `m`, different from `Q`: the coordinates of `R`. -/
theorem coords_of_mem {P Q R : X} {v : V} (hR : R ∈ line K Q v) (hRQ : R ≠ Q) :
    ∃ x : K, x ≠ 0 ∧ R = (x • v + (1 : K) • (Q -ᵥ P)) +ᵥ P := by
  obtain ⟨x, rfl⟩ := hR
  refine ⟨x, ?_, by rw [one_smul, ← vadd_vadd, vsub_vadd]⟩
  rintro rfl
  exact hRQ (by simp)

/-- The three lines through `R` that are of no use, by their directions. -/
theorem useless {P Q R : X} {v : V} {x : K} (hR : R ∈ line K Q v)
    (hx : R = (x • v + (1 : K) • (Q -ᵥ P)) +ᵥ P) :
    line K Q v = line K R ((1 : K) • v + (0 : K) • (Q -ᵥ P)) ∧
    line K R (P -ᵥ R) = line K R (x • v + (1 : K) • (Q -ᵥ P)) ∧
    line K R (Q -ᵥ P) = line K R ((0 : K) • v + (1 : K) • (Q -ᵥ P)) := by
  refine ⟨by rw [line_rebase hR, one_smul, zero_smul, add_zero], ?_, by simp⟩
  have h1 : P -ᵥ R = (-1 : K) • (x • v + (1 : K) • (Q -ᵥ P)) := by
    rw [neg_one_smul, ← neg_vsub_eq_vsub_rev]
    conv_lhs => rw [hx, vadd_vsub]
  rw [h1, line_smul R _ (neg_ne_zero.2 one_ne_zero)]

/-- A line in the plane that passes through `R` is `R + K (a v + b w)`. -/
theorem direction {P R : X} {v w : V} {x : K} (hx : R = (x • v + (1 : K) • w) +ᵥ P) {n : Set X}
    (hn : IsLine K n) (hR : R ∈ n) (hp : n ⊆ plane K P v w) :
    ∃ a b : K, a • v + b • w ≠ 0 ∧ n = line K R (a • v + b • w) := by
  obtain ⟨A, e, he, rfl⟩ := hn
  rw [line_rebase hR] at hp ⊢
  obtain ⟨c, d, h⟩ := hp (vadd_mem_line R e)
  have h1 : e = (c - x) • v + (d - 1) • w := by
    have h2 := congrArg (· -ᵥ P) h
    simp only [vadd_vsub] at h2
    rw [hx, vadd_vadd, vadd_vsub] at h2
    rw [eq_sub_of_add_eq h2]
    module
  exact ⟨c - x, d - 1, h1 ▸ he, by rw [← h1]⟩

/-- Of the lines through `R` in the plane, exactly the three are of no use. -/
theorem caught_iff {P Q R : X} {v : V} (hv : v ≠ 0) (hne : line K P v ≠ line K Q v)
    (hR : R ∈ line K Q v) (hRQ : R ≠ Q) {n : Set X} (hn : IsLine K n) (hRn : R ∈ n)
    (hp : n ⊆ plane K P v (Q -ᵥ P)) :
    MeetsInTwo n (line K P v) (line K P (Q -ᵥ P)) ↔
      n ≠ line K Q v ∧ n ≠ line K R (P -ᵥ R) ∧ n ≠ line K R (Q -ᵥ P) := by
  have hi := indep_of_not_mem hv (not_mem_of_ne hne)
  obtain ⟨x, hx0, hx⟩ := coords_of_mem (P := P) hR hRQ
  obtain ⟨h1, h2, h3⟩ := useless hR hx
  have hm := meets_iff hi P hx0
  rw [← hx] at hm
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · rw [h1, hm] at h
      exact h.1 rfl
    · rw [h2, hm] at h
      exact h.2.2 (one_mul x).symm
    · rw [h3, hm] at h
      exact h.2.1 rfl
  · rintro ⟨n1, n2, n3⟩
    obtain ⟨a, b, he, rfl⟩ := direction hx hn hRn hp
    refine (hm a b).2 ⟨?_, ?_, ?_⟩
    · rintro rfl
      have ha : a ≠ 0 := by rintro rfl; simp at he
      apply n1
      rw [line_rebase hR, zero_smul, add_zero, line_smul R v ha]
    · rintro rfl
      have hb : b ≠ 0 := by rintro rfl; simp at he
      apply n3
      rw [zero_smul, zero_add, line_smul R _ hb]
    · rintro rfl
      have hb : b ≠ 0 := by rintro rfl; simp at he
      apply n2
      rw [h2, ← line_smul R (x • v + (1 : K) • (Q -ᵥ P)) hb]
      congr 1
      module

/-- The three lines pass through `R`, lie in the plane of `ℓ` and `m`, and are different. -/
theorem three_lines {P Q R : X} {v : V} (hv : v ≠ 0) (hne : line K P v ≠ line K Q v)
    (hR : R ∈ line K Q v) (hRQ : R ≠ Q) :
    (∀ n ∈ ({line K Q v, line K R (P -ᵥ R), line K R (Q -ᵥ P)} : Set (Set X)),
      IsLine K n ∧ R ∈ n ∧ n ⊆ plane K P v (Q -ᵥ P)) ∧
    line K Q v ≠ line K R (P -ᵥ R) ∧ line K Q v ≠ line K R (Q -ᵥ P) ∧
      line K R (P -ᵥ R) ≠ line K R (Q -ᵥ P) := by
  have hi := indep_of_not_mem hv (not_mem_of_ne hne)
  obtain ⟨x, hx0, hx⟩ := coords_of_mem (P := P) hR hRQ
  obtain ⟨h1, h2, h3⟩ := useless hR hx
  have hw : Q -ᵥ P ≠ 0 := hi.ne_zero 1
  have hRP : R ≠ P := by
    rintro rfl
    exact hne (line_rebase hR).symm
  have hin : ∀ a b : K, line K R (a • v + b • (Q -ᵥ P)) ⊆ plane K P v (Q -ᵥ P) := by
    rintro a b _ ⟨t, rfl⟩
    refine ⟨x + t * a, 1 + t * b, ?_⟩
    conv_lhs => rw [hx, vadd_vadd]
    congr 1
    module
  -- equal lines have proportional directions
  have hdir : ∀ a b a' b' : K, line K R (a • v + b • (Q -ᵥ P)) = line K R (a' • v + b' • (Q -ᵥ P)) →
      ∃ t : K, a = t * a' ∧ b = t * b' := by
    intro a b a' b' h
    obtain ⟨t, ht⟩ := h ▸ vadd_mem_line (K := K) R (a • v + b • (Q -ᵥ P))
    refine ⟨t, hi.eq_of_pair ?_⟩
    rw [vadd_right_cancel _ ht]
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n (rfl | rfl | rfl)
    · exact ⟨⟨Q, v, hv, rfl⟩, hR, h1 ▸ hin _ _⟩
    · exact ⟨isLine_through hRP, self_mem_line _ _, h2 ▸ hin _ _⟩
    · exact ⟨⟨R, _, hw, rfl⟩, self_mem_line _ _, h3 ▸ hin _ _⟩
  · rw [h1, h2]
    intro h
    obtain ⟨t, h4, h5⟩ := hdir _ _ _ _ h
    rw [mul_one] at h5
    rw [← h5, zero_mul] at h4
    exact one_ne_zero h4
  · rw [h1, h3]
    intro h
    obtain ⟨t, h4, -⟩ := hdir _ _ _ _ h
    rw [mul_zero] at h4
    exact one_ne_zero h4
  · rw [h2, h3]
    intro h
    obtain ⟨t, h4, -⟩ := hdir _ _ _ _ h
    rw [mul_zero] at h4
    exact hx0 h4

/-- If there is a third number, there is a fourth line. -/
theorem exists_caught (hK : 2 < Cardinal.mk K) {P Q R : X} {v : V} (hv : v ≠ 0)
    (hne : line K P v ≠ line K Q v) (hR : R ∈ line K Q v) (hRQ : R ≠ Q) :
    ∃ n : Set X, IsLine K n ∧ R ∈ n ∧ MeetsInTwo n (line K P v) (line K P (Q -ᵥ P)) := by
  have hi := indep_of_not_mem hv (not_mem_of_ne hne)
  obtain ⟨x, hx0, hx⟩ := coords_of_mem (P := P) hR hRQ
  obtain ⟨c, hc⟩ := Cardinal.exists_notMem_of_length_lt [0, x] (by simpa using hK)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  refine ⟨line K R (c • v + (1 : K) • (Q -ᵥ P)), ⟨R, _, fun h => ?_, rfl⟩, self_mem_line _ _, ?_⟩
  · exact one_ne_zero (LinearIndependent.pair_iff.1 hi _ _ h).2
  · have h1 := meets_iff hi P hx0 c 1
    rw [← hx] at h1
    exact h1.2 ⟨one_ne_zero, hc.1, by rw [one_mul]; exact hc.2⟩

/-- In a plane over a field with `q` elements, `q + 1` lines pass through each point. -/
theorem lines_through [Finite K] (hV : Module.finrank K V = 2) (P : X) :
    {n : Set X | IsLine K n ∧ P ∈ n}.ncard = Nat.card K + 1 := by
  rw [← Projectivization.card_of_finrank_two K V hV, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : Projectivization K V => (⟨line K P p.rep, ⟨P, p.rep, p.rep_ne_zero, rfl⟩,
      self_mem_line _ _⟩ : {n : Set X | IsLine K n ∧ P ∈ n})) ⟨fun p q h => ?_, ?_⟩)).symm
  · have h1 : line K P p.rep = line K P q.rep := congrArg Subtype.val h
    obtain ⟨t, ht⟩ := h1 ▸ vadd_mem_line (K := K) P p.rep
    rw [← p.mk_rep, ← q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨t, (vadd_right_cancel _ ht).symm⟩
  · rintro ⟨n, ⟨A, v, hv, rfl⟩, hP⟩
    refine ⟨Projectivization.mk K v hv, Subtype.ext ?_⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    change line K P (Projectivization.mk K v hv).rep = line K A v
    rw [← ha, line_rebase hP]
    exact line_smul P v a.ne_zero

end Caught

section Two
variable {V X : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddTorsor V X]

theorem two_card (n : ℕ) (hn : n ≠ 0) (hV : Module.finrank (ZMod 2) V = n) :
    Nat.card X = 2 ^ n := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_pos (by lia)
  obtain ⟨O⟩ : Nonempty X := inferInstance
  rw [← Nat.card_congr (Equiv.vaddConst O), Module.natCard_eq_pow_finrank (K := ZMod 2), hV,
    Nat.card_zmod]

/-- Fewer than `dim V` vectors do not span `V`. -/
theorem exists_not_mem_span (s : Finset V) (h : s.card < Module.finrank (ZMod 2) V) :
    ∃ u : V, u ∉ Submodule.span (ZMod 2) (s : Set V) := by
  by_contra hc
  push Not at hc
  have h1 := finrank_span_finset_le_card (R := ZMod 2) s
  rw [Set.finrank, Submodule.eq_top_iff'.2 hc, finrank_top] at h1
  lia

/-- The exchange of two points `A`, `B` of a space of dimension 3 is not affine. With
`w = B - A`, `L(u) = u + w` for every `u` except `0`, `w`. Take `u`, `u'` such that `w`, `u`,
`u'` are independent. Then `L(u + u') = L(u) + L(u')` gives `w = 0`. -/
theorem exchange_two (hV : Module.finrank (ZMod 2) V = 3) {A B : X} (hAB : A ≠ B) {f : X → X}
    (hA : f A = B) (hf : ∀ C, C ≠ A → C ≠ B → f C = C) : ¬ IsAffine (ZMod 2) f := by
  classical
  rintro ⟨L, hL⟩
  set w : V := B -ᵥ A with hw
  have hw0 : w ≠ 0 := fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm
  have hval : ∀ u : V, u ≠ 0 → u ≠ w → L u + w = u := by
    intro u h0 h1
    have h2 := hL A u
    rw [hf _ (fun h => h0 (by simpa using congrArg (· -ᵥ A) h))
      (fun h => h1 (by simpa using congrArg (· -ᵥ A) h)), hA] at h2
    have h3 := congrArg (· -ᵥ A) h2
    simp only [vadd_vsub, vadd_vsub_assoc] at h3
    exact h3.symm
  obtain ⟨u, hu⟩ := exists_not_mem_span ({w} : Finset V) (by rw [hV]; simp)
  obtain ⟨u', hu'⟩ := exists_not_mem_span ({w, u} : Finset V)
    (by rw [hV]; exact Finset.card_le_two.trans_lt (by norm_num))
  have mw : w ∈ Submodule.span (ZMod 2) (({w} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  have mw' : w ∈ Submodule.span (ZMod 2) (({w, u} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  have mu' : u ∈ Submodule.span (ZMod 2) (({w, u} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  have e1 := hval u (fun h => hu (h ▸ zero_mem _)) (fun h => hu (h ▸ mw))
  have e2 := hval u' (fun h => hu' (h ▸ zero_mem _)) (fun h => hu' (h ▸ mw'))
  have e3 := hval (u + u') (fun h => hu' ((Submodule.add_mem_iff_right _ mu').1 (h ▸ zero_mem _)))
    (fun h => hu' ((Submodule.add_mem_iff_right _ mu').1 (h ▸ mw')))
  rw [map_add] at e3
  apply hw0
  have e4 : L u + w + (L u' + w) = L u + L u' + w := by rw [e1, e2, e3]
  rw [add_add_add_comm] at e4
  simpa using add_left_cancel e4

/-- Independent points `P_0, ..., P_3` do not lie in one plane. -/
theorem not_in_plane {P : Fin (3 + 1) → X}
    (hP : Arche.Lessons.First.G1Affine.Frames.Independent (ZMod 2) P) (O : X) (v w : V) :
    ∃ i, P i ∉ plane (ZMod 2) O v w := by
  classical
  by_contra hc
  push Not at hc
  have hmem : ∀ i : Fin 3, P i.succ -ᵥ P 0 ∈
      Submodule.span (ZMod 2) (({v, w} : Finset V) : Set V) := by
    intro i
    obtain ⟨x, y, h⟩ := hc i.succ
    obtain ⟨x', y', h'⟩ := hc 0
    rw [h, h', vadd_vsub_vadd_cancel_right]
    have hv := Submodule.subset_span (R := ZMod 2) (s := (({v, w} : Finset V) : Set V))
      (show v ∈ _ by simp)
    have hw := Submodule.subset_span (R := ZMod 2) (s := (({v, w} : Finset V) : Set V))
      (show w ∈ _ by simp)
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw))
      (add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw))
  have h1 : LinearIndependent (ZMod 2) fun i : Fin 3 =>
      (⟨P i.succ -ᵥ P 0, hmem i⟩ : Submodule.span (ZMod 2) (({v, w} : Finset V) : Set V)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hP
  have h2 := h1.fintype_card_le_finrank
  have h3 := finrank_span_finset_le_card (R := ZMod 2) ({v, w} : Finset V)
  rw [Set.finrank] at h3
  have h4 : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
  simp only [Fintype.card_fin] at h2
  lia

/-- In a space of dimension 3 let `A` and `B` be two different points. Among the six other points
there are four that do not lie in one plane, and an affine map that fixes these four fixes every
point. With `w = B - A` and `w`, `u`, `u'` independent, `A + u`, `A + u'`, `A + u + u'` and
`A + w + u` are such points. -/
theorem four_fixed (hV : Module.finrank (ZMod 2) V = 3) {A B : X} (hAB : A ≠ B) :
    ∃ P : Fin 4 → X, Function.Injective P ∧ (∀ i, P i ≠ A ∧ P i ≠ B) ∧
      (∀ (O : X) (v w : V), ∃ i, P i ∉ plane (ZMod 2) O v w) ∧
      ∀ g : X → X, IsAffine (ZMod 2) g → (∀ i, g (P i) = P i) → ∀ C, g C = C := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : V, B = w +ᵥ A := ⟨B -ᵥ A, (vsub_vadd B A).symm⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hAB (zero_vadd V A).symm
  obtain ⟨u, hu⟩ := exists_not_mem_span ({w} : Finset V) (by rw [hV]; simp)
  obtain ⟨u', hu'⟩ := exists_not_mem_span ({w, u} : Finset V)
    (by rw [hV]; exact Finset.card_le_two.trans_lt (by norm_num))
  have mw : w ∈ Submodule.span (ZMod 2) (({w} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  have mw' : w ∈ Submodule.span (ZMod 2) (({w, u} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  have mu' : u ∈ Submodule.span (ZMod 2) (({w, u} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  let P : Fin (3 + 1) → X := ![u +ᵥ A, u' +ᵥ A, (u + u') +ᵥ A, (w + u) +ᵥ A]
  have hP : Arche.Lessons.First.G1Affine.Frames.Independent (ZMod 2) P := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h : g 0 • (u' - u) + g 1 • u' + g 2 • w = 0 := by
      simpa [Fin.sum_univ_three, P, vadd_vsub_vadd_cancel_right] using hg
    have h1 : g 0 + g 1 = 0 := by
      by_contra hne
      refine hu' ((Submodule.smul_mem_iff _ hne).1 ?_)
      rw [show (g 0 + g 1) • u' = g 0 • u - g 2 • w by
        rw [← sub_eq_zero, ← h]; module]
      exact sub_mem (Submodule.smul_mem _ _ mu') (Submodule.smul_mem _ _ mw')
    have h2 : g 0 = 0 := by
      by_contra hne
      refine hu ((Submodule.smul_mem_iff _ hne).1 ?_)
      rw [show g 0 • u = g 2 • w by
        have h3 : (g 0 + g 1) • u' = 0 := by rw [h1, zero_smul]
        rw [← sub_eq_zero, ← neg_eq_zero, ← h, ← sub_eq_zero, ← neg_eq_zero, ← h3]; module]
      exact Submodule.smul_mem _ _ mw
    have h3 : g 1 = 0 := by simpa [h2] using h1
    have h4 : g 2 = 0 := by simpa [h2, h3, hw0] using h
    intro i
    fin_cases i
    exacts [h2, h3, h4]
  have hne : ∀ {x : V}, x ≠ 0 → x ≠ w → x +ᵥ A ≠ A ∧ x +ᵥ A ≠ w +ᵥ A := fun h0 h1 =>
    ⟨fun h => h0 (by simpa using congrArg (· -ᵥ A) h), fun h => h1 (vadd_right_cancel _ h)⟩
  have hd : Arche.Lessons.First.G1Affine.Frames.HasDim (K := ZMod 2) V 3 :=
    ⟨Module.finite_of_finrank_pos (by lia), hV⟩
  refine ⟨P, ?_, ?_, not_in_plane hP, fun g hg hgP C => ?_⟩
  · -- the vectors `P_i - P_0` are different from each other and from `0`
    have h0 : ∀ i : Fin 3, P i.succ ≠ P 0 := fun i h => hP.ne_zero i (vsub_eq_zero_iff_eq.2 h)
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd h.symm (h0 j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (h0 i)
      | succ j => exact congrArg Fin.succ (hP.injective (congrArg (· -ᵥ P 0) h))
  · intro i
    fin_cases i
    · exact hne (fun h => hu (h ▸ zero_mem _)) (fun h => hu (h ▸ mw))
    · exact hne (fun h => hu' (h ▸ zero_mem _)) (fun h => hu' (h ▸ mw'))
    · exact hne (fun h => hu' ((Submodule.add_mem_iff_right _ mu').1 (h ▸ zero_mem _)))
        (fun h => hu' ((Submodule.add_mem_iff_right _ mu').1 (h ▸ mw')))
    · exact hne (fun h => hu ((Submodule.add_mem_iff_right _ mw).1 (h ▸ zero_mem _)))
        (fun h => hu ((add_eq_left.1 h) ▸ zero_mem _))
  · have h1 := (Arche.Lessons.First.G1Affine.Determined.determined (Y := X) hd hP P).1
    exact congrFun (h1.unique (y₂ := id) ⟨hg, hgP⟩
      ⟨⟨LinearMap.id, fun _ _ => rfl⟩, fun _ => rfl⟩) C

/-- Every bijection of an affine plane with four points is affine, by the count of
`LinesWitnesses.square_affine`, carried over by coordinates. -/
theorem plane_affine (hV : Module.finrank (ZMod 2) V = 2) (f : X ≃ X) : IsAffine (ZMod 2) f := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_pos (by lia)
  obtain ⟨O⟩ : Nonempty X := inferInstance
  let e : V ≃ₗ[ZMod 2] Square := LinearEquiv.ofFinrankEq _ _ (by rw [hV]; simp)
  let c : Square ≃ X := e.symm.toEquiv.trans (Equiv.vaddConst O)
  have hc : ∀ (s : Square) (v : V), c (e v + s) = v +ᵥ c s := by
    intro s v
    change e.symm (e v + s) +ᵥ O = v +ᵥ e.symm s +ᵥ O
    rw [map_add, e.symm_apply_apply, vadd_vadd]
  obtain ⟨L, hL⟩ := square_affine ((c.trans f).trans c.symm)
  refine ⟨e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap, fun P v => ?_⟩
  obtain ⟨s, rfl⟩ := c.surjective P
  have h1 : c.symm (f (c (e v + s))) = L (e v) + c.symm (f (c s)) := hL s (e v)
  rw [← hc, ← c.apply_symm_apply (f (c (e v + s))), h1]
  have h2 := hc (c.symm (f (c s))) (e.symm (L (e v)))
  rw [e.apply_symm_apply, c.apply_symm_apply] at h2
  exact h2

end Two

/-- The claim `m6`. -/
theorem certificate {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] :
    -- `ℓ = P + K v` and `m = Q + K v` are different parallel lines, `R ≠ Q` is on `m`
    (∀ (P Q R : X) (v : V), v ≠ 0 → line K P v ≠ line K Q v → R ∈ line K Q v → R ≠ Q →
      -- with a third number there is a line through `R` that meets `ℓ` and `PQ` in two different
      -- points
      (2 < Cardinal.mk K →
        ∃ n : Set X, IsLine K n ∧ R ∈ n ∧ MeetsInTwo n (line K P v) (line K P (Q -ᵥ P))) ∧
      -- then for a bijection `f` that sends lines onto lines, `f(R)` is in the plane spanned by
      -- `f(ℓ) = f(P) + K' d` and `f(Q)`, and `f(ℓ)`, `f(m)` are parallel
      (2 < Cardinal.mk K → ∀ f : X → Y, Function.Bijective f → KeepsLines K K' f →
        (∃ d : V', LinearIndependent K' ![d, f Q -ᵥ f P] ∧ f '' line K P v = line K' (f P) d ∧
          f R ∈ plane K' (f P) d (f Q -ᵥ f P)) ∧
        Parallel K' (f '' line K P v) (f '' line K Q v)) ∧
      -- over every field: `ℓ` and `m` are in one plane; `m`, `RP` and the parallel to `PQ` through
      -- `R` are three different lines through `R` in this plane
      (line K P v ⊆ plane K P v (Q -ᵥ P) ∧ line K Q v ⊆ plane K P v (Q -ᵥ P)) ∧
      ((∀ n ∈ ({line K Q v, line K R (P -ᵥ R), line K R (Q -ᵥ P)} : Set (Set X)),
          IsLine K n ∧ R ∈ n ∧ n ⊆ plane K P v (Q -ᵥ P)) ∧
        line K Q v ≠ line K R (P -ᵥ R) ∧ line K Q v ≠ line K R (Q -ᵥ P) ∧
          line K R (P -ᵥ R) ≠ line K R (Q -ᵥ P)) ∧
      -- a line through `R` in this plane meets `ℓ` and `PQ` in two different points iff it is none
      -- of these three
      ∀ n : Set X, IsLine K n → R ∈ n → n ⊆ plane K P v (Q -ᵥ P) →
        (MeetsInTwo n (line K P v) (line K P (Q -ᵥ P)) ↔
          n ≠ line K Q v ∧ n ≠ line K R (P -ᵥ R) ∧ n ≠ line K R (Q -ᵥ P))) ∧
    -- in a plane over a field with `q` elements there are `q + 1` lines through each point
    (∀ q : ℕ, Finite K → Nat.card K = q → Module.finrank K V = 2 →
      ∀ P : X, {n : Set X | IsLine K n ∧ P ∈ n}.ncard = q + 1) ∧
    -- over the field with two elements
    (∀ (U U' S T : Type*) [AddCommGroup U] [Module (ZMod 2) U] [AddTorsor U S]
        [AddCommGroup U'] [Module (ZMod 2) U'] [AddTorsor U' T],
      -- a line has exactly two points, and any two points form a line
      (∀ s : Set S, IsLine (ZMod 2) s → s.ncard = 2) ∧
      (∀ A B : S, A ≠ B → IsLine (ZMod 2) ({A, B} : Set S)) ∧
      -- every bijection sends lines onto lines
      (∀ f : S → T, Function.Bijective f → KeepsLines (ZMod 2) (ZMod 2) f) ∧
      -- dimension 3: eight points, and the exchange of two points is not affine
      (Module.finrank (ZMod 2) U = 3 → Nat.card S = 8 ∧
        ∀ A B : S, A ≠ B → ∀ f : S → S, f A = B → f B = A → (∀ C, C ≠ A → C ≠ B → f C = C) →
          Function.Bijective f ∧ ¬ IsAffine (ZMod 2) f) ∧
      -- among the six fixed points there are four that do not lie in one plane, and an affine map
      -- that fixes these four fixes every point
      (Module.finrank (ZMod 2) U = 3 → ∀ A B : S, A ≠ B →
        {C : S | C ≠ A ∧ C ≠ B}.ncard = 6 ∧
        ∃ P : Fin 4 → S, Function.Injective P ∧ (∀ i, P i ≠ A ∧ P i ≠ B) ∧
          (∀ (O : S) (v w : U), ∃ i, P i ∉ plane (ZMod 2) O v w) ∧
          ∀ g : S → S, IsAffine (ZMod 2) g → (∀ i, g (P i) = P i) → ∀ C, g C = C) ∧
      -- dimension 2: four points, 24 bijections, all of them affine
      (Module.finrank (ZMod 2) U = 2 → Nat.card S = 4 ∧ Nat.card (S ≃ S) = 24 ∧
        ∀ f : S → S, Function.Bijective f → IsAffine (ZMod 2) f)) := by
  refine ⟨fun P Q R v hv hne hR hRQ => ⟨fun hK => exists_caught hK hv hne hR hRQ,
    fun hK f hf hl => ?_, ⟨?_, ?_⟩, three_lines hv hne hR hRQ,
    fun n hn hRn hp => caught_iff hv hne hR hRQ hn hRn hp⟩, ?_, ?_⟩
  · have hQ := not_mem_of_ne hne
    refine ⟨?_, step2 hK hf.1 hl ⟨P, Q, v, hv, rfl, rfl⟩⟩
    obtain ⟨A, d, hd, h⟩ := hl _ ⟨P, v, hv, rfl⟩
    have hP : f P ∈ line K' A d := h ▸ ⟨P, self_mem_line _ _, rfl⟩
    rw [line_rebase hP] at h
    refine ⟨d, indep_of_not_mem hd ?_, h, step2_plane hK hf.1 hl hQ h ⟨R, hR, rfl⟩⟩
    rw [← h]
    rintro ⟨S, hS, hSQ⟩
    exact hQ (hf.1 hSQ ▸ hS)
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, 0, by simp⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, 1, by rw [one_smul, ← vadd_vadd, vsub_vadd]⟩
  · rintro q _ rfl hV P
    exact lines_through hV P
  · intro U U' S T _ _ _ _ _ _
    refine ⟨fun s hs => ?_, fun A B h => (isLine_two_iff _).2 ⟨A, B, h, rfl⟩,
      fun f hf => keepsLines_two hf, fun hU => ⟨two_card 3 (by norm_num) hU,
        fun A B hAB f hA hB hf => ⟨?_, exchange_two hU hAB hA hf⟩⟩,
      fun hU A B hAB => ⟨?_, four_fixed hU hAB⟩, fun hU => ?_⟩
    · obtain ⟨A, B, h, rfl⟩ := (isLine_two_iff s).1 hs
      exact Set.ncard_pair h
    · refine Function.Involutive.bijective fun C => ?_
      by_cases h1 : C = A
      · rw [h1, hA, hB]
      by_cases h2 : C = B
      · rw [h2, hB, hA]
      rw [hf C h1 h2, hf C h1 h2]
    · have h8 : Nat.card S = 8 := two_card 3 (by norm_num) hU
      have : Finite S := Nat.finite_of_card_ne_zero (by rw [h8]; norm_num)
      rw [show {C | C ≠ A ∧ C ≠ B} = ({A, B} : Set S)ᶜ by ext C; simp, Set.ncard_compl,
        Set.ncard_pair hAB, h8]
    · have h4 : Nat.card S = 4 := two_card 2 (by norm_num) hU
      have : Finite S := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
      refine ⟨h4, ?_, fun f hf => plane_affine hU (Equiv.ofBijective f hf)⟩
      rw [show Nat.card (S ≃ S) = (Nat.card S).factorial from Nat.card_perm, h4]
      rfl

end Arche.Developments.WhereDidItGo.Claim6
