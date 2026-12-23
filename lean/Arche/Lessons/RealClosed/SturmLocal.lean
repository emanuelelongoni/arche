import Arche.Lessons.RealClosed.SturmChain
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial

/-! # The changes of sign near a place (steps 2 and 3 of logic.real.sturm.proof)

"Near `c`" is expressed by the neighbourhoods of the topology of the order. The field need not be
connected; instead, a polynomial without a root in an interval keeps its sign there. -/

open Polynomial Filter Topology
namespace Arche.Lessons.RealClosed.SturmLocal
open Shared Closed SturmChain

noncomputable section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `W(x)` for a list of polynomials. -/
def W (H : List R[X]) (x : R) : ℕ := changes 0 (H.map (eval x))

section Local
variable [TopologicalSpace R] [OrderTopology R]

lemma sign_near {p : R[X]} {c : R} (h : p.eval c ≠ 0) :
    ∀ᶠ x in 𝓝 c, SignType.sign (p.eval x) = SignType.sign (p.eval c) := by
  have hp := p.continuous.continuousAt (x := c)
  rcases h.lt_or_gt with h | h
  · filter_upwards [hp.eventually (gt_mem_nhds h)] with x hx
    rw [sign_neg h, sign_neg hx]
  · filter_upwards [hp.eventually (lt_mem_nhds h)] with x hx
    rw [sign_pos h, sign_pos hx]

/-! ### Step 2: places that are no roots of the first polynomial -/

/-- The number of changes is constant near `c`. -/
def Stable (H : List R[X]) (c : R) : Prop := ∀ᶠ x in 𝓝 c, W H x = W H c

omit [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
lemma W_cons (p : R[X]) (l : List R[X]) (x : R) :
    W (p :: l) x = changes (p.eval x) (l.map (eval x)) := by
  rw [W, List.map_cons, changes_zero_cons]

omit [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
/-- If `h_i(x)` and `h_{i+1}(x)` are not zero, count their change separately. -/
lemma W_cons_cons {p q : R[X]} (l : List R[X]) {x : R} (hq : q.eval x ≠ 0) :
    W (p :: q :: l) x = (if p.eval x * q.eval x < 0 then 1 else 0) + W (q :: l) x := by
  rw [W_cons, W_cons, List.map_cons, changes_cons _ hq]

omit [TopologicalSpace R] [OrderTopology R] in
/-- If `h_{i-1}(x)` and `h_{i+1}(x)` have different signs, there is exactly one change of sign in the
three members, whatever the sign of `h_i(x)` is. -/
lemma W_bridge {p q r : R[X]} (l : List R[X]) {x : R} (h : p.eval x * r.eval x < 0) :
    W (p :: q :: r :: l) x = 1 + W (r :: l) x := by
  have hr : r.eval x ≠ 0 := right_ne_zero_of_mul h.ne
  by_cases hq : q.eval x = 0
  · rw [W_cons, W_cons, List.map_cons, List.map_cons, hq, changes_cons_zero, changes_cons _ hr]
    simp [h]
  · rw [W_cons_cons _ hq, W_cons_cons _ hr, ← add_assoc]
    congr 1
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases lt_or_gt_of_ne hq with h3 | h3 <;>
      simp [mul_neg_iff, h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]

/-- Both the list and the list without its first member are stable where the first member is not zero. -/
lemma stable_of_reduced {H : List R[X]} (hH : Reduced H) :
    (∀ p l, H = p :: l → ∀ c, p.eval c ≠ 0 → Stable H c) ∧
    (∀ p q l, H = p :: q :: l → ∀ c, q.eval c ≠ 0 → Stable (q :: l) c) := by
  have one : ∀ c, Stable ([1] : List R[X]) c := fun c => .of_forall fun x => by simp [W]
  have cons : ∀ (p q : R[X]) (l : List R[X]) (c : R), p.eval c ≠ 0 → q.eval c ≠ 0 →
      Stable (q :: l) c → Stable (p :: q :: l) c := by
    intro p q l c hp hq h
    filter_upwards [h, sign_near hp, sign_near hq] with x hx h1 h2
    have hq' : q.eval x ≠ 0 := by rw [← sign_ne_zero, h2, sign_ne_zero]; exact hq
    rw [W_cons_cons _ hq', W_cons_cons _ hq, hx]
    simp only [mul_neg_iff_sign h1 h2]
  induction hH with
  | one => exact ⟨fun _ _ _ c _ => one c, fun _ _ _ h => by simp at h⟩
  | top p =>
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨⟩ c hp
      exact cons _ _ _ c hp (by simp) (one c)
    · rintro _ _ _ ⟨⟩ c -
      exact one c
  | step p q r d l h tail ih =>
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨⟩ c hp
      by_cases hq : q.eval c = 0
      · have hr : r.eval c ≠ 0 := tail.adjacent rfl c hq
        have hpr : p.eval c = - r.eval c := by rw [h, eval_sub, eval_mul, hq]; ring
        have hneg : p.eval c * r.eval c < 0 := by
          rw [hpr, neg_mul]
          exact neg_neg_of_pos (mul_self_pos.2 hr)
        filter_upwards [ih.2 _ _ _ rfl c hr, sign_near hp, sign_near hr] with x hx h1 h2
        rw [W_bridge _ hneg, W_bridge _ ((mul_neg_iff_sign h1 h2).2 hneg), hx]
      · exact cons _ _ _ c hp hq (ih.1 _ _ rfl c hq)
    · rintro _ _ _ ⟨⟩ c hq
      exact ih.1 _ _ rfl c hq

/-! ### Step 3: roots of the first polynomial -/

/-- The part of the number of changes that belongs to the root `c`: `[g(c) > 0]` on the left, `0` at
`c` and `[g(c) < 0]` on the right. -/
def share (g : R[X]) (c x : R) : ℤ :=
  if x < c then (if 0 < g.eval c then 1 else 0)
  else if c < x then (if g.eval c < 0 then 1 else 0) else 0

/-- `h₀(c) = 0` exactly if `f(c) = 0` and `g(c) ≠ 0`; and then `W` becomes smaller by `1` at `c` if
`g(c) > 0`, larger by `1` if `g(c) < 0`. -/
lemma crossing {f g G : R[X]} {H : List R[X]} (hf : f ≠ 0) (hH : Reduced H)
    (he : chain f g = H.map (G * ·)) (hG : ∀ d, d ∣ f → d ∣ derivative f * g → d ∣ G) (c : R) :
    if f.eval c = 0 then ∀ᶠ x in 𝓝 c, (W H x : ℤ) - share g c x = W H c
    else Stable H c := by
  obtain ⟨h₀, l, rfl⟩ : ∃ h₀ l, H = h₀ :: l := by
    cases H with
    | nil => simp [chain] at he
    | cons h₀ l => exact ⟨h₀, l, rfl⟩
  rw [chain, List.map_cons, List.cons.injEq] at he
  obtain ⟨hf0, he⟩ := he
  split_ifs with hfc
  swap
  · refine (stable_of_reduced hH).1 _ _ rfl c fun h => hfc ?_
    rw [hf0, eval_mul, h, mul_zero]
  -- `f = (X - c)^m u` and `f₁ = (X - c)^{m-1} (m u + (X - c) u') g`.
  obtain ⟨u, hu, hudvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf c
  obtain ⟨m, hm⟩ : ∃ m, f.rootMultiplicity c = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hf).2 hfc).ne'
  rw [hm] at hu
  have huc : u.eval c ≠ 0 := fun h => hudvd (dvd_iff_isRoot.2 h)
  set k : R[X] := C ((m : R) + 1) * u + (X - C c) * derivative u with hk
  have hf₁ : derivative f * g = (X - C c) ^ m * (k * g) := by
    rw [hu, derivative_mul, derivative_X_sub_C_pow, hk]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hkc : k.eval c = (m + 1) * u.eval c := by simp [hk]
  have hm0 : (0 : R) < m + 1 := by positivity
  by_cases hgc : g.eval c = 0
  · -- `(X - c)^m` divides `f₁` and so `f_r`.
    have h0 : h₀.eval c ≠ 0 := by
      intro h0
      have h1 : (X - C c) ^ (m + 1) ∣ G := by
        refine hG _ ⟨u, hu⟩ ?_
        rw [hf₁, pow_succ]
        exact mul_dvd_mul_left _ ((dvd_iff_isRoot.2 hgc).mul_left k)
      have h2 : (X - C c) ^ (m + 1) * (X - C c) ∣ (X - C c) ^ (m + 1) * u := by
        rw [← hu, hf0]
        exact mul_dvd_mul h1 (dvd_iff_isRoot.2 h0)
      exact hudvd ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero c))).1 h2)
    filter_upwards [(stable_of_reduced hH).1 _ _ rfl c h0] with x hx
    simp [hx, share, hgc]
  · have h0 : h₀.eval c = 0 := by
      by_contra h0
      have h1 : (X - C c) ^ (m + 1) ∣ G := by
        have hcop : IsCoprime ((X - C c) ^ (m + 1)) h₀ :=
          ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h => h0 (dvd_iff_isRoot.1 h)).pow_left
        exact hcop.dvd_of_dvd_mul_right ⟨u, by rw [← hu, hf0]⟩
      have hf₁0 : ∃ h₁, derivative f * g = G * h₁ := by
        by_cases h : derivative f * g = 0
        · exact ⟨0, by rw [h, mul_zero]⟩
        · rw [after_of_ne h] at he
          cases l with
          | nil => simp at he
          | cons h₁ l => exact ⟨h₁, (List.cons.inj he).1⟩
      obtain ⟨h₁, hh₁⟩ := hf₁0
      have h2 : (X - C c) ^ m * (X - C c) ∣ (X - C c) ^ m * (k * g) := by
        rw [← hf₁, hh₁, ← pow_succ]
        exact h1.mul_right _
      have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero c))).1 h2
      have h4 : (k * g).eval c = 0 := dvd_iff_isRoot.1 h3
      rw [eval_mul, hkc] at h4
      exact mul_ne_zero (mul_ne_zero hm0.ne' huc) hgc h4
    -- So there is a next member `h₁` with `h₁(c) ≠ 0`.
    have hf₁0 : derivative f * g ≠ 0 := by
      rw [hf₁]
      refine mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c)) fun h => ?_
      have := congrArg (eval c) h
      rw [eval_mul, hkc, eval_zero] at this
      exact mul_ne_zero (mul_ne_zero hm0.ne' huc) hgc this
    rw [after_of_ne hf₁0] at he
    obtain ⟨h₁, l, rfl⟩ : ∃ h₁ l', l = h₁ :: l' := by
      cases l with
      | nil => simp at he
      | cons h₁ l' => exact ⟨h₁, l', rfl⟩
    have hh₁ : derivative f * g = G * h₁ := (List.cons.inj he).1
    have h1 : h₁.eval c ≠ 0 := hH.adjacent rfl c h0
    -- `f₀ f₁ = (X - c)^{2m-1} (m u² + (X - c) u u') g`.
    have hprod : ∀ x, G.eval x ^ 2 * (h₀.eval x * h₁.eval x) =
        ((x - c) ^ m) ^ 2 * ((x - c) * ((u * k * g).eval x)) := by
      intro x
      have e1 := congrArg (eval x) (hf0.symm.trans hu)
      have e2 := congrArg (eval x) (hh₁.symm.trans hf₁)
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at e1 e2 ⊢
      calc _ = (G.eval x * h₀.eval x) * (G.eval x * h₁.eval x) := by ring
        _ = _ := by rw [e1, e2]; ring
    have hukg : (u * k * g).eval c = ((m + 1) * u.eval c ^ 2) * g.eval c := by
      rw [eval_mul, eval_mul, hkc]; ring
    have hpos : 0 < (m + 1) * u.eval c ^ 2 := by positivity
    have hukg0 : (u * k * g).eval c ≠ 0 := by rw [hukg]; exact mul_ne_zero hpos.ne' hgc
    have hsg : SignType.sign ((u * k * g).eval c) = SignType.sign (g.eval c) := by
      rw [hukg, sign_mul, sign_pos hpos, one_mul]
    filter_upwards [(stable_of_reduced hH).2 _ _ _ rfl c h1, sign_near h1, sign_near hukg0] with x hx hx1 hx2
    have hx1' : h₁.eval x ≠ 0 := by rw [← sign_ne_zero, hx1, sign_ne_zero]; exact h1
    rw [W_cons_cons _ hx1', W_cons_cons _ h1, h0, zero_mul, hx]
    by_cases hxc : x = c
    · subst hxc; simp [h0, share]
    -- The sign of `h₀ h₁` near `c`.
    have hneg : h₀.eval x * h₁.eval x < 0 ↔ (x - c) * g.eval c < 0 := by
      have hxc' : x - c ≠ 0 := sub_ne_zero.2 hxc
      have h3 : (x - c) * (u * k * g).eval x ≠ 0 :=
        mul_ne_zero hxc' (by rw [← sign_ne_zero, hx2, sign_ne_zero]; exact hukg0)
      have hGx : G.eval x ≠ 0 := by
        intro hGx
        have := hprod x
        rw [hGx] at this
        refine mul_ne_zero (pow_ne_zero 2 (pow_ne_zero m hxc')) h3 ?_
        rw [← this]; ring
      have h4 := congrArg SignType.sign (hprod x)
      rw [sign_mul, sign_mul (((x - c) ^ m) ^ 2), sign_pos (by positivity : 0 < G.eval x ^ 2),
        sign_pos (by positivity : 0 < ((x - c) ^ m) ^ 2), one_mul, one_mul, sign_mul (x - c),
        hx2, hsg, ← sign_mul] at h4
      rw [← sign_eq_neg_one_iff, h4, sign_eq_neg_one_iff]
    simp only [hneg, share]
    rcases lt_or_gt_of_ne hxc with h | h <;> rcases lt_or_gt_of_ne hgc with h' | h' <;>
      simp [mul_neg_iff, sub_neg, sub_pos, h, h', h.not_gt, h'.not_gt]

end Local
end
end Arche.Lessons.RealClosed.SturmLocal
