import Arche.Lessons.Buildings.DoubleCosets
import TauCeti.GroupTheory.Coxeter.ExchangeCondition

/-! Step 3 of grp.buildings.bn-pairs.proof: the Weyl group is a Coxeter group. The theorem that the
exchange condition gives a Coxeter system is quoted from the library, as in the atom. -/
namespace Arche.Lessons.Buildings.Exchange
open DoubleCosets

variable {G W I : Type*} [Group G] [Group W] {B N : Subgroup G} {q : N →* W} {s : I → W}
  (P : IsBNPair B N q s)
include P

/-- If `ℓ(su) > ℓ(u)` and `ℓ(sut) < ℓ(ut)`, then `su = ut`. -/
lemma turn (i t : I) (u : W) (h1 : len s u < len s (s i * u))
    (h2 : len s (s i * (u * s t)) < len s (u * s t)) : s i * u = u * s t := by
  obtain ⟨n, hn⟩ := P.surj (u * s t)
  obtain ⟨m, hm⟩ := P.surj (s t)
  have hm' : (m : G)⁻¹ ∈ Cell B N q (s t) := P.s_inv t ▸ IsBNPair.cell_inv (hm ▸ IsBNPair.mem_cell m)
  -- `sBut` meets `ButB`
  have h : (n : G) ∈ {x | ∃ g ∈ Cell B N q (s i), ∃ h ∈ Cell B N q (u * s t), x = g * h} := by
    rw [(P.products i (u * s t)).2 h2]; exact Or.inl (hn ▸ IsBNPair.mem_cell n)
  obtain ⟨g, hg, _, ⟨b, hb, n', hn', b', hb', rfl⟩, e⟩ := h
  -- `sBu` meets `ButBt`
  have h3 : b * (n' * m⁻¹ : N) ∈ Cell B N q u := by
    refine IsBNPair.cell_left hb ?_
    have := IsBNPair.mem_cell (B := B) (q := q) (n' * m⁻¹)
    rwa [map_mul, map_inv, hn', hm, mul_inv_cancel_right] at this
  have h4 : g * (b * (n' * m⁻¹ : N)) ∈ Cell B N q (s i * u) := by
    rw [← (P.products i u).1 h1]; exact ⟨g, hg, _, h3, rfl⟩
  have h5 : (n * b'⁻¹ : G) ∈ Cell B N q (u * s t) :=
    IsBNPair.cell_right (inv_mem hb') (hn ▸ IsBNPair.mem_cell n)
  have h6 := P.mul_right h5 hm'
  have e' : (n * b'⁻¹ * (m : G)⁻¹ : G) = g * (b * (n' * m⁻¹ : N)) := by rw [e]; push_cast; group
  rw [e', P.ss'] at h6
  rcases h6 with h6 | h6
  · exact P.disjoint h4 h6
  · exact absurd (mul_eq_right.mp (P.disjoint h4 h6)) (P.ne_one i)

/-- The exchange condition. The list is split after the letters `s₁, …, s_{j-1}` that were already
passed. -/
lemma scan (i : I) (l₂ : List I) : ∀ l₁ : List I,
    len s (l₁.map s).prod < len s (s i * (l₁.map s).prod) →
    len s (s i * ((l₁ ++ l₂).map s).prod) < len s ((l₁ ++ l₂).map s).prod →
    ∃ a t b, l₁ ++ l₂ = a ++ t :: b ∧
      s i * ((l₁ ++ l₂).map s).prod = ((a ++ b).map s).prod := by
  induction l₂ with
  | nil => intro l₁ h1 h2; rw [List.append_nil] at h2; omega
  | cons t l₂ ih =>
    intro l₁ h1 h2
    have hp : ((l₁ ++ [t]).map s).prod = (l₁.map s).prod * s t := by simp
    rcases lt_or_gt_of_ne (P.len_ne i ((l₁ ++ [t]).map s).prod) with h | h
    · refine ⟨l₁, t, l₂, rfl, ?_⟩
      rw [hp] at h
      have := turn P i t _ h1 h
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      rw [← mul_assoc, this, mul_assoc, ← mul_assoc (s t), P.sq, one_mul]
    · obtain ⟨a, r, b, h3, h4⟩ := ih (l₁ ++ [t]) h (by simpa using h2)
      exact ⟨a, r, b, by simpa using h3, by simpa using h4⟩

theorem exchange (i : I) (l : List I)
    (h : len s (s i * (l.map s).prod) ≤ len s (l.map s).prod) :
    ∃ a t b, l = a ++ t :: b ∧ s i * (l.map s).prod = ((a ++ b).map s).prod := by
  refine scan P i l [] ?_ (lt_of_le_of_ne h (P.len_ne i _))
  have := P.len_ne i 1
  simp only [List.map_nil, List.prod_nil]
  rw [IsBNPair.len_one] at this ⊢
  omega

/-- The orders of the products `s i * s i'`. -/
noncomputable def matrix : CoxeterMatrix I where
  M := fun i i' => orderOf (s i * s i')
  isSymm := by
    ext i i'
    change orderOf (s i' * s i) = orderOf (s i * s i')
    rw [← orderOf_inv, mul_inv_rev, P.s_inv, P.s_inv]
  diagonal i := by rw [P.sq, orderOf_one]
  off_diagonal i i' h h' := by
    have h' : s i * s i' = 1 := orderOf_eq_one_iff.mp h'
    exact h (P.inj (by rw [eq_inv_of_mul_eq_one_left h', P.s_inv]))

/-- Step 3. The Weyl group with `S` is a Coxeter system. -/
theorem coxeter : ∃ (M : CoxeterMatrix I) (cs : CoxeterSystem M W), ∀ i, cs.simple i = s i := by
  let M := matrix P
  have hl : M.IsLiftable s := fun i i' => pow_orderOf_eq_one _
  let c := M.toCoxeterSystem
  let φ : M.Group →* W := c.lift ⟨s, hl⟩
  have hφ (i) : φ (c.simple i) = s i := c.lift_apply_simple hl i
  have hw (l : List I) : φ (c.wordProd l) = (l.map s).prod := by
    induction l with
    | nil => simp
    | cons i l ih => rw [c.wordProd_cons, map_mul, hφ, ih]; simp
  refine ⟨M, c.ofExchange φ (len s) (fun i i' => ?_) (fun g => ⟨?_, ?_⟩) (fun l i h h' => ?_),
    fun i => ?_⟩
  · rw [hφ, hφ]; rfl
  · obtain ⟨l, h1, h2⟩ := P.reduced g
    exact ⟨l, by rw [hw, h1], h2⟩
  · rintro _ ⟨l, rfl, rfl⟩
    rw [hw]; exact IsBNPair.len_le l
  · -- the exchange condition for the inverse elements
    rw [hw] at h
    rw [map_mul, hw, hφ] at h' ⊢
    have hr (l : List I) : (l.reverse.map s).prod = ((l.map s).prod)⁻¹ := by
      rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
      congr 2
      exact List.map_congr_left fun i _ => (P.s_inv i).symm
    obtain ⟨a, t, b, h1, h2⟩ := exchange P i l.reverse (by
      rw [hr, ← P.s_inv, ← mul_inv_rev, P.len_inv, P.len_inv, h]; exact h')
    have h3 : l = b.reverse ++ t :: a.reverse := by
      rw [← l.reverse_reverse, h1]; simp
    refine ⟨b.reverse.length, by rw [h3]; simp, ?_⟩
    rw [hw]
    have h4 : l.eraseIdx b.reverse.length = (a ++ b).reverse := by
      rw [h3, List.eraseIdx_append_of_length_le le_rfl]; simp
    rw [h4, hr, ← h2, hr, mul_inv_rev, inv_inv, P.s_inv]
  · exact (CoxeterSystem.ofExchange_simple ..).trans (hφ i)

/-- The two lengths agree. -/
lemma len_eq {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (h : ∀ i, cs.simple i = s i) (w : W) :
    cs.length w = len s w := by
  have hw (l : List I) : cs.wordProd l = (l.map s).prod := by
    rw [CoxeterSystem.wordProd, show cs.simple = s from funext h]
  apply le_antisymm
  · obtain ⟨l, rfl, h2⟩ := P.reduced w
    rw [← h2, ← hw]; exact cs.length_wordProd_le l
  · obtain ⟨l, h1, rfl⟩ := cs.exists_isReduced w
    rw [h1.eq, hw]; exact IsBNPair.len_le l

end Arche.Lessons.Buildings.Exchange
