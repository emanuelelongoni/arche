import Arche.Lessons.First.G1Infinity.Lines

set_option autoImplicit false

namespace Arche.Lessons.First.G1Infinity.LinesTwo

open scoped LinearAlgebra.Projectivization
open Projectivization Lines

/-!
Steps 3 to 6 of `geo.infinity.lines.proof` and the whole statement `geo.infinity.lines`, the
fundamental theorem of projective geometry.

The hyperplane at infinity is `ℙ(U)` with `U = ker l`, and `w` is a vector with `l(w) = 1`. The
affine space `X = w + U` is written as `U` itself: the vector `u` stands for the point `w + u`. A
point `K x` outside `ℙ(U)` is `K (w + u)` for exactly one `u` in `U`.
-/

section OneSpace
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {l : W →ₗ[K] K} {w : W}

/-- The height of `w + u` is 1. -/
theorem height_one (hlw : l w = 1) (u : LinearMap.ker l) : l (w + u) = 1 := by
  rw [map_add, hlw, LinearMap.mem_ker.1 u.2, add_zero]

theorem ne_zero_of_height (hlw : l w = 1) (u : LinearMap.ker l) : w + (u : W) ≠ 0 := fun h =>
  one_ne_zero (α := K) (by rw [← height_one hlw u, h, map_zero])

/-- The point `K (w + u)` of `ℙ(W)` that belongs to the point `w + u` of `X`. -/
def pt (hlw : l w = 1) (u : LinearMap.ker l) : ℙ K W := mk K (w + u) (ne_zero_of_height hlw u)

/-- `geo.infinity.height` (a): different points of `X` give different points of `ℙ(W)`. -/
theorem pt_injective (hlw : l w = 1) : Function.Injective (pt hlw) := by
  intro u v h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
  have h1 := congrArg l ha
  rw [map_smul, height_one, height_one, smul_eq_mul, mul_one] at h1
  · rw [h1, one_smul] at ha
    exact Subtype.ext (add_left_cancel ha).symm
  all_goals exact hlw

/-- `geo.infinity.height` (a): the points of `X` are the points outside `ℙ(U)`. -/
theorem pt_notMem (hlw : l w = 1) (u : LinearMap.ker l) : pt hlw u ∉ flat (LinearMap.ker l) := by
  rw [pt, mk_mem_flat, LinearMap.mem_ker, height_one hlw]
  exact one_ne_zero

theorem exists_pt (hlw : l w = 1) {p : ℙ K W} (hp : p ∉ flat (LinearMap.ker l)) :
    ∃ u, pt hlw u = p := by
  induction p with | h x hx =>
  rw [mk_mem_flat, LinearMap.mem_ker] at hp
  refine ⟨⟨(l x)⁻¹ • x - w, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, hlw, smul_eq_mul, inv_mul_cancel₀ hp, sub_self]
  · exact (mk_eq_mk_iff' K _ _ _ _).2 ⟨(l x)⁻¹, by simp⟩

/-- `w + P` and a direction `d` in `U` are independent. -/
theorem indep_dir (hlw : l w = 1) (P : LinearMap.ker l) {d : LinearMap.ker l} (hd : d ≠ 0) :
    LinearIndependent K ![w + (P : W), (d : W)] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h1 := congrArg l h
  rw [map_add, map_smul, map_smul, height_one hlw, LinearMap.mem_ker.1 d.2, map_zero, smul_zero,
    add_zero, smul_eq_mul, mul_one] at h1
  rw [h1, zero_smul, zero_add] at h
  exact ⟨h1, (smul_eq_zero.1 h).resolve_right fun e => hd (Subtype.ext e)⟩

/-- The line `P + K d` of `X` is the line of `ℙ(W)` through `K (w + P)` and `K d`, without its point
in `ℙ(U)`. -/
theorem pt_mem_line (hlw : l w = 1) (P d u : LinearMap.ker l) :
    pt hlw u ∈ flat (Submodule.span K {w + (P : W), (d : W)}) ↔ u ∈ G1Affine.Lines.line K P d := by
  rw [pt, mk_mem_flat, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrArg l h
    rw [map_add, map_smul, map_smul, height_one hlw, height_one hlw, LinearMap.mem_ker.1 d.2,
      smul_zero, add_zero, smul_eq_mul, mul_one] at h1
    rw [h1, one_smul, add_assoc] at h
    refine ⟨b, Subtype.ext ?_⟩
    rw [← add_left_cancel h]
    simp [add_comm]
  · rintro ⟨t, rfl⟩
    refine ⟨1, t, ?_⟩
    simp only [one_smul, vadd_eq_add, Submodule.coe_add, Submodule.coe_smul]
    abel

/-- Every line of `ℙ(W)` through a point `K (w + P)` of `X` belongs to a line of `X`. -/
theorem exists_dir (hlw : l w = 1) {S : Submodule K W} (hS : Module.finrank K S = 2)
    {P : LinearMap.ker l} (hP : pt hlw P ∈ flat S) :
    ∃ d : LinearMap.ker l, d ≠ 0 ∧ S = Submodule.span K {w + (P : W), (d : W)} := by
  obtain ⟨x, hx, hx0, hlx⟩ := line_meets l hS
  have hd : (⟨x, hlx⟩ : LinearMap.ker l) ≠ 0 := fun e => hx0 (congrArg Subtype.val e)
  exact ⟨⟨x, hlx⟩, hd, eq_span hS (indep_dir hlw P hd) ((mk_mem_flat _).1 hP) hx⟩

/-- From `dim W ≥ 3`: the hyperplane `U` has a dimension at least 2. -/
theorem rank_ker (hW : 3 ≤ Module.rank K W) (l : W →ₗ[K] K) :
    2 ≤ Module.rank K (LinearMap.ker l) := by
  have h1 := LinearMap.lift_rank_range_add_rank_ker l
  have h2 : Module.rank K (LinearMap.range l) ≤ 1 := by
    simpa using Submodule.rank_le (LinearMap.range l)
  by_contra! h
  have h3 : Module.rank K (LinearMap.ker l) ≤ 1 := by
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (h.trans Cardinal.ofNat_lt_aleph0)
    rw [hn] at h ⊢
    have h' : n < 2 := by exact_mod_cast h
    exact_mod_cast Nat.lt_succ_iff.1 h'
  have h4 : (3 : Cardinal) ≤ 1 + 1 := by
    refine le_trans ?_ (h1.ge.trans (add_le_add (by simpa using h2) (by simpa using h3)))
    simpa using hW
  norm_num at h4

end OneSpace

section TwoSpaces
variable {K K' W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [Field K'] [AddCommGroup W']
  [Module K' W'] {f : ℙ K W → ℙ K' W'} {l : W →ₗ[K] K} {l' : W' →ₗ[K'] K'} {w : W} {w' : W'}

/-- Step 3. The map `f` gives a bijection `h : X → X'` that sends lines to lines. By
`geo.affine.lines` it is given by an isomorphism `σ` and an additive bijection `g₀ : U → U'`. -/
theorem step3 (hW : 3 ≤ Module.rank K W) (hK : 2 < Cardinal.mk K) (hf : Function.Bijective f)
    (hl : KeepsLines f) (hlw : l w = 1) (hlw' : l' w' = 1)
    (hU : f '' flat (LinearMap.ker l) = flat (LinearMap.ker l'))
    (h0 : f (pt hlw 0) = pt hlw' 0) :
    ∃ (σ : K ≃+* K') (g₀ : LinearMap.ker l → LinearMap.ker l'), Function.Bijective g₀ ∧
      (∀ u v, g₀ (u + v) = g₀ u + g₀ v) ∧ (∀ (a : K) u, g₀ (a • u) = σ a • g₀ u) ∧
      ∀ u, f (pt hlw u) = pt hlw' (g₀ u) := by
  have h1 : ∀ u, ∃ u', pt hlw' u' = f (pt hlw u) := fun u => exists_pt hlw' (by
    rw [← hU, hf.1.mem_set_image]
    exact pt_notMem hlw u)
  choose h hh using h1
  have hinj : Function.Injective h := fun u v e =>
    pt_injective hlw (hf.1 (by rw [← hh, ← hh, e]))
  have hsurj : Function.Surjective h := by
    intro u'
    obtain ⟨p, hp⟩ := hf.2 (pt hlw' u')
    have h2 : p ∉ flat (LinearMap.ker l) := by
      rw [← hf.1.mem_set_image, hU, hp]
      exact pt_notMem hlw' u'
    obtain ⟨u, rfl⟩ := exists_pt hlw h2
    exact ⟨u, pt_injective hlw' ((hh u).trans hp)⟩
  -- `h` sends lines to lines
  have hlines : G1Affine.Lines.KeepsLines K K' h := by
    rintro _ ⟨P, d, hd, rfl⟩
    obtain ⟨S', hS', hs⟩ := hl _ ⟨_, finrank_pair (indep_dir hlw P hd), rfl⟩
    have key : ∀ u, pt hlw' (h u) ∈ flat S' ↔ u ∈ G1Affine.Lines.line K P d := fun u => by
      rw [hh, ← hs, hf.1.mem_set_image, pt_mem_line]
    obtain ⟨d', hd', rfl⟩ := exists_dir hlw' hS' ((key P).2 (G1Affine.Lines.self_mem_line P d))
    refine ⟨h P, d', hd', ?_⟩
    ext u'
    obtain ⟨u, rfl⟩ := hsurj u'
    rw [hinj.mem_set_image, ← key, pt_mem_line]
  obtain ⟨σ, g₀, h2, h3, h4⟩ := G1Affine.Lines.part_a (rank_ker hW l) hK ⟨hinj, hsurj⟩ hlines
  have h5 : h 0 = 0 := pt_injective hlw' ((hh 0).trans h0)
  have h6 : h = g₀ := by
    funext u
    have := h2 0 u
    rwa [h5, vadd_eq_add, vadd_eq_add, add_zero, add_zero] at this
  subst h6
  exact ⟨σ, h, ⟨hinj, hsurj⟩, h3, h4, fun u => (hh u).symm⟩

/-- The part `u` in `U` of a vector `x = t w + u`, where `t = l(x)`. -/
def part (hlw : l w = 1) (x : W) : LinearMap.ker l :=
  ⟨x - l x • w, by rw [LinearMap.mem_ker, map_sub, map_smul, hlw, smul_eq_mul, mul_one, sub_self]⟩

theorem eq_part (hlw : l w = 1) (x : W) : x = l x • w + (part hlw x : W) :=
  (add_sub_cancel _ _).symm

theorem part_comb (hlw : l w = 1) (t : K) (u : LinearMap.ker l) :
    l (t • w + (u : W)) = t ∧ part hlw (t • w + (u : W)) = u := by
  have h1 : l (t • w + (u : W)) = t := by
    rw [map_add, map_smul, hlw, LinearMap.mem_ker.1 u.2, add_zero, smul_eq_mul, mul_one]
  exact ⟨h1, Subtype.ext (by simp only [part, h1, add_sub_cancel_left])⟩

/-- The map `g(t w + u) = σ(t) w' + g₀(u)` of Step 4. -/
def bigMap (hlw : l w = 1) (w' : W') (σ : K ≃+* K') (g₀ : LinearMap.ker l → LinearMap.ker l')
    (x : W) : W' := σ (l x) • w' + (g₀ (part hlw x) : W')

theorem bigMap_comb (hlw : l w = 1) (σ : K ≃+* K') (g₀ : LinearMap.ker l → LinearMap.ker l')
    (t : K) (u : LinearMap.ker l) :
    bigMap hlw w' σ g₀ (t • w + (u : W)) = σ t • w' + (g₀ u : W') := by
  rw [bigMap, (part_comb hlw t u).1, (part_comb hlw t u).2]

/-- Step 4, first half: `g` is a bijection with the first two properties in (a). -/
theorem step4_map (hlw : l w = 1) (hlw' : l' w' = 1) (σ : K ≃+* K')
    {g₀ : LinearMap.ker l → LinearMap.ker l'} (hb : Function.Bijective g₀)
    (hadd : ∀ u v, g₀ (u + v) = g₀ u + g₀ v) (hsmul : ∀ (a : K) u, g₀ (a • u) = σ a • g₀ u) :
    Function.Bijective (bigMap hlw w' σ g₀) ∧
      (∀ x y, bigMap hlw w' σ g₀ (x + y) = bigMap hlw w' σ g₀ x + bigMap hlw w' σ g₀ y) ∧
      ∀ (a : K) x, bigMap hlw w' σ g₀ (a • x) = σ a • bigMap hlw w' σ g₀ x := by
  refine ⟨⟨fun x y h => ?_, fun x' => ?_⟩, fun x y => ?_, fun a x => ?_⟩
  · have h1 := congrArg l' h
    rw [bigMap, bigMap, (part_comb hlw' _ _).1, (part_comb hlw' _ _).1] at h1
    have h2 := congrArg (part hlw') h
    rw [bigMap, bigMap, (part_comb hlw' _ _).2, (part_comb hlw' _ _).2] at h2
    rw [eq_part hlw x, eq_part hlw y, σ.injective h1, hb.1 h2]
  · obtain ⟨u, hu⟩ := hb.2 (part hlw' x')
    refine ⟨σ.symm (l' x') • w + (u : W), ?_⟩
    rw [bigMap_comb, hu, σ.apply_symm_apply, ← eq_part hlw' x']
  · have h1 : part hlw (x + y) = part hlw x + part hlw y := Subtype.ext (by
      simp only [part, map_add, Submodule.coe_add]
      module)
    simp only [bigMap, h1, hadd, map_add, Submodule.coe_add]
    module
  · have h1 : part hlw (a • x) = a • part hlw x := Subtype.ext (by
      simp only [part, map_smul, smul_eq_mul, Submodule.coe_smul]
      module)
    simp only [bigMap, h1, hsmul, map_smul, smul_eq_mul, map_mul, Submodule.coe_smul]
    module

/-- Step 4, second half: `f(K x) = K' g(x)` for `x = t w + u` with `t ≠ 0`. -/
theorem step4_point (hlw : l w = 1) (hlw' : l' w' = 1) (σ : K ≃+* K')
    {g₀ : LinearMap.ker l → LinearMap.ker l'} (hsmul : ∀ (a : K) u, g₀ (a • u) = σ a • g₀ u)
    (hpt : ∀ u, f (pt hlw u) = pt hlw' (g₀ u)) {t : K} (ht : t ≠ 0) (u : LinearMap.ker l)
    (hx : t • w + (u : W) ≠ 0) (hx' : σ t • w' + (g₀ u : W') ≠ 0) :
    f (mk K (t • w + (u : W)) hx) = mk K' (σ t • w' + (g₀ u : W')) hx' := by
  have h1 : mk K (t • w + (u : W)) hx = pt hlw (t⁻¹ • u) :=
    (mk_eq_mk_iff' K _ _ _ _).2 ⟨t, by
      rw [Submodule.coe_smul, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]⟩
  have h2 : mk K' (σ t • w' + (g₀ u : W')) hx' = pt hlw' (g₀ (t⁻¹ • u)) :=
    (mk_eq_mk_iff' K' _ _ _ _).2 ⟨σ t, by
      rw [hsmul, Submodule.coe_smul, smul_add, smul_smul, ← map_mul, mul_inv_cancel₀ ht, map_one,
        one_smul]⟩
  rw [h1, h2, hpt]

/-- Step 5. For `u ≠ 0` in `U` the point `K u` is the common point of `ℙ(U)` and the line through
`K w` and `K (w + u)`. So `f(K u) = K' g₀(u)`. -/
theorem step5 (hf : Function.Bijective f) (hl : KeepsLines f) (hlw : l w = 1) (hlw' : l' w' = 1)
    (hU : f '' flat (LinearMap.ker l) = flat (LinearMap.ker l'))
    {g₀ : LinearMap.ker l → LinearMap.ker l'} (hg0 : g₀ 0 = 0)
    (hpt : ∀ u, f (pt hlw u) = pt hlw' (g₀ u)) (u : LinearMap.ker l) (hu : (u : W) ≠ 0)
    (hu' : (g₀ u : W') ≠ 0) : f (mk K (u : W) hu) = mk K' (g₀ u : W') hu' := by
  have hi : LinearIndependent K ![w + ((0 : LinearMap.ker l) : W), w + (u : W)] := by
    rw [indep_iff (ne_zero_of_height hlw 0) (ne_zero_of_height hlw u)]
    exact (pt_injective hlw).ne fun e => hu (by rw [← e]; rfl)
  have h1 : f (mk K (u : W) hu) ∈
      flat (Submodule.span K' {w' + (g₀ 0 : W'), w' + (g₀ u : W')}) := by
    rw [← (image_through hf.1 hl hi (hpt 0) (hpt u)).2, hf.1.mem_set_image, mk_mem_flat,
      Submodule.mem_span_pair]
    exact ⟨-1, 1, by simp⟩
  have h2 : f (mk K (u : W) hu) ∈ flat (LinearMap.ker l') := by
    rw [← hU, hf.1.mem_set_image, mk_mem_flat]
    exact u.2
  obtain ⟨z, hz, hfz⟩ : ∃ z hz, f (mk K (u : W) hu) = mk K' z hz := ⟨_, _, (mk_rep _).symm⟩
  rw [hfz, mk_mem_flat] at h1 h2
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h1
  rw [LinearMap.mem_ker, map_add, map_smul, map_smul, height_one hlw', height_one hlw', smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at h2
  rw [hfz]
  refine (mk_eq_mk_iff' K' _ _ _ _).2 ⟨b, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h2, hg0, Submodule.coe_zero]
  module

/-- Part (a) of `geo.infinity.lines`. -/
theorem part_a (hW : 3 ≤ Module.rank K W) (hf : Function.Bijective f) (hl : KeepsLines f) :
    ∃ (σ : K ≃+* K') (g : W → W'), Function.Bijective g ∧ (∀ v w, g (v + w) = g v + g w) ∧
      (∀ (a : K) (v : W), g (a • v) = σ a • g v) ∧
      ∀ (w : W) (hw : w ≠ 0), ∃ hw' : g w ≠ 0, f (mk K w hw) = mk K' (g w) hw' := by
  classical
  by_cases hK2 : ∀ a : K, a = 0 ∨ a = 1
  · exact step1 hW hK2 hf hl
  -- now `K` has more than two elements
  have hK : 2 < Cardinal.mk K := by
    push Not at hK2
    obtain ⟨a, h0, h1⟩ := hK2
    by_contra! h
    have h2 : Cardinal.mk ({0, 1, a} : Finset K) ≤ Cardinal.mk K := Cardinal.mk_subtype_le _
    rw [Cardinal.mk_coe_finset,
      Finset.card_eq_three.2 ⟨0, 1, a, zero_ne_one, h0.symm, h1.symm, rfl⟩] at h2
    exact absurd (h2.trans h) (by norm_num)
  -- a hyperplane and a vector `w` outside it
  have := G1Affine.Lines.nontrivial_of_rank (le_trans (by norm_num) hW : 2 ≤ Module.rank K W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨l, hlv⟩ : ∃ l : W →ₗ[K] K, l v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 h)
  obtain ⟨w, hlw⟩ : ∃ w, l w = 1 :=
    ⟨(l v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hlw
  obtain ⟨w', hw', hww⟩ : ∃ w' hw', f (mk K w hw) = mk K' w' hw' := ⟨_, _, (mk_rep _).symm⟩
  obtain ⟨l', hlw', hU⟩ := step2 hf hl l (by rw [hlw]; exact one_ne_zero) hww
  have h0 : f (pt hlw 0) = pt hlw' 0 := by
    simpa only [pt, Submodule.coe_zero, add_zero] using hww
  obtain ⟨σ, g₀, hb, hadd, hsmul, hpt⟩ := step3 hW hK hf hl hlw hlw' hU h0
  obtain ⟨gb, ga, gs⟩ := step4_map hlw hlw' σ hb hadd hsmul
  refine ⟨σ, bigMap hlw w' σ g₀, gb, ga, gs, fun x hx => ?_⟩
  have hg0 : bigMap hlw w' σ g₀ 0 = 0 := by
    have := gs 0 0
    rwa [zero_smul, map_zero, zero_smul] at this
  have hx' : bigMap hlw w' σ g₀ x ≠ 0 := fun e => hx (gb.1 (e.trans hg0.symm))
  refine ⟨hx', ?_⟩
  obtain ⟨t, u, rfl⟩ : ∃ (t : K) (u : LinearMap.ker l), x = t • w + (u : W) :=
    ⟨_, _, eq_part hlw x⟩
  simp only [bigMap_comb] at hx' ⊢
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, map_zero, zero_add] at hx hx' ⊢
    refine step5 hf hl hlw hlw' hU ?_ hpt u hx hx'
    have := hsmul 0 0
    rwa [zero_smul, map_zero, zero_smul] at this
  · exact step4_point hlw hlw' σ hsmul hpt ht u hx hx'

end TwoSpaces

/-- Step 6. Part (b): a linear bijection `A` with `f = ℙ(A)`. -/
theorem part_b {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (hW : 3 ≤ Module.rank K W) (hK : ∀ τ : K ≃+* K, τ = RingEquiv.refl K)
    {f : ℙ K W → ℙ K W'} (hf : Function.Bijective f) (hl : KeepsLines f) :
    ∃ A : W ≃ₗ[K] W', f = Projectivization.map A.toLinearMap A.injective := by
  obtain ⟨σ, g, hb, hadd, hsmul, hpt⟩ := part_a hW hf hl
  rw [hK σ] at hsmul
  let A : W →ₗ[K] W' := { toFun := g, map_add' := hadd, map_smul' := hsmul }
  refine ⟨LinearEquiv.ofBijective A hb, funext fun p => ?_⟩
  induction p with | h x hx =>
  obtain ⟨_, h⟩ := hpt x hx
  exact h

/-- `geo.infinity.lines`, the fundamental theorem of projective geometry, by the route of
`geo.infinity.lines.proof`. The spaces `W` over `K` and `W'` over `K'` have any dimensions, finite
or infinite, with `dim W ≥ 3`. -/
theorem certificate {K K' W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [Field K']
    [AddCommGroup W'] [Module K' W'] (hW : 3 ≤ Module.rank K W) :
    -- (a) a bijection that sends lines to lines comes from an isomorphism `σ` and a bijection `g`
    (∀ f : ℙ K W → ℙ K' W', Function.Bijective f → KeepsLines f →
      ∃ (σ : K ≃+* K') (g : W → W'), Function.Bijective g ∧ (∀ v w, g (v + w) = g v + g w) ∧
        (∀ (a : K) (v : W), g (a • v) = σ a • g v) ∧
        ∀ (w : W) (hw : w ≠ 0), ∃ hw' : g w ≠ 0, f (mk K w hw) = mk K' (g w) hw') ∧
    -- (b) if `K = K'` has no automorphism except the identity, then `f` is a projective map
    (∀ {W₁ : Type*} [AddCommGroup W₁] [Module K W₁], (∀ τ : K ≃+* K, τ = RingEquiv.refl K) →
      ∀ f : ℙ K W → ℙ K W₁, Function.Bijective f → KeepsLines f →
        ∃ A : W ≃ₗ[K] W₁, f = Projectivization.map A.toLinearMap A.injective) :=
  ⟨fun _ hf hl => part_a hW hf hl, fun hK _ hf hl => part_b hW hK hf hl⟩

end Arche.Lessons.First.G1Infinity.LinesTwo
