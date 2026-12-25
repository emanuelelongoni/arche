import Arche.Developments.WhereDidItGo.Claim2

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim3

open Arche.Lessons.First.G1Affine.Lines
open Arche.Developments.WhereDidItGo.Claim2

/-!
Certificate for the claim `m3` of `dev.geo.affine.lines.where-did-it-go`, stated in the section
"One rule for all directions".

The theorem `geo.affine.lines` assumes a field with more than two elements. In a plane this is not
needed, because there two lines without a common point are parallel (`Claim2.keeps_parallels`). The
proof follows the page: parallelograms give the sums, and Thales gives one rule `σ` for all
directions. The map `g(v) = f(A + v) - f(A)` is `shiftMap f A` of the lessons.
-/

/-- The exercise "Sums in one direction": a map that respects the sums of independent vectors
respects all sums, if outside every `K v` there is a vector. -/
theorem additive_of_independent {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] (hout : ∀ v : V, ∃ u : V, ∀ a : K, a • v ≠ u) {g : V → W} (h0 : g 0 = 0)
    (hg : ∀ v w, LinearIndependent K ![v, w] → g (v + w) = g v + g w) (v w : V) :
    g (v + w) = g v + g w := by
  by_cases hv : v = 0
  · rw [hv, zero_add, h0, zero_add]
  by_cases hw : w = 0
  · rw [hw, add_zero, h0, add_zero]
  by_cases hi : LinearIndependent K ![v, w]
  · exact hg v w hi
  rw [LinearIndependent.pair_iff' hv] at hi
  push Not at hi
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨u, hu⟩ := hout v
  have h1 : LinearIndependent K ![v, c • v + u] := (LinearIndependent.pair_iff' hv).2 fun a ha =>
    hu (a - c) (by rw [sub_smul, ha, add_sub_cancel_left])
  have h2 : LinearIndependent K ![c • v, u] := (LinearIndependent.pair_iff' hw).2 fun a ha =>
    hu (a * c) (by rw [mul_smul, ha])
  have h3 : g (v + c • v + u) = g (v + c • v) + g u := by
    by_cases h4 : v + c • v = 0
    · rw [h4, zero_add, h0, zero_add]
    · refine hg _ _ ((LinearIndependent.pair_iff' h4).2 fun a ha => ?_)
      exact hu (a * (1 + c)) (by rw [mul_smul, add_smul, one_smul, ha])
  apply add_right_cancel (b := g u)
  rw [← h3, add_assoc, hg _ _ h1, hg _ _ h2, add_assoc]

section TwoPlanes
variable {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] {f : X → Y}

/-- The line through `A + w` with the direction `v` goes to a parallel to `f(A) + K' g(v)`, so
`g(v + w) - g(w)` is a multiple of `g(v)`. -/
theorem multiple (hV' : Module.finrank K' V' = 2) (hf : Function.Injective f)
    (hl : KeepsLines K K' f) (A : X) {v : V} (hv : v ≠ 0) (w : V) :
    ∃ t : K', shiftMap f A (v + w) - shiftMap f A w = t • (shiftMap f A v : V') := by
  obtain ⟨P, Q, d, hd, h1, h2⟩ := keeps_parallels hV' hf hl
    (⟨A, w +ᵥ A, v, hv, rfl, rfl⟩ : Parallel K (line K A v) (line K (w +ᵥ A) v))
  have hA : f A ∈ line K' P d := h1 ▸ ⟨A, self_mem_line _ _, rfl⟩
  have hW : f (w +ᵥ A) ∈ line K' Q d := h2 ▸ ⟨_, self_mem_line _ _, rfl⟩
  have hV : f (v +ᵥ A) ∈ line K' (f A) d := line_rebase hA ▸ h1 ▸ ⟨_, vadd_mem_line _ _, rfl⟩
  have hVW : f (v +ᵥ w +ᵥ A) ∈ line K' (f (w +ᵥ A)) d :=
    line_rebase hW ▸ h2 ▸ ⟨_, vadd_mem_line _ _, rfl⟩
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb⟩ := hVW
  have ha' : (shiftMap f A v : V') = a • d := by rw [shiftMap, ha, vadd_vsub]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact shiftMap_ne_zero hf A hv (by rw [ha', zero_smul])
  refine ⟨b / a, ?_⟩
  rw [ha', smul_smul, div_mul_cancel₀ _ ha0, shiftMap, shiftMap, vsub_sub_vsub_cancel_right,
    ← vadd_vadd, hb, vadd_vsub]

/-- The parallelogram: `g(v + w) = g(v) + g(w)` for different directions. -/
theorem parallelogram [Nontrivial V] [Nontrivial V'] (hV' : Module.finrank K' V' = 2)
    (hf : Function.Injective f) (hl : KeepsLines K K' f) (A : X) {v w : V}
    (h : LinearIndependent K ![v, w]) :
    (shiftMap f A (v + w) : V') = shiftMap f A v + shiftMap f A w := by
  have hv : v ≠ 0 := h.ne_zero 0
  have hw : w ≠ 0 := h.ne_zero 1
  obtain ⟨a, ha⟩ := multiple hV' hf hl A hv w
  obtain ⟨b, hb⟩ := multiple hV' hf hl A hw v
  rw [add_comm w v] at hb
  have h1 : (a - 1) • (shiftMap f A v : V') + (1 - b) • shiftMap f A w = 0 := by
    rw [sub_smul, sub_smul, ← ha, ← hb]
    module
  have h2 := (LinearIndependent.pair_iff.1 (shiftMap_indep hf hl A h) _ _ h1).1
  rw [sub_eq_zero.1 h2, one_smul] at ha
  exact eq_add_of_sub_eq ha

/-- The whole rule for two planes, over all fields. -/
theorem planes (hV : Module.finrank K V = 2) (hV' : Module.finrank K' V' = 2)
    (hf : Function.Injective f) (hl : KeepsLines K K' f) (A : X) :
    (∀ v w : V, (shiftMap f A (v + w) : V') = shiftMap f A v + shiftMap f A w) ∧
    ∃ σ : K ≃+* K', ∀ (x : K) (v : V), (shiftMap f A (x • v) : V') = σ x • shiftMap f A v := by
  have hn : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hn' : Nontrivial V' := Module.nontrivial_of_finrank_pos (R := K') (by omega)
  have hrank : 2 ≤ Module.rank K V := by
    have := Module.finite_of_finrank_pos (R := K) (M := V) (by omega)
    rw [← Module.finrank_eq_rank, hV]
    norm_num
  have hout := exists_outside hrank
  have hadd : ∀ v w : V, (shiftMap f A (v + w) : V') = shiftMap f A v + shiftMap f A w :=
    additive_of_independent hout (shiftMap_zero A) fun v w => parallelogram hV' hf hl A
  refine ⟨hadd, ?_⟩
  choose! s hbij hs using fun (v : V) (hv : v ≠ 0) => step4_line (V' := V') hf hl A hv
  -- Thales: the same number stands in front of `g(v)` and of `g(w)`
  have hind : ∀ v w : V, LinearIndependent K ![v, w] → s v = s w := by
    intro v w h
    have hv : v ≠ 0 := h.ne_zero 0
    have hw : w ≠ 0 := h.ne_zero 1
    have hg := shiftMap_indep (V' := V') hf hl A h
    funext x
    by_cases hx : x = 0
    · have h0 : ∀ u : V, u ≠ 0 → s u x = 0 := fun u hu => by
        have h1 := hs u hu x
        rw [hx, zero_smul, shiftMap_zero] at h1
        rw [hx]
        exact (smul_eq_zero.1 h1.symm).resolve_right (shiftMap_ne_zero hf A hu)
      rw [h0 v hv, h0 w hw]
    have hne : v +ᵥ A ≠ w +ᵥ A := fun e =>
      (LinearIndependent.pair_iff' hv).1 h 1 (by rw [one_smul]; exact vadd_right_cancel _ e)
    have hp := keeps_parallels hV' hf hl (thales h A hx)
    rw [image_through hf hl hne, ← shiftMap_vadd (f := f) A v,
      ← shiftMap_vadd (f := f) A w] at hp
    refine thales_converse hg (f A) hp ?_ ?_
    · rw [← hs v hv, shiftMap_vadd]
      exact ⟨_, self_mem_line _ _, rfl⟩
    · rw [← hs w hw, shiftMap_vadd]
      exact ⟨_, mem_through_right _ _, rfl⟩
  have hall : ∀ v w : V, v ≠ 0 → w ≠ 0 → s v = s w := by
    intro v w hv hw
    by_cases hi : LinearIndependent K ![v, w]
    · exact hind v w hi
    rw [LinearIndependent.pair_iff' hv] at hi
    push Not at hi
    obtain ⟨c, rfl⟩ := hi
    obtain ⟨u, hu⟩ := hout v
    rw [hind v u ((LinearIndependent.pair_iff' hv).2 hu),
      hind (c • v) u ((LinearIndependent.pair_iff' hw).2 fun a ha =>
        hu (a * c) (by rw [mul_smul, ha]))]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hg := shiftMap_ne_zero (V' := V') hf A hv
  have hσ : ∀ (a : K) (w : V), (shiftMap f A (a • w) : V') = s v a • shiftMap f A w := by
    intro a w
    by_cases hw : w = 0
    · rw [hw, smul_zero, shiftMap_zero, smul_zero]
    · rw [hs w hw, hall w v hw hv]
  refine ⟨{ Equiv.ofBijective (s v) (hbij v hv) with
      map_mul' := fun a b => ?_, map_add' := fun a b => ?_ }, hσ⟩
  · apply smul_left_injective K' hg
    change s v (a * b) • (shiftMap f A v : V') = (s v a * s v b) • shiftMap f A v
    rw [← hσ, mul_smul, hσ, hσ, smul_smul]
  · apply smul_left_injective K' hg
    change s v (a + b) • (shiftMap f A v : V') = (s v a + s v b) • shiftMap f A v
    rw [← hσ, add_smul, hadd, hσ, hσ, add_smul]

end TwoPlanes

theorem finrank_plane (K : Type*) [Field K] : Module.finrank K (K × K) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- The claim `m3`. The field `K` is arbitrary; the field with two elements is included. -/
theorem certificate (K : Type*) [Field K] (f : K × K → K × K) (hf : Function.Bijective f)
    (hl : KeepsLines K K f) (A : K × K) (g : K × K → K × K) (hg : ∀ v, g v = f (A + v) - f A) :
    -- sums are kept
    (∀ v w, g (v + w) = g v + g w) ∧
    -- there is a map `σ` with `g(x v) = σ(x) g(v)` for all `x` and `v`
    ∃ σ : K → K, (∀ (x : K) (v : K × K), g (x • v) = σ x • g v) ∧
      -- it is the only one
      (∀ τ : K → K, (∀ (x : K) (v : K × K), g (x • v) = τ x • g v) → τ = σ) ∧
      -- it is a bijection and respects sums and products
      Function.Bijective σ ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      σ 1 = 1 := by
  have hgs : g = shiftMap f A := funext fun v => by
    rw [hg, shiftMap, vsub_eq_sub, vadd_eq_add, add_comm]
  obtain ⟨hadd, σ, hσ⟩ := planes (finrank_plane K) (finrank_plane K) hf.1 hl A
  rw [← hgs] at hadd hσ
  refine ⟨hadd, σ, hσ, fun τ hτ => funext fun x => ?_, σ.bijective, map_add σ, map_mul σ,
    map_one σ⟩
  have h1 : g (1, 0) ≠ 0 := by
    rw [hgs]
    exact shiftMap_ne_zero hf.1 A (by simp)
  exact smul_left_injective K h1 ((hτ x (1, 0)).symm.trans (hσ x (1, 0)))

end Arche.Developments.WhereDidItGo.Claim3
