import Arche.Lessons.Buildings.RootSigns
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Set.Card

/-! grp.reflections.tits-cone.proof: steps 4 to 6 and the theorem. -/
namespace Arche.Lessons.Buildings.TitsCone
open Geometric RootSigns

variable {S W V : Type*} [Group W] {M : CoxeterMatrix S} [AddCommGroup V] [Module ℝ V]

/-- `W` acts on the dual space by `(wf)(v) = f(w⁻¹v)`. -/
def act (ρ : W →* (V ≃ₗ[ℝ] V)) (w : W) (f : Module.Dual ℝ V) : Module.Dual ℝ V :=
  f ∘ₗ (ρ w⁻¹ : V →ₗ[ℝ] V)

/-- `C`, where all `f(α_s)` are positive. -/
def chamber (α : Module.Basis S ℝ V) : Set (Module.Dual ℝ V) := {f | ∀ s, 0 < f (α s)}
/-- `D`, where all `f(α_s)` are `≥ 0`. -/
def closed (α : Module.Basis S ℝ V) : Set (Module.Dual ℝ V) := {f | ∀ s, 0 ≤ f (α s)}
/-- The Tits cone, the union of all `wD`. -/
def cone (ρ : W →* (V ≃ₗ[ℝ] V)) (α : Module.Basis S ℝ V) : Set (Module.Dual ℝ V) :=
  {f | ∃ w, ∃ d ∈ closed α, f = act ρ w d}

section action
variable (ρ : W →* (V ≃ₗ[ℝ] V))
lemma act_apply (w : W) (f : Module.Dual ℝ V) (v : V) : act ρ w f v = f (ρ w⁻¹ v) := rfl
lemma act_one (f : Module.Dual ℝ V) : act ρ 1 f = f := by
  ext v; rw [act_apply, inv_one, map_one]; rfl
lemma act_mul (w w' : W) (f : Module.Dual ℝ V) : act ρ (w * w') f = act ρ w (act ρ w' f) := by
  ext v; rw [act_apply, mul_inv_rev, map_mul]; rfl
end action

variable (α : Module.Basis S ℝ V) (cs : CoxeterSystem M W)

/-- The simple reflection `s` acts by `(sg)(v) = g(v) - 2β(v, α_s)g(α_s)`. -/
lemma act_simple (s : S) (g : Module.Dual ℝ V) (v : V) :
    act (σ α cs) (cs.simple s) g v = g v - 2 * β M α v (α s) * g (α s) := by
  rw [act_apply, cs.inv_simple, σ_simple, refl_apply, map_sub, map_smul, smul_eq_mul]

lemma eval (f : Module.Dual ℝ V) (v : V) : f v = (α.repr v).sum fun r c => c * f (α r) := by
  conv_lhs => rw [← α.linearCombination_repr v, Finsupp.linearCombination_apply]
  rw [map_finsuppSum]
  simp

variable {α} in
lemma nonneg_eval {f : Module.Dual ℝ V} (hf : f ∈ closed α) {v : V} (hv : Nonneg α v) : 0 ≤ f v := by
  rw [eval α]; exact Finsupp.sum_nonneg fun r _ => mul_nonneg (hv r) (hf r)
variable {α} in
lemma nonpos_eval {f : Module.Dual ℝ V} (hf : f ∈ closed α) {v : V} (hv : ∀ r, α.repr v r ≤ 0) :
    f v ≤ 0 := by
  rw [eval α]; exact Finsupp.sum_nonpos fun r _ => mul_nonpos_of_nonpos_of_nonneg (hv r) (hf r)
variable {α} in
lemma neg_eval {f : Module.Dual ℝ V} (hf : f ∈ chamber α) {v : V} (hv : ∀ r, α.repr v r ≤ 0)
    (h0 : v ≠ 0) : f v < 0 := by
  rw [eval α]
  have hne : (α.repr v).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => h0 (α.repr.map_eq_zero_iff.mp h)
  exact Finset.sum_neg (fun r hr => mul_neg_of_neg_of_pos
    (lt_of_le_of_ne (hv r) (Finsupp.mem_support_iff.mp hr)) (hf r)) hne

/-! ### Step 4 -/
/-- Step 4. The homomorphism `σ` is injective. -/
theorem injective : Function.Injective (σ α cs) := by
  rw [injective_iff_map_eq_one]
  intro w h
  by_contra hw
  obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hw
  have := (signs α cs w s).2 hs s
  rw [h] at this
  change α.repr (α s) s ≤ 0 at this
  rw [Module.Basis.repr_self, Finsupp.single_eq_same] at this
  linarith

lemma left_descent {w : W} (hw : w ≠ 1) : ∃ s, cs.length (cs.simple s * w) < cs.length w ∧
    ∀ r, α.repr (σ α cs w⁻¹ (α s)) r ≤ 0 := by
  obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hw
  have hs : cs.length (cs.simple s * w) < cs.length w := hs
  refine ⟨s, hs, (signs α cs w⁻¹ s).2 ?_⟩
  rw [← cs.length_inv, mul_inv_rev, cs.inv_simple, inv_inv, cs.length_inv w]
  exact hs

/-- Step 4. If `wC` meets `C`, then `w = 1`. -/
theorem disjoint {w : W} {f : Module.Dual ℝ V} (hf : f ∈ chamber α)
    (h : act (σ α cs) w f ∈ chamber α) : w = 1 := by
  by_contra hw
  obtain ⟨s, -, hs⟩ := left_descent α cs hw
  have h1 := neg_eval hf hs ((LinearEquiv.map_ne_zero_iff _).mpr (α.ne_zero s))
  have h2 := h s
  rw [act_apply] at h2
  linarith

/-! ### Step 5 -/
/-- Step 5. If `f` and `wf` are in `D`, then `wf = f`, and `w` is a product of elements `s` with
`f(α_s) = 0`. -/
theorem fundamental (n : ℕ) : ∀ w f, cs.length w = n → f ∈ closed α →
    act (σ α cs) w f ∈ closed α → act (σ α cs) w f = f ∧
      w ∈ Subgroup.closure (cs.simple '' {s | f (α s) = 0}) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro w f rfl hf hw
    by_cases h1 : w = 1
    · subst h1; exact ⟨act_one _ f, one_mem _⟩
    obtain ⟨s, hs, hneg⟩ := left_descent α cs h1
    have h0 : act (σ α cs) w f (α s) = 0 := le_antisymm (nonpos_eval hf hneg) (hw s)
    -- `s` fixes `wf`
    have hfix : act (σ α cs) (cs.simple s * w) f = act (σ α cs) w f := by
      rw [act_mul]; ext v; rw [act_simple, h0]; ring
    obtain ⟨h2, h3⟩ := ih _ hs _ f rfl hf (hfix ▸ hw)
    have h4 : act (σ α cs) w f = f := hfix ▸ h2
    refine ⟨h4, ?_⟩
    rw [h4] at h0
    have := mul_mem (Subgroup.subset_closure ⟨s, h0, rfl⟩ :
      cs.simple s ∈ Subgroup.closure (cs.simple '' {s | f (α s) = 0})) h3
    rwa [cs.simple_mul_simple_cancel_left] at this

theorem stabiliser {f : Module.Dual ℝ V} (hf : f ∈ closed α) (w : W) :
    act (σ α cs) w f = f ↔ w ∈ Subgroup.closure (cs.simple '' {s | f (α s) = 0}) := by
  refine ⟨fun h => (fundamental α cs _ w f rfl hf (h.symm ▸ hf)).2, fun h => ?_⟩
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have hs : f (α s) = 0 := hs
    ext v; rw [act_simple, hs]; ring
  | one => exact act_one _ f
  | mul x y _ _ hx hy => rw [act_mul, hy, hx]
  | inv x _ hx => nth_rw 1 [← hx]; rw [← act_mul, inv_mul_cancel, act_one]

theorem orbit {f : Module.Dual ℝ V} (hf : f ∈ cone (σ α cs) α) :
    ∃! d, d ∈ closed α ∧ ∃ w, d = act (σ α cs) w f := by
  obtain ⟨w, d, hd, rfl⟩ := hf
  refine ⟨d, ⟨hd, w⁻¹, by rw [← act_mul, inv_mul_cancel, act_one]⟩, ?_⟩
  rintro _ ⟨hd', w', rfl⟩
  rw [← act_mul] at hd' ⊢
  exact (fundamental α cs _ _ d rfl hd hd').1

/-! ### Step 6 -/
/-- The vectors `wα_s` with coefficients `≥ 0`. -/
def PosRoot (γ : V) : Prop := (∃ w s, γ = σ α cs w (α s)) ∧ Nonneg α γ

variable {α cs}
lemma root_sign {γ : V} (h : ∃ w s, γ = σ α cs w (α s)) : Nonneg α γ ∨ ∀ r, α.repr γ r ≤ 0 := by
  obtain ⟨w, s, rfl⟩ := h
  rcases lt_or_gt_of_ne (cs.length_mul_simple_ne w s) with h | h
  · exact Or.inr ((signs α cs w s).2 h)
  · exact Or.inl ((signs α cs w s).1 h)

/-- `s` permutes the positive roots that are different from `α_s`. -/
lemma permutes {γ : V} (h : PosRoot α cs γ) (s : S) (hs : γ ≠ α s) :
    PosRoot α cs (refl M α s γ) := by
  classical
  obtain ⟨⟨w, r, rfl⟩, hpos⟩ := h
  set γ := σ α cs w (α r) with hγ
  have hroot : ∃ w s', refl M α s γ = σ α cs w (α s') :=
    ⟨cs.simple s * w, r, by rw [σ_mul, σ_simple]⟩
  -- some other coefficient is positive
  obtain ⟨t, ht, hpt⟩ : ∃ t, t ≠ s ∧ 0 < α.repr γ t := by
    by_contra hc
    push Not at hc
    have e : γ = α.repr γ s • α s := by
      apply α.repr.injective
      ext t
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · exact le_antisymm (hc t h) (hpos t)
    have h1 : β M α γ γ = 1 := by rw [hγ, σ_β, β_basis, val_self]
    rw [e] at h1
    simp only [map_smul, LinearMap.smul_apply, β_basis, val_self, smul_eq_mul, mul_one] at h1
    have h2 : α.repr γ s = 1 := by nlinarith [hpos s]
    exact hs (by rw [e, h2, one_smul])
  refine ⟨hroot, (root_sign hroot).resolve_right fun hn => ?_⟩
  have := hn t
  rw [refl_apply, map_sub, map_smul, Module.Basis.repr_self, sub_apply,
    smul_apply, Finsupp.single_eq_of_ne ht, smul_zero, sub_zero] at this
  linarith

/-- Only finitely many positive roots have a negative image under `w⁻¹`. -/
lemma finite_inversions (w : W) :
    {γ | PosRoot α cs γ ∧ ¬ Nonneg α (σ α cs w⁻¹ γ)}.Finite := by
  induction w using cs.simple_induction_left with
  | one =>
    refine Set.finite_empty.subset ?_
    rintro γ ⟨h1, h2⟩
    rw [inv_one, map_one] at h2
    exact h2 h1.2
  | mul_simple_left w s ih =>
    refine ((ih.preimage (refl M α s).injective.injOn).insert (α s)).subset ?_
    rintro γ ⟨h1, h2⟩
    by_cases h : γ = α s
    · exact Or.inl h
    · refine Or.inr ⟨permutes h1 s h, ?_⟩
      rwa [mul_inv_rev, cs.inv_simple, σ_mul, σ_simple] at h2

variable (α cs)
/-- The positive roots on which `f` is negative. -/
def neg (f : Module.Dual ℝ V) : Set V := {γ | PosRoot α cs γ ∧ f γ < 0}

/-- Step 6. The set `U` consists of the `f` that are negative on only finitely many positive
roots. -/
theorem cone_iff (f : Module.Dual ℝ V) : f ∈ cone (σ α cs) α ↔ (neg α cs f).Finite := by
  constructor
  · rintro ⟨w, d, hd, rfl⟩
    refine (finite_inversions (α := α) (cs := cs) w).subset ?_
    rintro γ ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    have := nonneg_eval hd h
    rw [act_apply] at h2
    linarith
  · intro hf
    induction hn : (neg α cs f).ncard using Nat.strong_induction_on generalizing f with
    | _ n ih =>
      subst hn
      by_cases hD : f ∈ closed α
      · exact ⟨1, f, hD, (act_one _ f).symm⟩
      obtain ⟨s, hs⟩ : ∃ s, f (α s) < 0 := by simpa [closed] using hD
      have hα : α s ∈ neg α cs f := ⟨⟨⟨1, s, by rw [map_one]; rfl⟩, fun r => by
        classical
        rw [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num⟩, hs⟩
      let g := act (σ α cs) (cs.simple s) f
      have hg (v : V) : g v = f (refl M α s v) := by
        rw [act_apply, cs.inv_simple, σ_simple]
      -- the reflection `s` removes `α_s` from the set and permutes the other roots
      have hsub : neg α cs g ⊆ refl M α s '' (neg α cs f \ {α s}) := by
        rintro γ ⟨h1, h2⟩
        rw [hg] at h2
        have hne : γ ≠ α s := by
          rintro rfl; rw [refl_self, map_neg] at h2; linarith
        have hinv : refl M α s (refl M α s γ) = γ := refl₀_sq α s γ
        refine ⟨refl M α s γ, ⟨⟨permutes h1 s hne, h2⟩, fun h => ?_⟩, hinv⟩
        have h : refl M α s γ = α s := h
        rw [h, refl_self] at hinv
        have := h1.2 s
        rw [← hinv, map_neg, Module.Basis.repr_self, neg_apply, Finsupp.single_eq_same] at this
        linarith
      have hfin := (hf.subset (Set.sdiff_subset (t := {α s}))).image (refl M α s)
      have hlt : (neg α cs g).ncard < (neg α cs f).ncard :=
        ((Set.ncard_le_ncard hsub hfin).trans (Set.ncard_image_le (hf.subset Set.sdiff_subset))).trans_lt
          (Set.ncard_sdiff_singleton_lt_of_mem hα hf)
      obtain ⟨w, d, hd, e⟩ := ih _ hlt g (hfin.subset hsub) rfl
      refine ⟨cs.simple s * w, d, hd, ?_⟩
      rw [act_mul, ← e, ← act_mul, cs.simple_mul_simple_self, act_one]

/-- Step 6. The set `U` is a convex cone. -/
theorem convex {f g : Module.Dual ℝ V} (hf : f ∈ cone (σ α cs) α) (hg : g ∈ cone (σ α cs) α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a • f + b • g ∈ cone (σ α cs) α := by
  rw [cone_iff] at hf hg ⊢
  refine (hf.union hg).subset ?_
  rintro γ ⟨h1, h2⟩
  by_contra h
  have hfγ : 0 ≤ f γ := by by_contra h'; exact h (Or.inl ⟨h1, not_le.mp h'⟩)
  have hgγ : 0 ≤ g γ := by by_contra h'; exact h (Or.inr ⟨h1, not_le.mp h'⟩)
  have : (a • f + b • g) γ = a * f γ + b * g γ := rfl
  rw [this] at h2
  have := mul_nonneg ha hfγ
  have := mul_nonneg hb hgγ
  linarith

/-! ### The final remarks -/
/-- If `W` is finite, there are only finitely many roots, so `U = V*`. -/
theorem finite_case [Finite W] : cone (σ α cs) α = Set.univ := by
  have : Finite S := Finite.of_injective _ (simple_injective cs)
  refine Set.eq_univ_of_forall fun f => (cone_iff α cs f).mpr ?_
  refine (Set.finite_range fun p : W × S => σ α cs p.1 (α p.2)).subset ?_
  rintro _ ⟨⟨⟨w, s, rfl⟩, -⟩, -⟩
  exact ⟨(w, s), rfl⟩

section dihedral
variable {s t : S} (hm : M s t = 0)
include hm

lemma orthogonal {r : S} (hr : r = s ∨ r = t) : β M α (α s + α t) (α r) = 0 := by
  have h1 : val M s t = -1 := ite_eq_left hm
  have h2 : val M t s = -1 := by rw [val_symm, h1]
  rcases hr with rfl | rfl <;> simp [h1, h2]

/-- The roots of the infinite dihedral group are `nδ + α_s` and `nδ + α_t` with `δ = α_s + α_t`. -/
lemma dihedral_roots (all : ∀ r, r = s ∨ r = t) (w : W) (r : S) : ∃ n : ℤ,
    σ α cs w (α r) = (n : ℝ) • (α s + α t) + α s ∨ σ α cs w (α r) = (n : ℝ) • (α s + α t) + α t := by
  have h1 : val M s t = -1 := ite_eq_left hm
  have h2 : val M t s = -1 := by rw [val_symm, h1]
  induction w using cs.simple_induction_left with
  | one =>
    refine ⟨0, ?_⟩
    rw [map_one]
    rcases all r with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  | mul_simple_left w i ih =>
    obtain ⟨n, h | h⟩ := ih <;> rw [σ_mul, h, σ_simple, refl_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, orthogonal α hm (all i)] <;>
      rcases all i with rfl | rfl
    · refine ⟨n - 1, Or.inr ?_⟩
      rw [β_basis, val_self, smul_zero]; push_cast; module
    · refine ⟨n + 1, Or.inr ?_⟩
      rw [β_basis, h1, smul_zero]; push_cast; module
    · refine ⟨n + 1, Or.inl ?_⟩
      rw [β_basis, h2, smul_zero]; push_cast; module
    · refine ⟨n - 1, Or.inl ?_⟩
      rw [β_basis, val_self, smul_zero]; push_cast; module

/-- For the infinite dihedral group `β` is not positive definite, and `U` is an open half-plane
together with `0`. -/
theorem dihedral (hst : s ≠ t) (all : ∀ r, r = s ∨ r = t) :
    (∃ v, v ≠ 0 ∧ β M α v v = 0) ∧
      cone (σ α cs) α = {f | 0 < f (α s + α t)} ∪ {0} := by
  constructor
  · refine ⟨α s + α t, fun h => ?_, ?_⟩
    · have := congrArg (fun v => α.repr v s) h
      simp [hst] at this
    · rw [map_add, orthogonal α hm (Or.inl rfl), orthogonal α hm (Or.inr rfl), add_zero]
  have hfix (w : W) : σ α cs w (α s + α t) = α s + α t := by
    induction w using cs.simple_induction_left with
    | one => rw [map_one]; rfl
    | mul_simple_left w i ih =>
      rw [σ_mul, ih, σ_simple, refl_apply, orthogonal α hm (all i)]; simp
  ext f
  constructor
  · rintro ⟨w, d, hd, rfl⟩
    have e : act (σ α cs) w d (α s + α t) = d (α s) + d (α t) := by
      rw [act_apply, hfix, map_add]
    rcases (add_nonneg (hd s) (hd t)).lt_or_eq with h | h
    · left; change 0 < act (σ α cs) w d (α s + α t); rwa [e]
    · right
      have hd0 : d = 0 := α.ext fun r => by
        have := hd s; have := hd t
        rcases all r with rfl | rfl <;> rw [LinearMap.zero_apply] <;> linarith
      rw [hd0]; rfl
  · rintro (h | h)
    · have h : 0 < f (α s + α t) := h
      -- a positive root on which `f` is negative has a bounded `n`
      obtain ⟨K, hK⟩ := exists_nat_gt ((|f (α s)| + |f (α t)|) / f (α s + α t))
      rw [div_lt_iff₀ h] at hK
      rw [cone_iff]
      refine (((Finset.Icc (0 : ℤ) K).finite_toSet.image
        fun n : ℤ => (n : ℝ) • (α s + α t) + α s).union
        ((Finset.Icc (0 : ℤ) K).finite_toSet.image
        fun n : ℤ => (n : ℝ) • (α s + α t) + α t)).subset ?_
      rintro γ ⟨⟨⟨w, r, rfl⟩, hpos⟩, hneg⟩
      have h1 := abs_nonneg (f (α s))
      have h2 := abs_nonneg (f (α t))
      have h3 := neg_abs_le (f (α s))
      have h4 := neg_abs_le (f (α t))
      have bound (n : ℤ) (c : ℝ) (hc : -(|f (α s)| + |f (α t)|) ≤ c)
          (hn : (n : ℝ) * f (α s + α t) + c < 0) : n ≤ K := by
        by_contra hnK
        have : (K : ℝ) ≤ n := by exact_mod_cast (not_le.mp hnK).le
        have := mul_le_mul_of_nonneg_right this h.le
        linarith
      obtain ⟨n, e | e⟩ := dihedral_roots α cs hm all w r <;> rw [e] at hpos hneg ⊢ <;>
        rw [map_add, map_smul, smul_eq_mul] at hneg
      · refine Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨?_, bound n _ (by linarith) hneg⟩), rfl⟩
        have := hpos t
        simp [hst.symm] at this
        exact this
      · refine Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨?_, bound n _ (by linarith) hneg⟩), rfl⟩
        have := hpos s
        simp [hst] at this
        exact this
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨1, 0, fun s => le_rfl, rfl⟩
end dihedral

/-- grp.reflections.tits-cone.proof. Let `(W, S)` be a Coxeter system and let `V` be a real vector
space with a basis `α_s`.
(a) There is exactly one homomorphism `ρ : W → GL(V)` with `ρ(s)(v) = v - 2β(v, α_s)α_s`. It is
injective, so `W` is isomorphic to a group of real matrices with `|S|` rows.
(b) The coefficients of `wα_s` are all `≥ 0` if `ℓ(ws) > ℓ(w)`, and all `≤ 0` if `ℓ(ws) < ℓ(w)`.
(c) If `wC` meets `C`, then `w = 1`. Each orbit in the Tits cone `U` contains exactly one point of
`D`, the stabiliser of `f ∈ D` is generated by the `s` with `f(α_s) = 0`, and `U` is a convex cone.
Remarks: if `W` is finite, `U` is the whole dual space. For the infinite dihedral group `β` is not
positive definite, and `U` is an open half-plane together with `0`. -/
theorem titsCone : ∃ ρ : W →* (V ≃ₗ[ℝ] V),
    ((∀ s v, ρ (cs.simple s) v = v - (2 * β M α v (α s)) • α s) ∧
      (∀ ρ' : W →* (V ≃ₗ[ℝ] V),
        (∀ s v, ρ' (cs.simple s) v = v - (2 * β M α v (α s)) • α s) → ρ' = ρ) ∧
      Function.Injective ρ ∧
      ∀ [Fintype S] [DecidableEq S], ∃ τ : W →* Matrix.GeneralLinearGroup S ℝ,
        Function.Injective τ) ∧
    (∀ w s, (cs.length w < cs.length (w * cs.simple s) → ∀ r, 0 ≤ α.repr (ρ w (α s)) r) ∧
      (cs.length (w * cs.simple s) < cs.length w → ∀ r, α.repr (ρ w (α s)) r ≤ 0)) ∧
    ((∀ w, (∃ f ∈ chamber α, act ρ w f ∈ chamber α) → w = 1) ∧
      (∀ f ∈ cone ρ α, ∃! d, d ∈ closed α ∧ ∃ w, d = act ρ w f) ∧
      (∀ f ∈ closed α, ∀ w,
        act ρ w f = f ↔ w ∈ Subgroup.closure (cs.simple '' {s | f (α s) = 0})) ∧
      ∀ f ∈ cone ρ α, ∀ g ∈ cone ρ α, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • f + b • g ∈ cone ρ α) ∧
    (Finite W → cone ρ α = Set.univ) ∧
    ∀ s t : S, M s t = 0 → s ≠ t → (∀ r, r = s ∨ r = t) →
      (∃ v, v ≠ 0 ∧ β M α v v = 0) ∧ cone ρ α = {f | 0 < f (α s + α t)} ∪ {0} := by
  refine ⟨σ α cs, ⟨fun s v => by rw [σ_simple, refl_apply], fun ρ' h => unique α cs ρ' fun s =>
    LinearEquiv.ext fun v => by rw [h, refl_apply], injective α cs, ?_⟩, signs α cs,
    ⟨fun w ⟨f, h1, h2⟩ => disjoint α cs h1 h2, fun f hf => orbit α cs hf,
      fun f hf => stabiliser α cs hf, fun f hf g hg a b ha hb => convex α cs hf hg ha hb⟩,
    fun _ => finite_case α cs, fun s t hm hst all => dihedral α cs hm hst all⟩
  intro _ _
  let e : (V ≃ₗ[ℝ] V) ≃* Matrix.GeneralLinearGroup S ℝ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv α).toMulEquiv)
  exact ⟨e.toMonoidHom.comp (σ α cs), e.injective.comp (injective α cs)⟩

end Arche.Lessons.Buildings.TitsCone
