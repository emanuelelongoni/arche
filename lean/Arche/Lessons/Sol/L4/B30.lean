import Mathlib
import Arche.Lessons.Sol.L4.B29

/-!
Certificates for worked solutions: the isometries of the plane (exercises 7 to 14).
-/

namespace Arche.Lessons.Sol.L4.B30

open Arche.Lessons.CertFour.LinEuclidean.Shared
open Arche.Lessons.CertFour.LinEuclidean.FollowBasis
open Arche.Lessons.CertFour.LinEuclidean.Decomposition
open Arche.Lessons.CertFour.LinEuclidean
open Arche.Lessons.CertFour.LinEuclidean.RulesMatrices
open Arche.Lessons.Sol.L4.B29
open Matrix Real

/-- x.grp.linear.plane-isometries.07.solution -/
theorem iso07 :
    (∀ f ∈ E2,
      -- C, E, A, G
      t (-f 0) ∘ f ∈ E2 ∧ (t (-f 0) ∘ f) 0 = 0 ∧ t (-f 0) ∘ f ∈ O2 ∧
      t (f 0) ∘ (t (-f 0) ∘ f) = f ∧
      -- B, F
      (∀ b r, r ∈ O2 → f = t b ∘ r → f 0 = b ∧ t (-f 0) ∘ f = r) ∧
      -- exactly one pair
      (∃! p : Plane × (Plane → Plane), p.2 ∈ O2 ∧ f = t p.1 ∘ p.2)) ∧
    -- E: translations preserve distance
    (∀ a, t a ∈ E2) ∧
    -- D is false
    (∃ f ∈ E2, f 0 ≠ 0 ∧ ¬ IsLinearMap ℝ f) ∧
    (∀ f ∈ E2, (f 0 = 0 ↔ f ∈ O2)) := by
  refine ⟨fun f hf => ?_, t_mem_E2, ?_, fun f hf => ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩⟩
  · have hb := back hf
    have uniq : ∀ b r, r ∈ O2 → f = t b ∘ r → f 0 = b ∧ t (-f 0) ∘ f = r := by
      intro b r hr h
      have h' : t (f 0) ∘ (t (-f 0) ∘ f) = t b ∘ r := (forth f).trans h
      exact unique hb.2 hr.2 h'
    refine ⟨hb.1, hb.2, hb, forth f, uniq,
      ⟨(f 0, t (-f 0) ∘ f), ⟨hb, (forth f).symm⟩, fun p hp => ?_⟩⟩
    obtain ⟨h1, h2⟩ := uniq p.1 p.2 hp.1 hp.2
    exact Prod.ext h1.symm h2.symm
  · have e1 : (e₁ : Plane) ≠ 0 := fun h => by
      have := congrArg (fun v : Plane => v 0) h
      norm_num [e₁] at this
    have v : t e₁ 0 = e₁ := by simp [t]
    refine ⟨t e₁, t_mem_E2 _, by rw [v]; exact e1, fun h => e1 ?_⟩
    rw [← v]
    exact (h.mk' _).map_zero

/-! ### Elements of `O₂` -/

lemma rot_iff (θ θ' : ℝ) : rot θ = rot θ' ↔ ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  rw [← rot_eq_iff]
  refine ⟨fun h => act_injective (congrArg (fun g : orth => ⇑g.1) h), fun h => orth_ext ?_⟩
  rw [coe_rot, coe_rot, h]

lemma ref_iff (φ φ' : ℝ) : ref φ = ref φ' ↔ ∃ k : ℤ, φ - φ' = k * π := by
  rw [← ref_eq_iff]
  refine ⟨fun h => act_injective (congrArg (fun g : orth => ⇑g.1) h), fun h => orth_ext ?_⟩
  rw [coe_ref, coe_ref, h]

lemma rot_mul_ref (θ φ : ℝ) : rot θ * ref φ = ref (φ + θ / 2) := orth_ext (rot_ref θ φ)
lemma ref_mul_rot (φ θ : ℝ) : ref φ * rot θ = ref (φ - θ / 2) := orth_ext (ref_rot φ θ)
lemma ref_inv' (p : ℝ) : (ref p)⁻¹ = ref p := inv_eq_of_mul_eq_one_right (ref_sq p)

lemma conj_rr (α θ : ℝ) : rot α * rot θ * (rot α)⁻¹ = rot θ := by
  rw [rot_neg, rot_mul, rot_mul]; congr 1; ring
lemma conj_fr (p θ : ℝ) : ref p * rot θ * (ref p)⁻¹ = rot (-θ) := by
  rw [ref_inv', ref_rot_ref]
lemma conj_rf (α φ : ℝ) : rot α * ref φ * (rot α)⁻¹ = ref (φ + α) := by
  rw [rot_neg, rot_mul_ref, ref_mul_rot]; congr 1; ring
lemma conj_ff (p φ : ℝ) : ref p * ref φ * (ref p)⁻¹ = ref (2 * p - φ) := by
  rw [ref_inv', ref_mul, rot_mul_ref]; congr 1; ring

/-! ### The square -/

/-- The four corners of the square. -/
def Q : Set Plane := {!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]}

/-- The elements of `O₂` carrying the square onto itself. -/
def D : Subgroup orth where
  carrier := {g | g.1 '' Q = Q}
  one_mem' := by
    change (fun x : Plane => x) '' Q = Q
    exact Set.image_id' Q
  mul_mem' {f g} (hf : f.1 '' Q = Q) (hg : g.1 '' Q = Q) := by
    change (fun x => f.1 (g.1 x)) '' Q = Q
    rw [← Set.image_image, hg, hf]
  inv_mem' {f} (hf : f.1 '' Q = Q) := by
    change f.1.symm '' Q = Q
    conv_lhs => rw [← hf]
    exact f.1.symm_image_image Q

lemma rot_q : rot (π / 2) ∈ D := by
  have v (a b : ℝ) : (rot (π / 2)).1 !₂[a, b] = !₂[-b, a] := by
    change act (Rot (π / 2)) _ = _
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]
  change (rot (π / 2)).1 '' Q = Q
  rw [Q]
  simp only [Set.image_insert_eq, Set.image_singleton, v, neg_neg]
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma ref_q : ref 0 ∈ D := by
  have v (a b : ℝ) : (ref 0).1 !₂[a, b] = !₂[a, -b] := by
    change act (Ref 0) _ = _
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref]
  change (ref 0).1 '' Q = Q
  rw [Q]
  simp only [Set.image_insert_eq, Set.image_singleton, v, neg_neg]
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma rot_quarter_mem (k : ℤ) : rot (k * π / 2) ∈ D := by
  let h : Multiplicative ℝ →* orth :=
    MonoidHom.mk' (fun a => rot a.toAdd) fun a b => (rot_mul _ _).symm
  have e : rot (π / 2) ^ k = rot (k * π / 2) := by
    have := map_zpow h (Multiplicative.ofAdd (π / 2)) k
    change rot (k • (π / 2)) = rot (π / 2) ^ k at this
    rw [← this, zsmul_eq_mul, mul_div_assoc]
  exact e ▸ D.zpow_mem rot_q k

lemma ref_eighth_mem (k : ℤ) : ref (k * π / 4) ∈ D := by
  have := D.mul_mem (rot_quarter_mem k) ref_q
  rw [rot_mul_ref] at this
  convert this using 2; ring

lemma corner {g : orth} (hg : g ∈ D) :
    g.1 !₂[1, 1] = !₂[1, 1] ∨ g.1 !₂[1, 1] = !₂[-1, 1] ∨ g.1 !₂[1, 1] = !₂[-1, -1] ∨
      g.1 !₂[1, 1] = !₂[1, -1] := by
  have : g.1 !₂[1, 1] ∈ g.1 '' Q := ⟨_, Set.mem_insert _ _, rfl⟩
  rw [show g.1 '' Q = Q from hg] at this
  simpa [Q] using this

lemma rot_mem_iff (θ : ℝ) : rot θ ∈ D ↔ ∃ k : ℤ, θ = k * π / 2 := by
  constructor
  · intro h
    have get : ∀ a b : ℝ, (rot θ).1 !₂[1, 1] = !₂[a, b] →
        cos θ = (a + b) / 2 ∧ sin θ = (b - a) / 2 := by
      intro a b e
      have e0 := congrArg (fun v : Plane => v 0) e
      have e1 := congrArg (fun v : Plane => v 1) e
      change act (Rot θ) !₂[1, 1] 0 = a at e0
      change act (Rot θ) !₂[1, 1] 1 = b at e1
      simp [act_zero_coord, act_one_coord, Rot] at e0 e1
      constructor <;> linarith
    have fin : ∀ n : ℤ, cos θ = cos (n * π / 2) → sin θ = sin (n * π / 2) →
        ∃ k : ℤ, θ = k * π / 2 := by
      intro n c s
      obtain ⟨m, hm⟩ := (cos_sin_iff _ _).1 ⟨c, s⟩
      exact ⟨n + 4 * m, by push_cast; linear_combination hm⟩
    have c3 : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    have s3 : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    have m2 : (2 : ℝ) * π / 2 = π := by ring
    rcases corner h with e | e | e | e <;> obtain ⟨c, s⟩ := get _ _ e
    · exact fin 0 (by rw [c]; norm_num) (by rw [s]; norm_num)
    · exact fin 1 (by rw [c]; norm_num) (by rw [s]; norm_num)
    · exact fin 2 (by rw [c]; push_cast; rw [m2, cos_pi]; norm_num)
        (by rw [s]; push_cast; rw [m2, sin_pi]; norm_num)
    · exact fin 3 (by rw [c]; push_cast; rw [c3]; norm_num) (by rw [s]; push_cast; rw [s3]; norm_num)
  · rintro ⟨k, rfl⟩; exact rot_quarter_mem k

lemma ref_mem_iff (φ : ℝ) : ref φ ∈ D ↔ ∃ k : ℤ, φ = k * π / 4 := by
  constructor
  · intro h
    have get : ∀ a b : ℝ, (ref φ).1 !₂[1, 1] = !₂[a, b] →
        cos (2 * φ) = (a - b) / 2 ∧ sin (2 * φ) = (a + b) / 2 := by
      intro a b e
      have e0 := congrArg (fun v : Plane => v 0) e
      have e1 := congrArg (fun v : Plane => v 1) e
      change act (Ref φ) !₂[1, 1] 0 = a at e0
      change act (Ref φ) !₂[1, 1] 1 = b at e1
      simp [act_zero_coord, act_one_coord, Ref] at e0 e1
      constructor <;> linarith
    have fin : ∀ n : ℤ, cos (2 * φ) = cos (n * π / 2) → sin (2 * φ) = sin (n * π / 2) →
        ∃ k : ℤ, φ = k * π / 4 := by
      intro n c s
      obtain ⟨m, hm⟩ := (cos_sin_iff _ _).1 ⟨c, s⟩
      exact ⟨n + 4 * m, by push_cast; linear_combination hm / 2⟩
    have c3 : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    have s3 : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    have m2 : (2 : ℝ) * π / 2 = π := by ring
    rcases corner h with e | e | e | e <;> obtain ⟨c, s⟩ := get _ _ e
    · exact fin 1 (by rw [c]; norm_num) (by rw [s]; norm_num)
    · exact fin 2 (by rw [c]; push_cast; rw [m2, cos_pi]; norm_num)
        (by rw [s]; push_cast; rw [m2, sin_pi]; norm_num)
    · exact fin 3 (by rw [c]; push_cast; rw [c3]; norm_num) (by rw [s]; push_cast; rw [s3]; norm_num)
    · exact fin 0 (by rw [c]; norm_num) (by rw [s]; norm_num)
  · rintro ⟨k, rfl⟩; exact ref_eighth_mem k

lemma dclass (φ₀ : ℝ) (h0 : ∃ e : ℤ, φ₀ = e * π / 4) :
    {h : orth | ∃ c ∈ D, c * ref φ₀ * c⁻¹ = h} = {ref φ₀, ref (φ₀ + π / 2)} := by
  have two : ∀ m : ℤ, ∀ ψ, ψ = φ₀ + m * π / 2 → ref ψ = ref φ₀ ∨ ref ψ = ref (φ₀ + π / 2) := by
    intro m ψ e
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · left; rw [ref_iff]; exact ⟨j, by rw [e]; push_cast; ring⟩
    · right; rw [ref_iff]; exact ⟨j, by rw [e]; push_cast; ring⟩
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases orth_cases c with ⟨θ, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨k, rfl⟩ := (rot_mem_iff θ).1 hc
      rw [conj_rf]; exact two k _ rfl
    · obtain ⟨j, rfl⟩ := (ref_mem_iff p).1 hc
      rw [conj_ff]
      obtain ⟨e, he⟩ := h0
      exact two (j - e) _ (by push_cast; rw [he]; ring)
  · rintro (rfl | rfl)
    · exact ⟨1, D.one_mem, by simp⟩
    · refine ⟨rot (π / 2), rot_q, ?_⟩
      rw [conj_rf]

lemma class_rot (θ : ℝ) : {h : orth | IsConj (rot θ) h} = {rot θ, rot (-θ)} := by
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases orth_cases c with ⟨α, rfl⟩ | ⟨p, rfl⟩
    · exact .inl (conj_rr α θ)
    · exact .inr (conj_fr p θ)
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨ref 0, conj_fr 0 θ⟩

lemma class_ref (φ : ℝ) : {h : orth | IsConj (ref φ) h} = {h | ∃ ψ, h = ref ψ} := by
  ext h
  simp only [Set.mem_ofPred_eq, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases orth_cases c with ⟨α, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨_, conj_rf α φ⟩
    · exact ⟨_, conj_ff p φ⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨rot (ψ - φ), by rw [conj_rf]; congr 1; ring⟩

lemma ref_infinite : {h : orth | ∃ ψ, h = ref ψ}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ref (1 / (n + 2))) ?_
    fun n => ⟨_, rfl⟩
  intro m n h
  obtain ⟨k, hk⟩ := (ref_iff _ _).1 h
  have b (n : ℕ) : (0:ℝ) < 1 / (n + 2) ∧ (1:ℝ) / (n + 2) < 1 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have p3 := pi_gt_three
  have k0 : k = 0 := by
    have h1 : (k:ℝ) * π < 1 := by rw [← hk]; linarith [(b m).2, (b n).1]
    have h2 : -1 < (k:ℝ) * π := by rw [← hk]; linarith [(b m).1, (b n).2]
    have u : k < 1 := by
      by_contra c
      have : (1:ℝ) ≤ k := by exact_mod_cast (not_lt.1 c)
      nlinarith
    have l : -1 < k := by
      by_contra c
      have : (k:ℝ) ≤ -1 := by exact_mod_cast (not_lt.1 c)
      nlinarith
    omega
  rw [k0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [one_div, one_div, _root_.inv_inj] at hk
  exact_mod_cast add_right_cancel hk

/-- x.grp.linear.plane-isometries.08.solution -/
theorem iso08 :
    -- every element is a rotation or a reflection
    (∀ g : orth, (∃ θ, g = rot θ) ∨ ∃ φ, g = ref φ) ∧
    -- the two classes
    (∀ θ, {h : orth | IsConj (rot θ) h} = {rot θ, rot (-θ)}) ∧
    (∀ φ, {h : orth | IsConj (ref φ) h} = {h | ∃ ψ, h = ref ψ}) ∧
    {h : orth | ∃ ψ, h = ref ψ}.Infinite ∧
    -- the classes with one element
    (∀ θ, rot θ = rot (-θ) ↔ ∃ k : ℤ, θ = k * π) ∧
    (∀ g : orth, {h : orth | IsConj g h} = {g} ↔ g = rot 0 ∨ g = rot π) ∧
    -- conjugating the reflection in a line gives the reflection in the image line
    (∀ (g : orth) (φ : ℝ), ∃ ψ, g * ref φ * g⁻¹ = ref ψ ∧
      {x : Plane | (ref ψ).1 x = x} = g.1 '' {x | (ref φ).1 x = x}) ∧
    (∀ φ ψ : ℝ, ∃ α, (rot α).1 '' {x : Plane | (ref φ).1 x = x} = {x | (ref ψ).1 x = x}) ∧
    -- the symmetries of the square
    ((∀ θ, rot θ ∈ D ↔ ∃ k : ℤ, θ = k * π / 2) ∧ (∀ φ, ref φ ∈ D ↔ ∃ k : ℤ, φ = k * π / 4)) ∧
    ({h : orth | ∃ c ∈ D, c * ref 0 * c⁻¹ = h} = {ref 0, ref (π / 2)} ∧
      {h : orth | ∃ c ∈ D, c * ref (π / 4) * c⁻¹ = h} = {ref (π / 4), ref (3 * π / 4)} ∧
      ref 0 ≠ ref (π / 2) ∧ ref (π / 4) ≠ ref (3 * π / 4) ∧
      ref 0 ≠ ref (π / 4) ∧ ref 0 ≠ ref (3 * π / 4) ∧
      ref (π / 2) ≠ ref (π / 4) ∧ ref (π / 2) ≠ ref (3 * π / 4)) := by
  have rn (θ : ℝ) : rot θ = rot (-θ) ↔ ∃ k : ℤ, θ = k * π := by
    rw [rot_iff]
    exact exists_congr fun k => ⟨fun h => by linear_combination h / 2,
      fun h => by linear_combination 2 * h⟩
  have fixconj (g : orth) (a b : orth) (e : g * a * g⁻¹ = b) :
      {x : Plane | b.1 x = x} = g.1 '' {x | a.1 x = x} := by
    ext x
    have eb : b.1 x = g.1 (a.1 (g.1.symm x)) := by rw [← e]; rfl
    constructor
    · intro h
      refine ⟨g.1.symm x, ?_, g.1.apply_symm_apply x⟩
      apply g.1.injective
      rw [← eb, g.1.apply_symm_apply]; exact h
    · rintro ⟨y, hy, rfl⟩
      change b.1 (g.1 y) = g.1 y
      rw [← e]
      change g.1 (a.1 (g.1.symm (g.1 y))) = g.1 y
      rw [g.1.symm_apply_apply, hy]
  have ne (a b : ℝ) (h : ∀ k : ℤ, a - b ≠ k * π) : ref a ≠ ref b := fun e => by
    obtain ⟨k, hk⟩ := (ref_iff _ _).1 e
    exact h k hk
  have ne' (a b : ℝ) (n : ℤ) (e : a - b = n * π / 4) (h : ¬ (4 : ℤ) ∣ n) : ref a ≠ ref b := by
    refine ne a b fun k hk => h ⟨k, ?_⟩
    have : (n:ℝ) * π = (4 * k : ℝ) * π := by linear_combination 4 * hk - 4 * e
    exact_mod_cast mul_right_cancel₀ pi_ne_zero this
  refine ⟨orth_cases, class_rot, class_ref, ref_infinite, rn, fun g => ?_, fun g φ => ?_,
    fun φ ψ => ?_, ⟨rot_mem_iff, ref_mem_iff⟩, dclass 0 ⟨0, by simp⟩ |>.trans (by rw [zero_add]),
    (dclass (π / 4) ⟨1, by simp⟩).trans (by congr 3; ring),
    ne' _ _ (-2) (by push_cast; ring) (by decide),
    ne' _ _ (-2) (by push_cast; ring) (by decide),
    ne' _ _ (-1) (by push_cast; ring) (by decide),
    ne' _ _ (-3) (by push_cast; ring) (by decide),
    ne' _ _ 1 (by push_cast; ring) (by decide),
    ne' _ _ (-1) (by push_cast; ring) (by decide)⟩
  · have single : {h : orth | IsConj g h} = {g} ↔ ∀ h, IsConj g h → h = g :=
      ⟨fun e h hh => by
        have : h ∈ {h : orth | IsConj g h} := hh
        rwa [e] at this,
      fun e => Set.eq_singleton_iff_unique_mem.2 ⟨IsConj.refl g, e⟩⟩
    have cls (θ : ℝ) (h : rot θ = rot (-θ)) : {x : orth | IsConj (rot θ) x} = {rot θ} := by
      rw [class_rot, ← h, Set.pair_eq_singleton]
    constructor
    · intro h
      rcases orth_cases g with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
      · have : rot (-θ) = rot θ := single.1 h _ (isConj_iff.2 ⟨ref 0, conj_fr 0 θ⟩)
        obtain ⟨k, rfl⟩ := (rn θ).1 this.symm
        rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
        · left; rw [rot_iff]; exact ⟨j, by push_cast; ring⟩
        · right; rw [rot_iff]; exact ⟨j, by push_cast; ring⟩
      · rw [class_ref] at h
        exact absurd (h ▸ Set.finite_singleton (ref φ)) ref_infinite
    · rintro (rfl | rfl)
      · exact cls 0 ((rn 0).2 ⟨0, by simp⟩)
      · exact cls π ((rn π).2 ⟨1, by simp⟩)
  · obtain ⟨ψ, hψ⟩ : ∃ ψ, g * ref φ * g⁻¹ = ref ψ := by
      have : g * ref φ * g⁻¹ ∈ {h : orth | IsConj (ref φ) h} := isConj_iff.2 ⟨g, rfl⟩
      rwa [class_ref] at this
    exact ⟨ψ, hψ, fixconj g _ _ hψ⟩
  · exact ⟨ψ - φ, (fixconj _ (ref φ) (ref ψ) (by rw [conj_rf]; congr 1; ring)).symm⟩

/-! ### Centres -/

lemma orth_neg (g : orth) (x : Plane) : g.1 (-x) = -g.1 x := by
  rw [act_mat g]; exact ((act_linear _).mk' _).map_neg x

lemma rot_pi (x : Plane) : (rot π).1 x = -x := by
  change act (Rot π) x = -x
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]

/-- x.grp.linear.plane-isometries.09.solution -/
theorem iso09 :
    -- the centre of `O₂`
    (Subgroup.center orth : Set orth) = {rot 0, rot π} ∧
    (act (Rot 0) = id ∧ Rot 0 = 1 ∧ Rot π = -1) ∧
    (∀ θ, ref 0 * rot θ = rot θ * ref 0 → ∃ k : ℤ, θ = k * π) ∧
    (∀ φ, rot (π / 2) * ref φ ≠ ref φ * rot (π / 2)) ∧
    -- the centre of `E₂`
    Subgroup.center euclid = ⊥ := by
  have r0 : Rot 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]
  have only0 (θ : ℝ) (h : ref 0 * rot θ = rot θ * ref 0) : ∃ k : ℤ, θ = k * π := by
    have e : ref 0 * rot θ * ref 0 = rot θ := by rw [h, mul_assoc, ref_sq, mul_one]
    rw [ref_rot_ref, rot_iff] at e
    obtain ⟨k, hk⟩ := e
    exact ⟨-k, by push_cast; linear_combination -hk / 2⟩
  have notref (φ : ℝ) : rot (π / 2) * ref φ ≠ ref φ * rot (π / 2) := by
    rw [rot_mul_ref, ref_mul_rot, Ne, ref_iff]
    rintro ⟨k, hk⟩
    have : (2 * k : ℝ) * π = (1 : ℝ) * π := by linear_combination -2 * hk
    have : (2 * k : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero this
    omega
  have cpi : ∀ g : orth, g * rot π = rot π * g := by
    intro g
    refine orth_ext (funext fun x => ?_)
    change g.1 ((rot π).1 x) = (rot π).1 (g.1 x)
    rw [rot_pi, rot_pi, orth_neg]
  refine ⟨?_, ⟨by rw [r0, act_one], r0, ?_⟩, only0, notref, ?_⟩
  · ext z
    rw [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      rcases orth_cases z with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
      · obtain ⟨k, rfl⟩ := only0 θ (hz (ref 0))
        rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
        · left; rw [rot_iff]; exact ⟨j, by push_cast; ring⟩
        · right; rw [rot_iff]; exact ⟨j, by push_cast; ring⟩
      · exact absurd (hz (rot (π / 2))) (notref φ)
    · rintro (rfl | rfl) g
      · rw [rot_zero, mul_one, one_mul]
      · exact cpi g
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]
  · rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    obtain ⟨s, hs, h⟩ := product z.2
    set a := z.1 0 with ha
    have sfix : ∀ b, s b = b := by
      intro b
      have c := congrArg Subtype.val (hz ⟨tp b, t_mem_E2 b⟩)
      change tp b * z.1 = z.1 * tp b at c
      rw [h, mul_assoc (tp a) s, Conjugation.past hs b, ← mul_assoc (tp b), ← mul_assoc (tp a),
        tp_mul, tp_mul] at c
      have := tp_injective (mul_right_cancel c)
      rw [add_comm b a] at this
      exact (add_left_cancel this).symm
    have s1 : s = 1 := Equiv.ext sfix
    rw [s1, mul_one] at h
    have c := congrArg Subtype.val (hz ⟨(rot π).1, orth_le (rot π).2⟩)
    change (rot π).1 * z.1 = z.1 * (rot π).1 at c
    rw [h, Conjugation.past (rot π).2 a] at c
    have := tp_injective (mul_right_cancel c)
    rw [rot_pi, neg_eq_iff_add_eq_zero, ← two_smul ℝ a] at this
    have a0 : a = 0 := (smul_eq_zero.1 this).resolve_left two_ne_zero
    exact Subtype.ext (h.trans (by rw [a0, tp_zero]; rfl))

/-! ### A glide reflection -/

/-- The unit vector at angle `φ`. -/
noncomputable def u (φ : ℝ) : Plane := !₂[cos φ, sin φ]
/-- The unit vector perpendicular to it. -/
noncomputable def v (φ : ℝ) : Plane := !₂[-sin φ, cos φ]

/-- The reflection in the line through `c` at angle `φ`. -/
noncomputable def refl (c : Plane) (φ : ℝ) : Plane → Plane := t c ∘ act (Ref φ) ∘ t (-c)

noncomputable def line (c : Plane) (φ : ℝ) : Set Plane := Set.range fun r : ℝ => c + r • u φ

lemma ref_u (φ : ℝ) : act (Ref φ) (u φ) = u φ := by
  have c : cos (2 * φ) = cos φ ^ 2 - sin φ ^ 2 := by rw [cos_two_mul']
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, u, c, sin_two_mul]
  · linear_combination cos φ * sin_sq_add_cos_sq φ
  · linear_combination sin φ * sin_sq_add_cos_sq φ

lemma ref_v (φ : ℝ) : act (Ref φ) (v φ) = -v φ := by
  have c : cos (2 * φ) = cos φ ^ 2 - sin φ ^ 2 := by rw [cos_two_mul']
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, v, c, sin_two_mul]
  · linear_combination sin φ * sin_sq_add_cos_sq φ
  · linear_combination -cos φ * sin_sq_add_cos_sq φ

lemma refl_apply (c x : Plane) (φ : ℝ) :
    refl c φ x = act (Ref φ) x + (c - act (Ref φ) c) := by
  change act (Ref φ) (x + -c) + c = _
  have n : act (Ref φ) (-c) = -act (Ref φ) c := ((act_linear _).mk' _).map_neg c
  rw [(act_linear (Ref φ)).map_add, n]
  change _ + -act (Ref φ) c + c = _
  abel

lemma refl_eq (c : Plane) (φ : ℝ) : refl c φ = t (c - act (Ref φ) c) ∘ act (Ref φ) :=
  funext fun x => refl_apply c x φ

/-- `refl` is the reflection: it fixes the line pointwise and reverses the perpendicular direction. -/
lemma refl_line (c : Plane) (φ r : ℝ) :
    refl c φ (c + r • u φ) = c + r • u φ ∧ refl c φ (c + r • v φ) = c - r • v φ := by
  have l := act_linear (Ref φ)
  constructor
  · rw [refl_apply, l.map_add, l.map_smul, ref_u]; abel
  · rw [refl_apply, l.map_add, l.map_smul, ref_v, smul_neg]; abel

/-- x.grp.linear.plane-isometries.10.solution -/
theorem iso10 :
    let g : Plane → Plane := refl !₂[1, 0] (π / 2)
    let h : Plane → Plane := act (Rot (π / 2)) ∘ g
    g = t !₂[2, 0] ∘ act (Ref (π / 2)) ∧ (∀ x, g x = !₂[2 - x 0, x 1]) ∧
    h = t !₂[0, 2] ∘ act (Ref (3 * π / 4)) ∧
    (∀ a s, s ∈ O2 → h = t a ∘ s → a = !₂[0, 2] ∧ s = act (Ref (3 * π / 4))) ∧
    Ref (3 * π / 4) = !![0, -1; -1, 0] ∧
    (∀ x, h x = !₂[-x 1, 2 - x 0]) ∧
    (∀ x, h x ≠ x) ∧
    h ∘ h = t !₂[-2, 2] ∧
    -- the glide reflection: axis `x₁ + x₂ = 1`, slide `(-1, 1)`
    (u (3 * π / 4) = (√2)⁻¹ • !₂[-1, 1] ∧ v (3 * π / 4) = (√2)⁻¹ • !₂[-1, -1] ∧
      (!₂[0, 2] : Plane) = √2 • u (3 * π / 4) + (-√2) • v (3 * π / 4) ∧
      (-√2 / 2) • v (3 * π / 4) = !₂[1 / 2, 1 / 2] ∧ √2 • u (3 * π / 4) = !₂[-1, 1] ∧
      line !₂[1 / 2, 1 / 2] (3 * π / 4) = {x | x 0 + x 1 = 1} ∧
      h = t !₂[-1, 1] ∘ refl !₂[1 / 2, 1 / 2] (3 * π / 4)) ∧
    (∀ s : ℝ, h !₂[s, 1 - s] = !₂[s - 1, 2 - s] ∧ h (h !₂[s, 1 - s]) = !₂[s - 2, 3 - s]) := by
  intro g h
  have e2 : 2 * (π / 2) = π := by ring
  have c3 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have s3 : sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  have M : Ref (3 * π / 4) = !![0, -1; -1, 0] := by
    have e : 2 * (3 * π / 4) = π / 2 + π := by ring
    have c : cos (2 * (3 * π / 4)) = 0 := by rw [e, cos_add_pi, cos_pi_div_two, neg_zero]
    have s : sin (2 * (3 * π / 4)) = -1 := by rw [e, sin_add_pi, sin_pi_div_two]
    rw [Ref, c, s, neg_zero]
  have gx (x : Plane) : g x = !₂[2 - x 0, x 1] := by
    change refl _ _ x = _
    rw [refl_apply]
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e2] <;> ring
  have hx (x : Plane) : h x = !₂[-x 1, 2 - x 0] := by
    change act (Rot (π / 2)) (g x) = _
    rw [gx]
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]
  have dec : h = t !₂[0, 2] ∘ act (Ref (3 * π / 4)) := by
    funext x
    rw [hx]
    change _ = act _ x + _
    rw [M]
    apply plane_ext <;> simp [act_zero_coord, act_one_coord] <;> ring
  have sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  have hs : √2 / 2 = (√2)⁻¹ := by
    field_simp; linear_combination sq
  have uu : u (3 * π / 4) = (√2)⁻¹ • !₂[-1, 1] := by
    apply plane_ext <;> simp [u, c3, s3, hs]
  have vv : v (3 * π / 4) = (√2)⁻¹ • !₂[-1, -1] := by
    apply plane_ext <;> simp [v, c3, s3, hs]
  have su : √2 • u (3 * π / 4) = !₂[-1, 1] := by
    rw [uu, smul_smul, mul_inv_cancel₀ s0, one_smul]
  have sv : √2 • v (3 * π / 4) = !₂[-1, -1] := by
    rw [vv, smul_smul, mul_inv_cancel₀ s0, one_smul]
  refine ⟨?_, gx, dec, ?_, M, hx, ?_, ?_, ⟨uu, vv, ?_, ?_, su, ?_, ?_⟩, fun s => ?_⟩
  · funext x
    rw [gx]
    change _ = act _ x + _
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e2] <;> ring
  · intro a s hs' e
    have h0 : act (Ref (3 * π / 4)) 0 = 0 := (act_mem (ref_cols _)).2
    have := unique h0 hs'.2 (dec.symm.trans e)
    exact ⟨this.1.symm, this.2.symm⟩
  · intro x e
    rw [hx] at e
    have e0 := congrArg (fun w : Plane => w 0) e
    have e1 := congrArg (fun w : Plane => w 1) e
    simp at e0 e1
    linarith
  · funext x
    change h (h x) = x + _
    rw [hx, hx]
    apply plane_ext <;> simp <;> ring
  · rw [neg_smul, su, sv]
    apply plane_ext <;> norm_num
  · rw [show (-√2 / 2) • v (3 * π / 4) = (-(1/2 : ℝ)) • (√2 • v (3 * π / 4)) by
      rw [smul_smul]; congr 1; ring, sv]
    apply plane_ext <;> simp
  · ext x
    constructor
    · rintro ⟨r, rfl⟩
      change _ + _ = (1 : ℝ)
      simp [u, c3, s3]; ring
    · intro hx1
      change x 0 + x 1 = 1 at hx1
      refine ⟨(1 / 2 - x 0) * √2, ?_⟩
      change _ + ((1 / 2 - x 0) * √2) • u (3 * π / 4) = x
      rw [mul_smul, su]
      apply plane_ext
      · simp
      · simp; linarith
  · funext x
    rw [hx]
    change _ = refl _ _ x + _
    rw [refl_apply, M]
    apply plane_ext <;> simp [act_zero_coord, act_one_coord] <;> ring
  · have a : h !₂[s, 1 - s] = !₂[s - 1, 2 - s] := by
      rw [hx]; apply plane_ext <;> simp <;> ring
    refine ⟨a, ?_⟩
    rw [a, hx]
    apply plane_ext <;> simp <;> ring

/-! ### Two reflections -/

/-- x.grp.linear.plane-isometries.11.solution -/
theorem iso11 :
    -- `refl` is the reflection in the line through `c` at angle `φ`
    (∀ (c : Plane) (φ r : ℝ), refl c φ (c + r • u φ) = c + r • u φ ∧
      refl c φ (c + r • v φ) = c - r • v φ) ∧
    -- (a)
    (line 0 (π / 2) = {x : Plane | x 0 = 0} ∧ line !₂[1 / 2, 0] (π / 2) = {x : Plane | x 0 = 1 / 2} ∧
      refl 0 (π / 2) = act (Ref (π / 2)) ∧
      refl !₂[1 / 2, 0] (π / 2) = t !₂[1, 0] ∘ act (Ref (π / 2)) ∧
      refl !₂[1 / 2, 0] (π / 2) ∘ refl 0 (π / 2) = t !₂[1, 0] ∧
      refl 0 (π / 2) ∘ refl !₂[1 / 2, 0] (π / 2) = t !₂[-1, 0]) ∧
    -- (b): first the reflection in `m = (d, q)`, then the one in `ℓ = (c, p)`
    (∀ (c d w : Plane) (p q : ℝ), w ≠ 0 → refl c p ∘ refl d q = t w →
      (∃ k : ℤ, p - q = k * π) ∧ line c p ≠ line d q ∧
      ∃ β : ℝ, (∃ α : ℝ, c - d = α • u p + β • v p) ∧ w = (2 * β) • v p) := by
  have e2 : 2 * (π / 2) = π := by ring
  have r0 : refl 0 (π / 2) = act (Ref (π / 2)) := by
    funext x
    rw [refl_apply, show act (Ref (π / 2)) 0 = 0 from (act_mem (ref_cols _)).2, sub_zero, add_zero]
  have r1 : refl !₂[1 / 2, 0] (π / 2) = t !₂[1, 0] ∘ act (Ref (π / 2)) := by
    rw [refl_eq]; congr 2
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e2] <;> norm_num
  have sq : act (Ref (π / 2)) ∘ act (Ref (π / 2)) = id := by
    rw [← act_mul, RulesMatrices.r2, sub_self, mul_zero,
      show Rot 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], act_one]
  have ln (a : ℝ) : line !₂[a, 0] (π / 2) = {x : Plane | x 0 = a} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      change _ = a
      simp [u]
    · intro h
      change x 0 = a at h
      refine ⟨x 1, ?_⟩
      apply plane_ext <;> simp [u, h]
  have z : (!₂[0, 0] : Plane) = 0 := by apply plane_ext <;> simp
  refine ⟨refl_line, ⟨z ▸ ln 0, ln _, r0, r1, ?_, ?_⟩, fun c d w p q hw h => ?_⟩
  · rw [r0, r1, Function.comp_assoc, sq, Function.comp_id]
  · rw [r0, r1]
    funext x
    have inv : act (Ref (π / 2)) (act (Ref (π / 2)) x) = x := congrFun sq x
    change act (Ref (π / 2)) (act (Ref (π / 2)) x + !₂[1, 0]) = x + !₂[-1, 0]
    rw [(act_linear _).map_add, inv]
    congr 1
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e2]
  · -- linear parts
    have key : ∀ x, act (Ref p * Ref q) x +
        (act (Ref p) (d - act (Ref q) d) + (c - act (Ref p) c)) = x + w := by
      intro x
      have := congrFun h x
      change refl c p (refl d q x) = x + w at this
      rw [refl_apply, refl_apply, (act_linear _).map_add] at this
      rw [act_mul, ← this]
      change act (Ref p) (act (Ref q) x) + _ = _
      abel
    have z0 (A : Matrix (Fin 2) (Fin 2) ℝ) : act A 0 = 0 := ((act_linear A).mk' _).map_zero
    have k0 := key 0
    rw [z0, zero_add, zero_add] at k0
    have lin : act (Ref p * Ref q) = act 1 := by
      funext x
      have := key x
      rw [k0] at this
      rw [act_one]; exact add_right_cancel this
    have par : ∃ k : ℤ, p - q = k * π := by
      have := act_injective lin
      rw [RulesMatrices.r2, show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Rot 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], rot_eq_iff] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by linear_combination hk / 2⟩
    have same : Ref q = Ref p := by
      rw [ref_eq_iff]
      obtain ⟨k, hk⟩ := par
      exact ⟨-k, by push_cast; linear_combination -hk⟩
    -- the decomposition of `c - d` along the mirror and across it
    set α := (c - d) 0 * cos p + (c - d) 1 * sin p with hα
    set β := -((c - d) 0 * sin p) + (c - d) 1 * cos p with hβ
    have dec : c - d = α • u p + β • v p := by
      apply plane_ext
      · simp [u, v, hα, hβ]; linear_combination -(c 0 - d 0) * sin_sq_add_cos_sq p
      · simp [u, v, hα, hβ]; linear_combination -(c 1 - d 1) * sin_sq_add_cos_sq p
    have wv : w = (2 * β) • v p := by
      have l := act_linear (Ref p)
      have sq' : act (Ref p) (act (Ref p) d) = d := by
        have : act (Ref p * Ref p) d = d := by
          rw [RulesMatrices.r2, sub_self, mul_zero,
            show Rot 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], act_one]
          rfl
        rwa [act_mul] at this
      have sub (x y : Plane) : act (Ref p) (x - y) = act (Ref p) x - act (Ref p) y :=
        (l.mk' _).map_sub x y
      have e : w = (c - d) - act (Ref p) (c - d) := by
        rw [← k0, same, sub, sub, sq']; abel
      rw [e, dec, l.map_add, l.map_smul, l.map_smul, ref_u, ref_v]
      module
    refine ⟨par, fun le => hw ?_, β, ⟨α, dec⟩, wv⟩
    have mem : d ∈ line c p := by
      rw [le]
      exact ⟨0, by simp⟩
    obtain ⟨r, hr⟩ := mem
    have b0 : β = 0 := by
      have e : c - d = (-r) • u p := by rw [← hr]; module
      have e0 := congrArg (fun y : Plane => y 0) e
      have e1 := congrArg (fun y : Plane => y 1) e
      simp [u] at e0 e1
      rw [hβ]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      rw [e0, e1]; ring
    rw [wv, b0, mul_zero, zero_smul]

/-! ### True or false -/

/-- The rotation through `θ` about `c`. -/
noncomputable def rotAt (c : Plane) (θ : ℝ) : Plane → Plane := t c ∘ act (Rot θ) ∘ t (-c)

lemma rotAt_apply (c x : Plane) (θ : ℝ) :
    rotAt c θ x = act (Rot θ) x + (c - act (Rot θ) c) := by
  change act (Rot θ) (x + -c) + c = _
  have n : act (Rot θ) (-c) = -act (Rot θ) c := ((act_linear _).mk' _).map_neg c
  rw [(act_linear (Rot θ)).map_add, n]
  change _ + -act (Rot θ) c + c = _
  abel

lemma rotAt_comp (c d : Plane) (θ : ℝ) :
    rotAt d (-θ) ∘ rotAt c θ = t ((d - c) - act (Rot (-θ)) (d - c)) := by
  have l := act_linear (Rot (-θ))
  have cancel (y : Plane) : act (Rot (-θ)) (act (Rot θ) y) = y := by
    have : act (Rot (-θ) * Rot θ) y = y := by
      rw [r1, neg_add_cancel, show Rot 0 = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], act_one]
      rfl
    rwa [act_mul] at this
  have sub (x y : Plane) : act (Rot (-θ)) (x - y) = act (Rot (-θ)) x - act (Rot (-θ)) y :=
    (l.mk' _).map_sub x y
  funext x
  change rotAt d (-θ) (rotAt c θ x) = x + _
  rw [rotAt_apply, rotAt_apply, l.map_add, sub, cancel, cancel, sub]
  abel

/-- The determinant of the linear part. -/
noncomputable def Kr : Subgroup euclid := so2.comap Conjugation.L

/-- x.grp.linear.plane-isometries.12.solution -/
theorem iso12 :
    -- (a) false
    (orderOf (rot π) = 2 ∧ ⇑(rot π).1 = (fun x : Plane => -x) ∧ (∀ φ, rot π ≠ ref φ) ∧
      ¬ ∀ g : orth, orderOf g = 2 → ∃ φ, g = ref φ) ∧
    -- (b) true
    ((∀ f : euclid, f ∈ Kr ↔ ∃ a θ, f.1 = tp a * (rot θ).1) ∧ Kr.Normal ∧ Kr.index = 2 ∧
      Nat.card (euclid ⧸ Kr) = 2 ∧
      ∃ δ : euclid →* ℤˣ, (∀ (f : euclid) (A : Matrix (Fin 2) (Fin 2) ℝ) (a : Plane),
        (f.1 : Plane → Plane) = t a ∘ act A → act A ∈ O2 → (((δ f : ℤˣ) : ℤ) : ℝ) = A.det) ∧
        Function.Surjective δ ∧ δ.ker = Kr) ∧
    -- (c) false
    ((∀ (c d : Plane) (θ : ℝ), rotAt d (-θ) ∘ rotAt c θ = t ((d - c) - act (Rot (-θ)) (d - c))) ∧
      rotAt e₁ π = t ((2 : ℝ) • e₁) ∘ act (Rot π) ∧
      rotAt e₁ π ∘ rotAt 0 π = t ((2 : ℝ) • e₁) ∧
      ¬ ∀ (c d : Plane) (θ φ : ℝ), c ≠ d → rotAt c θ ≠ id → rotAt d φ ≠ id →
        ¬ ∃ a, rotAt d φ ∘ rotAt c θ = t a) := by
  have nr (φ : ℝ) : rot π ≠ ref φ := rot_ne π φ
  have ord : orderOf (rot π) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [pow_two, rot_mul, ← rot_zero, rot_iff]; exact ⟨1, by push_cast; ring⟩
    · rw [← rot_zero, Ne, rot_iff]
      rintro ⟨k, hk⟩
      have : (2 * k : ℝ) * π = (1 : ℝ) * π := by linear_combination -hk
      have : (2 * k : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero this
      omega
  have n2 : so2.Normal := Subgroup.normal_of_index_eq_two index_two
  have idx : Kr.index = 2 := by
    rw [Kr, Subgroup.index_comap_of_surjective _ Conjugation.L_surjective, index_two]
  have e1ne : (2 : ℝ) • e₁ ≠ (0 : Plane) := fun h => by
    have := congrArg (fun w : Plane => w 0) h
    norm_num [e₁] at this
  have half : rotAt e₁ π = t ((2 : ℝ) • e₁) ∘ act (Rot π) := by
    funext x
    rw [rotAt_apply]
    change _ = act _ x + _
    rw [show act (Rot π) e₁ = -e₁ from rot_pi e₁, sub_neg_eq_add, two_smul]
  have h0 : rotAt 0 π = act (Rot π) := by
    funext x
    rw [rotAt_apply, show act (Rot π) 0 = 0 by rw [show act (Rot π) 0 = -0 from rot_pi 0, neg_zero],
      sub_zero, add_zero]
  have comp : rotAt e₁ π ∘ rotAt 0 π = t ((2 : ℝ) • e₁) := by
    rw [half, h0, Function.comp_assoc, ← act_mul, r1,
      show Rot (π + π) = 1 by
        rw [← two_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [Rot],
      act_one, Function.comp_id]
  refine ⟨⟨ord, funext rot_pi, nr, fun h => ?_⟩, ⟨fun f => ?_, n2.comap _, idx, idx, ?_⟩,
    rotAt_comp, half, comp, fun h => ?_⟩
  · obtain ⟨φ, hφ⟩ := h _ ord
    exact nr φ hφ
  · change Conjugation.L f ∈ so2 ↔ _
    obtain ⟨s, a, hf⟩ := Conjugation.exists_part f
    rw [Conjugation.L_eq f a s hf, mem_so2]
    constructor
    · rintro ⟨θ, rfl⟩; exact ⟨a, θ, hf⟩
    · rintro ⟨b, θ, hb⟩
      exact ⟨θ, Conjugation.part_unique (hf.symm.trans hb)⟩
  · obtain ⟨-, -, -, ⟨δ, d1, d2, d3⟩, -⟩ := matrixRules
    refine ⟨δ.comp Conjugation.L, fun f A a hf hA => ?_, d2.comp Conjugation.L_surjective, ?_⟩
    · have e : f.1 = tp a * (toOrth _ hA).1 := Equiv.ext fun x => congrFun hf x
      change (((δ (Conjugation.L f) : ℤˣ) : ℤ) : ℝ) = _
      rw [Conjugation.L_eq f a _ e]
      exact d1 _ A rfl
    · rw [← MonoidHom.comap_ker, d3]; rfl
  · have ne0 : rotAt 0 π ≠ id := fun e => by
      have := congrFun e e₁
      rw [h0, show act (Rot π) e₁ = -e₁ from rot_pi e₁] at this
      have := congrArg (fun w : Plane => w 0) this
      norm_num [e₁] at this
    have ne1 : rotAt e₁ π ≠ id := fun e => by
      have := congrFun e 0
      rw [half] at this
      change act (Rot π) 0 + _ = 0 at this
      rw [show act (Rot π) 0 = -0 from rot_pi 0, neg_zero, zero_add] at this
      exact e1ne this
    have d : (0 : Plane) ≠ e₁ := fun e => by
      have := congrArg (fun w : Plane => w 0) e
      norm_num [e₁] at this
    exact h 0 e₁ π π d ne0 ne1 ⟨_, comp⟩

/-! ### Isometries of the line -/

def rr : Equiv.Perm ℝ := Equiv.neg ℝ
def ss : Equiv.Perm ℝ := Equiv.subLeft 1

/-- An element of `ZMod 0` as an integer. -/
def zi (i : ZMod 0) : ℤ := i
lemma zi_add (i j : ZMod 0) : zi (i + j) = zi i + zi j := rfl
lemma zi_sub (i j : ZMod 0) : zi (i - j) = zi i - zi j := rfl

/-- `x ↦ x + n` and `x ↦ -x - n` for the integer `n`. -/
def dmap : DihedralGroup 0 → Equiv.Perm ℝ
  | .r i => Equiv.addRight ((zi i) : ℝ)
  | .sr i => Equiv.subLeft (-((zi i) : ℝ))

def dhom : DihedralGroup 0 →* Equiv.Perm ℝ :=
  MonoidHom.mk' dmap fun a b => by
    rcases a with i | i <;> rcases b with j | j <;> refine Equiv.ext fun x => ?_
    · change x + (((zi i) + (zi j) : ℤ) : ℝ) =
        x + ((zi j) : ℝ) + ((zi i) : ℝ)
      push_cast; ring
    · change -(((zi j) - (zi i) : ℤ) : ℝ) - x =
        -((zi j) : ℝ) - x + ((zi i) : ℝ)
      push_cast; ring
    · change -(((zi i) + (zi j) : ℤ) : ℝ) - x =
        -((zi i) : ℝ) - (x + ((zi j) : ℝ))
      push_cast; ring
    · change x + (((zi j) - (zi i) : ℤ) : ℝ) =
        -((zi i) : ℝ) - (-((zi j) : ℝ) - x)
      push_cast; ring

lemma dhom_injective : Function.Injective dhom := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have := Equiv.congr_fun h 0
    change (0 : ℝ) + ((zi i) : ℝ) = 0 at this
    rw [zero_add, Int.cast_eq_zero] at this
    change i = 0 at this
    change DihedralGroup.r i = DihedralGroup.r 0
    exact congrArg _ this
  · have a := Equiv.congr_fun h 0
    have b := Equiv.congr_fun h 1
    change -((zi i) : ℝ) - 0 = 0 at a
    change -((zi i) : ℝ) - 1 = 1 at b
    linarith

lemma sr_pow (n : ℤ) (x : ℝ) : ((ss * rr) ^ n) x = x + n := by
  have e : ss * rr = Equiv.addRight (1 : ℝ) := Equiv.ext fun y => by
    change 1 - -y = y + 1
    ring
  rw [e, Equiv.zsmul_addRight, zsmul_one]
  rfl

lemma plus_mem (n : ℤ) : Equiv.addRight (n : ℝ) ∈ Subgroup.closure ({rr, ss} : Set (Equiv.Perm ℝ)) := by
  have h : ss * rr ∈ Subgroup.closure ({rr, ss} : Set (Equiv.Perm ℝ)) :=
    mul_mem (Subgroup.subset_closure (.inr rfl)) (Subgroup.subset_closure (.inl rfl))
  have e : Equiv.addRight (n : ℝ) = (ss * rr) ^ n := Equiv.ext fun x => (sr_pow n x).symm
  exact e ▸ zpow_mem h n

lemma range_dhom : dhom.range = Subgroup.closure ({rr, ss} : Set (Equiv.Perm ℝ)) := by
  apply le_antisymm
  · rintro _ ⟨(i | i), rfl⟩
    · exact plus_mem _
    · have e : dhom (.sr i) = rr * Equiv.addRight ((zi i) : ℝ) := Equiv.ext fun x => by
        change -((zi i) : ℝ) - x = -(x + ((zi i) : ℝ))
        ring
      rw [e]
      exact mul_mem (Subgroup.subset_closure (.inl rfl)) (plus_mem _)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · refine ⟨.sr (0 : ℤ), Equiv.ext fun x => ?_⟩
      change -(((0 : ℤ)) : ℝ) - x = -x
      simp
    · refine ⟨.sr (-1 : ℤ), Equiv.ext fun x => ?_⟩
      change -(((-1 : ℤ)) : ℝ) - x = 1 - x
      simp

lemma line_isometries (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| = |x - y|) :
    (∀ x, f x = x + f 0) ∨ (∀ x, f x = -x + f 0) := by
  have main : ∀ g : ℝ → ℝ, (∀ x y, |g x - g y| = |x - y|) → g 0 = 0 → g 1 = 1 → ∀ x, g x = x := by
    intro g hg g0 g1 x
    have a := congrArg (· ^ 2) (hg x 0)
    have b := congrArg (· ^ 2) (hg x 1)
    simp only [sq_abs, g0, g1, sub_zero] at a b
    linear_combination (a - b) / 2
  set g : ℝ → ℝ := fun x => f x - f 0 with hg
  have gi : ∀ x y, |g x - g y| = |x - y| := fun x y => by
    rw [← hf x y]; congr 1; simp [hg]
  have g0 : g 0 = 0 := by simp [hg]
  have g1 : g 1 = 1 ∨ g 1 = -1 := by
    have := gi 1 0
    rw [g0, sub_zero, sub_zero, abs_one] at this
    exact (abs_eq zero_le_one).1 this
  rcases g1 with h | h
  · left
    intro x
    have : f x - f 0 = x := main g gi g0 h x
    linarith
  · right
    intro x
    have := main (fun x => -g x) (fun x y => by
      rw [← gi x y, ← abs_neg]; congr 1; ring) (by simp [g0]) (by simp [h]) x
    have : -(f x - f 0) = x := this
    linarith

/-- x.grp.linear.plane-isometries.13.solution -/
theorem iso13 :
    -- (a)
    (∀ f : ℝ → ℝ, (∀ x y, |f x - f y| = |x - y|) → ∃ a, (∀ x, f x = x + a) ∨ (∀ x, f x = -x + a)) ∧
    (∀ a x y : ℝ, |(x + a) - (y + a)| = |x - y| ∧ |(-x + a) - (-y + a)| = |x - y|) ∧
    -- (b)
    (∀ x, rr x = -x) ∧ (∀ x, ss x = 1 - x) ∧ orderOf rr = 2 ∧ orderOf ss = 2 ∧
    (∀ x, (ss * rr) x = 1 + x) ∧ ¬ IsOfFinOrder (ss * rr) ∧
    {f : ℝ → ℝ | (∀ x y, |f x - f y| = |x - y|) ∧
        f '' Set.range (fun n : ℤ => (n : ℝ)) = Set.range (fun n : ℤ => (n : ℝ))} =
      (fun g : Equiv.Perm ℝ => ⇑g) '' (Subgroup.closure ({rr, ss} : Set (Equiv.Perm ℝ)) : Set _) ∧
    -- the group is infinite dihedral, and its translations are normal of index two
    (∃ e : DihedralGroup 0 ≃* Subgroup.closure ({rr, ss} : Set (Equiv.Perm ℝ)),
      (∀ n : ℤ, ∀ x, (e (.r n)).1 x = x + n) ∧
      ((Subgroup.zpowers (.r 1 : DihedralGroup 0)).map e.toMonoidHom).Normal ∧
      ((Subgroup.zpowers (.r 1 : DihedralGroup 0)).map e.toMonoidHom).index = 2) := by
  have iso (a x y : ℝ) : |(x + a) - (y + a)| = |x - y| ∧ |(-x + a) - (-y + a)| = |x - y| := by
    constructor
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  have ne1 (g : Equiv.Perm ℝ) (x : ℝ) (h : g x ≠ x) : g ≠ 1 := fun e => h (by rw [e]; rfl)
  have inf : ¬ IsOfFinOrder (ss * rr) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, e⟩
    have := sr_pow n 0
    rw [zpow_natCast, e] at this
    change (0 : ℝ) = 0 + ((n : ℤ) : ℝ) at this
    rw [zero_add, Int.cast_natCast] at this
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact this (by symm; assumption)
  refine ⟨fun f hf => ⟨f 0, line_isometries f hf⟩, iso, fun _ => rfl, fun _ => rfl, ?_, ?_,
    fun x => by change 1 - -x = 1 + x; ring, inf, ?_, ?_⟩
  · refine orderOf_eq_prime (Equiv.ext fun x => ?_) (ne1 _ 1 ?_)
    · change - -x = x
      ring
    · change -(1 : ℝ) ≠ 1
      norm_num
  · refine orderOf_eq_prime (Equiv.ext fun x => ?_) (ne1 _ 0 ?_)
    · change 1 - (1 - x) = x
      ring
    · change 1 - (0 : ℝ) ≠ 0
      norm_num
  · rw [← range_dhom]
    ext f
    constructor
    · rintro ⟨hf, himg⟩
      have f0 : ∃ n : ℤ, (n : ℝ) = f 0 := by
        have : f 0 ∈ f '' Set.range (fun n : ℤ => (n : ℝ)) := ⟨0, ⟨0, by simp⟩, rfl⟩
        rw [himg] at this
        exact this
      obtain ⟨n, hn⟩ := f0
      rcases line_isometries f hf with h | h
      · refine ⟨dhom (.r (n : ℤ)), ⟨_, rfl⟩, funext fun x => ?_⟩
        change x + (n : ℝ) = f x
        rw [h x, hn]
      · refine ⟨dhom (.sr (-n : ℤ)), ⟨_, rfl⟩, funext fun x => ?_⟩
        change -(((-n : ℤ)) : ℝ) - x = f x
        rw [h x, ← hn]; push_cast; ring
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      rcases d with i | i
      · change (∀ x y : ℝ, |(x + ((zi i) : ℝ)) - (y + ((zi i) : ℝ))| = |x - y|) ∧
          (fun x : ℝ => x + ((zi i) : ℝ)) '' _ = _
        refine ⟨fun x y => (iso _ x y).1, Set.ext fun z => ⟨?_, ?_⟩⟩
        · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
          exact ⟨m + (zi i), by push_cast; rfl⟩
        · rintro ⟨m, rfl⟩
          exact ⟨_, ⟨m - (zi i), rfl⟩, by push_cast; ring⟩
      · change (∀ x y : ℝ, |(-((zi i) : ℝ) - x) - (-((zi i) : ℝ) - y)| = |x - y|) ∧
          (fun x : ℝ => -((zi i) : ℝ) - x) '' _ = _
        refine ⟨fun x y => by rw [← abs_neg]; congr 1; ring, Set.ext fun z => ⟨?_, ?_⟩⟩
        · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
          exact ⟨-(zi i) - m, by push_cast; rfl⟩
        · rintro ⟨m, rfl⟩
          exact ⟨_, ⟨-(zi i) - m, rfl⟩, by push_cast; ring⟩
  · let e := (MonoidHom.ofInjective dhom_injective).trans (MulEquiv.subgroupCongr range_dhom)
    have idx : (Subgroup.zpowers (.r 1 : DihedralGroup 0)).index = 2 := by
      have mem : ∀ i, DihedralGroup.r i ∈ Subgroup.zpowers (.r 1 : DihedralGroup 0) := fun i =>
        ⟨(zi i), by
          change (DihedralGroup.r 1 : DihedralGroup 0) ^ (zi i) = _
          rw [DihedralGroup.r_one_zpow]
          rfl⟩
      have nm : ∀ i, DihedralGroup.sr i ∉ Subgroup.zpowers (.r 1 : DihedralGroup 0) := by
        rintro i ⟨k, hk⟩
        change (DihedralGroup.r 1 : DihedralGroup 0) ^ k = _ at hk
        rw [DihedralGroup.r_one_zpow] at hk
        cases hk
      rw [Subgroup.index_eq_two_iff]
      refine ⟨.sr 0, fun b => ?_⟩
      rcases b with i | i
      · refine .inr ⟨mem i, ?_⟩
        rw [DihedralGroup.r_mul_sr]; exact nm _
      · refine .inl ⟨?_, nm i⟩
        rw [DihedralGroup.sr_mul_sr]; exact mem _
    have idx' : ((Subgroup.zpowers (.r 1 : DihedralGroup 0)).map e.toMonoidHom).index = 2 := by
      exact (Subgroup.index_map_equiv _ e).trans idx
    exact ⟨e, fun _ _ => rfl, Subgroup.normal_of_index_eq_two idx', idx'⟩

/-! ### Fixed points -/

lemma fixed_rot (θ : ℝ) (hθ : ¬ ∃ k : ℤ, θ = k * (2 * π)) (a : Plane) :
    (1 - Rot θ).det = 2 - 2 * cos θ ∧ (1 - Rot θ).det ≠ 0 ∧
    ∃ c, c = act (1 - Rot θ)⁻¹ a ∧ c - act (Rot θ) c = a ∧
      {x | (t a ∘ act (Rot θ)) x = x} = {c} ∧ t a ∘ act (Rot θ) = rotAt c θ := by
  have det : (1 - Rot θ).det = 2 - 2 * cos θ := by
    rw [det_fin_two]
    simp [Rot]
    linear_combination sin_sq_add_cos_sq θ
  have ne : (1 - Rot θ).det ≠ 0 := by
    rw [det]
    intro h
    have : cos θ = 1 := by linarith
    obtain ⟨n, hn⟩ := (cos_eq_one_iff θ).1 this
    exact hθ ⟨n, hn.symm⟩
  have sub (x : Plane) : act (1 - Rot θ) x = x - act (Rot θ) x := by
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Matrix.sub_apply] <;> ring
  have u1 : IsUnit (1 - Rot θ).det := isUnit_iff_ne_zero.2 ne
  set c := act (1 - Rot θ)⁻¹ a with hc
  have ca : c - act (Rot θ) c = a := by
    rw [← sub]
    have : act ((1 - Rot θ) * (1 - Rot θ)⁻¹) a = a := by
      rw [mul_nonsing_inv _ u1, act_one]; rfl
    rwa [act_mul] at this
  have inj : ∀ x, x - act (Rot θ) x = a → x = c := by
    intro x hx
    have : act ((1 - Rot θ)⁻¹ * (1 - Rot θ)) x = x := by
      rw [nonsing_inv_mul _ u1, act_one]; rfl
    rw [act_mul] at this
    change act (1 - Rot θ)⁻¹ (act (1 - Rot θ) x) = x at this
    rw [sub, hx] at this
    exact this.symm
  refine ⟨det, ne, c, rfl, ca, ?_, ?_⟩
  · ext x
    change act (Rot θ) x + a = x ↔ x = c
    constructor
    · intro h
      exact inj x (sub_eq_of_eq_add' h.symm)
    · rintro rfl
      rw [← ca]; abel
  · funext x
    rw [rotAt_apply, ca]; rfl

/-- The `u`, `v` coordinates of a vector. -/
lemma split (φ : ℝ) (x : Plane) : ∃ α β : ℝ, x = α • u φ + β • v φ := by
  refine ⟨x 0 * cos φ + x 1 * sin φ, -(x 0 * sin φ) + x 1 * cos φ, ?_⟩
  apply plane_ext
  · simp [u, v]; linear_combination -(x 0) * sin_sq_add_cos_sq φ
  · simp [u, v]; linear_combination -(x 1) * sin_sq_add_cos_sq φ

lemma coords_zero (φ α β : ℝ) : α • u φ + β • v φ = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro h
    have e0 := congrArg (fun y : Plane => y 0) h
    have e1 := congrArg (fun y : Plane => y 1) h
    simp [u, v] at e0 e1
    have p := sin_sq_add_cos_sq φ
    constructor
    · linear_combination cos φ * e0 + sin φ * e1 - α * p
    · linear_combination -sin φ * e0 + cos φ * e1 - β * p
  · rintro ⟨rfl, rfl⟩; simp

lemma glide_part (φ l m α β : ℝ) :
    (t (l • u φ + m • v φ) ∘ act (Ref φ)) (α • u φ + β • v φ) - (α • u φ + β • v φ) =
      l • u φ + (m - 2 * β) • v φ := by
  have L := act_linear (Ref φ)
  change act (Ref φ) (α • u φ + β • v φ) + (l • u φ + m • v φ) - (α • u φ + β • v φ) = _
  rw [L.map_add, L.map_smul, L.map_smul, ref_u, ref_v, sub_smul, two_mul, add_smul, smul_neg]
  abel

lemma c_sub (φ m : ℝ) :
    (m / 2) • v φ - act (Ref φ) ((m / 2) • v φ) = m • v φ := by
  rw [(act_linear _).map_smul, ref_v, smul_neg, sub_neg_eq_add, ← add_smul, add_halves]

lemma fixed_ref (φ l m : ℝ) (hl : l ≠ 0) :
    (∀ x, (t (l • u φ + m • v φ) ∘ act (Ref φ)) x ≠ x) ∧
    t (l • u φ + m • v φ) ∘ act (Ref φ) = t (l • u φ) ∘ refl ((m / 2) • v φ) φ ∧
    t (l • u φ + m • v φ) ∘ act (Ref φ) = refl ((m / 2) • v φ) φ ∘ t (l • u φ) := by
  refine ⟨fun x h => ?_, ?_, ?_⟩
  · obtain ⟨α, β, rfl⟩ := split φ x
    have := glide_part φ l m α β
    rw [h, sub_self] at this
    exact hl ((coords_zero _ _ _).1 this.symm).1
  · rw [refl_eq, c_sub, ← Function.comp_assoc, t_comp]
  · rw [refl_eq, c_sub]
    funext x
    change act (Ref φ) x + (l • u φ + m • v φ) = act (Ref φ) (x + l • u φ) + m • v φ
    rw [(act_linear _).map_add, (act_linear _).map_smul, ref_u, add_assoc]

lemma fixed_mirror (φ m : ℝ) :
    {x | (t (m • v φ) ∘ act (Ref φ)) x = x} = line ((m / 2) • v φ) φ ∧
    t (m • v φ) ∘ act (Ref φ) = refl ((m / 2) • v φ) φ := by
  refine ⟨?_, by rw [refl_eq, c_sub]⟩
  ext x
  obtain ⟨α, β, rfl⟩ := split φ x
  have := glide_part φ 0 m α β
  simp only [zero_smul, zero_add] at this
  change _ = _ ↔ _
  rw [← sub_eq_zero, this]
  constructor
  · intro h
    have h0 := ((coords_zero φ 0 (m - 2 * β)).1 (by rw [zero_smul, zero_add]; exact h)).2
    refine ⟨α, ?_⟩
    change (m / 2) • v φ + α • u φ = α • u φ + β • v φ
    rw [add_comm, show β = m / 2 by linarith]
  · rintro ⟨r, hr⟩
    have : (r - α) • u φ + (m / 2 - β) • v φ = 0 := by
      rw [sub_smul, sub_smul]
      change (m / 2) • v φ + r • u φ = α • u φ + β • v φ at hr
      rw [show r • u φ - α • u φ + ((m / 2) • v φ - β • v φ) =
        ((m / 2) • v φ + r • u φ) - (α • u φ + β • v φ) by abel, hr, sub_self]
    have h2 := ((coords_zero _ _ _).1 this).2
    rw [show m - 2 * β = 0 by linarith, zero_smul]

lemma fixed_conj (f : Plane → Plane) (hf : f ∈ E2) (c : Plane) :
    f c = c ↔ ∃ r ∈ O2, f = t c ∘ r ∘ t (-c) := by
  constructor
  · intro h
    refine ⟨t (-c) ∘ f ∘ t c, ⟨comp_mem_E2 (t_mem_E2 _) (comp_mem_E2 hf (t_mem_E2 _)), ?_⟩, ?_⟩
    · change f (0 + c) + -c = 0
      rw [zero_add, h, add_neg_cancel]
    · funext x
      change f x = f (x + -c + c) + -c + c
      simp
  · rintro ⟨r, hr, rfl⟩
    change r (c + -c) + c = c
    rw [add_neg_cancel, hr.2, zero_add]

def FixesSome (f : Plane → Plane) : Prop := ∃ c, f c = c

def IsRigid (f : Plane → Plane) : Prop :=
  f = id ∨ (∃ c θ, f = rotAt c θ) ∨ ∃ c φ, f = refl c φ

def IsMoving (f : Plane → Plane) : Prop :=
  (∃ a, a ≠ 0 ∧ f = t a) ∨
    ∃ c φ, ∃ l : ℝ, l ≠ 0 ∧ f = t (l • u φ) ∘ refl c φ

lemma sorting (f : Plane → Plane) (hf : f ∈ E2) :
    (FixesSome f ∧ IsRigid f) ∨ (¬ FixesSome f ∧ IsMoving f) := by
  have hb := back hf
  have dec : f = t (f 0) ∘ (t (-f 0) ∘ f) := (forth f).symm
  set a := f 0
  set s := t (-a) ∘ f
  rcases part1 hb with ⟨θ, h⟩ | ⟨φ, h⟩
  · rw [h] at dec
    by_cases hθ : ∃ k : ℤ, θ = k * (2 * π)
    · have r1' : act (Rot θ) = id := by
        obtain ⟨k, hk⟩ := hθ
        have : Rot θ = 1 := by
          rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Rot 0 by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], rot_eq_iff]
          exact ⟨k, by rw [sub_zero]; exact hk⟩
        rw [this, act_one]
      rw [r1', Function.comp_id] at dec
      by_cases ha : a = 0
      · rw [ha, t_zero] at dec
        exact .inl ⟨⟨0, by rw [dec]; rfl⟩, .inl dec⟩
      · refine .inr ⟨?_, .inl ⟨a, ha, dec⟩⟩
        rintro ⟨c, hc⟩
        rw [dec] at hc
        exact ha (add_left_cancel (hc.trans (add_zero c).symm))
    · obtain ⟨-, -, c, -, -, fs, e⟩ := fixed_rot θ hθ a
      rw [← dec] at fs e
      refine .inl ⟨⟨c, ?_⟩, .inr (.inl ⟨c, θ, e⟩)⟩
      have : c ∈ {x | f x = x} := by rw [fs]; rfl
      exact this
  · rw [h] at dec
    obtain ⟨l, m, hlm⟩ := split φ a
    rw [hlm] at dec
    by_cases hl : l = 0
    · rw [hl, zero_smul, zero_add] at dec
      have e := (fixed_mirror φ m).2
      rw [← dec] at e
      refine .inl ⟨⟨(m / 2) • v φ, ?_⟩, .inr (.inr ⟨_, _, e⟩)⟩
      have := (refl_line ((m / 2) • v φ) φ 0).1
      rwa [zero_smul, add_zero, ← e] at this
    · obtain ⟨nf, gl, -⟩ := fixed_ref φ l m hl
      rw [← dec] at nf gl
      exact .inr ⟨fun ⟨c, hc⟩ => nf c hc, .inr ⟨_, _, l, hl, gl⟩⟩

/-- x.grp.linear.plane-isometries.14.solution -/
theorem iso14 :
    -- (a)
    (∀ θ, (¬ ∃ k : ℤ, θ = k * (2 * π)) → ∀ a,
      (1 - Rot θ).det = 2 - 2 * cos θ ∧ (1 - Rot θ).det ≠ 0 ∧
      ∃ c, c = act (1 - Rot θ)⁻¹ a ∧ c - act (Rot θ) c = a ∧
        {x | (t a ∘ act (Rot θ)) x = x} = {c} ∧ t a ∘ act (Rot θ) = rotAt c θ) ∧
    -- (b)
    (∀ a x : Plane, (t a x = x ↔ a = 0)) ∧
    -- (c)
    (∀ φ (a : Plane), ∃ l m : ℝ, a = l • u φ + m • v φ) ∧
    (∀ φ l m α β : ℝ, (t (l • u φ + m • v φ) ∘ act (Ref φ)) (α • u φ + β • v φ) -
      (α • u φ + β • v φ) = l • u φ + (m - 2 * β) • v φ) ∧
    (∀ φ l m : ℝ, l ≠ 0 → (∀ x, (t (l • u φ + m • v φ) ∘ act (Ref φ)) x ≠ x) ∧
      t (l • u φ + m • v φ) ∘ act (Ref φ) = t (l • u φ) ∘ refl ((m / 2) • v φ) φ ∧
      t (l • u φ + m • v φ) ∘ act (Ref φ) = refl ((m / 2) • v φ) φ ∘ t (l • u φ)) ∧
    (∀ φ m : ℝ, {x | (t (m • v φ) ∘ act (Ref φ)) x = x} = line ((m / 2) • v φ) φ ∧
      t (m • v φ) ∘ act (Ref φ) = refl ((m / 2) • v φ) φ) ∧
    -- (d)
    (∀ f : euclid, (∃ g : euclid, g * f * g⁻¹ ∈ O) ↔ ∃ c, f.1 c = c) ∧
    (∀ f ∈ E2, ∀ c, f c = c ↔ ∃ r ∈ O2, f = t c ∘ r ∘ t (-c)) ∧
    -- which elements these are
    (∀ f ∈ E2, ((∃ c, f c = c) ↔
        f = id ∨ (∃ c θ, f = rotAt c θ) ∨ ∃ c φ, f = refl c φ) ∧
      ((¬ ∃ c, f c = c) ↔
        (∃ a, a ≠ 0 ∧ f = t a) ∨ ∃ c φ, ∃ l : ℝ, l ≠ 0 ∧ f = t (l • u φ) ∘ refl c φ)) := by
  refine ⟨fixed_rot, fun a x => by simp [t], split, fun φ l m α β => glide_part φ l m α β,
    fixed_ref, fixed_mirror, fun f => ?_, fixed_conj, fun f hf => ?_⟩
  · have key (g : euclid) : g * f * g⁻¹ ∈ O ↔ f.1 (g⁻¹.1 0) = g⁻¹.1 0 := by
      rw [← mem_conj_iff, inv_inv]
    constructor
    · rintro ⟨g, h⟩
      exact ⟨_, (key g).1 h⟩
    · rintro ⟨c, hc⟩
      refine ⟨(⟨tp c, t_mem_E2 c⟩ : euclid)⁻¹, (key _).2 ?_⟩
      rw [inv_inv]
      change f.1 (0 + c) = 0 + c
      rw [zero_add]; exact hc
  · have rigid : IsRigid f → FixesSome f := by
      rintro (h | ⟨c, θ, h⟩ | ⟨c, φ, h⟩)
      · exact ⟨0, by rw [h]; rfl⟩
      · refine ⟨c, ?_⟩
        have z : act (Rot θ) 0 = 0 := (act_mem (rot_cols θ)).2
        rw [h]
        change act (Rot θ) (c + -c) + c = c
        rw [add_neg_cancel, z, zero_add]
      · refine ⟨c, ?_⟩
        have := (refl_line c φ 0).1
        rwa [zero_smul, add_zero, ← h] at this
    have moving : IsMoving f → ¬ FixesSome f := by
      rintro (⟨a, ha, h⟩ | ⟨c, φ, l, hl, h⟩) ⟨x, hx⟩
      · rw [h] at hx
        exact ha (add_left_cancel (hx.trans (add_zero x).symm))
      · obtain ⟨α, m, rfl⟩ := split φ c
        have e : refl (α • u φ + m • v φ) φ = refl (m • v φ) φ := by
          rw [refl_eq, refl_eq]
          congr 2
          have L := act_linear (Ref φ)
          rw [L.map_add, L.map_smul, L.map_smul, ref_u]; abel
        have e' : f = t (l • u φ + (2 * m) • v φ) ∘ act (Ref φ) := by
          rw [h, e, refl_eq, ← Function.comp_assoc, t_comp]
          congr 3
          rw [(act_linear _).map_smul, ref_v, smul_neg, sub_neg_eq_add, two_mul, add_smul]
        rw [e'] at hx
        exact (fixed_ref φ l (2 * m) hl).1 x hx
    rcases sorting f hf with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨fun _ => b, rigid⟩, ⟨fun h => absurd a h, fun h => absurd a (moving h)⟩⟩
    · exact ⟨⟨fun h => absurd h a, fun h => absurd (rigid h) a⟩, ⟨fun _ => b, moving⟩⟩

end Arche.Lessons.Sol.L4.B30
