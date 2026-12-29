import Mathlib

/-!
Certificates for the worked solutions of the exercises `x.grp.order.well-defined-map.08` to `.16`.
-/

namespace Arche.Lessons.Sol.L2.B34

universe u v w

/-- x.grp.order.well-defined-map.08.solution -/
theorem residues_three_six :
    (((0 : ℤ) : ZMod 3) = ((3 : ℤ) : ZMod 3) ∧ ((0 : ℤ) : ZMod 6) ≠ ((3 : ℤ) : ZMod 6)) ∧
    (¬ ∃ f : ZMod 3 → ZMod 6, ∀ x : ℤ, f x = x) ∧
    (∀ x y : ℤ, ((x : ZMod 3) + y = ((x + y : ℤ) : ZMod 3)) ∧
      (((x + y : ℤ) : ZMod 6) = (x : ZMod 6) + y)) ∧
    (∀ (m n : ℕ) (f : ZMod m → ZMod n), (∀ x : ℤ, f x = x) → ∀ a b, f (a + b) = f a + f b) ∧
    (∀ m n : ℕ, (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f x = x) ↔ n ∣ m) ∧
    (∀ f : ZMod 3 →+ ZMod 6, ∃ k : ℤ, (k = 0 ∨ k = 2 ∨ k = 4) ∧
      ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod 6)) ∧
    (∀ k : ℤ, (k = 0 ∨ k = 2 ∨ k = 4) →
      ∃ f : ZMod 3 →+ ZMod 6, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod 6)) := by
  have h03 : ((0 : ℤ) : ZMod 3) = ((3 : ℤ) : ZMod 3) := by decide
  have h06 : ((0 : ℤ) : ZMod 6) ≠ ((3 : ℤ) : ZMod 6) := by decide
  have hmap : ∀ m n : ℕ, (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f x = x) ↔ n ∣ m := by
    intro m n
    constructor
    · rintro ⟨f, hf⟩
      have h1 := hf (m : ℤ)
      have h2 := hf 0
      have e : ((m : ℤ) : ZMod m) = ((0 : ℤ) : ZMod m) := by simp
      rw [e, h2] at h1
      have h3 : ((m : ℕ) : ZMod n) = 0 := by simpa using h1.symm
      exact (ZMod.natCast_eq_zero_iff m n).1 h3
    · intro h
      refine ⟨ZMod.castHom h (ZMod n), fun x => ?_⟩
      exact map_intCast _ x
  refine ⟨⟨h03, h06⟩, ?_, ?_, ?_, hmap, ?_, ?_⟩
  · intro h
    exact absurd ((hmap 3 6).1 h) (by decide)
  · intro x y
    constructor <;> push_cast <;> rfl
  · intro m n f hf a b
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    rw [← Int.cast_add, hf, hf, hf, Int.cast_add]
  · intro f
    have key : ∀ x : ℤ, f x = (x : ZMod 6) * f 1 := by
      intro x
      have := map_zsmul f x (1 : ZMod 3)
      rwa [zsmul_one, zsmul_eq_mul] at this
    have h3 : f 1 + f 1 + f 1 = 0 := by
      rw [← map_add, ← map_add]
      have : (1 : ZMod 3) + 1 + 1 = 0 := by decide
      rw [this, map_zero]
    have hv : ∀ v : ZMod 6, v + v + v = 0 → v = 0 ∨ v = 2 ∨ v = 4 := by decide
    have fin : ∀ k : ℤ, f 1 = (k : ZMod 6) → ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod 6) := by
      intro k hk x
      rw [key, hk, Int.cast_mul, mul_comm]
    rcases hv _ h3 with h | h | h
    · exact ⟨0, Or.inl rfl, fin 0 (by simpa using h)⟩
    · exact ⟨2, Or.inr (Or.inl rfl), fin 2 (by simpa using h)⟩
    · exact ⟨4, Or.inr (Or.inr rfl), fin 4 (by simpa using h)⟩
  · intro k hk
    have hk3 : (3 : ℤ) • (k : ZMod 6) = 0 := by
      rcases hk with rfl | rfl | rfl <;> decide
    let g : ℤ →+ ZMod 6 := (AddMonoidHom.mulLeft (k : ZMod 6)).comp (Int.castAddHom (ZMod 6))
    have hg : g (3 : ℕ) = 0 := by
      show (k : ZMod 6) * (((3 : ℕ) : ℤ) : ZMod 6) = 0
      rw [mul_comm]
      simpa using hk3
    refine ⟨ZMod.lift 3 ⟨g, hg⟩, fun x => ?_⟩
    rw [ZMod.lift_coe]
    show (k : ZMod 6) * (x : ZMod 6) = _
    rw [Int.cast_mul]

/-- x.grp.order.well-defined-map.09.solution -/
theorem chosen_representatives :
    (∀ (G : Type u) (K : Type v) [Group G] [Group K] (N : Subgroup G) [N.Normal] (φ : G →* K),
      (∀ c : G ⧸ N → G, (∀ C, (c C : G ⧸ N) = C) → ∀ C D, ((c C * c D : G) : G ⧸ N) = C * D) ∧
      ((∀ c : G ⧸ N → G, (∀ C, (c C : G ⧸ N) = C) → ∀ C D, φ (c (C * D)) = φ (c C * c D)) ↔
        N ≤ φ.ker) ∧
      ((∀ x y : G, (x : G ⧸ N) = y → φ x = φ y) ↔ N ≤ φ.ker) ∧
      (N ≤ φ.ker → ∃ ψ : G ⧸ N →* K, ∀ c : G ⧸ N → G, (∀ C, (c C : G ⧸ N) = C) →
        ∀ C, ψ C = φ (c C))) ∧
    (∃ c : ZMod 2 → ℤ, (∀ C, (c C : ZMod 2) = C) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      c (1 + 1) = 0 ∧ c 1 + c 1 = 2) ∧
    (∀ ψ : ZMod 2 →+ ℤ, ψ = 0) ∧
    (¬ ∃ ψ : ZMod 2 →+ ℤ, ∀ C : ZMod 2, ∃ c : ℤ, (c : ZMod 2) = C ∧ ψ C = c) := by
  have zero : ∀ ψ : ZMod 2 →+ ℤ, ψ = 0 := by
    intro ψ
    have h1 : ψ 1 = 0 := by
      have h : ψ 1 + ψ 1 = 0 := by
        rw [← map_add]
        have : (1 : ZMod 2) + 1 = 0 := by decide
        rw [this, map_zero]
      omega
    ext x
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases this x with rfl | rfl
    · simp
    · simpa using h1
  refine ⟨?_, ?_, zero, ?_⟩
  · intro G K _ _ N _ φ
    have const : (∀ x y : G, (x : G ⧸ N) = y → φ x = φ y) ↔ N ≤ φ.ker := by
      constructor
      · intro h n hn
        have e : (n : G ⧸ N) = ((1 : G) : G ⧸ N) := by
          rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]; exact hn
        rw [MonoidHom.mem_ker, h n 1 e, map_one]
      · intro h x y hxy
        have h1 := h (QuotientGroup.eq.1 hxy)
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
        exact h1
    have step4 : ∀ c : G ⧸ N → G, (∀ C, (c C : G ⧸ N) = C) → ∀ C D,
        ((c C * c D : G) : G ⧸ N) = C * D := by
      intro c hc C D
      rw [QuotientGroup.mk_mul, hc, hc]
    refine ⟨step4, ?_, const, ?_⟩
    · constructor
      · intro h n hn
        classical
        let c : G ⧸ N → G := fun C => if C = 1 then n else Quotient.out C
        have hc : ∀ C, (c C : G ⧸ N) = C := by
          intro C
          by_cases hC : C = 1
          · simp only [c, ite_eq_left hC]
            rw [hC, QuotientGroup.eq_one_iff]; exact hn
          · simp only [c, ite_eq_right hC]
            exact QuotientGroup.out_eq' C
        have h1 := h c hc 1 1
        have c1 : c 1 = n := ite_eq_left rfl
        rw [mul_one, c1, map_mul] at h1
        exact (left_eq_mul.1 h1)
      · intro h c hc C D
        apply const.2 h
        rw [hc, step4 c hc]
    · intro h
      refine ⟨QuotientGroup.lift N φ h, fun c hc C => ?_⟩
      conv_lhs => rw [← hc C]
      rfl
  · refine ⟨fun C => (C.val : ℤ), ?_, by decide, by decide, by decide, by decide⟩
    decide
  · rintro ⟨ψ, h⟩
    obtain ⟨c, hc, he⟩ := h 1
    rw [zero ψ] at he
    have : c = 0 := by simpa using he.symm
    rw [this] at hc
    exact absurd hc (by decide)

/-- x.grp.order.well-defined-map.10.solution -/
theorem coset_product_lines :
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (x x' y y' : G),
      (x : G ⧸ N) = x' → (y : G ⧸ N) = y' →
      ∃ n ∈ N, ∃ m ∈ N, x' = x * n ∧ y' = y * m ∧
        x' * y' = x * n * y * m ∧ x * n * y * m = x * y * (y⁻¹ * n * y) * m ∧
        y⁻¹ * n * y ∈ N ∧ (y⁻¹ * n * y) * m ∈ N ∧
        ((x * y : G) : G ⧸ N) = ((x' * y' : G) : G ⧸ N)) ∧
    (∃ (N : Subgroup (Equiv.Perm (Fin 3))) (n y : Equiv.Perm (Fin 3)),
      N = alternatingGroup (Fin 3) ∧ N.Normal ∧ n ∈ N ∧
      n = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ y = Equiv.swap 0 1 ∧
      n * y = Equiv.swap 0 2 ∧ y * n = Equiv.swap 1 2 ∧ n * y ≠ y * n) := by
  constructor
  · intro G _ N hN x x' y y' hx hy
    have hn : x⁻¹ * x' ∈ N := QuotientGroup.eq.1 hx
    have hm : y⁻¹ * y' ∈ N := QuotientGroup.eq.1 hy
    have hc : y⁻¹ * (x⁻¹ * x') * y ∈ N := hN.conj_mem' _ hn y
    have hp : (y⁻¹ * (x⁻¹ * x') * y) * (y⁻¹ * y') ∈ N := mul_mem hc hm
    refine ⟨_, hn, _, hm, by group, by group, by group, by group, hc, hp, ?_⟩
    rw [QuotientGroup.eq]
    have e : (x * y)⁻¹ * (x' * y') = (y⁻¹ * (x⁻¹ * x') * y) * (y⁻¹ * y') := by group
    rw [e]; exact hp
  · refine ⟨_, _, _, rfl, inferInstance, ?_, rfl, rfl, by decide, by decide, by decide⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    decide

/-- Every rule on the cosets of the trivial subgroup is well defined (part of 12(b)). -/
theorem rule_on_trivial_cosets (G : Type u) [Group G] {α : Type v} (r : G → α) :
    ∃ f : G ⧸ (⊥ : Subgroup G) → α, ∀ g : G, f g = r g := by
  refine ⟨Quotient.lift r ?_, fun _ => rfl⟩
  intro a b hab
  have h := QuotientGroup.leftRel_apply.1 hab
  rw [Subgroup.mem_bot, inv_mul_eq_one] at h
  rw [h]

/-- The rule `gH ↦ gK`: when it is well defined and when it is injective (12(b)). -/
theorem rule_between_cosets (G : Type u) [Group G] (H K : Subgroup G) :
    ((∃ f : G ⧸ H → G ⧸ K, ∀ g : G, f g = g) ↔ H ≤ K) ∧
    (∀ f : G ⧸ H → G ⧸ K, (∀ g : G, f g = g) →
      (Function.Injective f ↔ ∀ g g' : G, (g : G ⧸ K) = g' → (g : G ⧸ H) = g') ∧
      (Function.Injective f ↔ K ≤ H) ∧
      (Function.Injective f ↔ H = K)) := by
  have wd : (∃ f : G ⧸ H → G ⧸ K, ∀ g : G, f g = g) ↔ H ≤ K := by
    constructor
    · rintro ⟨f, hf⟩ h hh
      have e : ((1 : G) : G ⧸ H) = (h : G ⧸ H) := by
        rw [QuotientGroup.eq]; simpa using hh
      have := congrArg f e
      rw [hf, hf, QuotientGroup.eq] at this
      simpa using this
    · intro hle
      refine ⟨Quotient.map' id ?_, fun _ => rfl⟩
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hle hab
  refine ⟨wd, fun f hf => ?_⟩
  have hle : H ≤ K := wd.1 ⟨f, hf⟩
  have inj : Function.Injective f ↔ ∀ g g' : G, (g : G ⧸ K) = g' → (g : G ⧸ H) = g' := by
    constructor
    · intro h g g' e
      apply h
      rw [hf, hf, e]
    · intro h a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          intro e
          rw [hf, hf] at e
          exact h a b e
  have injK : Function.Injective f ↔ K ≤ H := by
    rw [inj]
    constructor
    · intro h k hk
      have e : ((1 : G) : G ⧸ K) = (k : G ⧸ K) := by
        rw [QuotientGroup.eq]; simpa using hk
      have := h 1 k e
      rw [QuotientGroup.eq] at this
      simpa using this
    · intro h g g' e
      rw [QuotientGroup.eq] at e ⊢
      exact h e
  refine ⟨inj, injK, ?_⟩
  rw [injK]
  exact ⟨fun h => le_antisymm hle h, fun h => h ▸ le_rfl⟩

/-- x.grp.order.well-defined-map.12.solution -/
theorem well_defined_not_hom_not_injective :
    (∃ f : ZMod 4 → ZMod 4, (∀ x : ℤ, f x = ((x ^ 2 : ℤ) : ZMod 4)) ∧
      f (1 + 1) = 0 ∧ f 1 + f 1 = 2 ∧ f (1 + 1) ≠ f 1 + f 1) ∧
    (∀ (G : Type u) [Group G] (α : Type v) (r : G → α),
      ∃ f : G ⧸ (⊥ : Subgroup G) → α, ∀ g : G, f g = r g) ∧
    (∃ f : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))) →
        Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3),
      (∀ g : Equiv.Perm (Fin 3), f g = g) ∧ ¬ Function.Injective f) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G),
      ((∃ f : G ⧸ H → G ⧸ K, ∀ g : G, f g = g) ↔ H ≤ K) ∧
      (∀ f : G ⧸ H → G ⧸ K, (∀ g : G, f g = g) →
        (Function.Injective f ↔ ∀ g g' : G, (g : G ⧸ K) = g' → (g : G ⧸ H) = g') ∧
        (Function.Injective f ↔ K ≤ H) ∧
        (Function.Injective f ↔ H = K))) := by
  refine ⟨?_, fun G _ α r => rule_on_trivial_cosets G r, ?_, fun G _ H K => rule_between_cosets G H K⟩
  · refine ⟨fun x => x ^ 2, fun x => by push_cast; rfl, by decide, by decide, by decide⟩
  · obtain ⟨f, hf⟩ := rule_on_trivial_cosets (Equiv.Perm (Fin 3))
      (fun g => (g : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)))
    refine ⟨f, hf, fun hinj => ?_⟩
    have h := (((rule_between_cosets _ ⊥ (alternatingGroup (Fin 3))).2 f hf).2.1).1 hinj
    have hm : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have := h hm
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)

/-- x.grp.order.well-defined-map.13.solution -/
theorem left_compatible_relations (G : Type u) [Group G] :
    (∀ H : Subgroup G, Equivalence (fun x y : G => x⁻¹ * y ∈ H) ∧
      ∀ x y z : G, x⁻¹ * y ∈ H → (z * x)⁻¹ * (z * y) ∈ H) ∧
    (∀ S : Set G, Equivalence (fun x y : G => x⁻¹ * y ∈ S) → ∃ H : Subgroup G, (H : Set G) = S) ∧
    (∀ s : Setoid G, (∀ x y z : G, s x y → s (z * x) (z * y)) →
      (∃! H : Subgroup G, ∀ x y : G, s x y ↔ x⁻¹ * y ∈ H) ∧
      ∀ H : Subgroup G, (∀ x y : G, s x y ↔ x⁻¹ * y ∈ H) →
        (H : Set G) = {x | s 1 x} ∧
        (∀ x : G, {y | s x y} = (fun h => x * h) '' (H : Set G)) ∧
        ((∀ x y z : G, s x y → s (x * z) (y * z)) ↔ H.Normal)) ∧
    (∃ e : {s : Setoid G // ∀ x y z : G, s x y → s (z * x) (z * y)} ≃ Subgroup G,
      ∀ s x y, s.1 x y ↔ x⁻¹ * y ∈ e s) := by
  have partA : ∀ H : Subgroup G, Equivalence (fun x y : G => x⁻¹ * y ∈ H) ∧
      ∀ x y z : G, x⁻¹ * y ∈ H → (z * x)⁻¹ * (z * y) ∈ H := by
    intro H
    refine ⟨⟨fun x => by simp, fun {x y} h => ?_, fun {x y z} h k => ?_⟩, fun x y z h => ?_⟩
    · simpa [mul_inv_rev] using inv_mem h
    · simpa [mul_assoc] using mul_mem h k
    · have e : (z * x)⁻¹ * (z * y) = x⁻¹ * y := by group
      rw [e]; exact h
  have partS : ∀ S : Set G, Equivalence (fun x y : G => x⁻¹ * y ∈ S) →
      ∃ H : Subgroup G, (H : Set G) = S := by
    intro S hS
    have one : (1 : G) ∈ S := by simpa using hS.refl 1
    have inv : ∀ a ∈ S, a⁻¹ ∈ S := by
      intro a ha
      have h : (1 : G)⁻¹ * a ∈ S := by simpa using ha
      simpa using hS.symm h
    have mul : ∀ a b : G, a ∈ S → b ∈ S → a * b ∈ S := by
      intro a b ha hb
      have h1 : (1 : G)⁻¹ * a ∈ S := by simpa using ha
      have h2 : a⁻¹ * (a * b) ∈ S := by simpa using hb
      simpa using hS.trans h1 h2
    exact ⟨{ carrier := S, one_mem' := one, mul_mem' := fun {a b} => mul a b,
             inv_mem' := fun {a} => inv a }, rfl⟩
  have partB : ∀ s : Setoid G, (∀ x y z : G, s x y → s (z * x) (z * y)) →
      ∃ H : Subgroup G, ∀ x y : G, s x y ↔ x⁻¹ * y ∈ H := by
    intro s hs
    have key : ∀ x y : G, s x y ↔ s 1 (x⁻¹ * y) := by
      intro x y
      constructor
      · intro h
        simpa using hs _ _ x⁻¹ h
      · intro h
        simpa using hs _ _ x h
    have hS : Equivalence (fun x y : G => x⁻¹ * y ∈ {g | s 1 g}) := by
      have e : (fun x y : G => x⁻¹ * y ∈ {g | s 1 g}) = fun x y => s x y := by
        funext x y
        exact propext (key x y).symm
      rw [e]; exact s.iseqv
    obtain ⟨H, hH⟩ := partS _ hS
    refine ⟨H, fun x y => ?_⟩
    rw [key, ← SetLike.mem_coe, hH]
    rfl
  have cls : ∀ s : Setoid G, ∀ H : Subgroup G, (∀ x y : G, s x y ↔ x⁻¹ * y ∈ H) →
      (H : Set G) = {x | s 1 x} := by
    intro s H h
    ext x
    simp [h]
  have uniq : ∀ s : Setoid G, ∀ H H' : Subgroup G, (∀ x y : G, s x y ↔ x⁻¹ * y ∈ H) →
      (∀ x y : G, s x y ↔ x⁻¹ * y ∈ H') → H = H' := by
    intro s H H' h h'
    exact SetLike.coe_injective ((cls s H h).trans (cls s H' h').symm)
  refine ⟨partA, partS, fun s hs => ⟨?_, fun H h => ⟨cls s H h, fun x => ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨H, h⟩ := partB s hs
    exact ⟨H, h, fun H' h' => uniq s H' H h' h⟩
  · ext y
    constructor
    · intro hy
      exact ⟨x⁻¹ * y, (h x y).1 hy, by group⟩
    · rintro ⟨k, hk, rfl⟩
      show s x (x * k)
      rw [h]; simpa using hk
  · constructor
    · intro hr
      refine ⟨fun n hn g => ?_⟩
      have h1 : s 1 n := by rw [h]; simpa using hn
      have h2 := hr _ _ g⁻¹ (hs _ _ g h1)
      rw [h] at h2
      simpa [mul_assoc] using h2
    · intro hN x y z hxy
      rw [h] at hxy ⊢
      have := hN.conj_mem' _ hxy z
      have e : (x * z)⁻¹ * (y * z) = z⁻¹ * (x⁻¹ * y) * z := by group
      rw [e]; exact this
  · choose F hF using partB
    let mk : Subgroup G → {s : Setoid G // ∀ x y z : G, s x y → s (z * x) (z * y)} :=
      fun H => ⟨⟨_, (partA H).1⟩, fun x y z h => (partA H).2 x y z h⟩
    refine ⟨{ toFun := fun s => F s.1 s.2, invFun := mk, left_inv := ?_, right_inv := ?_ },
      fun s x y => hF s.1 s.2 x y⟩
    · intro s
      apply Subtype.ext
      apply Setoid.ext
      intro x y
      exact (hF s.1 s.2 x y).symm
    · intro H
      exact uniq (mk H).1 _ H (hF (mk H).1 (mk H).2) (fun _ _ => Iff.rfl)

/-- x.grp.order.well-defined-map.14.solution -/
theorem index_of_intersection_and_third (G : Type u) [Group G] :
    (∀ H K : Subgroup G, H.index ≠ 0 → K.index ≠ 0 →
      (∃ f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K),
        (∀ g : G, f g = ((g : G ⧸ H), (g : G ⧸ K))) ∧ Function.Injective f) ∧
      (H ⊓ K).index ≠ 0 ∧ (H ⊓ K).index ≤ H.index * K.index ∧
      (Nat.Coprime H.index K.index → (H ⊓ K).index = H.index * K.index)) ∧
    (∀ (N M : Subgroup G) [N.Normal] [M.Normal], N ≤ M →
      ∃ f : G ⧸ N →* G ⧸ M, (∀ g : G, f g = g) ∧ Function.Surjective f ∧
        f.ker = M.map (QuotientGroup.mk' N) ∧
        Nonempty ((G ⧸ N) ⧸ M.map (QuotientGroup.mk' N) ≃* G ⧸ M)) := by
  constructor
  · intro H K hH hK
    let f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) := fun x =>
      (Quotient.map' id (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢; exact hab.1) x,
       Quotient.map' id (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢; exact hab.2) x)
    have hf : ∀ g : G, f g = ((g : G ⧸ H), (g : G ⧸ K)) := fun _ => rfl
    have inj : Function.Injective f := by
      intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          intro e
          rw [hf, hf, Prod.mk.injEq, QuotientGroup.eq, QuotientGroup.eq] at e
          rw [QuotientGroup.eq]
          exact ⟨e.1, e.2⟩
    have : H.FiniteIndex := ⟨hH⟩
    have : K.FiniteIndex := ⟨hK⟩
    have fin : (H ⊓ K).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have le : (H ⊓ K).index ≤ H.index * K.index := by
      rw [Subgroup.index, Subgroup.index, Subgroup.index, ← Nat.card_prod]
      exact Nat.card_le_card_of_injective f inj
    refine ⟨⟨f, hf, inj⟩, fin, le, fun hc => le_antisymm le ?_⟩
    have dH : H.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_left
    have dK : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero fin) (hc.mul_dvd_of_dvd_of_dvd dH dK)
  · intro N M _ _ h
    refine ⟨QuotientGroup.map N M (MonoidHom.id G) h, fun _ => rfl, ?_, ?_,
      ⟨QuotientGroup.quotientQuotientEquivQuotient N M h⟩⟩
    · intro y
      induction y using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
    · ext x
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [MonoidHom.mem_ker]
        have e : QuotientGroup.map N M (MonoidHom.id G) h (g : G ⧸ N) = (g : G ⧸ M) := rfl
        rw [e, QuotientGroup.eq_one_iff]
        constructor
        · intro hg
          exact ⟨g, hg, rfl⟩
        · rintro ⟨m, hm, e'⟩
          have h1 : m⁻¹ * g ∈ N := QuotientGroup.eq.1 e'
          have := mul_mem hm (h h1)
          simpa using this

/-- x.grp.order.well-defined-map.15.solution -/
theorem quotient_universal_property {X : Type u} {Q : Type v} (s : Setoid X) (q : X → Q)
    (hq : ∀ x y, s x y → q x = q y) :
    (Function.Surjective q → (∀ x y, q x = q y → s x y) →
      (∀ (Y : Type w) (f : X → Y), (∀ x y, s x y → f x = f y) → ∃! g : Q → Y, g ∘ q = f) ∧
      ∃! φ : Quotient s ≃ Q, ∀ x, φ (Quotient.mk s x) = q x) ∧
    ((∀ (Y : Type u) (f : X → Y), (∀ x y, s x y → f x = f y) → ∃! g : Q → Y, g ∘ q = f) →
      Function.Surjective q ∧ ∀ x y, q x = q y ↔ s x y) := by
  constructor
  · intro hs hk
    let φ0 : Quotient s → Q := Quotient.lift q hq
    have bij : Function.Bijective φ0 := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | h a =>
          induction b using Quotient.inductionOn with
          | h b => exact fun e => Quotient.sound (hk a b e)
      · intro y
        obtain ⟨x, rfl⟩ := hs y
        exact ⟨Quotient.mk s x, rfl⟩
    let φ : Quotient s ≃ Q := Equiv.ofBijective φ0 bij
    have hφ : ∀ x, φ (Quotient.mk s x) = q x := fun _ => rfl
    constructor
    · intro Y f hf
      refine ⟨fun y => Quotient.lift f hf (φ.symm y), ?_, ?_⟩
      · funext x
        show Quotient.lift f hf (φ.symm (q x)) = f x
        rw [← hφ x, Equiv.symm_apply_apply]
        rfl
      · intro g' hg'
        funext y
        obtain ⟨x, rfl⟩ := hs y
        show g' (q x) = Quotient.lift f hf (φ.symm (q x))
        rw [← hφ x, Equiv.symm_apply_apply, hφ x]
        exact congrFun hg' x
    · refine ⟨φ, hφ, fun ψ hψ => ?_⟩
      apply Equiv.ext
      intro a
      induction a using Quotient.inductionOn with
      | h a => rw [hψ, hφ]
  · intro U
    constructor
    · classical
      intro y
      by_contra hy
      have U2 := U (ULift.{u} Bool) (fun _ => ⟨false⟩) (fun _ _ _ => rfl)
      have h1 : (fun _ : Q => (⟨false⟩ : ULift.{u} Bool)) ∘ q = fun _ => ⟨false⟩ := rfl
      have h2 : (fun z : Q => if ∃ x, q x = z then (⟨false⟩ : ULift.{u} Bool) else ⟨true⟩) ∘ q
          = fun _ => ⟨false⟩ := by
        funext x
        exact ite_eq_left ⟨x, rfl⟩
      have e := congrFun (U2.unique h1 h2) y
      rw [ite_eq_right (fun h => hy h)] at e
      exact absurd (congrArg ULift.down e) (by simp)
    · intro x y
      refine ⟨fun e => ?_, hq x y⟩
      obtain ⟨g, hg, -⟩ := U (Quotient s) (Quotient.mk s) (fun a b h => Quotient.sound h)
      apply Quotient.exact
      have hx := congrFun hg x
      have hy := congrFun hg y
      simp only [Function.comp] at hx hy
      rw [← hx, ← hy, e]

/-- x.grp.order.well-defined-map.16.solution -/
theorem induced_maps_true_false :
    (∀ (X : Type u) (Y : Type v) (Z : Type w) (s : Setoid X) (t : Setoid Y) (r : Setoid Z)
      (f : X → Y) (g : Y → Z) (f' : Quotient s → Quotient t) (g' : Quotient t → Quotient r),
      (∀ x, f' (Quotient.mk s x) = Quotient.mk t (f x)) →
      (∀ y, g' (Quotient.mk t y) = Quotient.mk r (g y)) →
      (∃! h : Quotient s → Quotient r, ∀ x, h (Quotient.mk s x) = Quotient.mk r (g (f x))) ∧
      ∀ x, (g' ∘ f') (Quotient.mk s x) = Quotient.mk r (g (f x))) ∧
    (∀ (X : Type u) (Y : Type v) (s : Setoid X) (f : X → Y), Function.Injective f →
      (∀ x y, s x y → f x = f y) → ∀ x, {y | s x y} = {x}) ∧
    (∃ (s : Setoid ℤ) (f : ℤ → ZMod 2) (fbar : Quotient s → ZMod 2),
      (∀ x y, s x y ↔ (x : ZMod 2) = y) ∧ (∀ x : ℤ, f x = x) ∧
      (∀ x, fbar (Quotient.mk s x) = f x) ∧ Function.Injective fbar ∧ f 0 = f 2 ∧
      ¬ Function.Injective f) ∧
    (∀ (X : Type u) (Y : Type v) (s : Setoid X) (f : X → Y) (fbar : Quotient s → Y),
      (∀ x, fbar (Quotient.mk s x) = f x) →
      (Function.Injective fbar ↔ ∀ x y, s x y ↔ f x = f y) ∧
      (Function.Injective f ↔ Function.Injective fbar ∧ ∀ x y, s x y → x = y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z s t r f g f' g' hf hg
    have comp : ∀ x, (g' ∘ f') (Quotient.mk s x) = Quotient.mk r (g (f x)) := by
      intro x
      simp only [Function.comp, hf, hg]
    refine ⟨⟨g' ∘ f', comp, fun h hh => ?_⟩, comp⟩
    funext a
    induction a using Quotient.inductionOn with
    | h a => rw [hh, comp]
  · intro X Y s f hf hc x
    ext y
    constructor
    · intro h
      exact (hf (hc x y h)).symm
    · rintro rfl
      exact s.refl _
  · let f : ℤ → ZMod 2 := fun x => x
    have h02 : f 0 = f 2 := by
      show ((0 : ℤ) : ZMod 2) = ((2 : ℤ) : ZMod 2)
      decide
    refine ⟨Setoid.ker f, f, Quotient.lift f (fun _ _ h => h), fun _ _ => Iff.rfl, fun _ => rfl,
      fun _ => rfl, ?_, h02, fun h => ?_⟩
    · intro a b
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b => exact fun e => Quotient.sound e
    · exact absurd (h h02) (by decide)
  · intro X Y s f fbar hf
    have wd : ∀ x y, s x y → f x = f y := by
      intro x y h
      rw [← hf, ← hf, Quotient.sound h]
    have inj : Function.Injective fbar ↔ ∀ x y, s x y ↔ f x = f y := by
      constructor
      · intro h x y
        refine ⟨wd x y, fun e => Quotient.exact (h ?_)⟩
        rw [hf, hf, e]
      · intro h a b
        induction a using Quotient.inductionOn with
        | h a =>
          induction b using Quotient.inductionOn with
          | h b =>
            intro e
            rw [hf, hf] at e
            exact Quotient.sound ((h a b).2 e)
    refine ⟨inj, ?_, ?_⟩
    · intro h
      refine ⟨inj.2 fun x y => ⟨wd x y, fun e => ?_⟩, fun x y e => h (wd x y e)⟩
      rw [h e]
    · rintro ⟨h1, h2⟩ x y e
      exact h2 x y ((inj.1 h1 x y).2 e)

end Arche.Lessons.Sol.L2.B34
