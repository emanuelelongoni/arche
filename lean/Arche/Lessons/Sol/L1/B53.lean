import Mathlib

/-! Certificates for worked solutions in the lessons on cosets: index, normal subgroups, Poincaré. -/

namespace Arche.Lessons.Sol.L1.B53

open Equiv Equiv.Perm Subgroup DihedralGroup
open scoped Pointwise

/-! ### Helpers -/

lemma coe_closure_pair {G : Type*} [Group G] [DecidableEq G] (x y : G) (F : Finset G)
    (h1 : (1 : G) ∈ F) (hx : x ∈ F) (hy : y ∈ F) (hm : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F)
    (hi : ∀ a ∈ F, a⁻¹ ∈ F) (hw : ∀ a ∈ F, ∃ i j : Fin 6, a = x ^ (i : ℕ) * y ^ (j : ℕ)) :
    (closure {x, y} : Set G) = F := by
  apply Set.Subset.antisymm
  · let K : Subgroup G :=
      { carrier := F
        one_mem' := h1
        mul_mem' := fun ha hb => hm _ ha _ hb
        inv_mem' := fun ha => hi _ ha }
    have : closure {x, y} ≤ K := by
      rw [closure_le]
      rintro z (rfl | rfl)
      · exact hx
      · exact hy
    exact this
  · intro a ha
    obtain ⟨i, j, rfl⟩ := hw a ha
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _) (pow_mem (Subgroup.subset_closure (by simp)) _)

lemma coe_zpowers_finset {G : Type*} [Group G] [DecidableEq G] (x : G) (F : Finset G)
    (h1 : (1 : G) ∈ F) (hx : x ∈ F) (hm : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F)
    (hi : ∀ a ∈ F, a⁻¹ ∈ F) (hw : ∀ a ∈ F, ∃ i : Fin 6, a = x ^ (i : ℕ)) :
    (zpowers x : Set G) = F := by
  rw [zpowers_eq_closure, ← Set.pair_eq_singleton]
  refine coe_closure_pair x x F h1 hx hx hm hi (fun a ha => ?_)
  obtain ⟨i, hi⟩ := hw a ha
  exact ⟨i, 0, by simpa using hi⟩

/-! ### Exercise: left transversals -/

/-- x.grp.cosets.index.15.solution -/
theorem transversal_products :
    (∃ (H : Subgroup (Perm (Fin 3))) (S T : Set (Perm (Fin 3))),
      H = zpowers (swap 0 1) ∧
      S = {1, swap 0 2, (finRotate 3)⁻¹} ∧ T = {1, swap 0 1} ∧
      (H : Set (Perm (Fin 3))) = T ∧
      (∀ g, ∃! s, s ∈ S ∧ s⁻¹ * g ∈ H) ∧
      swap 0 1 * swap 0 2 = 1 * (finRotate 3)⁻¹ ∧
      swap 0 1 * (finRotate 3)⁻¹ = 1 * swap (0 : Fin 3) 2 ∧
      (T * S).ncard = 4 ∧ Nat.card (Perm (Fin 3)) = 6 ∧
      (¬ ∀ g : Perm (Fin 3), ∃! x, x ∈ T * S ∧ x⁻¹ * g ∈ (⊥ : Subgroup (Perm (Fin 3)))) ∧
      swap (0 : Fin 3) 2 * ((finRotate 3)⁻¹)⁻¹ ∈ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (S : Set G),
      (∀ g, ∃! s, s ∈ S ∧ s⁻¹ * g ∈ H) →
      ((∀ g : G, ∃! p : G × G, p.1 ∈ H ∧ p.2 ∈ S ∧ p.1 * p.2 = g) ↔
        (∀ g : G, ∃! s, s ∈ S ∧ s * g⁻¹ ∈ H))) := by
  classical
  constructor
  · have hH : (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) =
        (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set _) :=
      coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hmem : ∀ x : Perm (Fin 3), x ∈ zpowers (swap (0 : Fin 3) 1) ↔
        x ∈ ({1, swap 0 1} : Finset (Perm (Fin 3))) := fun x => by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]
    have hTS : ({1, swap 0 1} : Set (Perm (Fin 3))) * {1, swap 0 2, (finRotate 3)⁻¹} =
        ((({1, swap 0 1} : Finset (Perm (Fin 3))) *
          {1, swap 0 2, (finRotate 3)⁻¹} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      push_cast; rfl
    refine ⟨_, _, _, rfl, rfl, rfl, by rw [hH]; push_cast; rfl, ?_, by decide, by decide,
      ?_, ?_, ?_, (hmem _).2 (by decide)⟩
    · intro g
      have key : ∀ g : Perm (Fin 3),
          ∃ s ∈ ({1, swap 0 2, (finRotate 3)⁻¹} : Finset (Perm (Fin 3))),
          s⁻¹ * g ∈ ({1, swap 0 1} : Finset (Perm (Fin 3))) ∧
          ∀ t ∈ ({1, swap 0 2, (finRotate 3)⁻¹} : Finset (Perm (Fin 3))),
            t⁻¹ * g ∈ ({1, swap 0 1} : Finset (Perm (Fin 3))) → t = s := by decide
      obtain ⟨s, hs, h1, h2⟩ := key g
      refine ⟨s, ⟨by simpa using hs, (hmem _).2 h1⟩, fun t ht => ?_⟩
      exact h2 t (by simpa using ht.1) ((hmem _).1 ht.2)
    · rw [hTS, Set.ncard_coe_finset]; decide
    · rw [Nat.card_eq_fintype_card]; decide
    · intro h
      obtain ⟨x, ⟨hx, hb⟩, -⟩ := h (swap 1 2)
      rw [Subgroup.mem_bot, inv_mul_eq_one] at hb
      rw [hb, hTS, Finset.mem_coe] at hx
      revert hx; decide
  · intro G _ H S _
    constructor
    · intro h g
      obtain ⟨⟨t, s⟩, ⟨ht, hs, hp⟩, -⟩ := h g
      simp only at ht hs hp
      refine ⟨s, ⟨hs, ?_⟩, ?_⟩
      · rw [← hp]; simpa [mul_inv_rev] using ht
      · rintro s' ⟨hs', h'⟩
        obtain ⟨p, -, hu⟩ := h s'
        have h1 := hu (1, s') ⟨one_mem _, hs', one_mul _⟩
        have h2 := hu (s' * s⁻¹, s) ⟨?_, hs, by simp⟩
        · exact (Prod.ext_iff.1 (h1.trans h2.symm)).2
        · have : s' * s⁻¹ = (s' * g⁻¹) * t := by rw [← hp]; group
          show s' * s⁻¹ ∈ H
          rw [this]; exact mul_mem h' ht
    · intro h g
      obtain ⟨s, ⟨hs, hm⟩, hu⟩ := h g
      have hgs : g * s⁻¹ ∈ H := by simpa [mul_inv_rev] using inv_mem hm
      refine ⟨(g * s⁻¹, s), ⟨hgs, hs, by simp⟩, ?_⟩
      rintro ⟨t', s'⟩ ⟨ht', hs', hp⟩
      simp only at ht' hs' hp
      have : s' = s := hu s' ⟨hs', by
        have : s' * g⁻¹ = t'⁻¹ := by rw [← hp]; group
        rw [this]; exact inv_mem ht'⟩
      subst this
      rw [← hp]; simp

/-! ### Exercise: subgroups of S₃ -/

lemma finsets_s3 : ∀ F : Finset (Perm (Fin 3)), (1 : Perm (Fin 3)) ∈ F →
    (∀ a ∈ F, ∀ b ∈ F, a * b ∈ F) →
    F ∈ ([{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2},
      {1, finRotate 3, finRotate 3 * finRotate 3}, Finset.univ] :
      List (Finset (Perm (Fin 3)))) := by
  decide +kernel

lemma nodup_s3 : ([{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2},
    {1, finRotate 3, finRotate 3 * finRotate 3}, Finset.univ] :
    List (Finset (Perm (Fin 3)))).Nodup := by decide

/-- x.grp.cosets.normal-subgroups.01.solution -/
theorem subgroups_s3 :
    let L : List (Subgroup (Perm (Fin 3))) :=
      [⊥, zpowers (swap 0 1), zpowers (swap 0 2), zpowers (swap 1 2),
        zpowers (finRotate 3), ⊤];
    L.Nodup ∧ (∀ H : Subgroup (Perm (Fin 3)), H ∈ L) ∧
    zpowers (finRotate 3) = alternatingGroup (Fin 3) ∧
    (∀ H : Subgroup (Perm (Fin 3)), H.Normal ↔
      H = ⊥ ∨ H = zpowers (finRotate 3) ∨ H = ⊤) := by
  classical
  intro L
  have h01 : (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) =
      (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 : (zpowers (swap (0 : Fin 3) 2) : Set (Perm (Fin 3))) =
      (({1, swap 0 2} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : (zpowers (swap (1 : Fin 3) 2) : Set (Perm (Fin 3))) =
      (({1, swap 1 2} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : (zpowers (finRotate 3) : Set (Perm (Fin 3))) =
      (({1, finRotate 3, finRotate 3 * finRotate 3} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb : ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) =
      (({1} : Finset (Perm (Fin 3))) : Set _) := by simp
  have ht : ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) =
      ((Finset.univ : Finset (Perm (Fin 3))) : Set _) := by simp
  have eq_of : ∀ (H K : Subgroup (Perm (Fin 3))) (F : Finset (Perm (Fin 3))),
      (K : Set (Perm (Fin 3))) = F → (∀ x, x ∈ H ↔ x ∈ F) → H = K := by
    intro H K F hK h
    ext x; rw [h x, ← SetLike.mem_coe (p := K), hK, Finset.mem_coe]
  have all : ∀ H : Subgroup (Perm (Fin 3)), H ∈ L := by
    intro H
    have key := finsets_s3
    have hF : ∀ x, x ∈ H ↔ x ∈ Finset.univ.filter (· ∈ H) := by simp
    have := key (Finset.univ.filter (· ∈ H)) (by simp [one_mem]) (by
      intro a ha b hb
      rw [← hF] at ha hb ⊢; exact mul_mem ha hb)
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons,
      List.mem_singleton] at this
    simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rcases this with h | h | h | h | h | h <;> rw [h] at hF
    · exact Or.inl (eq_of _ _ _ hb hF)
    · exact Or.inr (Or.inl (eq_of _ _ _ h01 hF))
    · exact Or.inr (Or.inr (Or.inl (eq_of _ _ _ h02 hF)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of _ _ _ h12 hF))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of _ _ _ h3 hF)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of _ _ _ ht hF)))))
  have nodup : L.Nodup := by
    let f : Subgroup (Perm (Fin 3)) → Finset (Perm (Fin 3)) :=
      fun H => Finset.univ.filter (· ∈ H)
    have hf : ∀ (H : Subgroup (Perm (Fin 3))) (F : Finset (Perm (Fin 3))),
        (H : Set (Perm (Fin 3))) = F → f H = F := by
      intro H F h
      ext x
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← SetLike.mem_coe, h, Finset.mem_coe]
    have : L.map f = [{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2},
        {1, finRotate 3, finRotate 3 * finRotate 3}, Finset.univ] := by
      simp only [L, List.map_cons, List.map_nil, hf _ _ h01, hf _ _ h02, hf _ _ h12, hf _ _ h3,
        hf _ _ hb, hf _ _ ht]
    exact List.Nodup.of_map f (this ▸ nodup_s3)
  have alt : zpowers (finRotate 3) = alternatingGroup (Fin 3) := by
    refine (eq_of _ _ _ h3 (fun x => ?_)).symm
    rw [mem_alternatingGroup]; revert x; decide
  refine ⟨nodup, all, alt, fun H => ⟨fun hn => ?_, ?_⟩⟩
  · have refl : ∀ (s g : Perm (Fin 3)) (K : Subgroup (Perm (Fin 3))),
        (K : Set (Perm (Fin 3))) = (({1, s} : Finset (Perm (Fin 3))) : Set _) →
        g * s * g⁻¹ ∉ ({1, s} : Finset (Perm (Fin 3))) → H = K → False := by
      intro s g K hK hg e
      subst e
      apply hg
      have hs : s ∈ H := by rw [← SetLike.mem_coe, hK]; simp
      have := hn.conj_mem s hs g
      rwa [← SetLike.mem_coe, hK, Finset.mem_coe] at this
    have := all H
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h
    · exact Or.inl h
    · exact (refl _ (swap 0 2) _ h01 (by decide) h).elim
    · exact (refl _ (swap 0 1) _ h02 (by decide) h).elim
    · exact (refl _ (swap 0 1) _ h12 (by decide) h).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · infer_instance
    · rw [alt]; infer_instance
    · infer_instance

/-! ### Exercise: conjugation-stable generating sets -/

lemma normal_closure_of_conj {G : Type*} [Group G] (C : Set G)
    (h : ∀ g : G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) : (closure C).Normal := by
  refine ⟨fun n hn g => ?_⟩
  induction hn using closure_induction with
  | mem x hx => exact Subgroup.subset_closure (h g x hx)
  | one => simp
  | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
  | inv a _ ha => simpa [mul_assoc] using inv_mem ha

/-- x.grp.cosets.normal-subgroups.10.solution -/
theorem conj_stable :
    (∀ (G : Type*) [Group G],
      (∀ C : Set G, (∀ g : G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) → (closure C).Normal) ∧
      (∀ n : ℕ, 1 ≤ n → (closure {x : G | orderOf x = n}).Normal) ∧
      (closure {y : G | ∃ x : G, x ^ 2 = y}).Normal) ∧
    ({y : Perm (Fin 4) | ∃ x, x ^ 2 = y} = (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) ∧
      closure {y : Perm (Fin 4) | ∃ x, x ^ 2 = y} = alternatingGroup (Fin 4)) ∧
    ((∀ a b c : Fin 4, [a, b, c].Nodup →
        [a, b, c].formPerm ^ 2 = [a, c, b].formPerm) ∧
      swap (0 : Fin 4) 1 * swap 2 3 = [0, 2, 1, 3].formPerm ^ 2 ∧
      swap (0 : Fin 4) 2 * swap 1 3 = [0, 1, 2, 3].formPerm ^ 2 ∧
      swap (0 : Fin 4) 3 * swap 1 2 = [0, 1, 3, 2].formPerm ^ 2) ∧
    (closure {y : DihedralGroup 4 | ∃ x, x ^ 2 = y} = zpowers (r 2) ∧
      closure {x : DihedralGroup 4 | orderOf x = 2} = ⊤) := by
  refine ⟨fun G _ => ⟨fun C h => normal_closure_of_conj C h, fun n _ => ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply normal_closure_of_conj
    intro g c hc
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply] at this
    simpa [this] using hc
  · apply normal_closure_of_conj
    rintro g c ⟨x, rfl⟩
    exact ⟨g * x * g⁻¹, conj_pow⟩
  · have h : {y : Perm (Fin 4) | ∃ x, x ^ 2 = y} =
        (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) := by
      ext y
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_alternatingGroup]
      revert y; decide
    exact ⟨h, by rw [h, closure_eq]⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · constructor
    · apply le_antisymm
      · rw [closure_le]
        rintro y ⟨x, rfl⟩
        have key : ∀ x : DihedralGroup 4, x ^ 2 = 1 ∨ x ^ 2 = r 2 := by decide
        rcases key x with h | h
        · rw [h]; exact one_mem _
        · rw [h]; exact mem_zpowers _
      · rw [zpowers_le]
        exact Subgroup.subset_closure ⟨r 1, by decide⟩
    · rw [eq_top_iff]
      intro x _
      have hs : ∀ i : ZMod 4, sr i ∈ closure {x : DihedralGroup 4 | orderOf x = 2} := by
        intro i
        apply Subgroup.subset_closure
        show orderOf (sr i) = 2
        exact orderOf_sr i
      have h1 : (r 1 : DihedralGroup 4) ∈ closure {x : DihedralGroup 4 | orderOf x = 2} := by
        have := mul_mem (hs 0) (hs 1)
        simpa using this
      have hr : ∀ i : ZMod 4, r i ∈ closure {x : DihedralGroup 4 | orderOf x = 2} := by
        intro i
        have := pow_mem h1 i.val
        rwa [r_one_pow, ZMod.natCast_zmod_val] at this
      cases x with
      | r i => exact hr i
      | sr i => exact hs i

/-! ### Exercise: checking normality on generators -/

lemma rotations_mem {n : ℕ} {x : DihedralGroup n} (hx : x ∈ zpowers (r 1 : DihedralGroup n)) :
    ∃ i : ZMod n, x = r i := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
  exact ⟨k, r_one_zpow k⟩

lemma normal_of_le_rotations {n : ℕ} (K : Subgroup (DihedralGroup n))
    (hK : K ≤ zpowers (r 1)) : K.Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨i, rfl⟩ := rotations_mem (hK hx)
  cases g with
  | r j =>
    have : r j * r i * (r j)⁻¹ = r i := by
      rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
    rwa [this]
  | sr j =>
    have : sr j * r i * (sr j)⁻¹ = (r i)⁻¹ := by
      rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
    rw [this]; exact inv_mem hx

def affine : Subgroup (Perm ℚ) where
  carrier := {f | ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β}
  one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun q => by rw [Perm.mul_apply, hf, hg]; ring⟩
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun q => ?_⟩
    apply f.injective
    rw [show f (f⁻¹ q) = q from f.apply_symm_apply q, hf]
    field_simp; ring

def translations : Subgroup (Perm ℚ) where
  carrier := {f | ∃ β : ℚ, ∀ q, f q = q + β}
  one_mem' := ⟨0, fun q => by simp⟩
  mul_mem' := by
    rintro f g ⟨b, hf⟩ ⟨d, hg⟩
    exact ⟨d + b, fun q => by rw [Perm.mul_apply, hf, hg]; ring⟩
  inv_mem' := by
    rintro f ⟨b, hf⟩
    refine ⟨-b, fun q => ?_⟩
    apply f.injective
    rw [show f (f⁻¹ q) = q from f.apply_symm_apply q, hf]; ring

def gens : Set (Perm ℚ) :=
  {f | (∃ β : ℚ, f = Equiv.addRight β) ∨ ∃ (α : ℚ) (h : α ≠ 0), f = Equiv.mulLeft₀ α h}

lemma conj_translation (β b : ℚ) :
    Equiv.addRight β * Equiv.addRight b * (Equiv.addRight β)⁻¹ = (Equiv.addRight b : Perm ℚ) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext q; simp [Perm.mul_apply]; ring

lemma conj_scaling (α b : ℚ) (h : α ≠ 0) :
    Equiv.mulLeft₀ α h * Equiv.addRight b * (Equiv.mulLeft₀ α h)⁻¹ =
      (Equiv.addRight (α * b) : Perm ℚ) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext q; simp [Perm.mul_apply]; ring

lemma mem_translations (f : Perm ℚ) : f ∈ translations ↔ ∃ β : ℚ, f = Equiv.addRight β := by
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, Equiv.ext hb⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, fun q => rfl⟩

/-- x.grp.cosets.normal-subgroups.13.solution -/
theorem generators_normality :
    (∀ n : ℕ, ∀ K : Subgroup (DihedralGroup n), K ≤ zpowers (r 1) → K.Normal) ∧
    (closure gens = affine ∧
      (∀ t ∈ gens, ∀ x ∈ translations, t * x * t⁻¹ ∈ translations) ∧
      (∀ t ∈ gens, t⁻¹ ∈ gens) ∧
      (∀ β b : ℚ, Equiv.addRight β * Equiv.addRight b * (Equiv.addRight β)⁻¹ =
        (Equiv.addRight b : Perm ℚ)) ∧
      (∀ (α b : ℚ) (h : α ≠ 0),
        Equiv.mulLeft₀ α h * Equiv.addRight b * (Equiv.mulLeft₀ α h)⁻¹ =
          (Equiv.addRight (α * b) : Perm ℚ)) ∧
      ¬ IsOfFinOrder (Equiv.mulLeft₀ (2 : ℚ) two_ne_zero) ∧
      Infinite translations ∧
      (∀ f g : Perm ℚ, ∀ α β γ δ : ℚ, α ≠ 0 → (∀ q, f q = α * q + β) →
        (∀ q, g q = γ * q + δ) → (f⁻¹ * g ∈ translations ↔ α = γ)) ∧
      (translations.subgroupOf affine).index = 0 ∧
      (translations.subgroupOf affine).Normal) := by
  have hclos : closure gens = affine := by
    apply le_antisymm
    · rw [closure_le]
      rintro f (⟨b, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨1, b, one_ne_zero, fun q => by simp⟩
      · exact ⟨a, 0, ha, fun q => by simp⟩
    · rintro f ⟨a, b, ha, hf⟩
      have : f = Equiv.addRight b * Equiv.mulLeft₀ a ha := by
        ext q; simp [Perm.mul_apply, hf]
      rw [this]
      exact mul_mem (Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)) (Subgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩))
  have hconj : ∀ t ∈ gens, ∀ x ∈ translations, t * x * t⁻¹ ∈ translations := by
    rintro t (⟨b, rfl⟩ | ⟨a, ha, rfl⟩) x hx <;> obtain ⟨c, rfl⟩ := (mem_translations x).1 hx
    · rw [conj_translation]; exact (mem_translations _).2 ⟨_, rfl⟩
    · rw [conj_scaling]; exact (mem_translations _).2 ⟨_, rfl⟩
  have hinv : ∀ t ∈ gens, t⁻¹ ∈ gens := by
    rintro t (⟨b, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine Or.inl ⟨-b, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      ext q; simp [Perm.mul_apply]
    · refine Or.inr ⟨a⁻¹, inv_ne_zero ha, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      ext q; simp [Perm.mul_apply, ha]
  have hcoset : ∀ f g : Perm ℚ, ∀ α β γ δ : ℚ, α ≠ 0 → (∀ q, f q = α * q + β) →
      (∀ q, g q = γ * q + δ) → (f⁻¹ * g ∈ translations ↔ α = γ) := by
    intro f g α β γ δ hα hf hg
    have key : ∀ q, f ((f⁻¹ * g) q) = γ * q + δ := fun q => by
      rw [Perm.mul_apply, show f (f⁻¹ (g q)) = g q from f.apply_symm_apply _, hg]
    constructor
    · rintro ⟨c, hc⟩
      have h0 := key 0
      have h1 := key 1
      rw [hc, hf] at h0 h1
      linear_combination h1 - h0
    · rintro rfl
      refine ⟨(δ - β) / α, fun q => f.injective ?_⟩
      rw [key, hf]; field_simp; ring
  have hN : translations ≤ affine := by
    rintro f ⟨b, hf⟩
    exact ⟨1, b, one_ne_zero, fun q => by rw [hf]; ring⟩
  refine ⟨fun n K hK => normal_of_le_rotations K hK, hclos, hconj, hinv, conj_translation,
    conj_scaling, ?_, ?_, hcoset, ?_, ?_⟩
  · rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    have h2 : ∀ k : ℕ, (Equiv.mulLeft₀ (2 : ℚ) two_ne_zero ^ k) 1 = 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ']; rfl
    have := h2 n
    rw [h] at this
    have h3 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    rw [Perm.one_apply] at this
    rw [← this] at h3
    exact lt_irrefl _ h3
  · refine Infinite.of_injective
      (fun b : ℚ => (⟨Equiv.addRight b, (mem_translations _).2 ⟨b, rfl⟩⟩ : translations))
      (fun a b h => ?_)
    have := congrArg (fun f : translations => (f : Perm ℚ) 0) h
    simpa using this
  · have hmem : ∀ a : ℚˣ, Equiv.mulLeft₀ (a : ℚ) a.ne_zero ∈ affine :=
      fun a => ⟨a, 0, a.ne_zero, fun q => by simp⟩
    have : Infinite ℚˣ := by
      refine Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℚ) + 1) (by positivity))
        (fun a b h => ?_)
      simpa using congrArg Units.val h
    have : Infinite (affine ⧸ translations.subgroupOf affine) := by
      refine Infinite.of_injective
        (fun a : ℚˣ => (QuotientGroup.mk (⟨_, hmem a⟩ : affine) :
          affine ⧸ translations.subgroupOf affine)) (fun a b h => ?_)
      rw [QuotientGroup.eq, mem_subgroupOf] at h
      exact Units.ext ((hcoset _ _ (a : ℚ) 0 (b : ℚ) 0 a.ne_zero (fun q => by simp)
        (fun q => by simp)).1 h)
    exact Nat.card_eq_zero_of_infinite
  · refine ⟨fun x hx g => ?_⟩
    rw [mem_subgroupOf] at hx ⊢
    have hg : (g : Perm ℚ) ∈ closure gens := by rw [hclos]; exact g.2
    have : ∀ g ∈ closure gens, ∀ x ∈ translations, g * x * g⁻¹ ∈ translations := by
      intro g hg
      induction hg using closure_induction_left with
      | one => simp
      | mul_left a ha b _ ih =>
        intro x hx
        simpa [mul_assoc] using hconj a ha _ (ih x hx)
      | inv_mul_cancel a ha b _ ih =>
        intro x hx
        simpa [mul_assoc] using hconj _ (hinv a ha) _ (ih x hx)
    simpa using this _ hg _ hx

/-! ### Exercise: a proper inclusion of a conjugate -/

lemma conj_lt {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom < H) : Infinite H ∧ ¬ IsOfFinOrder g := by
  constructor
  · by_contra hf
    rw [not_infinite_iff_finite] at hf
    exact h.ne (eq_of_le_of_card_ge h.le (card_map_of_injective (MulAut.conj g).injective).ge)
  · intro hg
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    have comp : ∀ j : ℕ, H.map (MulAut.conj (g ^ (j + 1))).toMonoidHom =
        (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj (g ^ j)).toMonoidHom := by
      intro j
      rw [map_map]; congr 1
      ext x; simp [pow_succ, mul_assoc]
    have chain : ∀ j : ℕ, H.map (MulAut.conj (g ^ (j + 1))).toMonoidHom ≤
        H.map (MulAut.conj g).toMonoidHom := by
      intro j
      induction j with
      | zero => rw [zero_add, pow_one]
      | succ j ih =>
        refine le_trans ?_ ih
        rw [comp (j + 1)]
        exact map_mono h.le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := chain j
    rw [hk1] at this
    have e : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
      ext x; simp [mem_map]
    rw [e] at this
    exact absurd h (not_lt_of_ge this)

def fixNeg : Subgroup (Perm ℤ) where
  carrier := {h | ∀ n : ℤ, n < 0 → h n = n}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb n hn => by rw [Perm.mul_apply, hb n hn, ha n hn]
  inv_mem' := fun {a} ha n hn => by
    apply a.injective
    rw [show a (a⁻¹ n) = n from a.apply_symm_apply n, ha n hn]

/-- x.grp.cosets.normal-subgroups.14.solution -/
theorem strict_conjugate :
    (let g : Perm ℤ := Equiv.addRight 1;
      (∀ x ∈ fixNeg.map (MulAut.conj g).toMonoidHom, ∀ n : ℤ, n ≤ 0 → x n = n) ∧
      fixNeg.map (MulAut.conj g).toMonoidHom < fixNeg) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G),
      H.map (MulAut.conj g).toMonoidHom < H → Infinite H ∧ ¬ IsOfFinOrder g) := by
  refine ⟨?_, fun G _ H g h => conj_lt H g h⟩
  intro g
  have hfix : ∀ x ∈ fixNeg.map (MulAut.conj g).toMonoidHom, ∀ n : ℤ, n ≤ 0 → x n = n := by
    rintro x ⟨h, hh, rfl⟩ n hn
    have e : g⁻¹ n = n - 1 := by
      apply g.injective
      rw [show g (g⁻¹ n) = n from g.apply_symm_apply n]
      simp [g]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
      Perm.mul_apply, e]
    rw [hh (n - 1) (by omega)]
    simp [g]
  refine ⟨hfix, lt_of_le_of_ne ?_ ?_⟩
  · intro x hx n hn
    exact hfix x hx n hn.le
  · intro e
    have hs : swap (0 : ℤ) 1 ∈ fixNeg := fun n hn =>
      swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [← e] at hs
    have := hfix _ hs 0 le_rfl
    simp at this

/-! ### Exercise: find the flaw -/

lemma conj_gen_le {G : Type*} [Group G] (S : Set G) (t : G)
    (h : ∀ s ∈ S, t * s * t⁻¹ ∈ closure S) :
    (closure S).map (MulAut.conj t).toMonoidHom = closure ((MulAut.conj t) '' S) ∧
    (closure S).map (MulAut.conj t).toMonoidHom ≤ closure S := by
  have e : (closure S).map (MulAut.conj t).toMonoidHom = closure ((MulAut.conj t) '' S) := by
    rw [MonoidHom.map_closure]; rfl
  refine ⟨e, ?_⟩
  rw [e, closure_le]
  rintro x ⟨s, hs, rfl⟩
  exact h s hs

lemma normal_of_both {G : Type*} [Group G] (T : Set G) (hT : closure T = ⊤) (N : Subgroup G)
    (h1 : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N) (h2 : ∀ t ∈ T, ∀ n ∈ N, t⁻¹ * n * t ∈ N) :
    N.Normal := by
  have : ∀ g ∈ closure T, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g hg
    induction hg using closure_induction_left with
    | one => simp
    | mul_left a ha b _ ih =>
      intro n hn
      simpa [mul_assoc] using h1 a ha _ (ih n hn)
    | inv_mul_cancel a ha b _ ih =>
      intro n hn
      simpa [mul_assoc] using h2 a ha _ (ih n hn)
  exact ⟨fun n hn g => this g (hT ▸ mem_top g) n hn⟩

lemma inv_conj_of_eq {G : Type*} [Group G] (N : Subgroup G) (t : G)
    (h : N ≤ N.map (MulAut.conj t).toMonoidHom) : ∀ n ∈ N, t⁻¹ * n * t ∈ N := by
  intro n hn
  obtain ⟨m, hm, e⟩ := h hn
  have : t⁻¹ * n * t = m := by
    rw [← e]; simp [mul_assoc]
  rwa [this]

/-- x.grp.cosets.normal-subgroups.15.solution -/
theorem find_the_flaw :
    (∀ (G : Type*) [Group G] (T S : Set G), closure T = ⊤ →
      (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ closure S) →
      let N := closure S;
      let M : Set G := {g | ∀ n ∈ N, g * n * g⁻¹ ∈ N};
      (∀ t ∈ T, N.map (MulAut.conj t).toMonoidHom = closure ((MulAut.conj t) '' S) ∧
        N.map (MulAut.conj t).toMonoidHom ≤ N) ∧
      ((1 : G) ∈ M ∧ ∀ g ∈ M, ∀ h ∈ M, g * h ∈ M) ∧
      (∀ g ∈ M, N ≤ N.map (MulAut.conj g⁻¹).toMonoidHom) ∧
      ((∀ g ∈ M, g⁻¹ ∈ M) → N.Normal) ∧
      (Finite G → N.Normal) ∧ (Finite N → N.Normal) ∧ (N.index ≠ 0 → N.Normal) ∧
      ((∀ t ∈ T, t⁻¹ ∈ T) → N.Normal)) ∧
    (∃ a b : Perm ℚ, (∀ q, a q = 2 * q) ∧ (∀ q, b q = q + 1) ∧
      let G := closure ({a, b} : Set (Perm ℚ));
      ∃ a' b' : G, (a' : Perm ℚ) = a ∧ (b' : Perm ℚ) = b ∧
        closure ({a', b'} : Set G) = ⊤ ∧
        a' * b' * a'⁻¹ = b' ^ 2 ∧ b' * b' * b'⁻¹ = b' ∧
        (∀ t ∈ ({a', b'} : Set G), ∀ s ∈ ({b'} : Set G), t * s * t⁻¹ ∈ closure ({b'} : Set G)) ∧
        (∀ q, ((a'⁻¹ * b' * a' : G) : Perm ℚ) q = q + 1 / 2) ∧
        a'⁻¹ * b' * a' ∉ zpowers b' ∧
        (∀ n ∈ zpowers b', a' * n * a'⁻¹ ∈ zpowers b') ∧
        ¬ (∀ n ∈ zpowers b', a'⁻¹ * n * (a'⁻¹)⁻¹ ∈ zpowers b') ∧
        ¬ (zpowers b').Normal) := by
  constructor
  · intro G _ T S hT h N M
    have h1 : ∀ t ∈ T, N.map (MulAut.conj t).toMonoidHom = closure ((MulAut.conj t) '' S) ∧
        N.map (MulAut.conj t).toMonoidHom ≤ N := fun t ht => conj_gen_le S t (h t ht)
    have hTM : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N :=
      fun t ht n hn => (h1 t ht).2 ⟨n, hn, rfl⟩
    have h2 : (1 : G) ∈ M ∧ ∀ g ∈ M, ∀ h ∈ M, g * h ∈ M := by
      refine ⟨fun n hn => by simpa using hn, fun g hg k hk n hn => ?_⟩
      simpa [mul_assoc] using hg _ (hk n hn)
    have h3 : ∀ g ∈ M, N ≤ N.map (MulAut.conj g⁻¹).toMonoidHom := by
      intro g hg n hn
      exact ⟨g * n * g⁻¹, hg n hn, by simp [mul_assoc]⟩
    have both : (∀ t ∈ T, N ≤ N.map (MulAut.conj t).toMonoidHom) → N.Normal :=
      fun hh => normal_of_both T hT N hTM (fun t ht => inv_conj_of_eq N t (hh t ht))
    have hfin : Finite N → N.Normal := by
      intro _
      refine both (fun t ht => ?_)
      exact (eq_of_le_of_card_ge (h1 t ht).2
        (card_map_of_injective (MulAut.conj t).injective).ge).ge
    refine ⟨h1, h2, h3, ?_, fun _ => hfin inferInstance, hfin, ?_, ?_⟩
    · intro hi
      refine normal_of_both T hT N hTM (fun t ht n hn => ?_)
      simpa using hi t (hTM t ht) n hn
    · intro hidx
      refine both (fun t ht => ?_)
      have e : (N.map (MulAut.conj t).toMonoidHom).index = N.index :=
        index_map_of_bijective (f := (MulAut.conj t).toMonoidHom) (MulAut.conj t).bijective N
      have := relIndex_mul_index (h1 t ht).2
      rw [e] at this
      have r1 : (N.map (MulAut.conj t).toMonoidHom).relIndex N = 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hidx) (by rw [this, one_mul])
      exact relIndex_eq_one.1 r1
    · intro hc
      refine normal_of_both T hT N hTM (fun t ht n hn => ?_)
      simpa using hTM _ (hc t ht) n hn
  · refine ⟨Equiv.mulLeft₀ 2 two_ne_zero, Equiv.addRight 1, fun _ => rfl, fun _ => rfl, ?_⟩
    intro G
    let a' : G := ⟨Equiv.mulLeft₀ 2 two_ne_zero, subset_closure (by simp)⟩
    let b' : G := ⟨Equiv.addRight 1, subset_closure (by simp)⟩
    have htop : closure ({a', b'} : Set G) = ⊤ := by
      have := closure_closure_coe_preimage
        (k := ({Equiv.mulLeft₀ (2 : ℚ) two_ne_zero, Equiv.addRight 1} : Set (Perm ℚ)))
      convert this using 2
      ext ⟨x, hx⟩
      simp [a', b', Subtype.ext_iff]
    have hab : a' * b' * a'⁻¹ = b' ^ 2 := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Subtype.ext
      ext q
      simp [a', b', pow_two, Perm.mul_apply]; ring
    have hhalf : ∀ q, ((a'⁻¹ * b' * a' : G) : Perm ℚ) q = q + 1 / 2 := by
      intro q
      apply (a' : Perm ℚ).injective
      have : (a' : Perm ℚ) (((a'⁻¹ * b' * a' : G) : Perm ℚ) q) =
          ((a' * (a'⁻¹ * b' * a') : G) : Perm ℚ) q := rfl
      rw [this, show a' * (a'⁻¹ * b' * a') = b' * a' by group]
      show 2 * q + 1 = 2 * (q + 1 / 2)
      ring
    have hnot : a'⁻¹ * b' * a' ∉ zpowers b' := by
      intro hm
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hm
      have hz : ∀ k : ℤ, ((b' ^ k : G) : Perm ℚ) 0 = (k : ℚ) := by
        intro k
        have : ((b' ^ k : G) : Perm ℚ) = (Equiv.addRight (1 : ℚ)) ^ k := rfl
        rw [this, Equiv.zsmul_addRight (1 : ℚ) k]
        simp
      have h0 := hhalf 0
      rw [← hk, hz] at h0
      have : (2 * k : ℤ) = 1 := by
        have : (2 : ℚ) * k = 1 := by rw [h0]; norm_num
        exact_mod_cast this
      omega
    have haM : ∀ n ∈ zpowers b', a' * n * a'⁻¹ ∈ zpowers b' := by
      intro n hn
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
      rw [← conj_zpow, hab]
      exact zpow_mem (pow_mem (mem_zpowers _) _) _
    have hnot' : ¬ (∀ n ∈ zpowers b', a'⁻¹ * n * (a'⁻¹)⁻¹ ∈ zpowers b') := by
      intro h
      apply hnot
      simpa using h b' (mem_zpowers _)
    refine ⟨a', b', rfl, rfl, htop, hab, by group, ?_, hhalf, hnot, haM, hnot', ?_⟩
    · rintro t (rfl | rfl) s rfl
      · rw [hab]; exact pow_mem (Subgroup.subset_closure rfl) _
      · rw [mul_inv_cancel_right]; exact Subgroup.subset_closure rfl
    · intro hn
      apply hnot
      simpa using hn.conj_mem b' (mem_zpowers _) a'⁻¹

/-! ### Exercise: normal subgroups of dihedral groups -/

/-- The parity character `r i ↦ i`, `sr i ↦ i - e`, for `n` even. -/
def parityHom (n : ℕ) (h : 2 ∣ n) (e : ZMod n) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (i - e))
  map_one' := by
    show Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) 0) = 1
    simp
  map_mul' x y := by
    have key : ∀ a b : ZMod 2, a - b = b + a ∧ a - b = a + b := by decide
    cases x <;> cases y <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      apply Multiplicative.toAdd.injective <;>
      simp only [toAdd_mul, toAdd_ofAdd, map_add, map_sub]
    · rename_i i j
      linear_combination (key (ZMod.castHom h (ZMod 2) j) (ZMod.castHom h (ZMod 2) i)).1
        - (key (ZMod.castHom h (ZMod 2) e) 0).1 * 0
        + (key 0 (ZMod.castHom h (ZMod 2) e)).1 * 0
    · ring
    · rename_i i j
      have := (key (ZMod.castHom h (ZMod 2) j) (ZMod.castHom h (ZMod 2) i)).2
      have h2 : (2 : ZMod 2) = 0 := by decide
      linear_combination (-(ZMod.castHom h (ZMod 2) i) + ZMod.castHom h (ZMod 2) e) * h2

lemma sr_conj {n : ℕ} (k j : ZMod n) : r j * sr k * (r j)⁻¹ = sr (k - 2 * j) := by
  rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring

lemma rot_subgroup {n : ℕ} (K : Subgroup (DihedralGroup n)) (hK : K ≤ zpowers (r 1)) :
    ∃ m : ℕ, m ∣ n ∧ K = zpowers (r (m : ZMod n)) := by
  let A : AddSubgroup ℤ :=
    { carrier := {k | r (k : ZMod n) ∈ K}
      zero_mem' := by
        show r ((0 : ℤ) : ZMod n) ∈ K
        rw [Int.cast_zero, r_zero]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        show r ((a + b : ℤ) : ZMod n) ∈ K
        rw [Int.cast_add, ← r_mul_r]; exact mul_mem ha hb
      neg_mem' := fun {a} ha => by
        show r ((-a : ℤ) : ZMod n) ∈ K
        rw [Int.cast_neg, ← inv_r]; exact inv_mem ha }
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top A).1 inferInstance
  have hA : ∀ k : ℤ, r (k : ZMod n) ∈ K ↔ (a.natAbs : ℤ) ∣ k := by
    intro k
    show k ∈ A ↔ _
    rw [← ha, AddSubgroup.mem_zmultiples_iff, Int.natAbs_dvd]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by rw [smul_eq_mul, mul_comm]⟩
  have hn : (a.natAbs : ℤ) ∣ n := by
    refine (hA n).1 ?_
    rw [Int.cast_natCast, ZMod.natCast_self, r_zero]; exact one_mem _
  have hm : r ((a.natAbs : ℕ) : ZMod n) ∈ K := by
    have := (hA a.natAbs).2 dvd_rfl
    rwa [Int.cast_natCast] at this
  refine ⟨a.natAbs, by exact_mod_cast hn, le_antisymm ?_ (by rwa [zpowers_le])⟩
  intro x hx
  obtain ⟨i, rfl⟩ := rotations_mem (hK hx)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨c, rfl⟩ := (hA k).1 hx
  refine mem_zpowers_iff.2 ⟨c, ?_⟩
  have : (r ((a.natAbs : ℕ) : ZMod n)) = (r 1) ^ (a.natAbs : ℤ) := by
    rw [r_one_zpow, Int.cast_natCast]
  rw [this, ← zpow_mul, r_one_zpow]

lemma r_one_mem_top {n : ℕ} (N : Subgroup (DihedralGroup n)) (k : ZMod n)
    (h1 : r 1 ∈ N) (hk : sr k ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hr : ∀ i : ZMod n, r i ∈ N := by
    intro i
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective i
    rw [← r_one_zpow]; exact zpow_mem h1 _
  cases x with
  | r i => exact hr i
  | sr i =>
    have : sr i = sr k * r (i - k) := by rw [sr_mul_r]; congr 1; ring
    rw [this]; exact mul_mem hk (hr _)

lemma refl_mem {n : ℕ} (N : Subgroup (DihedralGroup n)) (hN : N.Normal) (k : ZMod n)
    (hk : sr k ∈ N) (j : ZMod n) : sr (k + 2 * j) ∈ N := by
  have := hN.conj_mem _ hk (r (-j))
  rw [sr_conj] at this
  have e : k - 2 * -j = k + 2 * j := by ring
  rwa [e] at this

lemma r_two_mem {n : ℕ} (N : Subgroup (DihedralGroup n)) (hN : N.Normal) (k : ZMod n)
    (hk : sr k ∈ N) : r 2 ∈ N := by
  have := mul_mem hk (refl_mem N hN k hk 1)
  rw [sr_mul_sr] at this
  have e : k + 2 * 1 - k = 2 := by ring
  rwa [e] at this

lemma int_eq_two_mul_add (c : ℤ) (n : ℕ) :
    (c : ZMod n) = 2 * ((c / 2 : ℤ) : ZMod n) + ((c % 2 : ℤ) : ZMod n) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod c 2]
  push_cast; ring

lemma ker_parity {n : ℕ} (h : 2 ∣ n) (e : ZMod n) :
    (parityHom n h e).ker = closure {r 2, sr e} := by
  have hz : ∀ i : ZMod n, ZMod.castHom h (ZMod 2) i = 0 → ∃ j : ZMod n, i = 2 * j := by
    intro i hi
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective i
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    obtain ⟨d, rfl⟩ := hi
    exact ⟨d, by push_cast; ring⟩
  have h2 : (r 2 : DihedralGroup n) ∈ closure {r 2, sr e} := Subgroup.subset_closure (by simp)
  have he : (sr e : DihedralGroup n) ∈ closure {r 2, sr e} := Subgroup.subset_closure (by simp)
  have heven : ∀ j : ZMod n, r (2 * j) ∈ closure {r 2, sr e} := by
    intro j
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective j
    have : (r (2 * (c : ZMod n))) = (r 2) ^ c := by
      have h' : (r 2 : DihedralGroup n) = (r 1) ^ (2 : ℤ) := by rw [r_one_zpow]; norm_num
      rw [h', ← zpow_mul, r_one_zpow]; push_cast; ring_nf
    rw [this]; exact zpow_mem h2 _
  apply le_antisymm
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    cases x with
    | r i =>
      obtain ⟨j, rfl⟩ := hz i (Multiplicative.ofAdd.injective hx)
      exact heven j
    | sr i =>
      obtain ⟨j, hj⟩ := hz (i - e) (Multiplicative.ofAdd.injective hx)
      have : sr i = sr e * r (2 * j) := by rw [sr_mul_r, ← hj]; congr 1; ring
      rw [this]; exact mul_mem he (heven j)
  · rw [closure_le]
    rintro x (rfl | rfl)
    · show Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) 2) = 1
      rw [map_ofNat]; decide
    · show Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (e - e)) = 1
      rw [sub_self, map_zero]; rfl

lemma normal_dn_classify {n : ℕ} (hn : 3 ≤ n) (N : Subgroup (DihedralGroup n)) :
    N.Normal ↔ (∃ m : ℕ, m ∣ n ∧ N = zpowers (r (m : ZMod n))) ∨ N = ⊤ ∨
      (Even n ∧ (N = closure {r 2, sr 0} ∨ N = closure {r 2, r 1 * sr 0})) := by
  have hrs : (r 1 * sr 0 : DihedralGroup n) = sr (-1) := by rw [r_mul_sr, zero_sub]
  rw [hrs]
  constructor
  swap
  · rintro (⟨m, -, rfl⟩ | rfl | ⟨he, h | h⟩)
    · apply normal_of_le_rotations
      rw [zpowers_le]
      refine mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [r_one_zpow, Int.cast_natCast]
    · infer_instance
    · rw [h, ← ker_parity he.two_dvd]; infer_instance
    · rw [h, ← ker_parity he.two_dvd]; infer_instance
  intro hN
  by_cases hrot : N ≤ zpowers (r 1)
  · exact Or.inl (rot_subgroup N hrot)
  right
  obtain ⟨k, hk⟩ : ∃ k, sr k ∈ N := by
    by_contra hc
    apply hrot
    intro x hx
    cases x with
    | r i =>
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective i
      exact mem_zpowers_iff.2 ⟨c, r_one_zpow c⟩
    | sr i => exact (hc ⟨i, hx⟩).elim
  rcases Nat.even_or_odd n with he | ho
  swap
  · left
    obtain ⟨t, ht⟩ := ho
    have h2 : (2 : ZMod n) * ((t + 1 : ℕ) : ZMod n) = 1 := by
      have : 2 * (t + 1) = n + 1 := by omega
      have := congrArg (fun a : ℕ => (a : ZMod n)) this
      simpa using this
    have h1 := refl_mem N hN k hk ((t + 1 : ℕ) : ZMod n)
    rw [h2] at h1
    refine r_one_mem_top N k ?_ hk
    have := mul_mem hk h1
    rw [sr_mul_sr] at this
    have e : k + 1 - k = 1 := by ring
    rwa [e] at this
  · have h2n := he.two_dvd
    have hr2 := r_two_mem N hN k hk
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective k
    have key : ∀ e : ZMod n, sr e ∈ N → (∃ d : ℤ, (c : ZMod n) = e + 2 * d) →
        N = ⊤ ∨ N = closure {r 2, sr e} := by
      intro e heN _
      by_cases hle : N ≤ (parityHom n h2n e).ker
      · right
        rw [← ker_parity h2n e]
        refine le_antisymm hle ?_
        rw [ker_parity h2n e, closure_le]
        rintro x (rfl | rfl)
        exacts [hr2, heN]
      · left
        rw [not_le_iff_exists_mem_notMem] at hle
        obtain ⟨x, hx, hxk⟩ := hle
        have odd : ∀ i : ZMod n, r i ∈ N → ZMod.castHom h2n (ZMod 2) i ≠ 0 → N = ⊤ := by
          intro i hi hi0
          obtain ⟨d, rfl⟩ := ZMod.intCast_surjective i
          rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi0
          have hd : d = 2 * (d / 2) + 1 := by omega
          have h2d : r (2 * ((d / 2 : ℤ) : ZMod n)) ∈ N := by
            have h' : (r (2 * ((d / 2 : ℤ) : ZMod n)) : DihedralGroup n) = (r 2) ^ (d / 2) := by
              have h'' : (r 2 : DihedralGroup n) = (r 1) ^ (2 : ℤ) := by
                rw [r_one_zpow]; norm_num
              rw [h'', ← zpow_mul, r_one_zpow]; push_cast; ring_nf
            rw [h']; exact zpow_mem hr2 _
          refine r_one_mem_top N e ?_ heN
          have := mul_mem (inv_mem h2d) hi
          rw [inv_r, r_mul_r] at this
          have e1 : -(2 * ((d / 2 : ℤ) : ZMod n)) + (d : ZMod n) = 1 := by
            have := congrArg (fun a : ℤ => (a : ZMod n)) hd
            push_cast at this
            linear_combination this
          rwa [e1] at this
        cases x with
        | r i =>
          exact odd i hx (fun h0 => hxk (by
            show Multiplicative.ofAdd (ZMod.castHom h2n (ZMod 2) i) = 1
            rw [h0]; rfl))
        | sr i =>
          have := mul_mem heN hx
          rw [sr_mul_sr] at this
          exact odd _ this (fun h0 => hxk (by
            show Multiplicative.ofAdd (ZMod.castHom h2n (ZMod 2) (i - e)) = 1
            rw [h0]; rfl))
    have hc := int_eq_two_mul_add c n
    rcases Int.emod_two_eq_zero_or_one c with h0 | h1
    · have e0 : sr (0 : ZMod n) ∈ N := by
        have := refl_mem N hN _ hk (-((c / 2 : ℤ) : ZMod n))
        have e : (c : ZMod n) + 2 * -((c / 2 : ℤ) : ZMod n) = 0 := by
          rw [h0, Int.cast_zero] at hc; linear_combination hc
        rwa [e] at this
      rcases key 0 e0 ⟨c / 2, by rw [h0, Int.cast_zero] at hc; linear_combination hc⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨he, Or.inl h⟩
    · have e1 : sr (-1 : ZMod n) ∈ N := by
        have := refl_mem N hN _ hk (-((c / 2 : ℤ) : ZMod n) - 1)
        have e : (c : ZMod n) + 2 * (-((c / 2 : ℤ) : ZMod n) - 1) = -1 := by
          rw [h1, Int.cast_one] at hc; linear_combination hc
        rwa [e] at this
      rcases key (-1) e1 ⟨c / 2 + 1, by
        rw [h1, Int.cast_one] at hc; push_cast; linear_combination hc⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨he, Or.inr h⟩

lemma orderOf_r_dvd {n m : ℕ} [NeZero n] (h : m ∣ n) :
    orderOf (r (m : ZMod n)) = n / m := by
  rw [orderOf_r, ZMod.val_natCast, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_eq_right h]

lemma count_normal {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} =
      n.divisors.card + if Even n then 3 else 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let R : Finset (Subgroup (DihedralGroup n)) :=
    n.divisors.image (fun m : ℕ => zpowers (r (m : ZMod n)))
  have hR : R.card = n.divisors.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    rw [Finset.mem_coe, Nat.mem_divisors] at ha hb
    have := congrArg (fun K : Subgroup (DihedralGroup n) => Nat.card K) hab
    simp only [Nat.card_zpowers, orderOf_r_dvd ha.1, orderOf_r_dvd hb.1] at this
    have h1 := Nat.div_div_self ha.1 ha.2
    have h2 := Nat.div_div_self hb.1 hb.2
    rw [← h1, ← h2, this]
  have hsr : ∀ (e : ZMod n), ∀ K : Subgroup (DihedralGroup n), sr e ∈ K → K ∉ R := by
    intro e K he hK
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hK
    have : zpowers (r (m : ZMod n)) ≤ zpowers (r 1) := by
      rw [zpowers_le]
      exact mem_zpowers_iff.2 ⟨m, by rw [r_one_zpow, Int.cast_natCast]⟩
    obtain ⟨i, hi⟩ := rotations_mem (this he)
    cases hi
  have htop : ⊤ ∉ R := hsr 0 ⊤ (mem_top _)
  have iff : ∀ N : Subgroup (DihedralGroup n), N.Normal ↔
      N ∈ (if Even n then insert (closure {r 2, sr 0}) (insert (closure {r 2, r 1 * sr 0})
        (insert ⊤ R)) else insert ⊤ R) := by
    intro N
    rw [normal_dn_classify hn]
    have hmem : (∃ m : ℕ, m ∣ n ∧ N = zpowers (r (m : ZMod n))) ↔ N ∈ R := by
      simp only [R, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, ⟨hm, by omega⟩, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm.1, rfl⟩
    rw [hmem]
    split_ifs with he
    · simp only [Finset.mem_insert, he, true_and]; tauto
    · simp only [Finset.mem_insert, he, false_and, or_false]; tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight iff), Nat.card_eq_fintype_card, Fintype.card_coe]
  split_ifs with he
  swap
  · rw [Finset.card_insert_of_notMem htop, hR]
  have h2n := he.two_dvd
  have hrs : (r 1 * sr 0 : DihedralGroup n) = sr (-1) := by rw [r_mul_sr, zero_sub]
  rw [hrs, ← ker_parity h2n, ← ker_parity h2n]
  have h1ne : (-1 : ZMod 2) ≠ 0 := by decide
  have hnot : ∀ e : ZMod n, (parityHom n h2n e).ker ≠ ⊤ := by
    intro e h
    have : (r 1 : DihedralGroup n) ∈ (parityHom n h2n e).ker := h ▸ mem_top _
    have h' : ZMod.castHom h2n (ZMod 2) 1 = 0 := Multiplicative.ofAdd.injective this
    rw [map_one] at h'
    exact one_ne_zero h'
  have hmemk : ∀ e : ZMod n, sr e ∈ (parityHom n h2n e).ker := by
    intro e
    rw [ker_parity]; exact Subgroup.subset_closure (by simp)
  have hne : (parityHom n h2n 0).ker ≠ (parityHom n h2n (-1)).ker := by
    intro h
    have : sr (-1 : ZMod n) ∈ (parityHom n h2n 0).ker := h ▸ hmemk (-1)
    have h' : ZMod.castHom h2n (ZMod 2) (-1 - 0) = 0 := Multiplicative.ofAdd.injective this
    rw [sub_zero, map_neg, map_one] at h'
    exact h1ne h'
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem htop, hR]
  · rw [Finset.mem_insert, not_or]
    exact ⟨hnot _, hsr _ _ (hmemk _)⟩
  · rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨hne, hnot _, hsr _ _ (hmemk _)⟩

/-- x.grp.cosets.normal-subgroups.18.solution -/
theorem normal_dn :
    (∀ N : Subgroup (DihedralGroup 3), N.Normal ↔ N = ⊥ ∨ N = zpowers (r 1) ∨ N = ⊤) ∧
    (∀ N : Subgroup (DihedralGroup 4), N.Normal ↔ N = ⊥ ∨ N = zpowers (r 2) ∨
      N = zpowers (r 1) ∨ N = closure {r 2, sr 0} ∨ N = closure {r 2, r 1 * sr 0} ∨ N = ⊤) ∧
    (∀ N : Subgroup (DihedralGroup 5), N.Normal ↔ N = ⊥ ∨ N = zpowers (r 1) ∨ N = ⊤) ∧
    (∀ N : Subgroup (DihedralGroup 6), N.Normal ↔ N = ⊥ ∨ N = zpowers (r 3) ∨
      N = zpowers (r 2) ∨ N = zpowers (r 1) ∨ N = closure {r 2, sr 0} ∨
      N = closure {r 2, r 1 * sr 0} ∨ N = ⊤) ∧
    (Nat.card {N : Subgroup (DihedralGroup 3) // N.Normal} = 3 ∧
      Nat.card {N : Subgroup (DihedralGroup 4) // N.Normal} = 6 ∧
      Nat.card {N : Subgroup (DihedralGroup 5) // N.Normal} = 3 ∧
      Nat.card {N : Subgroup (DihedralGroup 6) // N.Normal} = 7) ∧
    (∀ n : ℕ, 3 ≤ n →
      (∀ N : Subgroup (DihedralGroup n), N.Normal ↔
        (∃ m : ℕ, m ∣ n ∧ N = zpowers (r (m : ZMod n))) ∨ N = ⊤ ∨
        (Even n ∧ (N = closure {r 2, sr 0} ∨ N = closure {r 2, r 1 * sr 0}))) ∧
      (Odd n → Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = n.divisors.card + 1) ∧
      (Even n → Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = n.divisors.card + 3)) := by
  have z : ∀ n : ℕ, zpowers (r (n : ZMod n)) = ⊥ := by
    intro n
    rw [ZMod.natCast_self, r_zero, zpowers_one_eq_bot]
  have d3 : ∀ m : ℕ, m ∣ 3 ↔ m = 1 ∨ m = 3 := fun m => by
    rw [Nat.dvd_prime (by norm_num)]
  have d5 : ∀ m : ℕ, m ∣ 5 ↔ m = 1 ∨ m = 5 := fun m => by
    rw [Nat.dvd_prime (by norm_num)]
  have d4 : ∀ m : ℕ, m ∣ 4 ↔ m = 1 ∨ m = 2 ∨ m = 4 := fun m => by
    have : m ∣ 4 ↔ m ∈ Nat.divisors 4 := by simp [Nat.mem_divisors]
    rw [this, show Nat.divisors 4 = {1, 2, 4} by decide]; simp
  have d6 : ∀ m : ℕ, m ∣ 6 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := fun m => by
    have : m ∣ 6 ↔ m ∈ Nat.divisors 6 := by simp [Nat.mem_divisors]
    rw [this, show Nat.divisors 6 = {1, 2, 3, 6} by decide]; simp
  have e3 : ¬ Even 3 := by decide
  have e5 : ¬ Even 5 := by decide
  have e4 : Even 4 := by decide
  have e6 : Even 6 := by decide
  have b4 : zpowers (r (4 : ZMod 4)) = ⊥ := by
    rw [show (4 : ZMod 4) = 0 by decide, r_zero, zpowers_one_eq_bot]
  have b6 : zpowers (r (6 : ZMod 6)) = ⊥ := by
    rw [show (6 : ZMod 6) = 0 by decide, r_zero, zpowers_one_eq_bot]
  refine ⟨fun N => ?_, fun N => ?_, fun N => ?_, fun N => ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun n hn => ⟨normal_dn_classify hn, fun ho => ?_, fun he => ?_⟩⟩
  · rw [normal_dn_classify (by norm_num)]
    simp only [d3, or_and_right, exists_or, exists_eq_left, z, e3, false_and, or_false,
      Nat.cast_one]
    tauto
  · rw [normal_dn_classify (by norm_num)]
    simp only [d4, or_and_right, exists_or, exists_eq_left, e4, true_and, Nat.cast_one,
      Nat.cast_ofNat, b4]
    tauto
  · rw [normal_dn_classify (by norm_num)]
    simp only [d5, or_and_right, exists_or, exists_eq_left, z, e5, false_and, or_false,
      Nat.cast_one]
    tauto
  · rw [normal_dn_classify (by norm_num)]
    simp only [d6, or_and_right, exists_or, exists_eq_left, e6, true_and, Nat.cast_one,
      Nat.cast_ofNat, b6]
    tauto
  · rw [count_normal (by norm_num), ite_eq_right e3]; decide
  · rw [count_normal (by norm_num), ite_eq_left e4]; decide
  · rw [count_normal (by norm_num), ite_eq_right e5]; decide
  · rw [count_normal (by norm_num), ite_eq_left e6]; decide
  · rw [count_normal hn, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
  · rw [count_normal hn, ite_eq_left he]

/-! ### Exercise: four pairs in S₄ -/

lemma index_of_coe {G : Type*} [Group G] (H : Subgroup G) (F : Finset G)
    (h : (H : Set G) = F) : H.index * F.card = Nat.card G := by
  have : Nat.card H = F.card := by
    have e : Nat.card H = (H : Set G).ncard := Nat.card_coe_set_eq _
    rw [e, h, Set.ncard_coe_finset]
  rw [← this, mul_comm, card_mul_index]

/-- x.grp.cosets.poincare.02.solution -/
theorem four_pairs :
    let A := alternatingGroup (Fin 4);
    let T := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4);
    let R := zpowers ([0, 1, 2, 3].formPerm : Perm (Fin 4));
    let D := closure ({[0, 1, 2, 3].formPerm, swap 0 2} : Set (Perm (Fin 4)));
    let D' := closure ({[0, 1, 3, 2].formPerm, swap 0 3} : Set (Perm (Fin 4)));
    let V : Set (Perm (Fin 4)) := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
      swap 0 3 * swap 1 2};
    (A.index = 2 ∧ T.index = 4 ∧ R.index = 6 ∧ D.index = 3 ∧ D'.index = 3) ∧
    ((A ⊓ T : Set (Perm (Fin 4))) = {1, [0, 1, 2].formPerm, [0, 2, 1].formPerm} ∧
      (A ⊓ T).index = 8 ∧ (A ⊓ T).index = A.index * T.index ∧
      (A : Set (Perm (Fin 4))) * (T : Set (Perm (Fin 4))) = Set.univ) ∧
    ((R ⊓ T : Set (Perm (Fin 4))) = {1} ∧
      (R ⊓ T).index = 24 ∧ (R ⊓ T).index = R.index * T.index ∧
      (R : Set (Perm (Fin 4))) * (T : Set (Perm (Fin 4))) = Set.univ) ∧
    ((D ⊓ D' : Set (Perm (Fin 4))) = V ∧
      (D ⊓ D').index = 6 ∧ (D ⊓ D').index < D.index * D'.index ∧
      ¬ (D ⊓ D').index ∣ D.index * D'.index ∧
      (D : Set (Perm (Fin 4))) * (D' : Set (Perm (Fin 4))) ≠ Set.univ ∧
      ((D : Set (Perm (Fin 4))) * (D' : Set (Perm (Fin 4)))).ncard = 16) ∧
    ((R ⊓ A : Set (Perm (Fin 4))) = {1, swap 0 2 * swap 1 3} ∧
      (R ⊓ A).index = 12 ∧ (R ⊓ A).index = R.index * A.index ∧
      (R : Set (Perm (Fin 4))) * (A : Set (Perm (Fin 4))) = Set.univ) ∧
    ((R : Set (Perm (Fin 4))) = {1, [0, 1, 2, 3].formPerm, swap 0 2 * swap 1 3,
        [0, 3, 2, 1].formPerm} ∧
      (D' : Set (Perm (Fin 4))) = {1, [0, 1, 3, 2].formPerm, swap 0 3 * swap 1 2,
        [0, 2, 3, 1].formPerm, swap 0 3, swap 1 2, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3}) ∧
    Nat.Coprime 2 4 = False ∧ Nat.Coprime 6 4 = False ∧ Nat.Coprime 6 2 = False := by
  intro A T R D D' V
  let fA : Finset (Perm (Fin 4)) := Finset.univ.filter (fun g => Perm.sign g = 1)
  let fT : Finset (Perm (Fin 4)) := Finset.univ.filter (fun g => g 3 = 3)
  let fR : Finset (Perm (Fin 4)) :=
    Finset.univ.image (fun i : Fin 4 => ([0, 1, 2, 3].formPerm : Perm (Fin 4)) ^ (i : ℕ))
  let fD : Finset (Perm (Fin 4)) :=
    Finset.univ.image (fun p : Fin 4 × Fin 2 =>
      ([0, 1, 2, 3].formPerm : Perm (Fin 4)) ^ (p.1 : ℕ) * swap 0 2 ^ (p.2 : ℕ))
  let fD' : Finset (Perm (Fin 4)) :=
    Finset.univ.image (fun p : Fin 4 × Fin 2 =>
      ([0, 1, 3, 2].formPerm : Perm (Fin 4)) ^ (p.1 : ℕ) * swap 0 3 ^ (p.2 : ℕ))
  have hA : (A : Set (Perm (Fin 4))) = fA := by
    ext g; simp [A, fA, mem_alternatingGroup]
  have hT : (T : Set (Perm (Fin 4))) = fT := by
    ext g; simp [T, fT, MulAction.mem_stabilizer_iff]
  have hR : (R : Set (Perm (Fin 4))) = fR :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hD : (D : Set (Perm (Fin 4))) = fD :=
    coe_closure_pair _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hD' : (D' : Set (Perm (Fin 4))) = fD' :=
    coe_closure_pair _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have idx : ∀ (H : Subgroup (Perm (Fin 4))) (F : Finset (Perm (Fin 4))) (k m : ℕ),
      (H : Set (Perm (Fin 4))) = F → F.card = k → m * k = 24 → 0 < k → H.index = m := by
    intro H F k m h hk hm h0
    have := index_of_coe H F h
    rw [c, hk, ← hm] at this
    exact Nat.eq_of_mul_eq_mul_right h0 this
  have inter : ∀ (H K : Subgroup (Perm (Fin 4))) (F F' : Finset (Perm (Fin 4))),
      (H : Set (Perm (Fin 4))) = F → (K : Set (Perm (Fin 4))) = F' →
      ((H ⊓ K : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) = (F ∩ F' : Finset _) := by
    intro H K F F' h h'
    rw [coe_inf, h, h', Finset.coe_inter]
  have prod : ∀ (H K : Subgroup (Perm (Fin 4))) (F F' : Finset (Perm (Fin 4))),
      (H : Set (Perm (Fin 4))) = F → (K : Set (Perm (Fin 4))) = F' →
      (H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4))) = (F * F' : Finset _) := by
    intro H K F F' h h'
    rw [h, h', Finset.coe_mul]
  have iA : A.index = 2 := idx A fA 12 2 hA (by decide +kernel) rfl (by norm_num)
  have iT : T.index = 4 := idx T fT 6 4 hT (by decide +kernel) rfl (by norm_num)
  have iR : R.index = 6 := idx R fR 4 6 hR (by decide +kernel) rfl (by norm_num)
  have iD : D.index = 3 := idx D fD 8 3 hD (by decide +kernel) rfl (by norm_num)
  have iD' : D'.index = 3 := idx D' fD' 8 3 hD' (by decide +kernel) rfl (by norm_num)
  have i1 : (A ⊓ T).index = 8 :=
    idx _ _ 3 8 (inter _ _ _ _ hA hT) (by decide +kernel) rfl (by norm_num)
  have i2 : (R ⊓ T).index = 24 :=
    idx _ _ 1 24 (inter _ _ _ _ hR hT) (by decide +kernel) rfl (by norm_num)
  have i3 : (D ⊓ D').index = 6 :=
    idx _ _ 4 6 (inter _ _ _ _ hD hD') (by decide +kernel) rfl (by norm_num)
  have i4 : (R ⊓ A).index = 12 :=
    idx _ _ 2 12 (inter _ _ _ _ hR hA) (by decide +kernel) rfl (by norm_num)
  have full : ∀ F : Finset (Perm (Fin 4)), F = Finset.univ → (F : Set (Perm (Fin 4))) = Set.univ :=
    fun F h => by rw [h, Finset.coe_univ]
  have card16 : (fD * fD').card = 16 := by decide +kernel
  have h16 : ((D : Set (Perm (Fin 4))) * (D' : Set (Perm (Fin 4)))).ncard = 16 := by
    rw [prod _ _ _ _ hD hD', Set.ncard_coe_finset, card16]
  refine ⟨⟨iA, iT, iR, iD, iD'⟩, ⟨?_, i1, by rw [i1, iA, iT], ?_⟩,
    ⟨?_, i2, by rw [i2, iR, iT], ?_⟩,
    ⟨?_, i3, by rw [i3, iD, iD']; norm_num, by rw [i3, iD, iD']; norm_num, ?_, h16⟩,
    ⟨?_, i4, by rw [i4, iR, iA], ?_⟩, ⟨?_, ?_⟩, by decide, by decide, by decide⟩
  · rw [← coe_inf, inter _ _ _ _ hA hT]
    rw [show fA ∩ fT = {1, [0, 1, 2].formPerm, [0, 2, 1].formPerm} by decide +kernel]
    push_cast; rfl
  · rw [prod _ _ _ _ hA hT]; exact full _ (by decide +kernel)
  · rw [← coe_inf, inter _ _ _ _ hR hT, show fR ∩ fT = {1} by decide +kernel]
    push_cast; rfl
  · rw [prod _ _ _ _ hR hT]; exact full _ (by decide +kernel)
  · rw [← coe_inf, inter _ _ _ _ hD hD']
    rw [show fD ∩ fD' = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} by
      decide +kernel]
    simp only [V, Finset.coe_insert, Finset.coe_singleton]
  · intro h
    rw [h, Set.ncard_univ, c] at h16
    omega
  · rw [← coe_inf, inter _ _ _ _ hR hA,
      show fR ∩ fA = {1, swap 0 2 * swap 1 3} by decide +kernel]
    push_cast; rfl
  · rw [prod _ _ _ _ hR hA]; exact full _ (by decide +kernel)
  · rw [hR, show fR = {1, [0, 1, 2, 3].formPerm, swap 0 2 * swap 1 3,
        [0, 3, 2, 1].formPerm} by decide +kernel]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  · rw [hD', show fD' = {1, [0, 1, 3, 2].formPerm, swap 0 3 * swap 1 2,
        [0, 2, 3, 1].formPerm, swap 0 3, swap 1 2, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} by
      decide +kernel]
    simp only [Finset.coe_insert, Finset.coe_singleton]

/-! ### Exercise: three subgroups of index two in ℤ × ℤ -/

/-- x.grp.cosets.poincare.03.solution -/
theorem three_parity :
    ∀ H K L : AddSubgroup (ℤ × ℤ), (∀ p, p ∈ H ↔ 2 ∣ p.1) → (∀ p, p ∈ K ↔ 2 ∣ p.2) →
      (∀ p, p ∈ L ↔ 2 ∣ p.1 + p.2) →
      (H.index = 2 ∧ K.index = 2 ∧ L.index = 2) ∧
      ((H ⊓ K).index = 4 ∧ (H ⊓ L).index = 4 ∧ (K ⊓ L).index = 4) ∧
      (H ⊓ K ⊓ L).index = 4 ∧
      ((H ⊓ K).index = H.index * K.index ∧ (H ⊓ L).index = H.index * L.index ∧
        (K ⊓ L).index = K.index * L.index ∧
        (H ⊓ K ⊓ L).index < H.index * K.index * L.index) ∧
      ((H ⊓ K) ⊔ L = L ∧ L ≠ ⊤) ∧ (H ⊔ K = ⊤ ∧ H ⊔ L = ⊤ ∧ K ⊔ L = ⊤) := by
  intro H K L hH hK hL
  have two : ∀ (M : AddSubgroup (ℤ × ℤ)) (f : ℤ × ℤ → ℤ), (∀ p, p ∈ M ↔ 2 ∣ f p) →
      (∀ p q, f (p + q) = f p + f q) → ∀ a, f a = 1 → M.index = 2 := by
    intro M f hM hadd a ha
    rw [AddSubgroup.index_eq_two_iff]
    refine ⟨a, fun b => ?_⟩
    rw [hM, hM, hadd, ha]
    simp only [xor_iff_not_iff]
    omega
  have h2H : H.index = 2 := two H (fun p => p.1) hH (fun _ _ => rfl) (1, 0) rfl
  have h2K : K.index = 2 := two K (fun p => p.2) hK (fun _ _ => rfl) (0, 1) rfl
  have h2L : L.index = 2 := two L (fun p => p.1 + p.2) hL
    (fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring) (1, 0) rfl
  let φ : ℤ × ℤ →+ ZMod 2 × ZMod 2 :=
    (Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 2))
  have hφ : Function.Surjective φ := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨(x, y), rfl⟩
  have hker : ∀ p : ℤ × ℤ, p ∈ φ.ker ↔ 2 ∣ p.1 ∧ 2 ∣ p.2 := by
    intro p
    rw [AddMonoidHom.mem_ker, Prod.ext_iff]
    exact and_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2) (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)
  have h4 : φ.ker.index = 4 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hφ,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]
  have e1 : H ⊓ K = φ.ker := by
    ext p; rw [AddSubgroup.mem_inf, hH, hK, hker]
  have e2 : H ⊓ L = φ.ker := by
    ext p; rw [AddSubgroup.mem_inf, hH, hL, hker]; omega
  have e3 : K ⊓ L = φ.ker := by
    ext p; rw [AddSubgroup.mem_inf, hK, hL, hker]; omega
  have e4 : H ⊓ K ⊓ L = φ.ker := by
    rw [e1]; apply inf_eq_left.2
    intro p hp
    rw [hker] at hp; rw [hL]; omega
  have sup : ∀ (M N : AddSubgroup (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, ∃ a ∈ M, ∃ b ∈ N, a + b = p) → M ⊔ N = ⊤ := by
    intro M N h
    rw [eq_top_iff]
    intro p _
    exact AddSubgroup.mem_sup.2 (h p)
  refine ⟨⟨h2H, h2K, h2L⟩, ⟨by rw [e1, h4], by rw [e2, h4], by rw [e3, h4]⟩, by rw [e4, h4],
    ⟨by rw [e1, h4, h2H, h2K], by rw [e2, h4, h2H, h2L], by rw [e3, h4, h2K, h2L],
      by rw [e4, h4, h2H, h2K, h2L]; norm_num⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply sup_eq_right.2
    intro p hp
    rw [AddSubgroup.mem_inf, hH, hK] at hp; rw [hL]; omega
  · intro h
    rw [h] at h2L
    simp at h2L
  · refine sup H K (fun p => ⟨(0, p.2), (hH _).2 (dvd_zero _), (p.1, 0), (hK _).2 (dvd_zero _), ?_⟩)
    ext <;> simp
  · refine sup H L (fun p => ⟨(0, p.2 + p.1), (hH _).2 (dvd_zero _), (p.1, -p.1),
      (hL _).2 (by simp), ?_⟩)
    ext <;> simp
  · refine sup K L (fun p => ⟨(p.1 + p.2, 0), (hK _).2 (dvd_zero _), (-p.2, p.2),
      (hL _).2 (by simp), ?_⟩)
    ext <;> simp

/-! ### Exercise: true or false about indices -/

/-- x.grp.cosets.poincare.04.solution -/
theorem four_statements :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ≠ 0 ∧ Nat.lcm H.index K.index ∣ (H ⊓ K).index) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      (H ⊓ K).index ≤ H.index * K.index ↔
        Nat.card H * Nat.card K ≤ Nat.card G * Nat.card (H ⊓ K : Subgroup G)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index ≠ 0 → Infinite K →
      Infinite (H ⊓ K : Subgroup G)) ∧
    ((∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 4 → K.index = 6 →
        (H ⊓ K).index = 12 ∨ (H ⊓ K).index = 24) ∧
      ((AddSubgroup.zmultiples (4 : ℤ)).index = 4 ∧ (AddSubgroup.zmultiples (6 : ℤ)).index = 6 ∧
        (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ)).index = 12) ∧
      (let H : AddSubgroup (ℤ × ℤ) := (AddSubgroup.zmultiples (4 : ℤ)).prod ⊤;
        let K : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples (6 : ℤ));
        H.index = 4 ∧ K.index = 6 ∧ (H ⊓ K).index = 24)) := by
  have lcm_dvd : ∀ (G : Type _) [Group G] (H K : Subgroup G),
      Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
    fun G _ H K => Nat.lcm_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)
  refine ⟨fun G _ H K hH hK => ⟨index_inf_ne_zero hH hK,
    Nat.lcm_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ H K
    have h1 := card_mul_index H
    have h2 := card_mul_index K
    have h3 := card_mul_index (H ⊓ K)
    have pa : 0 < Nat.card H := Nat.card_pos
    have pb : 0 < Nat.card K := Nat.card_pos
    have pc : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
    have pg : 0 < Nat.card G := Nat.card_pos
    generalize Nat.card H = a, Nat.card K = b, Nat.card (H ⊓ K : Subgroup G) = c,
      Nat.card G = g, H.index = i, K.index = j, (H ⊓ K).index = k at *
    have P : 0 < a * b * c := by positivity
    have e1 : a * b * c * k = g * (a * b) := by rw [← h3]; ring
    have e2 : a * b * c * (i * j) = g * (g * c) := by
      have : a * b * c * (i * j) = (a * i) * (b * j) * c := by ring
      rw [this, h1, h2]; ring
    rw [← Nat.mul_le_mul_left_iff P, e1, e2, Nat.mul_le_mul_left_iff pg]
  · intro G _ H K hH hK
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have : Finite (H.subgroupOf K) := by
      refine Finite.of_injective (β := (H ⊓ K : Subgroup G))
        (fun x => ⟨((x : K) : G), x.2, (x : K).2⟩) (fun a b h => ?_)
      have := congrArg (fun y : (H ⊓ K : Subgroup G) => (y : G)) h
      exact Subtype.ext (Subtype.ext this)
    have h1 := card_mul_index (H.subgroupOf K)
    have h2 : (H.subgroupOf K).index ≠ 0 := fun h0 => hH (by
      have hr : H.relIndex K = 0 := h0
      by_contra hc
      have : H.FiniteIndex := ⟨hc⟩
      exact (FiniteIndex.index_ne_zero (H := H.subgroupOf K)) h0)
    rw [Nat.card_eq_zero_of_infinite (α := K)] at h1
    rcases Nat.mul_eq_zero.1 h1 with h | h
    · exact absurd h Nat.card_pos.ne'
    · exact h2 h
  · intro G _ H K hH hK
    have h1 := lcm_dvd G H K
    rw [hH, hK, show Nat.lcm 4 6 = 12 by decide] at h1
    have h2 : (H ⊓ K).index ≠ 0 := index_inf_ne_zero (by omega) (by omega)
    have h3 : (H ⊓ K).index ≤ 4 * 6 := by
      exact index_inf_le.trans (le_of_eq (by rw [hH, hK]))
    obtain ⟨c, hc⟩ := h1
    omega
  · refine ⟨by simp [Int.index_zmultiples], by simp [Int.index_zmultiples], ?_⟩
    have : AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (6 : ℤ) =
        AddSubgroup.zmultiples (12 : ℤ) := by
      ext x
      simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
      omega
    rw [this]; simp [Int.index_zmultiples]
  · intro H K
    have e : H ⊓ K = (AddSubgroup.zmultiples (4 : ℤ)).prod (AddSubgroup.zmultiples (6 : ℤ)) := by
      ext p; simp [H, K, AddSubgroup.mem_prod]
    refine ⟨by simp [H, AddSubgroup.index_prod, Int.index_zmultiples],
      by simp [K, AddSubgroup.index_prod, Int.index_zmultiples], ?_⟩
    rw [e]; simp [AddSubgroup.index_prod, Int.index_zmultiples]

/-! ### Exercise: which indices occur -/

lemma s3_pair : (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
    let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
    H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6) := by
  intro H K
  have c : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have idx : ∀ x : Perm (Fin 3), orderOf x = 2 → (zpowers x).index = 3 := by
    intro x hx
    have := card_mul_index (zpowers x)
    rw [Nat.card_zpowers, hx, c] at this
    omega
  have h01 : (H : Set (Perm (Fin 3))) = (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 : (K : Set (Perm (Fin 3))) = (({1, swap 0 2} : Finset (Perm (Fin 3))) : Set _) :=
    coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inf.1 hx
    rw [← SetLike.mem_coe, h01, Finset.mem_coe] at h1
    rw [← SetLike.mem_coe, h02, Finset.mem_coe] at h2
    rw [mem_bot]
    have key : ∀ x : Perm (Fin 3), x ∈ ({1, swap 0 1} : Finset (Perm (Fin 3))) →
        x ∈ ({1, swap 0 2} : Finset (Perm (Fin 3))) → x = 1 := by decide
    exact key x h1 h2
  refine ⟨e, idx _ (orderOf_eq_prime (by decide) (by decide)),
    idx _ (orderOf_eq_prime (by decide) (by decide)), by rw [e, index_bot, c]⟩

/-- x.grp.cosets.poincare.05.solution -/
theorem which_indices :
    (∃ H K : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)),
      H = (⊤ : Subgroup _).prod ⊥ ∧ K = (⊥ : Subgroup _).prod ⊤ ∧
      Nat.card H = 3 ∧ Nat.card K = 3 ∧ H ⊓ K = ⊥ ∧
      H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 9) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → K.index = 3 →
      (H ⊓ K).index = 6 ∧ (H ⊓ K).index ≠ 3) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      H ≠ K ∧ Nat.card H = 2 ∧ Nat.card K = 2 ∧ H ⊓ K = ⊥ ∧
      H.index = 2 ∧ K.index = 2 ∧ (H ⊓ K).index = 4) ∧
    (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
      let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
      H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → K.index = 4 →
      (H ⊓ K).index ≠ 6) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 3 →
      ((H ⊓ K).index = 3 → H = K) ∧
      ((H ⊓ K).index = 3 ∨ (H ⊓ K).index = 6 ∨ (H ⊓ K).index = 9)) ∧
    (∃ H : Subgroup (Perm (Fin 3)), H.index = 3 ∧ (H ⊓ H).index = 3) := by
  have prodcase : ∀ (n : ℕ) [NeZero n],
      let H : Subgroup (Multiplicative (ZMod n) × Multiplicative (ZMod n)) :=
        (⊤ : Subgroup _).prod ⊥;
      let K : Subgroup (Multiplicative (ZMod n) × Multiplicative (ZMod n)) :=
        (⊥ : Subgroup _).prod ⊤;
      Nat.card H = n ∧ Nat.card K = n ∧ H ⊓ K = ⊥ ∧ H.index = n ∧ K.index = n ∧
        (H ⊓ K).index = n * n := by
    intro n _ H K
    have c : Nat.card (Multiplicative (ZMod n)) = n :=
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
    have e : H ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inf.1 hx
      exact mem_bot.2 (Prod.ext (mem_bot.1 (mem_prod.1 h2).1) (mem_bot.1 (mem_prod.1 h1).2))
    have iH : H.index = n := by
      simp only [H, index_prod, index_top, index_bot, c, one_mul]
    have iK : K.index = n := by
      simp only [K, index_prod, index_top, index_bot, c, mul_one]
    have tot : Nat.card (Multiplicative (ZMod n) × Multiplicative (ZMod n)) = n * n := by
      rw [Nat.card_prod, c]
    have pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have card : ∀ M : Subgroup (Multiplicative (ZMod n) × Multiplicative (ZMod n)),
        M.index = n → Nat.card M = n := by
      intro M hM
      have := card_mul_index M
      rw [hM, tot] at this
      exact Nat.eq_of_mul_eq_mul_right pos this
    exact ⟨card H iH, card K iK, e, iH, iK, by rw [e, index_bot, tot]⟩
  have s3 := s3_pair
  refine ⟨?_, ?_, ?_, s3, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, d, e, f⟩ := prodcase 3
    exact ⟨_, _, rfl, rfl, a, b, c, d, e, f⟩
  · intro G _ H K hH hK
    have h2 : 2 ∣ (H ⊓ K).index := hH ▸ index_dvd_of_le inf_le_left
    have h3 : 3 ∣ (H ⊓ K).index := hK ▸ index_dvd_of_le inf_le_right
    have h0 : (H ⊓ K).index ≠ 0 := index_inf_ne_zero (by omega) (by omega)
    have h6 : (H ⊓ K).index ≤ 2 * 3 := by
      exact index_inf_le.trans (le_of_eq (by rw [hH, hK]))
    exact ⟨by omega, by omega⟩
  · obtain ⟨a, b, c, d, e, f⟩ := prodcase 2
    refine ⟨_, _, fun h => ?_, a, b, c, d, e, f⟩
    rw [← h, inf_idem] at c
    rw [c] at a
    simp at a
  · intro G _ H K hH hK h6
    have : K.index ∣ (H ⊓ K).index := index_dvd_of_le inf_le_right
    rw [hK, h6] at this
    omega
  · intro G _ H K hH hK
    refine ⟨fun h => ?_, ?_⟩
    · have key : ∀ A B : Subgroup G, A ≤ B → A.index = 3 → B.index = 3 → A = B := by
        intro A B hle hA hB
        have := relIndex_mul_index hle
        rw [hA, hB] at this
        exact le_antisymm hle (relIndex_eq_one.1 (by omega))
      have e1 := key _ _ inf_le_left h hH
      have e2 := key _ _ inf_le_right h hK
      rw [← e1, e2]
    · have h3 : 3 ∣ (H ⊓ K).index := hH ▸ index_dvd_of_le inf_le_left
      have h0 : (H ⊓ K).index ≠ 0 := index_inf_ne_zero (by omega) (by omega)
      have h9 : (H ⊓ K).index ≤ 3 * 3 := by
        exact index_inf_le.trans (le_of_eq (by rw [hH, hK]))
      omega
  · exact ⟨_, s3.2.1, by rw [inf_idem]; exact s3.2.1⟩

/-! ### Exercise: the flawed divisibility proof -/

/-- x.grp.cosets.poincare.07.solution -/
theorem flawed_divisibility :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H ⊓ K).index = H.index * K.relIndex H ∧
      (∃ f : H ⧸ K.subgroupOf H → G ⧸ K, Function.Injective f ∧
        (∀ h : H, f (QuotientGroup.mk h) = QuotientGroup.mk (h : G)) ∧
        Set.range f = QuotientGroup.mk '' ((H : Set G) * (K : Set G))) ∧
      (∀ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G) →
        K ≤ M ∧ K.relIndex H = K.relIndex M ∧ K.index = M.index * K.relIndex M ∧
        (H ⊓ K).index ∣ H.index * K.index)) ∧
    (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
      let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
      H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6 ∧
      ¬ (H ⊓ K).index ∣ H.index * K.index ∧
      ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))).ncard = 4 ∧
      ¬ ∃ M : Subgroup (Perm (Fin 3)),
        (M : Set (Perm (Fin 3))) = (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) := by
  constructor
  · intro G _ H K
    have tower : (H ⊓ K).index = H.index * K.relIndex H := by
      rw [← relIndex_mul_index (inf_le_left : H ⊓ K ≤ H), inf_relIndex_left, mul_comm]
    let f : H ⧸ K.subgroupOf H → G ⧸ K :=
      Quotient.map' (fun h : H => (h : G)) (fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact hab)
    have finj : Function.Injective f := by
      intro x y
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          intro h
          have h' : (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk (b : G) := h
          rw [QuotientGroup.eq] at h' ⊢
          exact h'
    have frange : Set.range f = QuotientGroup.mk '' ((H : Set G) * (K : Set G)) := by
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        induction x using QuotientGroup.induction_on with
        | H a =>
          exact ⟨(a : G), ⟨a, a.2, 1, one_mem K, mul_one _⟩, rfl⟩
      · rintro ⟨x, ⟨h, hh, k, hk, rfl⟩, rfl⟩
        refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
        show (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk (h * k)
        rw [QuotientGroup.eq]
        simpa using hk
    refine ⟨tower, ⟨f, finj, fun _ => rfl, frange⟩, fun M hM => ?_⟩
    have hKM : K ≤ M := fun k hk => by
      rw [← SetLike.mem_coe, hM]; exact ⟨1, one_mem H, k, hk, one_mul _⟩
    have hHM : H ≤ M := fun h hh => by
      rw [← SetLike.mem_coe, hM]; exact ⟨h, hh, 1, one_mem K, mul_one _⟩
    have rel : K.relIndex H = K.relIndex M := by
      let g : H ⧸ K.subgroupOf H → M ⧸ K.subgroupOf M :=
        Quotient.map' (inclusion hHM) (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          exact hab)
      have ginj : Function.Injective g := by
        intro x y
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            intro h
            have h' : (QuotientGroup.mk (inclusion hHM a) : M ⧸ K.subgroupOf M) =
              QuotientGroup.mk (inclusion hHM b) := h
            rw [QuotientGroup.eq] at h' ⊢
            exact h'
      have gsurj : Function.Surjective g := by
        intro y
        induction y using QuotientGroup.induction_on with
        | H m =>
          have hm : (m : G) ∈ (H : Set G) * (K : Set G) := hM ▸ m.2
          obtain ⟨h, hh, k, hk, e⟩ := hm
          refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
          show (QuotientGroup.mk (inclusion hHM ⟨h, hh⟩) : M ⧸ K.subgroupOf M) = QuotientGroup.mk m
          rw [QuotientGroup.eq, mem_subgroupOf]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_inclusion]
          rw [← e]
          simpa using hk
      exact Nat.card_congr (Equiv.ofBijective g ⟨ginj, gsurj⟩)
    have tw : K.index = M.index * K.relIndex M := by
      rw [← relIndex_mul_index hKM, mul_comm]
    refine ⟨hKM, rel, tw, ?_⟩
    rw [tower, rel, tw]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  · intro H K
    obtain ⟨e, hH, hK, h6⟩ : H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6 :=
      s3_pair
    have h01 : (H : Set (Perm (Fin 3))) = (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set _) :=
      coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 : (K : Set (Perm (Fin 3))) = (({1, swap 0 2} : Finset (Perm (Fin 3))) : Set _) :=
      coe_zpowers_finset _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))).ncard = 4 := by
      rw [h01, h02, ← Finset.coe_mul, Set.ncard_coe_finset]; decide
    refine ⟨e, hH, hK, h6, by rw [h6, hH, hK]; decide, h4, ?_⟩
    rintro ⟨M, hM⟩
    have c : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have : Nat.card M = 4 := (Nat.card_coe_set_eq (M : Set (Perm (Fin 3)))).trans (hM ▸ h4)
    have d := card_subgroup_dvd_card M
    rw [this, c] at d
    omega

/-! ### Exercise: simultaneous congruences -/

/-- x.grp.cosets.poincare.09.solution -/
theorem congruences :
    (∀ x : ℤ, (x ≡ 2 [ZMOD 9] ∧ x ≡ 5 [ZMOD 12]) ↔ x ≡ 29 [ZMOD 36]) ∧
    (¬ ∃ x : ℤ, x ≡ 1 [ZMOD 9] ∧ x ≡ 5 [ZMOD 12]) ∧
    ({b : ZMod 12 | ∃ x : ℤ, x ≡ 2 [ZMOD 9] ∧ (x : ZMod 12) = b} = {2, 5, 8, 11} ∧
      {b : ZMod 12 | ∃ x : ℤ, x ≡ 2 [ZMOD 9] ∧ (x : ZMod 12) = b}.ncard = 4) ∧
    (AddSubgroup.zmultiples (9 : ℤ) ⊔ AddSubgroup.zmultiples 12 = AddSubgroup.zmultiples 3 ∧
      AddSubgroup.zmultiples (9 : ℤ) ⊓ AddSubgroup.zmultiples 12 = AddSubgroup.zmultiples 36 ∧
      (AddSubgroup.zmultiples (3 : ℤ)).index = 3) ∧
    (let f : ZMod 36 → ZMod 9 × ZMod 12 := fun x =>
        (ZMod.castHom (show 9 ∣ 36 by norm_num) (ZMod 9) x,
          ZMod.castHom (show 12 ∣ 36 by norm_num) (ZMod 12) x);
      Function.Injective f ∧ Nat.card (Set.range f) = 36 ∧ Nat.card (ZMod 9 × ZMod 12) = 108) := by
  have c : {b : ZMod 12 | ∃ x : ℤ, x ≡ 2 [ZMOD 9] ∧ (x : ZMod 12) = b} = {2, 5, 8, 11} := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      unfold Int.ModEq at hx
      have h : (x : ZMod 12) = ((x % 12 : ℤ) : ZMod 12) := (ZMod.intCast_mod x 12).symm
      have h' : x % 12 = 2 ∨ x % 12 = 5 ∨ x % 12 = 8 ∨ x % 12 = 11 := by omega
      rcases h' with h' | h' | h' | h' <;> rw [h, h'] <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, rfl, rfl⟩
      · exact ⟨29, rfl, by decide⟩
      · exact ⟨20, rfl, by decide⟩
      · exact ⟨11, rfl, by decide⟩
  refine ⟨?_, ?_, ⟨c, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold Int.ModEq
    omega
  · rintro ⟨x, h1, h2⟩
    unfold Int.ModEq at h1 h2
    omega
  · rw [c, Set.ncard_eq_toFinset_card']
    decide
  · apply le_antisymm
    · apply sup_le <;> rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff] <;> norm_num
    · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_sup]
      exact ⟨-9, by rw [Int.mem_zmultiples_iff]; norm_num, 12,
        by rw [Int.mem_zmultiples_iff], by norm_num⟩
  · ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    omega
  · simp [Int.index_zmultiples]
  · intro f
    have inj : Function.Injective f := by
      have : ∀ a b : ZMod 36, f a = f b → a = b := by
        simp only [f]; decide +kernel
      exact fun a b => this a b
    refine ⟨inj, ?_, ?_⟩
    · rw [Nat.card_range_of_injective inj, Nat.card_zmod]
    · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-! ### Exercise: the intersection of all conjugates -/

lemma mem_conj {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- x.grp.cosets.poincare.14.solution -/
theorem core_bound :
    ∀ (G : Type*) [Group G] (H : Subgroup G) (n : ℕ), H.index = n → n ≠ 0 →
      let N := ⨅ g : G, H.map (MulAut.conj g).toMonoidHom;
      N.Normal ∧ N ≤ H ∧ N.index ≠ 0 ∧ N.index ≤ n ^ n := by
  intro G _ H n hn hn0 N
  have wd : ∀ a b : G, QuotientGroup.leftRel H a b →
      H.map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj b).toMonoidHom := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    ext x
    rw [mem_conj, mem_conj]
    have e : b⁻¹ * x * b = (a⁻¹ * b)⁻¹ * (a⁻¹ * x * a) * (a⁻¹ * b) := by group
    rw [e, H.mul_mem_cancel_right hab, H.mul_mem_cancel_left (inv_mem hab)]
  let c : G ⧸ H → Subgroup G := Quotient.lift (fun g => H.map (MulAut.conj g).toMonoidHom) wd
  have eN : N = ⨅ q, c q := by
    apply le_antisymm
    · refine le_iInf fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H g => exact iInf_le (fun g => H.map (MulAut.conj g).toMonoidHom) g
    · exact le_iInf fun g => iInf_le c (QuotientGroup.mk g)
  have : H.FiniteIndex := ⟨hn ▸ hn0⟩
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have ic : ∀ q, (c q).index = n := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      exact (index_map_of_bijective (f := (MulAut.conj g).toMonoidHom)
        (MulAut.conj g).bijective H).trans hn
  have card : Fintype.card (G ⧸ H) = n := by
    rw [← hn, index, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx g => ?_⟩
    simp only [N, mem_iInf] at hx ⊢
    intro k
    have := hx (g⁻¹ * k)
    rw [mem_conj] at this ⊢
    have e : k⁻¹ * (g * x * g⁻¹) * k = (g⁻¹ * k)⁻¹ * x * (g⁻¹ * k) := by group
    rwa [e]
  · refine le_trans (iInf_le _ (1 : G)) ?_
    rintro x ⟨y, hy, rfl⟩
    simpa using hy
  · rw [eN]
    exact index_iInf_ne_zero (fun q => by rw [ic]; exact hn0)
  · rw [eN]
    refine (index_iInf_le c).trans ?_
    rw [Finset.prod_congr rfl (fun q _ => ic q), Finset.prod_const, Finset.card_univ, card]

/-! ### Exercise: finite residuals -/

/-- x.grp.cosets.poincare.15.solution -/
theorem residuals :
    sInf {H : AddSubgroup ℤ | H.index ≠ 0} = ⊥ ∧
    sInf {H : AddSubgroup ℚ | H.index ≠ 0} = ⊤ ∧
    sInf {H : AddSubgroup (ℤ × ℚ) | H.index ≠ 0} = (⊥ : AddSubgroup ℤ).prod ⊤ := by
  have key : ∀ (A : Type) [AddCommGroup A] (H : AddSubgroup A), H.index ≠ 0 →
      ∀ f : ℚ →+ A, ∀ q : ℚ, f q ∈ H := by
    intro A _ H hH f q
    have h := H.nsmul_index_mem (f (q / H.index))
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀] at h
    · exact h
    · exact_mod_cast hH
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_sInf] at hx
    have := hx (AddSubgroup.zmultiples ((x.natAbs : ℤ) + 1))
      (by
        show (AddSubgroup.zmultiples ((x.natAbs : ℤ) + 1)).index ≠ 0
        rw [Int.index_zmultiples]; omega)
    rw [Int.mem_zmultiples_iff] at this
    rw [AddSubgroup.mem_bot]
    apply Int.natAbs_eq_zero.1
    refine Nat.eq_zero_of_dvd_of_lt (a := x.natAbs + 1) ?_ (by omega)
    have h2 := Int.natAbs_dvd_natAbs.2 this
    have h3 : ((x.natAbs : ℤ) + 1).natAbs = x.natAbs + 1 := by omega
    rwa [h3] at h2
  · rw [eq_top_iff]
    intro q _
    rw [AddSubgroup.mem_sInf]
    intro H hH
    exact key ℚ H hH (AddMonoidHom.id ℚ) q
  · apply le_antisymm
    · intro p hp
      rw [AddSubgroup.mem_sInf] at hp
      rw [AddSubgroup.mem_prod]
      refine ⟨?_, trivial⟩
      have := hp ((AddSubgroup.zmultiples ((p.1.natAbs : ℤ) + 1)).prod ⊤)
        (by
          show ((AddSubgroup.zmultiples ((p.1.natAbs : ℤ) + 1)).prod
            (⊤ : AddSubgroup ℚ)).index ≠ 0
          rw [AddSubgroup.index_prod, Int.index_zmultiples, AddSubgroup.index_top]; omega)
      rw [AddSubgroup.mem_prod, Int.mem_zmultiples_iff] at this
      rw [AddSubgroup.mem_bot]
      apply Int.natAbs_eq_zero.1
      refine Nat.eq_zero_of_dvd_of_lt (a := p.1.natAbs + 1) ?_ (by omega)
      have h2 := Int.natAbs_dvd_natAbs.2 this.1
      have h3 : ((p.1.natAbs : ℤ) + 1).natAbs = p.1.natAbs + 1 := by omega
      rwa [h3] at h2
    · rintro ⟨a, q⟩ h
      rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot] at h
      obtain ⟨rfl, -⟩ := h
      rw [AddSubgroup.mem_sInf]
      intro H hH
      exact key (ℤ × ℚ) H hH (AddMonoidHom.inr ℤ ℚ) q

end Arche.Lessons.Sol.L1.B53
