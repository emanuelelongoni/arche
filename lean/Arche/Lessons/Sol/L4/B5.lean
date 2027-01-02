import Mathlib
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Smith
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Conclusions

/-!
Solutions of Exercises 8 to 15 of the lesson on the Smith normal form.
-/

namespace Arche.Lessons.Sol.L4.B5

open Submodule Module

/-! ### Exercise 8 -/

/-- Every subgroup of a free abelian group, of any rank, is free abelian. -/
theorem free_submodule {ι M : Type*} [AddCommGroup M] (b : Basis ι ℤ M)
    (H : Submodule ℤ M) : Module.Free ℤ H := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let below : ι → Submodule ℤ H := fun i =>
    (Finsupp.supported ℤ ℤ (Set.Iic i)).comap (b.repr.toLinearMap.comp H.subtype)
  have mem_below : ∀ (i : ι) (x : H), x ∈ below i ↔ ∀ j, i < j → b.repr x j = 0 := by
    intro i x
    simp only [below, mem_comap, Finsupp.mem_supported', Set.mem_Iic, not_le]
    rfl
  let coef : ι → H →ₗ[ℤ] ℤ := fun i => (b.coord i).comp H.subtype
  have gen : ∀ i, ∃ h ∈ below i, (below i).map (coef i) = span ℤ {coef i h} := by
    intro i
    have p : ((below i).map (coef i)).IsPrincipal := inferInstance
    obtain ⟨g, hg⟩ := p.principal
    have : g ∈ (below i).map (coef i) := hg ▸ mem_span_singleton_self g
    obtain ⟨h, hh, rfl⟩ := this
    exact ⟨h, hh, hg⟩
  choose h hmem hgen using gen
  let J := {i : ι // coef i (h i) ≠ 0}
  have indep : LinearIndependent ℤ (fun j : J => h j.1) := by
    rw [linearIndependent_iff']
    intro s g hs
    by_contra hne
    push Not at hne
    obtain ⟨j, hj, hjg⟩ := hne
    have ne : (s.filter fun k => g k ≠ 0).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, hjg⟩⟩
    let J' := (s.filter fun k => g k ≠ 0).image (fun k : J => k.1)
    have ne' : J'.Nonempty := ne.image _
    obtain ⟨t, ht, htm⟩ := Finset.mem_image.1 (J'.max'_mem ne')
    have ht' := Finset.mem_filter.1 ht
    have := congrArg (coef t.1) hs
    rw [map_sum, map_zero, Finset.sum_eq_single t] at this
    · rw [map_smul, smul_eq_mul, mul_eq_zero] at this
      exact this.elim ht'.2 t.2
    · intro k hk hkt
      rw [map_smul]
      by_cases hk0 : g k = 0
      · rw [hk0, zero_smul]
      have le : k.1 ≤ t.1 := htm ▸ J'.le_max' _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hk, hk0⟩))
      have lt : k.1 < t.1 := lt_of_le_of_ne le (fun e => hkt (Subtype.ext e))
      have : coef t.1 (h k.1) = 0 := (mem_below _ _).1 (hmem k.1) _ lt
      rw [this, smul_zero]
    · exact fun c => absurd ht'.1 c
  have top : ∀ x : H, x = 0 ∨ ∃ t, b.repr x t ≠ 0 ∧ x ∈ below t := by
    intro x
    by_cases hx : (b.repr x).support.Nonempty
    · refine Or.inr ⟨_, Finsupp.mem_support_iff.1 ((b.repr x).support.max'_mem hx),
        (mem_below _ x).2 fun j hj => ?_⟩
      by_contra c
      exact absurd ((b.repr x).support.le_max' j (Finsupp.mem_support_iff.2 c)) (not_le.2 hj)
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hx
      exact Or.inl (Subtype.ext (by simpa using hx))
  have sp : ∀ i, below i ≤ span ℤ (Set.range fun j : J => h j.1) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx
      have : coef i x ∈ (below i).map (coef i) := mem_map_of_mem hx
      rw [hgen i, mem_span_singleton] at this
      obtain ⟨k, hk⟩ := this
      obtain ⟨k', hk', hmemk⟩ : ∃ k' : ℤ, k' • coef i (h i) = coef i x ∧
          k' • h i ∈ span ℤ (Set.range fun j : J => h j.1) := by
        by_cases h0 : coef i (h i) = 0
        · refine ⟨0, ?_, by simp⟩
          rw [← hk, h0]; simp
        · exact ⟨k, hk, smul_mem _ _ (subset_span ⟨⟨i, h0⟩, rfl⟩)⟩
      have hy : x - k' • h i ∈ below i := sub_mem hx (smul_mem _ _ (hmem i))
      have hy0 : coef i (x - k' • h i) = 0 := by rw [map_sub, map_smul, hk', sub_self]
      have : x - k' • h i ∈ span ℤ (Set.range fun j : J => h j.1) := by
        rcases top (x - k' • h i) with e | ⟨t, ht, hb⟩
        · rw [e]; exact zero_mem _
        · have lt : t < i := by
            rcases lt_trichotomy t i with c | c | c
            · exact c
            · subst c; exact absurd hy0 ht
            · exact absurd ((mem_below _ _).1 hy t c) ht
          exact ih t lt hb
      simpa using add_mem this hmemk
  refine Module.Free.of_basis (Basis.mk indep ?_)
  intro x _
  rcases top x with e | ⟨t, _, hb⟩
  · rw [e]; exact zero_mem _
  · exact sp t hb

/-- `x.grp.abelian.smith-normal-form.08.solution`: steps (1), (2), (4), (5) are right; step (3) is
right for finitely generated groups and wrong in general, with witness `ℚ`. -/
theorem exercise08 :
    -- (1)
    (∀ (A : Type*) [AddCommGroup A] (S : Set A), LinearIndependent ℤ (Subtype.val : S → A) →
      Nonempty (Basis S ℤ (span ℤ S)) ∧ Module.Free ℤ (span ℤ S)) ∧
    -- (2)
    (∀ (A : Type*) [AddCommGroup A] (S : Set A), LinearIndependent ℤ (Subtype.val : S → A) →
      (∀ T : Set A, LinearIndependent ℤ (Subtype.val : T → A) → S ⊆ T → T = S) →
      ∀ x : A, ∃ c : ℤ, 1 ≤ c ∧ c • x ∈ span ℤ S) ∧
    -- (3) for finitely many generators
    (∀ (A : Type*) [AddCommGroup A] (F : Submodule ℤ A) (n : ℕ) (g : Fin n → A),
      span ℤ (Set.range g) = ⊤ → (∀ x : A, ∃ c : ℤ, 1 ≤ c ∧ c • x ∈ F) →
      ∀ c : Fin n → ℤ, (∀ i, 1 ≤ c i) → (∀ i, c i • g i ∈ F) →
        1 ≤ ∏ i, c i ∧ ∀ x : A, (∏ i, c i) • x ∈ F) ∧
    -- (4)
    (∀ (A : Type*) [AddCommGroup A] [IsAddTorsionFree A] (F : Submodule ℤ A) (m : ℤ), 1 ≤ m →
      (∀ x : A, m • x ∈ F) → ∃ φ : A →+ F, (∀ x, (φ x : A) = m • x) ∧ Function.Injective φ) ∧
    -- (5)
    ((∀ (ι F : Type*) [AddCommGroup F], Basis ι ℤ F → ∀ H : Submodule ℤ F, Module.Free ℤ H) ∧
      (∀ (ι A F : Type*) [AddCommGroup A] [AddCommGroup F], Basis ι ℤ F →
        ∀ φ : A →ₗ[ℤ] F, Function.Injective φ → Module.Free ℤ A)) ∧
    -- the witness `ℚ`
    (IsAddTorsionFree ℚ ∧
      LinearIndependent ℤ (Subtype.val : ({1} : Set ℚ) → ℚ) ∧
      (∀ T : Set ℚ, LinearIndependent ℤ (Subtype.val : T → ℚ) → {1} ⊆ T → T = {1}) ∧
      (∀ q : ℚ, q ∈ span ℤ ({1} : Set ℚ) ↔ ∃ z : ℤ, (z : ℚ) = q) ∧
      (∀ k : ℕ, 1 ≤ k → IsLeast {c : ℕ | 1 ≤ c ∧ (c : ℤ) • (1 / (k : ℚ)) ∈ span ℤ ({1} : Set ℚ)} k) ∧
      (¬ ∃ m : ℤ, 1 ≤ m ∧ ∀ x : ℚ, m • x ∈ span ℤ ({1} : Set ℚ)) ∧
      ¬ Module.Free ℤ ℚ) := by
  have memZ : ∀ q : ℚ, q ∈ span ℤ ({1} : Set ℚ) ↔ ∃ z : ℤ, (z : ℚ) = q := by
    intro q
    simp [mem_span_singleton]
  have least : ∀ k : ℕ, 1 ≤ k →
      IsLeast {c : ℕ | 1 ≤ c ∧ (c : ℤ) • (1 / (k : ℚ)) ∈ span ℤ ({1} : Set ℚ)} k := by
    intro k hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    refine ⟨⟨hk, (memZ _).2 ⟨1, by simp [hk0]⟩⟩, ?_⟩
    rintro c ⟨hc, h⟩
    obtain ⟨z, hz⟩ := (memZ _).1 h
    have e : (c : ℤ) = z * k := by
      have : ((c : ℤ) : ℚ) = z * k := by
        rw [hz]; simp [hk0]
      exact_mod_cast this
    have : (k : ℤ) ∣ (c : ℤ) := ⟨z, by rw [e, mul_comm]⟩
    exact Nat.le_of_dvd (by omega) (by exact_mod_cast this)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, inferInstance, ?_, ?_, memZ, least, ?_, ?_⟩
  · intro A _ S hS
    have : Basis S ℤ (span ℤ (Set.range (Subtype.val : S → A))) := Basis.span hS
    rw [Subtype.range_coe] at this
    exact ⟨⟨this⟩, Module.Free.of_basis this⟩
  · intro A _ S hS hmax x
    by_cases hx : x ∈ S
    · exact ⟨1, le_rfl, by simpa using subset_span hx⟩
    have : ¬ LinearIndependent ℤ (Subtype.val : ↥(insert x S) → A) := fun h =>
      hx (hmax _ h (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
    have this' : ¬ LinearIndepOn ℤ id (insert x S) := this
    rw [linearDepOn_iff] at this'
    obtain ⟨f, hf, h0, hne⟩ := this'
    classical
    replace h0 : Finsupp.linearCombination ℤ id f = 0 := h0
    rw [Finsupp.mem_supported] at hf
    have supp : f.erase x ∈ Finsupp.supported ℤ ℤ S := by
      rw [Finsupp.mem_supported]
      intro y hy
      rw [Finsupp.support_erase, Finset.coe_erase] at hy
      exact (hf hy.1).resolve_left hy.2
    have split : f x • x + Finsupp.linearCombination ℤ id (f.erase x) = 0 := by
      conv_rhs => rw [← h0, ← Finsupp.single_add_erase x f]
      rw [map_add, Finsupp.linearCombination_single, id]
    have mem : Finsupp.linearCombination ℤ id (f.erase x) ∈ span ℤ S := by
      have := (Finsupp.mem_span_image_iff_linearCombination ℤ (v := id) (s := S)
        (x := Finsupp.linearCombination ℤ id (f.erase x))).2 ⟨_, supp, rfl⟩
      simpa using this
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ c • x ∈ span ℤ S := by
      refine ⟨f x, fun hfx => hne ?_, by rw [eq_neg_of_add_eq_zero_left split]; exact neg_mem mem⟩
      have e : f.erase x = f := Finsupp.erase_of_notMem_support (by simpa using hfx)
      rw [hfx, zero_smul, zero_add, e] at split
      have hS' : LinearIndepOn ℤ id S := hS
      exact linearIndepOn_iff.1 hS' f (e ▸ supp) split
    refine ⟨|c|, Int.one_le_abs hc.1, ?_⟩
    rcases abs_choice c with e | e <;> rw [e]
    · exact hc.2
    · rw [neg_smul]; exact neg_mem hc.2
  · intro A _ F n g hg _ c hc hcg
    refine ⟨Finset.one_le_prod₀ fun i _ => hc i, fun x => ?_⟩
    have : span ℤ (Set.range g) ≤ F.comap ((∏ i, c i) • LinearMap.id) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      show (∏ i, c i) • g i ∈ F
      rw [← Finset.prod_erase_mul _ c (Finset.mem_univ i), mul_smul]
      exact smul_mem _ _ (hcg i)
    exact this (hg ▸ mem_top (x := x))
  · intro A _ _ F m hm h
    refine ⟨AddMonoidHom.mk' (fun x => ⟨m • x, h x⟩) (fun x y => Subtype.ext (smul_add m x y)),
      fun _ => rfl, fun x y e => ?_⟩
    have : m • x = m • y := congrArg Subtype.val e
    by_contra ne
    have z : m • (x - y) = 0 := by rw [smul_sub, this, sub_self]
    have := (IsAddTorsionFree.zsmul_eq_zero_iff_left (sub_ne_zero.2 ne)).1 z
    omega
  · intro ι F _ b H
    exact free_submodule b H
  · intro ι A F _ _ b φ hφ
    have := free_submodule b (LinearMap.range φ)
    exact Module.Free.of_equiv (LinearEquiv.ofInjective φ hφ).symm
  · exact LinearIndepOn.singleton (R := ℤ) (v := id) one_ne_zero
  · intro T hT h1
    refine Set.Subset.antisymm (fun q hq => ?_) h1
    by_contra hq1
    have : LinearIndependent ℤ ![(⟨q, hq⟩ : T).1, (1 : ℚ)] := by
      have hinj : Function.Injective ![(⟨q, hq⟩ : T), ⟨1, h1 rfl⟩] := by
        intro i j e
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (congrArg Subtype.val e) (by simpa using hq1)
        · exact absurd (congrArg Subtype.val e).symm (by simpa using hq1)
        · rfl
      have := hT.comp _ hinj
      convert this using 1
      ext i; fin_cases i <;> rfl
    have h := (LinearIndependent.pair_iff.1 this) (q.den : ℤ) (-q.num) (by
      simp [mul_comm])
    exact q.den_ne_zero (by exact_mod_cast h.1)
  · rintro ⟨m, hm, h⟩
    have hk : 1 ≤ m.toNat + 1 := by omega
    have hm' : m.toNat ∈ {c : ℕ | 1 ≤ c ∧
        (c : ℤ) • (1 / ((m.toNat + 1 : ℕ) : ℚ)) ∈ span ℤ ({1} : Set ℚ)} := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact h _
    have := (least _ hk).2 hm'
    omega
  · intro hfree
    let b := Module.Free.chooseBasis ℤ ℚ
    obtain ⟨i⟩ := b.index_nonempty
    have e : b i = (2 : ℤ) • (b i / 2) := by
      rw [zsmul_eq_mul]; push_cast; ring
    have := congrArg (fun q => b.repr q i) e
    simp only [map_smul, b.repr_self, Finsupp.single_eq_same, smul_apply,
      smul_eq_mul] at this
    omega

/-! ### Exercise 9 -/

/-- `x.grp.abelian.smith-normal-form.09.solution`: step (2), with the two other row operations. -/
theorem exercise09 {m n : Type*} [DecidableEq m] (A : Matrix m n ℤ) :
    (∀ (c : ℤ) (i j : m), i ≠ j →
      let A' : Matrix m n ℤ := A.updateRow j (A j + c • A i)
      A = A'.updateRow j (A' j + (-c) • A' i) ∧ (∀ k, A k ∈ span ℤ (Set.range A')) ∧
        span ℤ (Set.range A) ≤ span ℤ (Set.range A') ∧
        span ℤ (Set.range A') = span ℤ (Set.range A)) ∧
    (∀ i j : m,
      let A' : Matrix m n ℤ := A.submatrix (Equiv.swap i j) id
      A'.submatrix (Equiv.swap i j) id = A ∧ span ℤ (Set.range A') = span ℤ (Set.range A)) ∧
    (∀ j : m,
      let A' : Matrix m n ℤ := A.updateRow j (-A j)
      A'.updateRow j (-A' j) = A ∧ span ℤ (Set.range A') = span ℤ (Set.range A)) := by
  have le : ∀ (B : Matrix m n ℤ) (c : ℤ) (i j : m),
      span ℤ (Set.range (B.updateRow j (B j + c • B i) : Matrix m n ℤ)) ≤
        span ℤ (Set.range B) := by
    intro B c i j
    rw [span_le]
    rintro _ ⟨k, rfl⟩
    by_cases h : k = j
    · subst h
      rw [Matrix.updateRow_self]
      exact add_mem (subset_span ⟨k, rfl⟩) (smul_mem _ _ (subset_span ⟨i, rfl⟩))
    · rw [Matrix.updateRow_ne h]
      exact subset_span ⟨k, rfl⟩
  refine ⟨fun c i j hij => ?_, fun i j => ?_, fun j => ?_⟩
  · intro A'
    have back : A = A'.updateRow j (A' j + (-c) • A' i) := by
      funext k
      by_cases h : k = j
      · subst h
        simp [A', Matrix.updateRow_ne hij]
      · simp [A', Matrix.updateRow_ne h]
    have sub : span ℤ (Set.range A) ≤ span ℤ (Set.range A') := by
      conv_lhs => rw [back]
      exact le A' (-c) i j
    exact ⟨back, fun k => sub (subset_span ⟨k, rfl⟩), sub, le_antisymm (le A c i j) sub⟩
  · intro A'
    refine ⟨?_, ?_⟩
    · funext k l
      simp [A']
    · have : Set.range A' = Set.range A :=
        (Equiv.swap i j).surjective.range_comp (A : m → n → ℤ)
      rw [this]
  · intro A'
    have back : A'.updateRow j (-A' j) = A := by
      funext k
      by_cases h : k = j
      · subst h; simp [A']
      · simp [A', Matrix.updateRow_ne h]
    have le' : ∀ B : Matrix m n ℤ,
        span ℤ (Set.range (B.updateRow j (-B j) : Matrix m n ℤ)) ≤ span ℤ (Set.range B) := by
      intro B
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      by_cases h : k = j
      · subst h
        rw [Matrix.updateRow_self]
        exact neg_mem (subset_span ⟨k, rfl⟩)
      · rw [Matrix.updateRow_ne h]
        exact subset_span ⟨k, rfl⟩
    refine ⟨back, le_antisymm (le' A) ?_⟩
    have := le' A'
    rwa [back] at this

/-! ### Exercise 10 -/

/-- `x.grp.abelian.smith-normal-form.10.solution`: both parts, the adjugate route and the least `k`. -/
theorem exercise10 (n : ℕ) :
    (∀ (H : AddSubgroup (Fin n → ℤ)) (m : ℕ), H.index = m → m ≠ 0 →
      ∀ v : Fin n → ℤ, (m : ℤ) • v ∈ H) ∧
    (∀ m : ℕ, m ≠ 0 → {H : AddSubgroup (Fin n → ℤ) | H.index = m}.Finite) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℤ), A.adjugate * A = A.det • 1 ∧
      ∀ i, A.det • (Pi.single i 1 : Fin n → ℤ) ∈ span ℤ (Set.range A)) ∧
    (∀ (H : AddSubgroup (Fin n → ℤ)), H.index ≠ 0 →
      (∀ k : ℕ, (∀ v : Fin n → ℤ, (k : ℤ) • v ∈ H) ↔
        AddMonoid.exponent ((Fin n → ℤ) ⧸ H) ∣ k) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ∀ v : Fin n → ℤ, (k : ℤ) • v ∈ H}
        (AddMonoid.exponent ((Fin n → ℤ) ⧸ H)) ∧
      AddMonoid.exponent ((Fin n → ℤ) ⧸ H) ≤ H.index ∧
      (¬ IsAddCyclic ((Fin n → ℤ) ⧸ H) →
        AddMonoid.exponent ((Fin n → ℤ) ⧸ H) < H.index)) := by
  have a : ∀ (H : AddSubgroup (Fin n → ℤ)) (m : ℕ), H.index = m →
      ∀ v : Fin n → ℤ, (m : ℤ) • v ∈ H := by
    intro H m h v
    rw [natCast_zsmul, ← h]
    exact H.nsmul_index_mem v
  refine ⟨fun H m h _ => a H m h, fun m hm => ?_, fun A => ?_, fun H hH => ?_⟩
  · have : NeZero m := ⟨hm⟩
    let red : (Fin n → ℤ) →+ (Fin n → ZMod m) :=
      AddMonoidHom.mk' (fun v i => (v i : ZMod m)) (fun x y => by ext; simp)
    have key : ∀ H : AddSubgroup (Fin n → ℤ), H.index = m → (H.map red).comap red = H := by
      intro H h
      refine AddSubgroup.comap_map_eq_self fun v hv => ?_
      have : ∀ i, (m : ℤ) ∣ v i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hv i)
      choose w hw using this
      have : v = (m : ℤ) • w := funext fun i => by simpa using hw i
      rw [this]; exact a H m h w
    refine Set.Finite.of_finite_image (f := fun H => (H.map red : Set (Fin n → ZMod m)))
      (Set.toFinite _) ?_
    intro H hH K hK e
    rw [← key H hH, ← key K hK, SetLike.coe_injective e]
  · refine ⟨A.adjugate_mul, fun i => ?_⟩
    have : A.det • (Pi.single i 1 : Fin n → ℤ) = ∑ k, A.adjugate i k • A k := by
      funext j
      have := congrFun (congrFun A.adjugate_mul i) j
      rw [Matrix.mul_apply] at this
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this.symm
    rw [this]
    exact sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · have : H.FiniteIndex := ⟨hH⟩
    have iff : ∀ k : ℕ, (∀ v : Fin n → ℤ, (k : ℤ) • v ∈ H) ↔
        AddMonoid.exponent ((Fin n → ℤ) ⧸ H) ∣ k := by
      intro k
      rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
      constructor
      · intro h q
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← natCast_zsmul]
        exact h v
      · intro h v
        have := h (v : (Fin n → ℤ) ⧸ H)
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← natCast_zsmul] at this
    have dv : AddMonoid.exponent ((Fin n → ℤ) ⧸ H) ∣ H.index := (iff _).1 (a H _ rfl)
    have pos : AddMonoid.exponent ((Fin n → ℤ) ⧸ H) ≠ 0 :=
      AddMonoid.ExponentExists.of_finite.exponent_ne_zero
    refine ⟨iff, ⟨⟨Nat.one_le_iff_ne_zero.2 pos, (iff _).2 dvd_rfl⟩, ?_⟩,
      Nat.le_of_dvd (Nat.pos_of_ne_zero hH) dv, fun nc => ?_⟩
    · rintro k ⟨hk, h⟩
      exact Nat.le_of_dvd hk ((iff k).1 h)
    · refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hH) dv) fun e => nc ?_
      exact IsAddCyclic.of_exponent_eq_card e

/-! ### Exercise 12 -/

/-- `G` is generated by `k` elements. -/
def Gens (G : Type*) [AddCommGroup G] (k : ℕ) : Prop :=
  ∃ g : Fin k → G, AddSubgroup.closure (Set.range g) = ⊤

lemma Gens.map {G E : Type*} [AddCommGroup G] [AddCommGroup E] {k : ℕ} (h : Gens G k)
    (f : G →+ E) (hf : Function.Surjective f) : Gens E k := by
  obtain ⟨g, hg⟩ := h
  refine ⟨f ∘ g, ?_⟩
  rw [Set.range_comp, ← AddMonoidHom.map_closure, hg, ← AddMonoidHom.range_eq_map,
    AddMonoidHom.range_eq_top.2 hf]

abbrev Model (s : ℕ) {r : ℕ} (d : Fin r → ℕ) := (Fin s → ℤ) × ((i : Fin r) → ZMod (d i))

/-- `x.grp.abelian.smith-normal-form.12.solution`. -/
theorem exercise12 (s r : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (chain : ∀ i j, i ≤ j → d i ∣ d j) :
    IsLeast {k | Gens (Model s d) k} (s + r) ∧
    (∀ p : ℕ, p.Prime → (∀ i, p ∣ d i) →
      Nat.card (Model s d ⧸ (nsmulAddMonoidHom p : Model s d →+ Model s d).range) = p ^ (s + r)) := by
  have quot : ∀ p : ℕ, p.Prime → (∀ i, p ∣ d i) →
      ∃ φ : Model s d →+ (Fin s ⊕ Fin r → ZMod p), Function.Surjective φ ∧
        φ.ker = (nsmulAddMonoidHom p : Model s d →+ Model s d).range := by
    intro p hp hpd
    have : NeZero p := ⟨hp.ne_zero⟩
    have : ∀ i, NeZero (d i) := fun i => ⟨by have := hd i; omega⟩
    let c : ∀ j : Fin r, ZMod (d j) →+ ZMod p := fun j => (ZMod.castHom (hpd j) (ZMod p)).toAddMonoidHom
    let φ : Model s d →+ (Fin s ⊕ Fin r → ZMod p) :=
      AddMonoidHom.mk' (fun v => Sum.elim (fun i => (v.1 i : ZMod p)) (fun j => c j (v.2 j)))
        (fun x y => by
          funext t
          cases t <;> simp)
    have cval : ∀ (j : Fin r) (x : ZMod (d j)), c j x = (x.val : ZMod p) := by
      intro j x
      show (ZMod.castHom (hpd j) (ZMod p)) x = _
      rw [ZMod.castHom_apply, ZMod.natCast_val]
    refine ⟨φ, fun w => ?_, ?_⟩
    · refine ⟨(fun i => ((w (.inl i)).val : ℤ), fun j => ((w (.inr j)).val : ZMod (d j))), ?_⟩
      funext t
      rcases t with i | j
      · show (((w (.inl i)).val : ℤ) : ZMod p) = _
        simp
      · show c j ((w (.inr j)).val : ZMod (d j)) = _
        exact (map_natCast (ZMod.castHom (hpd j) (ZMod p)) _).trans (ZMod.natCast_zmod_val _)
    · apply le_antisymm
      · intro v hv
        have h1 : ∀ i, (p : ℤ) ∣ v.1 i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hv (.inl i))
        have h2 : ∀ j, p ∣ (v.2 j).val := fun j => by
          have := congrFun hv (.inr j)
          rw [← ZMod.natCast_eq_zero_iff, ← cval j]
          exact this
        choose a ha using h1
        choose b hb using h2
        refine ⟨(a, fun j => (b j : ZMod (d j))), ?_⟩
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [ha i]
        · have := congrArg (fun m : ℕ => (m : ZMod (d j))) (hb j)
          simpa [nsmul_eq_mul] using this.symm
      · rintro _ ⟨u, rfl⟩
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
        funext t
        simp
  have card : ∀ p : ℕ, p.Prime → (∀ i, p ∣ d i) →
      Nat.card (Model s d ⧸ (nsmulAddMonoidHom p : Model s d →+ Model s d).range) = p ^ (s + r) := by
    intro p hp hpd
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨φ, surj, ker⟩ := quot p hp hpd
    rw [← ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ surj).toEquiv]
    simp
  refine ⟨⟨?_, ?_⟩, card⟩
  · let g : Fin s ⊕ Fin r → Model s d :=
      Sum.elim (fun i => (Pi.single i 1, 0)) (fun j => (0, Pi.single j 1))
    refine ⟨g ∘ finSumFinEquiv.symm, ?_⟩
    rw [finSumFinEquiv.symm.surjective.range_comp, eq_top_iff]
    rintro ⟨a, b⟩ -
    have e : (a, b) = (∑ i, a i • g (.inl i)) + ∑ j, ((b j).cast : ℤ) • g (.inr j) := by
      refine Prod.ext ?_ ?_
      · simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
          smul_zero, Finset.sum_const_zero, add_zero]
        conv_lhs => rw [← Finset.univ_sum_single a]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul]; simp
      · simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
          smul_zero, Finset.sum_const_zero, zero_add]
        conv_lhs => rw [← Finset.univ_sum_single b]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Pi.single_smul, zsmul_one, ZMod.intCast_zmod_cast]
    rw [e]
    exact add_mem
      (sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (f := g) _)) _)
      (sum_mem fun j _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (f := g) _)) _)
  · rintro k ⟨g, hg⟩
    obtain ⟨p, hp, hpd⟩ : ∃ p : ℕ, p.Prime ∧ ∀ i, p ∣ d i := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact ⟨2, Nat.prime_two, fun i => absurd i.2 (by omega)⟩
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (hd ⟨0, h⟩).ne'
        exact ⟨p, hp, fun i => hpd.trans (chain _ _ (Nat.zero_le _))⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨φ, surj, -⟩ := quot p hp hpd
    have top : span (ZMod p) (Set.range (φ ∘ g)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨x, rfl⟩ := surj w
      have : AddSubgroup.closure (Set.range g) ≤
          (span (ZMod p) (Set.range (φ ∘ g))).toAddSubgroup.comap φ := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact subset_span ⟨i, rfl⟩
      exact this (hg ▸ AddSubgroup.mem_top x)
    have := finrank_range_le_card (R := ZMod p) (φ ∘ g)
    rw [Set.finrank, top, finrank_top] at this
    simpa using this

/-- `x.grp.abelian.smith-normal-form.12.solution`, last sentence: every finitely generated abelian
group needs exactly (rank) + (number of invariant factors of its torsion) generators. -/
theorem exercise12_every (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ (s r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      s = finrank ℤ (G ⧸ torsion ℤ G) ∧
      Nonempty (torsion ℤ G ≃+ ((i : Fin r) → ZMod (d i))) ∧
      IsLeast {k | Gens G k} (s + r) := by
  obtain ⟨_, _, _, s, r, d, _, _, hs, hd, chain, et, ⟨e⟩⟩ :=
    Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure.diagonalise G
  refine ⟨s, r, d, hd, chain, hs, et, ?_⟩
  have : {k | Gens G k} = {k | Gens (Model s d) k} := by
    ext k
    exact ⟨fun h => h.map e.toAddMonoidHom e.surjective,
      fun h => h.map e.symm.toAddMonoidHom e.symm.surjective⟩
  rw [this]
  exact (exercise12 s r d hd chain).1

/-! ### Exercise 11 -/

lemma Gens.mono {G : Type*} [AddCommGroup G] {k l : ℕ} (h : Gens G k) (hkl : k ≤ l) : Gens G l := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i => if hi : i.1 < k then g ⟨i, hi⟩ else 0, ?_⟩
  rw [eq_top_iff, ← hg]
  apply AddSubgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hkl⟩, by simp⟩

lemma prod_torsion (A B : Type*) [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree A]
    [Finite B] : Module.Free ℤ A →
    Module.Free ℤ ((A × B) ⧸ torsion ℤ (A × B)) ∧
    finrank ℤ ((A × B) ⧸ torsion ℤ (A × B)) = finrank ℤ A ∧
    Nat.card (torsion ℤ (A × B)) = Nat.card B := by
  intro _
  have ht : torsion ℤ (A × B) = LinearMap.ker (LinearMap.fst ℤ A B) := by
    ext v
    rw [mem_torsion_iff, LinearMap.mem_ker, LinearMap.fst_apply]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      have h1 : a • v.1 = 0 := congrArg Prod.fst h
      by_contra ne
      exact nonZeroDivisors.ne_zero ha
        ((IsAddTorsionFree.zsmul_eq_zero_iff_left ne).1 h1)
    · intro h
      refine ⟨⟨(Nat.card B : ℤ), mem_nonZeroDivisors_of_ne_zero
        (by exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
      show (Nat.card B : ℤ) • v = 0
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, h, smul_zero, Prod.fst_zero]
      · rw [Prod.smul_snd, natCast_zsmul, card_nsmul_eq_zero', Prod.snd_zero]
  let e : ((A × B) ⧸ torsion ℤ (A × B)) ≃ₗ[ℤ] A :=
    (Submodule.quotEquivOfEq _ _ ht).trans
      ((LinearMap.fst ℤ A B).quotKerEquivOfSurjective Prod.fst_surjective)
  refine ⟨Module.Free.of_equiv e.symm, e.finrank_eq, ?_⟩
  let f : torsion ℤ (A × B) ≃ B :=
    { toFun := fun v => v.1.2
      invFun := fun w => ⟨(0, w), by rw [ht]; exact rfl⟩
      left_inv := fun v => by
        have : v.1.1 = 0 := by
          exact (show v.1 ∈ LinearMap.ker (LinearMap.fst ℤ A B) from ht ▸ v.2)
        exact Subtype.ext (Prod.ext this.symm rfl)
      right_inv := fun w => rfl }
  exact Nat.card_congr f

lemma chains72 (r : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 1 < d i) (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (h : ∏ i, d i = 72) :
    (⟨r, d⟩ : Σ r, Fin r → ℕ) ∈ ([⟨1, ![72]⟩, ⟨2, ![2, 36]⟩, ⟨2, ![3, 24]⟩, ⟨2, ![6, 12]⟩,
      ⟨3, ![2, 2, 18]⟩, ⟨3, ![2, 6, 6]⟩] : List (Σ r, Fin r → ℕ)) := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; simp at h
  have pw : d ⟨0, h0⟩ ^ r ∣ 72 := by
    rw [← h]
    have := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ => d ⟨0, h0⟩) d
      (fun i _ => chain _ _ (Nat.zero_le _))
    simpa using this
  have two : 1 < d ⟨0, h0⟩ := hd _
  have r6 : r ≤ 6 := by
    have : 2 ^ r ≤ 72 := (Nat.pow_le_pow_left two r).trans (Nat.le_of_dvd (by norm_num) pw)
    by_contra c
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 7 ≤ r by omega)
    omega
  have le72 : d ⟨0, h0⟩ ≤ 72 :=
    Nat.le_of_dvd (by norm_num) ((dvd_pow_self _ h0.ne').trans pw)
  interval_cases r
  · have e : d 0 = 72 := by simpa using h
    have : d = ![72] := by
      funext i; fin_cases i; exact e
    subst this; simp
  · have e : d 0 * d 1 = 72 := by simpa [Fin.prod_univ_two] using h
    have c : d 0 ∣ d 1 := chain 0 1 (by decide)
    have q : d 0 ^ 2 ∣ 72 := pw
    have h1 : 1 < d 0 := hd 0
    have b : d 0 ≤ 8 := by
      have := Nat.le_of_dvd (by norm_num) q
      nlinarith
    have : d = ![d 0, d 1] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    generalize d 0 = x at *
    generalize d 1 = y at *
    interval_cases x <;> norm_num at q <;> (try omega)
    · have : y = 36 := by omega
      subst this; simp
    · have : y = 24 := by omega
      subst this; simp
    · have : y = 12 := by omega
      subst this; simp
  · have e : d 0 * d 1 * d 2 = 72 := by simpa [Fin.prod_univ_three] using h
    have c : d 0 ∣ d 1 := chain 0 1 (by decide)
    have c' : d 1 ∣ d 2 := chain 1 2 (by decide)
    have q : d 0 ^ 3 ∣ 72 := pw
    have h1 : 1 < d 0 := hd 0
    have b : d 0 ≤ 4 := by
      have := Nat.le_of_dvd (by norm_num) q
      by_contra c
      have := Nat.pow_le_pow_left (show 5 ≤ d 0 by omega) 3
      omega
    have x2 : d 0 = 2 := by
      generalize d 0 = x at *
      interval_cases x <;> norm_num at q <;> rfl
    have e' : d 1 * d 2 = 36 := by
      rw [x2, mul_assoc] at e; omega
    have q' : d 1 * d 1 ∣ 36 := e' ▸ Nat.mul_dvd_mul_left _ c'
    have b' : d 1 ≤ 6 := by
      have := Nat.le_of_dvd (by norm_num) q'
      nlinarith
    have h2 : 1 < d 1 := hd 1
    rw [x2] at c
    have : d = ![d 0, d 1, d 2] := by
      funext i; fin_cases i <;> rfl
    rw [this, x2]
    generalize d 1 = y at *
    generalize d 2 = z at *
    interval_cases y <;> (try norm_num at q') <;> (try norm_num at c) <;> (try omega)
    · have : z = 18 := by omega
      subst this; simp
    · have : z = 6 := by omega
      subst this; simp
  all_goals
    exfalso
    generalize d ⟨0, h0⟩ = x at *
    interval_cases x <;> norm_num at pw

def T : Fin 6 → Σ r, Fin r → ℕ :=
  ![⟨1, ![72]⟩, ⟨2, ![2, 36]⟩, ⟨2, ![3, 24]⟩, ⟨2, ![6, 12]⟩, ⟨3, ![2, 2, 18]⟩, ⟨3, ![2, 6, 6]⟩]

lemma T_spec (j : Fin 6) : (∀ i, 1 < (T j).2 i) ∧ (∀ i k, i ≤ k → (T j).2 i ∣ (T j).2 k) ∧
    ∏ i, (T j).2 i = 72 := by
  revert j; decide

/-- `x.grp.abelian.smith-normal-form.11.solution`. -/
theorem exercise11 :
    (∀ j : Fin 6, Module.Free ℤ (Model 2 (T j).2 ⧸ torsion ℤ (Model 2 (T j).2)) ∧
      finrank ℤ (Model 2 (T j).2 ⧸ torsion ℤ (Model 2 (T j).2)) = 2 ∧
      Nat.card (torsion ℤ (Model 2 (T j).2)) = 72) ∧
    (∀ (G : Type*) [AddCommGroup G], Module.Free ℤ (G ⧸ torsion ℤ G) →
      finrank ℤ (G ⧸ torsion ℤ G) = 2 → Nat.card (torsion ℤ G) = 72 →
      ∃! j : Fin 6, Nonempty (G ≃+ Model 2 (T j).2)) ∧
    Nat.card {j : Fin 6 // Gens (Model 2 (T j).2) 3} = 1 ∧
    Nat.card {j : Fin 6 // Gens (Model 2 (T j).2) 4} = 4 := by
  have inj : Function.Injective T := by
    intro a b h
    have : ∀ a b : Fin 6, (T a).1 = (T b).1 → (List.ofFn (T a).2 = List.ofFn (T b).2) → a = b := by
      decide
    exact this a b (by rw [h]) (by rw [h])
  have count : ∀ k : ℕ, ∀ j : Fin 6, Gens (Model 2 (T j).2) k ↔ 2 + (T j).1 ≤ k := by
    intro k j
    have least := (exercise12 2 (T j).1 (T j).2 (T_spec j).1 (T_spec j).2.1).1
    exact ⟨fun h => least.2 h, fun h => Gens.mono least.1 h⟩
  refine ⟨fun j => ?_, fun G _ hfree hrank hcard => ?_, ?_, ?_⟩
  · have : ∀ i, NeZero ((T j).2 i) := fun i => ⟨(Nat.zero_lt_of_lt ((T_spec j).1 i)).ne'⟩
    obtain ⟨free, rk, card⟩ :=
      prod_torsion (Fin 2 → ℤ) ((i : Fin (T j).1) → ZMod ((T j).2 i)) inferInstance
    refine ⟨free, by rw [rk]; simp, ?_⟩
    rw [card, Nat.card_pi]
    simp only [Nat.card_zmod]
    exact (T_spec j).2.2
  · have : Finite (torsion ℤ G) := Nat.finite_of_card_ne_zero (by omega)
    have : Module.Finite ℤ (G ⧸ torsion ℤ G) := Module.finite_of_finrank_pos (by omega)
    have : Module.Finite ℤ G := Module.Finite.of_submodule_quotient (torsion ℤ G)
    obtain ⟨_, _, _, s, r, d, _, _, hs, hd, chain, ⟨et⟩, ⟨e⟩⟩ :=
      Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure.diagonalise G
    have : ∀ i, NeZero (d i) := fun i => ⟨by have := hd i; omega⟩
    have prod : ∏ i, d i = 72 := by
      rw [← hcard, Nat.card_congr et.toEquiv, Nat.card_pi]
      simp
    have s2 : s = 2 := by omega
    subst s2
    have mem := chains72 r d hd chain prod
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, T j = ⟨r, d⟩ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩]
    have ex : Nonempty (G ≃+ Model 2 (T j).2) := by
      rw [hj]; exact ⟨e⟩
    refine ⟨j, ex, fun k ⟨f⟩ => inj ?_⟩
    obtain ⟨g⟩ := ex
    exact (Arche.Lessons.Astra.AbelianSmithNormalForm2.Layers.unique (s := 2) (t := 2) (T k).2 (T j).2
      (T_spec k).1 (T_spec k).2.1 (T_spec j).1 (T_spec j).2.1 (f.symm.trans g)).2
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (count 3)), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (count 4)), Nat.card_eq_fintype_card]
    decide

/-! ### Exercise 13 -/

open Arche.Lessons.Astra.AbelianSmithNormalForm2 in
/-- `x.grp.abelian.smith-normal-form.13.solution`. -/
theorem exercise13 (n : ℕ) :
    (∀ H H' : AddSubgroup (Fin n → ℤ),
      Nonempty (((Fin n → ℤ) ⧸ H) ≃+ ((Fin n → ℤ) ⧸ H')) ↔
        ∃ α : (Fin n → ℤ) ≃+ (Fin n → ℤ), H.map α.toAddMonoidHom = H') ∧
    (∀ α : (Fin n → ℤ) ≃+ (Fin n → ℤ), ∃ U : Matrix (Fin n) (Fin n) ℤ,
      IsUnit U.det ∧ ∀ v, α v = Matrix.vecMul v U) := by
  refine ⟨fun H H' => ⟨fun ⟨iso⟩ => ?_, fun ⟨α, h⟩ => ?_⟩, fun α => ?_⟩
  rotate_left
  · exact ⟨QuotientAddGroup.congr H H' α h⟩
  · have mat : ∀ β : (Fin n → ℤ) ≃+ (Fin n → ℤ), ∀ v,
        Matrix.vecMul v (Matrix.of fun i => β (Pi.single i 1)) = β v := by
      intro β v
      conv_rhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      funext j
      show ∑ i, v i * β (Pi.single i 1) j = _
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Pi.single i (v i) = v i • (Pi.single i 1 : Fin n → ℤ) := by
        rw [← Pi.single_smul]; simp
      rw [this, map_zsmul]
      simp
    refine ⟨_, ?_, fun v => (mat α v).symm⟩
    refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i => α.symm (Pi.single i 1)) ?_
    funext i
    have := mat α.symm (α (Pi.single i 1))
    rw [α.symm_apply_apply] at this
    funext j
    have e := congrFun this j
    rw [Matrix.mul_apply_eq_vecMul]
    show Matrix.vecMul (α (Pi.single i 1)) _ j = _
    rw [e, Matrix.one_eq_pi_single]
  · obtain ⟨k, hk, d, ⟨pos, ch, B, C, diag⟩, -, ⟨q⟩⟩ :=
      Smith.certificate (Pi.basisFun ℤ (Fin n)) H
    obtain ⟨k', hk', d', ⟨pos', ch', B', C', diag'⟩, -, ⟨q'⟩⟩ :=
      Smith.certificate (Pi.basisFun ℤ (Fin n)) H'
    have m : Shared.Model (n - k) d ≃+ Shared.Model (n - k') d' :=
      (AddEquiv.prodComm.trans q.symm).trans (iso.trans (q'.trans AddEquiv.prodComm))
    have read := Layers.readLayers d d' pos pos' (fun p _ j => Layers.invariant m p j)
    have : k = k' := by have := read.1; omega
    subst this
    have dd : d = d' := Layers.sortedEqual d d' pos ch pos' ch' read.2
    subst dd
    let α : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := B.equiv B' (Equiv.refl _)
    refine ⟨α.toAddEquiv, ?_⟩
    have gen : ∀ (K : AddSubgroup (Fin n → ℤ)) (D : Basis (Fin k) ℤ K),
        K = (span ℤ (Set.range fun i => (D i).val)).toAddSubgroup := by
      intro K D
      apply le_antisymm
      · intro x hx
        have e := congrArg (fun y : K => y.val) (D.sum_repr ⟨x, hx⟩)
        simp only [AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul] at e
        rw [mem_toAddSubgroup, ← e]
        exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
      · intro x hx
        have : span ℤ (Set.range fun i => (D i).val) ≤ K.toIntSubmodule := by
          rw [span_le]
          rintro _ ⟨i, rfl⟩
          exact (D i).2
        exact this hx
    have img : (fun i => α (C i).val) = fun i => (C' i).val := by
      funext i
      rw [diag, diag', map_zsmul]
      simp [α]
    have key : (span ℤ (Set.range fun i => (C i).val)).map α.toLinearMap =
        span ℤ (Set.range fun i => (C' i).val) := by
      rw [map_span, ← Set.range_comp]
      exact congrArg (fun f => span ℤ (Set.range f)) img
    rw [gen H' C']
    conv_lhs => rw [gen H C]
    exact congrArg Submodule.toAddSubgroup key

/-! ### Exercise 14 -/

/-- `x.grp.abelian.smith-normal-form.14.solution`, with the example `ℤ × C₂`. -/
theorem exercise14 :
    (∀ (G : Type*) [AddCommGroup G] [Module.Finite ℤ G],
      Nat.card {C : AddSubgroup G // C ⊓ (torsion ℤ G).toAddSubgroup = ⊥ ∧
          C ⊔ (torsion ℤ G).toAddSubgroup = ⊤}
        = Nat.card (torsion ℤ G) ^ finrank ℤ (G ⧸ torsion ℤ G)) ∧
    (AddSubgroup.closure {((1, 0) : ℤ × ZMod 2)} ≠ AddSubgroup.closure {((1, 1) : ℤ × ZMod 2)} ∧
      ∀ C : AddSubgroup (ℤ × ZMod 2),
        (C ⊓ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup = ⊥ ∧
          C ⊔ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup = ⊤) ↔
        (C = AddSubgroup.closure {((1, 0) : ℤ × ZMod 2)} ∨
          C = AddSubgroup.closure {((1, 1) : ℤ × ZMod 2)})) := by
  refine ⟨fun G _ _ => ?_, ?_, fun C => ?_⟩
  · set p := torsion ℤ G with hp
    have : Finite p := Module.finite_of_fg_torsion p (hp ▸ torsion_isTorsion)
    have e1 : {C : AddSubgroup G // C ⊓ p.toAddSubgroup = ⊥ ∧ C ⊔ p.toAddSubgroup = ⊤} ≃
        {q : Submodule ℤ G // IsCompl p q} := by
      refine Equiv.subtypeEquiv AddSubgroup.toIntSubmodule.toEquiv fun C => ?_
      have h : p = AddSubgroup.toIntSubmodule p.toAddSubgroup := rfl
      conv_rhs => rw [h]
      show _ ↔ IsCompl (AddSubgroup.toIntSubmodule p.toAddSubgroup) (AddSubgroup.toIntSubmodule C)
      rw [AddSubgroup.toIntSubmodule.isCompl_iff.symm, isCompl_comm, isCompl_iff,
        disjoint_iff, codisjoint_iff]
    rw [Nat.card_congr (e1.trans (isComplEquivProj p))]
    obtain ⟨σ, hσ⟩ := projective_lifting_property p.mkQ LinearMap.id p.mkQ_surjective
    have sec : ∀ y, p.mkQ (σ y) = y := fun y => LinearMap.congr_fun hσ y
    have mk0 : ∀ x : p, p.mkQ x = 0 := fun x => (Submodule.Quotient.mk_eq_zero p).2 x.2
    have mem : ∀ x, x - σ (p.mkQ x) ∈ p := fun x => by
      rw [← Submodule.Quotient.mk_eq_zero p, ← mkQ_apply, map_sub, sec, sub_self]
    let f0 : G →ₗ[ℤ] p := LinearMap.codRestrict p (LinearMap.id - σ.comp p.mkQ) mem
    have f0p : ∀ x : p, f0 x = x := fun x => Subtype.ext (by
      show (x : G) - σ (p.mkQ x) = x
      rw [mk0, map_zero, sub_zero])
    have lift : ∀ f : {f : G →ₗ[ℤ] p // ∀ x : p, f x = x}, p ≤ LinearMap.ker (f.1 - f0) := by
      intro f x hx
      have h1 := f.2 ⟨x, hx⟩
      have h2 := f0p ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, h1, h2, sub_self]
    have e2 : {f : G →ₗ[ℤ] p // ∀ x : p, f x = x} ≃ ((G ⧸ p) →ₗ[ℤ] p) :=
      { toFun := fun f => p.liftQ (f.1 - f0) (lift f)
        invFun := fun g => ⟨f0 + g.comp p.mkQ, fun x => by
          rw [LinearMap.add_apply, LinearMap.comp_apply, mk0, map_zero, add_zero, f0p]⟩
        left_inv := fun f => by
          apply Subtype.ext
          refine LinearMap.ext fun x => ?_
          show f0 x + (f.1 x - f0 x) = f.1 x
          abel
        right_inv := fun g => by
          refine Submodule.linearMap_qext p (LinearMap.ext fun x => ?_)
          show (f0 x + g (p.mkQ x)) - f0 x = g (p.mkQ x)
          abel }
    rw [Nat.card_congr (e2.trans ((Module.finBasis ℤ (G ⧸ p)).constr ℤ).symm.toEquiv),
      Nat.card_fun, Nat.card_fin]
  · intro h
    have : ((1, 0) : ℤ × ZMod 2) ∈ AddSubgroup.closure {((1, 1) : ℤ × ZMod 2)} :=
      h ▸ AddSubgroup.subset_closure rfl
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 this
    have h1 : k = 1 := by simpa using congrArg Prod.fst hk
    subst h1
    exact absurd (congrArg Prod.snd hk) (by decide)
  · have tor : ∀ v : ℤ × ZMod 2, v ∈ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup ↔ v.1 = 0 := by
      intro v
      rw [mem_toAddSubgroup, mem_torsion_iff]
      constructor
      · rintro ⟨⟨a, ha⟩, h⟩
        have h1 : a * v.1 = 0 := congrArg Prod.fst h
        exact (mul_eq_zero.1 h1).resolve_left (nonZeroDivisors.ne_zero ha)
      · intro h
        refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
        show (2 : ℤ) • v = 0
        refine Prod.ext (by simp [h]) ?_
        have : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := by decide
        exact this v.2
    have good : ∀ e : ZMod 2,
        AddSubgroup.closure {((1, e) : ℤ × ZMod 2)} ⊓ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup = ⊥ ∧
        AddSubgroup.closure {((1, e) : ℤ × ZMod 2)} ⊔ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup = ⊤ := by
      intro e
      constructor
      · rw [eq_bot_iff]
        rintro v ⟨hv, ht⟩
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hv
        have : k = 0 := by simpa using (tor _).1 ht
        simp [this]
      · rw [eq_top_iff]
        intro v _
        refine AddSubgroup.mem_sup.2 ⟨v.1 • (1, e), AddSubgroup.zsmul_mem _
          (AddSubgroup.subset_closure rfl) _, v - v.1 • (1, e), (tor _).2 (by simp),
          add_sub_cancel _ _⟩
    constructor
    · rintro ⟨hinf, hsup⟩
      have : ((1, 0) : ℤ × ZMod 2) ∈ C ⊔ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup :=
        hsup ▸ AddSubgroup.mem_top _
      obtain ⟨c, hc, t, ht, sum⟩ := AddSubgroup.mem_sup.1 this
      have c1 : c.1 = 1 := by
        have := congrArg Prod.fst sum
        rw [Prod.fst_add, (tor t).1 ht, add_zero] at this
        exact this
      have gen : C = AddSubgroup.closure {c} := by
        apply le_antisymm
        · intro x hx
          have d : x - x.1 • c ∈ C ⊓ (torsion ℤ (ℤ × ZMod 2)).toAddSubgroup :=
            AddSubgroup.mem_inf.2 ⟨AddSubgroup.sub_mem _ hx (AddSubgroup.zsmul_mem _ hc _),
              (tor _).2 (by simp [c1])⟩
          rw [hinf, AddSubgroup.mem_bot, sub_eq_zero] at d
          exact AddSubgroup.mem_closure_singleton.2 ⟨x.1, d.symm⟩
        · rw [AddSubgroup.closure_le]
          simpa using hc
      have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases two c.2 with h | h
      · left; rw [gen, show c = (1, 0) from Prod.ext c1 h]
      · right; rw [gen, show c = (1, 1) from Prod.ext c1 h]
    · rintro (rfl | rfl)
      exacts [good 0, good 1]

/-! ### Exercise 15 -/

/-- The relation matrix `I + aS` for `n = m + 2`; row `i` is the relation `x_i + a x_{i+1}`. -/
def M15 (m : ℕ) (a : ℤ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  Matrix.of fun i => Pi.single i 1 + a • Pi.single (i + 1) 1

/-- The group `G_{m+2,a}`. -/
abbrev G15 (m : ℕ) (a : ℤ) :=
  (Fin (m + 2) → ℤ) ⧸ AddSubgroup.closure (Set.range fun i => M15 m a i)

lemma iso15 (m : ℕ) (a : ℤ) : Nonempty (G15 m a ≃+ ZMod (1 - (-a) ^ (m + 2)).natAbs) ∧
    AddSubgroup.closure {(QuotientAddGroup.mk (Pi.single (Fin.last (m + 1)) 1) : G15 m a)} = ⊤ := by
  set N : ℤ := 1 - (-a) ^ (m + 2) with hN
  set R := AddSubgroup.closure (Set.range fun i => M15 m a i)
  set L : Fin (m + 2) := Fin.last (m + 1) with hL
  let w : Fin (m + 2) → ℤ := fun i => (-a) ^ (m + 1 - i.val)
  have nz : (N : ZMod N.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl)
  let ψ : (Fin (m + 2) → ℤ) →+ ZMod N.natAbs :=
    AddMonoidHom.mk' (fun v => ((∑ i, v i * w i : ℤ) : ZMod N.natAbs)) (fun x y => by
      simp [add_mul, Finset.sum_add_distrib])
  have single : ∀ (i : Fin (m + 2)) (c : ℤ), ψ (Pi.single i c) = ((c * w i : ℤ) : ZMod N.natAbs) := by
    intro i c
    show ((∑ j, (Pi.single i c : Fin (m + 2) → ℤ) j * w j : ℤ) : ZMod N.natAbs) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp
  have rel : ∀ i : Fin (m + 2), M15 m a i = Pi.single i 1 + a • Pi.single (i + 1) 1 := fun i => rfl
  have wL : w L = 1 := by simp [w, hL]
  have inner : ∀ i : Fin (m + 2), i ≠ L → w i + a * w (i + 1) = 0 := by
    intro i hi
    have lt : i.val < m + 1 := Fin.val_lt_last hi
    have v : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
    have e : m + 1 - i.val = (m + 1 - (i + 1).val) + 1 := by omega
    simp only [w]
    rw [e, pow_succ]; ring
  have kills : ∀ i, ψ (M15 m a i) = 0 := by
    intro i
    rw [rel, map_add, map_zsmul, single, single, one_mul, one_mul, zsmul_eq_mul,
      ← Int.cast_mul, ← Int.cast_add]
    by_cases hi : i = L
    · subst hi
      have h0 : L + 1 = 0 := by simp [hL]
      have : w L + a * w (L + 1) = N := by
        rw [wL, h0]
        show 1 + a * (-a) ^ (m + 1 - (0 : Fin (m + 2)).val) = N
        rw [hN, Fin.val_zero, Nat.sub_zero, pow_succ (-a) (m + 1)]; ring
      rw [show (a : ℤ) = ((a : ℤ)) from rfl]
      simpa [this] using nz
    · simp [inner i hi]
  have le : R ≤ ψ.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact kills i
  have surj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨Pi.single L z, by rw [single, wL, mul_one]⟩
  let q : (Fin (m + 2) → ℤ) →+ G15 m a := QuotientAddGroup.mk' R
  have qrel : ∀ i, q (M15 m a i) = 0 := fun i =>
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have step : ∀ i : Fin (m + 2), q (Pi.single i 1) = w i • q (Pi.single L 1) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => rw [← hL, wL, one_zsmul]
    | cast i ih =>
      have ne : i.castSucc ≠ L := Fin.castSucc_ne_last i
      have s : i.castSucc + 1 = i.succ := Fin.coeSucc_eq_succ
      have h := qrel i.castSucc
      rw [rel, map_add, map_zsmul, s, ih] at h
      have e : w i.castSucc = -(a * w i.succ) := by
        have := inner _ ne
        rw [s] at this
        omega
      rw [eq_neg_of_add_eq_zero_left h, e, neg_zsmul, mul_zsmul']
      rw [smul_comm]
  have all : ∀ v, q v = (∑ i, v i * w i) • q (Pi.single L 1) := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_smul.symm
    have : Pi.single i (v i) = v i • (Pi.single i 1 : Fin (m + 2) → ℤ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_zsmul, step, mul_zsmul]
  have NL : N • q (Pi.single L 1) = 0 := by
    have h := qrel L
    have h0 : L + 1 = 0 := by simp [hL]
    rw [rel, map_add, map_zsmul, h0, step 0, ← mul_zsmul'] at h
    have : (1 : ℤ) + w 0 * a = N := by
      show 1 + (-a) ^ (m + 1 - (0 : Fin (m + 2)).val) * a = N
      rw [hN, Fin.val_zero, Nat.sub_zero, pow_succ (-a) (m + 1)]; ring
    rw [← this, add_zsmul, one_zsmul, mul_zsmul']
    rwa [mul_zsmul'] at h
  have ker : ψ.ker = R := by
    refine le_antisymm (fun v hv => ?_) le
    have hv' : ((∑ i, v i * w i : ℤ) : ZMod N.natAbs) = 0 := hv
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd] at hv'
    obtain ⟨k, hk⟩ := hv'
    refine (QuotientAddGroup.eq_zero_iff v).1 ?_
    show q v = 0
    rw [all, hk, mul_comm, mul_zsmul, NL, zsmul_zero]
  refine ⟨⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ surj)⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective R x
  exact AddSubgroup.mem_closure_singleton.2 ⟨_, (all v).symm⟩

/-- `x.grp.abelian.smith-normal-form.15.solution`; here `n = m + 2`. -/
theorem exercise15 :
    (∀ (m : ℕ) (a : ℤ),
      Nonempty (G15 m a ≃+ ZMod (1 - (-a) ^ (m + 2)).natAbs) ∧
      IsAddCyclic (G15 m a) ∧
      AddSubgroup.closure {(QuotientAddGroup.mk (Pi.single (Fin.last (m + 1)) 1) : G15 m a)} = ⊤ ∧
      (1 - (-a) ^ (m + 2) = 0 ↔ a = -1 ∨ (a = 1 ∧ Even (m + 2))) ∧
      (M15 m a).det = 1 - (-a) ^ (m + 2) ∧
      (Finite (G15 m a) ↔ (M15 m a).det ≠ 0) ∧
      ((M15 m a).det ≠ 0 → Nat.card (G15 m a) = (M15 m a).det.natAbs) ∧
      ((M15 m a).submatrix Fin.castSucc Fin.castSucc).det = 1 ∧
      (∃ P Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
        P * M15 m a * Q = Matrix.diagonal
          (Function.update 1 (Fin.last (m + 1)) ((1 - (-a) ^ (m + 2)).natAbs : ℤ)))) ∧
    -- (a)
    (∀ m : ℕ, (Even (m + 2) → Nonempty (G15 m 1 ≃+ ℤ)) ∧
      (Odd (m + 2) → Nonempty (G15 m 1 ≃+ ZMod 2))) ∧
    -- (b)
    Nonempty (G15 0 2 ≃+ ZMod 3) ∧ Nonempty (G15 1 2 ≃+ ZMod 9) ∧ Nonempty (G15 2 2 ≃+ ZMod 15) ∧
    Nonempty (G15 1 (-2) ≃+ ZMod 7) ∧ (∀ m : ℕ, Nonempty (G15 m (-1) ≃+ ℤ)) := by
  refine ⟨fun m a => ?_, fun m => ⟨fun h => ?_, fun h => ?_⟩, (iso15 0 2).1, (iso15 1 2).1,
    (iso15 2 2).1, (iso15 1 (-2)).1, fun m => ?_⟩
  rotate_left
  · have e : (1 - (-1 : ℤ) ^ (m + 2)).natAbs = 0 := by rw [h.neg_one_pow]; rfl
    have := (iso15 m 1).1
    rw [e] at this
    exact this
  · have e : (1 - (-1 : ℤ) ^ (m + 2)).natAbs = 2 := by rw [h.neg_one_pow]; rfl
    have := (iso15 m 1).1
    rwa [e] at this
  · have e : (1 - (- -1 : ℤ) ^ (m + 2)).natAbs = 0 := by simp
    have := (iso15 m (-1)).1
    rw [e] at this
    exact this
  set N : ℤ := 1 - (-a) ^ (m + 2) with hN
  set L : Fin (m + 2) := Fin.last (m + 1) with hL
  obtain ⟨⟨iso⟩, gen⟩ := iso15 m a
  rw [← hN] at iso
  -- the matrices
  let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
    (M15 m a).updateRow L (Pi.single L 1)
  let c : Fin (m + 2) → ℤ := fun j => if j = L then 1 else (-a) ^ (j.val + 1)
  let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := (1 : Matrix _ _ ℤ).updateRow L c
  have Mval : ∀ i j, M15 m a i j = (if j = i then 1 else 0) + a * (if j = i + 1 then 1 else 0) := by
    intro i j
    simp [M15, Pi.single_apply]
  have vsucc : ∀ i : Fin (m + 2), i ≠ L → (i + 1).val = i.val + 1 := fun i hi =>
    Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
  have Utri : U.BlockTriangular id := by
    intro i j (h : j < i)
    by_cases hi : i = L
    · subst hi
      simp [U, h.ne]
    · have h1 : j ≠ i + 1 := fun e => by
        have := congrArg Fin.val e
        rw [vsucc i hi] at this
        have : j.val < i.val := h
        omega
      simp [U, Matrix.updateRow_ne hi, Mval, h.ne, h1]
  have Udet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular Utri]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = L
    · subst hi; simp [U]
    · have h1 : i ≠ i + 1 := fun e => by
        have := congrArg Fin.val e
        rw [vsucc i hi] at this
        omega
      simp [U, Matrix.updateRow_ne hi, Mval, h1]
  have Ptri : P.BlockTriangular OrderDual.toDual := by
    intro i j h
    have h : i < j := h
    have hi : i ≠ L := fun e => absurd (Fin.le_last j) (not_le.2 (by rw [← hL, ← e]; exact h))
    simp [P, Matrix.updateRow_ne hi, h.ne]
  have Pdet : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P Ptri]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = L
    · subst hi; simp [P, c]
    · simp [P, Matrix.updateRow_ne hi]
  have PM : P * M15 m a = Matrix.diagonal (Function.update 1 L N) * U := by
    funext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i = L
    · subst hi
      have UL : U L j = if j = L then 1 else 0 := by simp [U, Pi.single_apply]
      rw [Function.update_self, UL, Matrix.mul_apply]
      have PL : ∀ k, P L k = c k := fun k => by simp [P]
      simp only [PL, Mval, mul_add, Finset.sum_add_distrib]
      have first : ∑ k, c k * (if j = k then (1 : ℤ) else 0) = c j := by simp
      rw [first]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
      · have h0 : (0 : Fin (m + 2)) = L + 1 := by simp [hL]
        have second : ∑ k, c k * (a * if (0 : Fin (m + 2)) = k + 1 then 1 else 0) = a := by
          rw [Finset.sum_eq_single L]
          · rw [if_pos h0]; simp [c]
          · intro k _ hk
            rw [if_neg (fun e => hk (add_right_cancel (e.symm.trans h0))), mul_zero, mul_zero]
          · simp
        have z : (0 : Fin (m + 2)) ≠ L := by
          rw [hL]; exact (Fin.last_pos' (n := m + 1)).ne
        rw [second, if_neg z, mul_zero]
        show (if (0 : Fin (m + 2)) = L then 1 else (-a) ^ ((0 : Fin (m + 2)).val + 1)) + a = 0
        rw [if_neg z, Fin.val_zero]; ring
      · have second : ∑ k, c k * (a * if t.succ = k + 1 then 1 else 0) = c t.castSucc * a := by
          rw [Finset.sum_eq_single t.castSucc]
          · rw [if_pos Fin.coeSucc_eq_succ.symm, mul_one]
          · intro k _ hk
            rw [if_neg (fun e => hk (add_right_cancel
              (e.symm.trans Fin.coeSucc_eq_succ.symm))), mul_zero, mul_zero]
          · simp
        have cs : c t.castSucc = (-a) ^ (t.val + 1) := by
          have : t.castSucc ≠ L := Fin.castSucc_ne_last t
          simp [c, this]
        rw [second, cs]
        by_cases ht : t.succ = L
        · have tv : t.val = m := by
            have := congrArg Fin.val ht
            simp [hL] at this
            exact this
          rw [ht, if_pos rfl, mul_one, hN, tv]
          simp only [c, if_true]
          ring
        · rw [if_neg ht, mul_zero]
          simp only [c, if_neg ht, Fin.val_succ]
          ring
    · have r : (P * M15 m a) i j = M15 m a i j := by
        rw [Matrix.mul_apply]
        simp [P, Matrix.updateRow_ne hi, Matrix.one_apply]
      rw [r, Function.update_of_ne hi]
      simp [U, Matrix.updateRow_ne hi]
  have det : (M15 m a).det = N := by
    have := congrArg Matrix.det PM
    rw [Matrix.det_mul, Matrix.det_mul, Pdet, Udet, one_mul, mul_one, Matrix.det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ _)] at this
    simpa using this
  have fin : Finite (G15 m a) ↔ N ≠ 0 := by
    constructor
    · intro _ h
      have : Finite (ZMod N.natAbs) := Finite.of_equiv _ iso.toEquiv
      rw [h, Int.natAbs_zero] at this
      exact not_finite (ZMod 0)
    · intro h
      have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.2 h⟩
      exact Finite.of_equiv _ iso.symm.toEquiv
  refine ⟨⟨iso⟩, isAddCyclic_of_surjective iso.symm iso.symm.surjective, gen, ?_, det,
    by rw [det]; exact fin, fun _ => ?_, ?_, ?_⟩
  · constructor
    · intro h
      have p : (-a) ^ (m + 2) = 1 := by omega
      rcases (pow_eq_one_iff_cases.1 p) with h0 | h1 | ⟨h1, he⟩
      · omega
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, he⟩
    · rintro (h | ⟨h, he⟩)
      · subst h; simp [hN]
      · rw [hN, h, he.neg_one_pow, sub_self]
  · rw [det, Nat.card_congr iso.toEquiv, Nat.card_zmod]
  · have tri : ((M15 m a).submatrix Fin.castSucc Fin.castSucc).BlockTriangular id := by
      intro i j (h : j < i)
      have := Utri (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_lt_castSucc_iff.2 h)
      rw [Matrix.submatrix_apply]
      simpa [U, Matrix.updateRow_ne (show i.castSucc ≠ L from Fin.castSucc_ne_last i)] using this
    rw [Matrix.det_of_isUpperTriangular tri]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 : i.castSucc ≠ i.castSucc + 1 := fun e => by
      have := congrArg Fin.val e
      rw [vsucc _ (Fin.castSucc_ne_last i)] at this
      omega
    rw [Matrix.submatrix_apply, Mval, if_pos rfl, if_neg h1, mul_zero, add_zero]
  · have Sdet : IsUnit (Matrix.diagonal (Function.update 1 L (if N < 0 then (-1 : ℤ) else 1)) :
        Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ).det := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      split_ifs <;> simp
    refine ⟨Matrix.diagonal (Function.update 1 L (if N < 0 then (-1 : ℤ) else 1)) * P, U⁻¹,
      by rw [Matrix.det_mul, Pdet, mul_one]; exact Sdet, ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Udet]; simp
    · rw [Matrix.mul_assoc (Matrix.diagonal _), PM, ← Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv U (by rw [Udet]; exact isUnit_one), Matrix.mul_one,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = L
      · subst hi
        rw [Function.update_self, Function.update_self, Function.update_self]
        split_ifs <;> omega
      · simp [Function.update_of_ne hi]

end Arche.Lessons.Sol.L4.B5
