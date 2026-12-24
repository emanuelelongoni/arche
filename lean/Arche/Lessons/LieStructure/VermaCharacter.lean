import Arche.Lessons.LieStructure.Verma

/-! `ring.lie-structure.weyl-character.proof`, step 2: the dimension of a weight space of `M(μ)` is
the number of ways to write the difference of the weights as a sum of positive roots. -/
namespace Arche.Lessons.LieStructure.VermaCharacter
open Module LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights Verma
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w

/-- Subspaces of independent subspaces that span everything are equal to them. -/
lemma eq_of_indep {V κ : Type*} [AddCommGroup V] [Module ℂ V] {W S : κ → Submodule ℂ V}
    (ind : iSupIndep W) (le : ∀ k, S k ≤ W k) (top : ⨆ k, S k = ⊤) (k : κ) : W k = S k := by
  refine le_antisymm (fun x hx => ?_) (le k)
  have m : x ∈ S k ⊔ ⨆ j, ⨆ _ : j ≠ k, W j := by
    refine (?_ : ⨆ j, S j ≤ _) (by rw [top]; trivial)
    refine iSup_le fun j => ?_
    by_cases q : j = k
    · rw [q]; exact le_sup_left
    · exact le_sup_of_le_right ((le j).trans (le_iSup₂_of_le j q le_rfl))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp m
  have : z = 0 := Submodule.disjoint_def.mp (ind k) z (by
    have := Submodule.sub_mem _ hx (le k hy)
    rwa [add_sub_cancel_left] at this) hz
  rw [this, add_zero]; exact hy

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

/-- With a basis of weight vectors the multiplicities are counted by the basis. -/
lemma finrank_wt {V κ : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (hH : IsToral H) (B : Basis κ ℂ V) {ω : κ → Dual ℂ H} (hB : ∀ i, B i ∈ wt H V (ω i))
    (ν : Dual ℂ H) : finrank ℂ (wt H V ν) = Nat.card {i // ω i = ν} := by
  have e : wt H V ν = Submodule.span ℂ (Set.range fun i : {i // ω i = ν} => B i) := by
    refine eq_of_indep (S := fun ν => Submodule.span ℂ (Set.range fun i : {i // ω i = ν} => B i))
      (indep V hH) (fun ν => ?_) ?_ ν
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, rfl⟩, rfl⟩; exact hB i
    · rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem (ω i) (Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩)
  rw [e]
  exact finrank_eq_nat_card_basis
    (Basis.span (B.linearIndependent.comp _ Subtype.val_injective : LinearIndependent ℂ
      fun i : {i // ω i = ν} => B i))

/-- The number of ways to write `ν` as a sum of elements of `S`. -/
noncomputable def ways (S : Set (Dual ℂ H)) (ν : Dual ℂ H) : ℕ :=
  Nat.card {m : Multiset (Dual ℂ H) // (∀ x ∈ m, x ∈ S) ∧ m.sum = ν}

variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

/-- An element of `H` at which every positive root is a positive integer. -/
lemma height (hb : IsBase a P) : ∃ h0 : H, (∀ i, a i h0 = 1) ∧
    ∀ α ∈ P, ∃ m : ℕ, 0 < m ∧ α h0 = m := by
  obtain ⟨h0, hh0⟩ := hb.level
  refine ⟨h0, hh0, fun α hα => ?_⟩
  obtain ⟨k, hk⟩ := hb.coord α hα
  refine ⟨∑ i, k i, Nat.pos_of_ne_zero fun z => (hb.sub hα).1 ?_, ?_⟩
  · rw [hk]
    exact Finset.sum_eq_zero fun i hi => by rw [Finset.sum_eq_zero_iff.mp z i hi, zero_smul]
  · rw [hk]; simp [LinearMap.sum_apply, hh0]

include hH in
lemma ways_finite (hb : IsBase a P) {S : Set (Dual ℂ H)} (hS : S ⊆ P) (ν : Dual ℂ H) :
    Finite {m : Multiset (Dual ℂ H) // (∀ x ∈ m, x ∈ S) ∧ m.sum = ν} := by
  classical
  obtain ⟨h0, -, pos⟩ := height hb
  have fS : Finite S := ((roots_finite hH.1).subset (hS.trans hb.sub)).to_subtype
  have bd (m : Multiset (Dual ℂ H)) (hm : ∀ x ∈ m, x ∈ S) : (m.card : ℝ) ≤ (m.sum h0).re := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      have := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
      obtain ⟨k, k0, hk⟩ := pos x (hS (hm x (Multiset.mem_cons_self x m)))
      rw [Multiset.sum_cons, LinearMap.add_apply, Complex.add_re, hk, Complex.natCast_re,
        Multiset.card_cons]
      have : (1 : ℝ) ≤ k := by exact_mod_cast k0
      push_cast; linarith
  have fin : {l : List S | l.length ≤ ⌊(ν h0).re⌋₊}.Finite := List.finite_length_le S _
  suffices h : {m : Multiset (Dual ℂ H) | (∀ x ∈ m, x ∈ S) ∧ m.sum = ν}.Finite from h.to_subtype
  refine ((fin.image fun l => ((l.map Subtype.val : List (Dual ℂ H)) :
    Multiset (Dual ℂ H))).subset ?_)
  rintro m ⟨hm, rfl⟩
  have c := bd m hm
  induction m using Quotient.inductionOn with
  | _ l =>
    refine ⟨l.attach.map fun x => ⟨x.1, hm x.1 x.2⟩, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq, List.length_map, List.length_attach]
      exact Nat.le_floor c
    · simp only [List.map_map]
      change ((l.attach.map Subtype.val : List (Dual ℂ H)) : Multiset (Dual ℂ H)) = _
      rw [List.attach_map_subtype_val]; rfl

include hH in
/-- The rule for one more root: `α` occurs or not. -/
lemma ways_insert (hb : IsBase a P) {S : Set (Dual ℂ H)} {α : Dual ℂ H} (hS : insert α S ⊆ P)
    (hα : α ∉ S) (ν : Dual ℂ H) :
    ways (insert α S) ν = ways S ν + ways (insert α S) (ν - α) := by
  classical
  have := ways_finite hH hb hS (ν - α)
  have := ways_finite hH hb ((Set.subset_insert α S).trans hS) ν
  rw [ways, ways, ways, ← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun s : {m : Multiset (Dual ℂ H) // (∀ x ∈ m, x ∈ S) ∧ m.sum = ν} ⊕
        {m : Multiset (Dual ℂ H) // (∀ x ∈ m, x ∈ insert α S) ∧ m.sum = ν - α} =>
      (Sum.elim (fun m => ⟨m.1, fun x hx => .inr (m.2.1 x hx), m.2.2⟩)
        (fun m => ⟨α ::ₘ m.1, fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact .inl rfl
          · exact m.2.1 x hx, by rw [Multiset.sum_cons, m.2.2, add_sub_cancel]⟩) s :
        {m : Multiset (Dual ℂ H) // (∀ x ∈ m, x ∈ insert α S) ∧ m.sum = ν})) ⟨?_, ?_⟩)).symm
  · rintro (m | m) (m' | m') h
    · have : m.1 = m'.1 := by simp only [Sum.elim_inl, Subtype.mk.injEq] at h; exact h
      exact congrArg Sum.inl (Subtype.ext this)
    · exfalso
      have : m.1 = α ::ₘ m'.1 := congrArg Subtype.val h
      exact hα (m.2.1 α (this ▸ Multiset.mem_cons_self _ _))
    · exfalso
      have : α ::ₘ m.1 = m'.1 := congrArg Subtype.val h
      exact hα (m'.2.1 α (this ▸ Multiset.mem_cons_self _ _))
    · have : α ::ₘ m.1 = α ::ₘ m'.1 := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext ((Multiset.cons_inj_right α).mp this))
  · rintro ⟨m, hm, rfl⟩
    by_cases h : α ∈ m
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem h
      exact ⟨.inr ⟨m', fun x hx => hm x (Multiset.mem_cons_of_mem hx), by
        rw [Multiset.sum_cons, add_sub_cancel_left]⟩, rfl⟩
    · exact ⟨.inl ⟨m, fun x hx => (hm x hx).resolve_left fun e => h (e ▸ hx), rfl⟩, rfl⟩

omit [FiniteDimensional ℂ L] in
open scoped Classical in
lemma ways_empty (ν : Dual ℂ H) : ways (∅ : Set (Dual ℂ H)) ν = if ν = 0 then 1 else 0 := by
  rw [ways]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun m m' => Subtype.ext ?_⟩, ⟨0, by simp, by simp [h]⟩⟩
    rw [Multiset.eq_zero_of_forall_notMem fun x hx => m.2.1 x hx,
      Multiset.eq_zero_of_forall_notMem fun x hx => m'.2.1 x hx]
  · rw [Nat.card_eq_zero]
    refine .inl ⟨fun m => h ?_⟩
    rw [← m.2.2, Multiset.eq_zero_of_forall_notMem fun x hx => m.2.1 x hx, Multiset.sum_zero]

include hL hH in
/-- `N⁻` has a basis of vectors `y_α ∈ L_(-α)`, one for each positive root. -/
lemma basis_lower (hb : IsBase a P) : ∃ (n : ℕ) (p : Fin n → Dual ℂ H)
    (bN : Basis (Fin n) ℂ (lower H a)), Function.Injective p ∧ Set.range p = P ∧
      ∀ i, (bN i : L) ∈ rootSpace H (-p i) := by
  have := ((roots_finite hH.1).subset hb.sub).fintype
  let q := (Fintype.equivFin P).symm
  have ex (i) : ∃ y ∈ rootSpace H (-(q i : Dual ℂ H)), y ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (neg_root hL hH (hb.sub (q i).2)).2
  choose y hy ny using ex
  have inj : Function.Injective fun i => -(q i : Dual ℂ H) :=
    neg_injective.comp (Subtype.val_injective.comp q.injective)
  have li : LinearIndependent ℂ y :=
    ((decomposition hH.1).1.comp inj).linearIndependent _ hy ny
  have sp : Submodule.span ℂ (Set.range y) = lower H a := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hb.coord _ (q i).2
      have k0 : k ≠ 0 := by
        rintro rfl
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hk
        exact (hb.sub (q i).2).1 hk
      refine Submodule.mem_iSup_of_mem ⟨k, k0⟩ ?_
      have := hy i
      rwa [hk] at this
    · refine iSup_le fun k => ?_
      by_cases b : rootSpace H (-∑ i, k.1 i • a i) = ⊥
      · rw [b]; exact bot_le
      have n0 : ∑ i, k.1 i • a i ≠ 0 := fun z => k.2 (hb.injective (by simpa using z))
      have rt : -∑ i, k.1 i • a i ∈ roots H := ⟨neg_ne_zero.mpr n0, b⟩
      have hP : ∑ i, k.1 i • a i ∈ P := by
        rcases hb.sign _ rt with h | h
        · exfalso
          obtain ⟨m, hm⟩ := hb.coord _ h
          apply k.2
          have : ∑ i, (m + k.1) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
              Finset.sum_const_zero]
            rw [← hm, neg_add_cancel]
          have := hb.injective this
          funext i
          have := congrFun this i
          simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
        · rwa [neg_neg] at h
      obtain ⟨i, hi⟩ := q.surjective ⟨_, hP⟩
      intro x hx
      have hyi := hy i
      rw [show (q i : Dual ℂ H) = ∑ i, k.1 i • a i by rw [hi]] at hyi
      obtain ⟨c, rfl⟩ := multiple hL hH rt hyi hx (ny i)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨_, fun i => q i, (Basis.span li).map (LinearEquiv.ofEq _ _ sp),
    Subtype.val_injective.comp q.injective, ?_, fun i => ?_⟩
  · ext α
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (q i).2, fun h => ⟨q.symm ⟨α, h⟩, by simp⟩⟩
  · rw [Basis.map_apply]
    change ((Basis.span li i : Submodule.span ℂ (Set.range y)) : L) ∈ _
    rw [Basis.span_apply]; exact hy i

include hL hH in
/-- Step 2: `M(μ)` and its character. -/
theorem exists_verma_character (hb : IsBase a P) (l : Dual ℂ H) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : LieRingModule L M)
      (_ : LieModule ℂ L M) (v : M), IsHighest P v l ∧
      (∀ N : LieSubmodule ℂ L M, v ∈ N → N = ⊤) ∧
      ∀ ν, finrank ℂ (wt H M ν) = ways P (l - ν) := by
  obtain ⟨M, _, _, _, _, v, hv, gv, -, bas⟩ := exists_verma_basis.{u, u} hL hH hb l
  refine ⟨M, _, _, _, _, v, hv, gv, fun ν => ?_⟩
  obtain ⟨n, p, bN, inj, ran, hN⟩ := basis_lower hL hH hb
  obtain ⟨li, sp⟩ := bas n bN
  let B := Basis.mk li sp.ge
  have weight (u : List (Fin n)) :
      word (fun i => (bN i : L)) v u ∈ wt H M (l - (u.map p).sum) := by
    induction u with
    | nil => simpa [word] using hv.2.1
    | cons i u ih =>
      have := lie_wt (hN i) ih
      rwa [show -p i + (l - (u.map p).sum) = l - ((i :: u).map p).sum by
        rw [List.map_cons, List.sum_cons]; abel] at this
  rw [finrank_wt hH.1 B (ω := fun u => l - (u.1.map p).sum)
    (fun u => by rw [Basis.mk_apply]; exact weight u.1), ways]
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨((u.1.1.map p : List _) : Multiset _),
    fun x hx => ?_, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
    rw [← ran]; exact ⟨i, rfl⟩
  · have := u.2
    rw [Multiset.sum_coe, ← sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp this)]
  · rintro ⟨⟨u, hu⟩, _⟩ ⟨⟨w, hw⟩, _⟩ h
    have h : ((u.map p : List (Dual ℂ H)) : Multiset (Dual ℂ H)) = (w.map p : List (Dual ℂ H)) :=
      Subtype.ext_iff.mp h
    rw [← Multiset.map_coe, ← Multiset.map_coe] at h
    have := Multiset.coe_eq_coe.mp (Multiset.map_injective inj h)
    exact Subtype.ext (Subtype.ext (this.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hu hw))
  · rintro ⟨m, hm, e⟩
    obtain ⟨m', rfl⟩ : ∃ m' : Multiset (Fin n), m'.map p = m := by
      induction m using Multiset.induction_on generalizing ν with
      | empty => exact ⟨0, rfl⟩
      | cons x m ih =>
        obtain ⟨m', hm'⟩ := ih (l - m.sum) (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
          (by rw [sub_sub_cancel])
        have hx := hm x (Multiset.mem_cons_self x m)
        rw [← ran] at hx
        obtain ⟨i, rfl⟩ := hx
        exact ⟨i ::ₘ m', by rw [Multiset.map_cons, hm']⟩
    have so : ((m'.sort (· ≤ ·) : List (Fin n)) : Multiset (Fin n)) = m' := Multiset.sort_eq _ _
    refine ⟨⟨⟨m'.sort (· ≤ ·), Multiset.pairwise_sort _ _⟩, ?_⟩, Subtype.ext ?_⟩
    · simp only
      rw [← Multiset.sum_coe, ← Multiset.map_coe, so, e, sub_sub_cancel]
    · simp only
      rw [← Multiset.map_coe, so]

end Arche.Lessons.LieStructure.VermaCharacter
