import Arche.Lessons.Quivers.Flip

/-! `ring.quivers.gabriel.proof`, step 2: the operation at a vertex `i` where all arrows arrive, and
the operation in the other direction. Both send indecomposable representations to indecomposable
ones, except the one with the vector `e_i`. -/

namespace Arche.Lessons.Quivers.Reflect

open Rep Flip

universe u
variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A} [DecidableEq I] {i : I}

/-! ### The representation with the vector `e_i` -/

/-- A representation with the vector `e_i` is indecomposable. -/
lemma indec_of_dimv {V : Rep K Q} (h : V.dimv = Pi.single i 1) : V.Indec := by
  constructor
  · rw [isZero_iff, h]
    intro h0
    have := congrFun h0 i
    simp at this
  · intro X Y e
    have h1 (j : I) : X.dimv j + Y.dimv j = (Pi.single i 1 : I → ℤ) j := by
      rw [← h, e.dimv]
      unfold dimv
      rw [Module.finrank_prod]
      push_cast; rfl
    have hX j : 0 ≤ X.dimv j := Nat.cast_nonneg _
    have hY j : 0 ≤ Y.dimv j := Nat.cast_nonneg _
    have h2 {Z : Rep K Q} (hZ : ∀ j, 0 ≤ Z.dimv j) (hle : ∀ j, Z.dimv j ≤ (Pi.single i 1 : I → ℤ) j)
        (h0 : Z.dimv i = 0) : Z.IsZero := by
      rw [isZero_iff]
      funext j
      by_cases hj : j = i
      · subst hj; exact h0
      · have := hle j
        rw [Pi.single_eq_of_ne hj] at this
        exact le_antisymm this (hZ j)
    have h3 := h1 i
    rw [Pi.single_eq_same] at h3
    have := hX i; have := hY i
    rcases (by omega : X.dimv i = 0 ∨ Y.dimv i = 0) with h0 | h0
    · exact .inl (h2 hX (fun j => by have := h1 j; have := hY j; omega) h0)
    · exact .inr (h2 hY (fun j => by have := h1 j; have := hX j; omega) h0)

/-- There is one representation with the vector `e_i`, if no arrow goes from `i` to `i`. -/
lemma iso_of_dimv {V W : Rep K Q} (hl : ∀ a, Q.src a = i → Q.tgt a ≠ i)
    (h : V.dimv = Pi.single i 1) (h' : W.dimv = Pi.single i 1) : V.Iso W := by
  have hz {Z : Rep K Q} (hZ : Z.dimv = Pi.single i 1) {j : I} (hj : j ≠ i) :
      Subsingleton (Z.obj j) := by
    have := congrFun hZ j
    rw [Pi.single_eq_of_ne hj] at this
    exact (Module.finrank_zero_iff (R := K)).1 (Nat.cast_eq_zero.1 this)
  refine ⟨fun j => LinearEquiv.ofFinrankEq _ _ (Nat.cast_injective (R := ℤ)
    (congrFun (h.trans h'.symm) j)), fun a x => ?_⟩
  by_cases ha : Q.src a = i
  · have := hz h' (hl a ha)
    exact Subsingleton.elim _ _
  · have := hz h ha
    rw [Subsingleton.elim x 0]
    simp

/-- The representation `S_i`. -/
lemma exists_simple (Q : Quiv I A) (i : I) : ∃ V : Rep K Q, V.dimv = Pi.single i 1 := by
  refine ⟨⟨fun j => {_u : Unit // j = i} → K, fun _ => 0⟩, funext fun j => ?_⟩
  unfold dimv
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- If a vector `v ≠ 0` at `i` is sent to `0` by all arrows that leave `i`, and a linear form with
`l v ≠ 0` vanishes on the images of the arrows that arrive at `i`, then `v` generates a direct
summand. So an indecomposable representation has the vector `e_i`. -/
lemma dimv_of_split {V : Rep K Q} (hV : V.Indec) {v : V.obj i} {l : V.obj i →ₗ[K] K} (hl : l v ≠ 0)
    (hout : ∀ a k (hj : Q.src a = i) (hk : Q.tgt a = k), V.m a hj hk v = 0)
    (hin : ∀ a j (hj : Q.src a = j) (hk : Q.tgt a = i) x, l (V.m a hj hk x) = 0) :
    V.dimv = Pi.single i 1 := by
  obtain ⟨S, hS, hS'⟩ := glue (P := fun j => Submodule K (V.obj j)) i (K ∙ v) fun _ _ => ⊥
  obtain ⟨T, hT, hT'⟩ := glue (P := fun j => Submodule K (V.obj j)) i (LinearMap.ker l) fun _ _ => ⊤
  have h1 : ∀ a j k (hj : Q.src a = j) (hk : Q.tgt a = k), ∀ x ∈ S j, V.m a hj hk x ∈ S k := by
    intro a j k hj hk x hx
    by_cases h : j = i
    · subst h
      rw [hS] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hout, smul_zero]; exact Submodule.zero_mem _
    · rw [hS' j h, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact Submodule.zero_mem _
  have h2 : ∀ a j k (hj : Q.src a = j) (hk : Q.tgt a = k), ∀ x ∈ T j, V.m a hj hk x ∈ T k := by
    intro a j k hj hk x hx
    by_cases h : k = i
    · subst h
      rw [hT]; exact hin a j hj hk x
    · rw [hT' k h]; trivial
  have hc : IsCompl (K ∙ v) (LinearMap.ker l) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hx'
      rw [(mul_eq_zero.1 hx').resolve_right hl, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨(l x / l v) • v, Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self v), x - (l x / l v) • v, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, sub_self]
  have hv : v ≠ 0 := fun h => hl (by rw [h, map_zero])
  rcases hV.sub_eq_bot S T (fun a => h1 a _ _ rfl rfl) (fun a => h2 a _ _ rfl rfl) (fun j => by
    by_cases h : j = i
    · subst h; rw [hS, hT]; exact hc
    · rw [hS' j h, hT' j h]; exact isCompl_bot_top) with h | h
  · have := h i
    rw [hS, Submodule.span_singleton_eq_bot] at this
    exact absurd this hv
  · funext j
    unfold dimv
    by_cases hj : j = i
    · subst hj
      have h3 : K ∙ v = ⊤ := by
        have h4 := hc.sup_eq_top
        rwa [← hT, h j, sup_bot_eq] at h4
      rw [Pi.single_eq_same, ← finrank_top, ← h3, finrank_span_singleton hv]; rfl
    · have h3 := h j
      rw [hT' j hj] at h3
      rw [Pi.single_eq_of_ne hj, ← finrank_top, h3, finrank_bot]; rfl

/-! ### The spaces after the operation -/

section Upd
variable (E : Type u) [AddCommGroup E] [Module K E] (F : I → Type u) [∀ j, AddCommGroup (F j)]
  [∀ j, Module K (F j)] (i)

variable (K) in
/-- The space `E` at the vertex `i`, and `F j` at the others. -/
def Upd (j : I) : Submodule K (E × F j) where
  carrier := {p | (j ≠ i → p.1 = 0) ∧ (j = i → p.2 = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem' := fun {p q} hp hq =>
    ⟨fun h => by rw [Prod.fst_add, hp.1 h, hq.1 h, add_zero],
      fun h => by rw [Prod.snd_add, hp.2 h, hq.2 h, add_zero]⟩
  smul_mem' := fun c p hp =>
    ⟨fun h => by rw [Prod.smul_fst, hp.1 h, smul_zero],
      fun h => by rw [Prod.smul_snd, hp.2 h, smul_zero]⟩

variable {E F i}

/-- The space at `i`. -/
def self {j : I} (h : j = i) : Upd K i E F j ≃ₗ[K] E where
  toFun p := p.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨(x, 0), fun h' => absurd h h', fun _ => rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (p.2.2 h).symm)
  right_inv _ := rfl

/-- The space at another vertex. -/
def other {j : I} (h : j ≠ i) : Upd K i E F j ≃ₗ[K] F j where
  toFun p := p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨(0, x), fun _ => rfl, fun h' => absurd h' h⟩
  left_inv p := Subtype.ext (Prod.ext (p.2.1 h).symm rfl)
  right_inv _ := rfl

end Upd

/-- The identity between two names of one space. -/
def tr (V : Rep K Q) {j k : I} (h : j = k) : V.obj j →ₗ[K] V.obj k := by
  subst h; exact LinearMap.id

variable [Fintype A]

/-- The operation of step 2: `V' i` is the kernel of `h`. -/
theorem exists_kernel (hs : ∀ a, Q.src a ≠ i) (V : Rep K Q)
    (h : Function.Surjective (sumMap i V)) : ∃ V' : Rep K (Q.flip i), Nonempty (Link hs V V') := by
  let U := Upd K i (LinearMap.ker (sumMap i V)) V.obj
  let m a j k (hj : (Q.flip i).src a = j) (hk : (Q.flip i).tgt a = k) : U j →ₗ[K] U k :=
    if ha : Q.tgt a = i then
      (other (hk ▸ (ftgt ha).symm ▸ hs a : k ≠ i)).symm.toLinearMap ∘ₗ
        tr V ((ftgt ha).symm.trans hk) ∘ₗ LinearMap.proj (⟨a, ha⟩ : In Q i) ∘ₗ
        (LinearMap.ker (sumMap i V)).subtype ∘ₗ
        (self (hj.symm.trans (fsrc ha))).toLinearMap
    else (other (hk ▸ (ftgt' ha).symm ▸ ha : k ≠ i)).symm.toLinearMap ∘ₗ
      V.m a ((fsrc' ha).symm.trans hj) ((ftgt' ha).symm.trans hk) ∘ₗ
      (other (hj ▸ (fsrc' ha).symm ▸ hs a : j ≠ i)).toLinearMap
  let V' : Rep K (Q.flip i) := ofM (fun j => U j) m
  have h1 (a : In Q i) (x : U i) : (other (hs a) (V'.m a (fsrc a.2) (ftgt a.2) x) : V.obj _) =
      (self rfl x : LinearMap.ker (sumMap i V)).1 a := by
    rw [ofM_m]
    simp only [m, a.2, dite_true]
    rfl
  refine ⟨V', ⟨⟨fun j hj => other hj, ?_, ?_, ?_, h⟩⟩⟩
  · intro a j k hj hk hi x
    have ha : ¬ Q.tgt a = i := hk ▸ hi
    rw [ofM_m]
    simp only [m, ha, dite_false]
    rfl
  · intro x hx
    refine (LinearEquiv.map_eq_zero_iff (self rfl)).1 (Subtype.ext (funext fun a => ?_))
    rw [← h1, hx, map_zero]; rfl
  · intro y
    constructor
    · intro hy
      refine ⟨(self rfl).symm ⟨y, hy⟩, fun a => ?_⟩
      rw [h1, LinearEquiv.apply_symm_apply]
    · rintro ⟨x, hx⟩
      have : (self rfl x : LinearMap.ker (sumMap i V)).1 = y := funext fun a => by rw [← h1, hx]
      rw [← this]
      exact (self rfl x : LinearMap.ker (sumMap i V)).2

/-- No vector at `i` is sent to `0` by all turned arrows. -/
def SrcInj (V' : Rep K (Q.flip i)) : Prop :=
  ∀ x : V'.obj i, (∀ a : In Q i, V'.m a (fsrc a.2) (ftgt a.2) x = 0) → x = 0

/-- The operation in the other direction: `V i` is the cokernel. -/
theorem exists_cokernel (hs : ∀ a, Q.src a ≠ i) (V' : Rep K (Q.flip i)) (h : SrcInj V') :
    ∃ V : Rep K Q, Nonempty (Link hs V V') := by
  classical
  let θ : V'.obj i →ₗ[K] ∀ a : In Q i, V'.obj (Q.src a) :=
    LinearMap.pi fun a => V'.m a (fsrc a.2) (ftgt a.2)
  let U := Upd K i ((∀ a : In Q i, V'.obj (Q.src a)) ⧸ LinearMap.range θ) V'.obj
  let m a j k (hj : Q.src a = j) (hk : Q.tgt a = k) : U j →ₗ[K] U k :=
    if ha : k = i then
      (self ha).symm.toLinearMap ∘ₗ (LinearMap.range θ).mkQ ∘ₗ
        LinearMap.single K (fun a : In Q i => V'.obj (Q.src a)) ⟨a, hk.trans ha⟩ ∘ₗ
        tr V' hj.symm ∘ₗ (other (hj ▸ hs a : j ≠ i)).toLinearMap
    else (other ha).symm.toLinearMap ∘ₗ
      V'.m a ((fsrc' (hk ▸ ha)).trans hj) ((ftgt' (hk ▸ ha)).trans hk) ∘ₗ
      (other (hj ▸ hs a : j ≠ i)).toLinearMap
  let V : Rep K Q := ofM (fun j => U j) m
  have h1 (y : ∀ a : In Q i, V.obj (Q.src a)) : self rfl (sumMap i V y) =
      (LinearMap.range θ).mkQ fun a => other (hs a) (y a) := by
    have h2 (a : In Q i) : self rfl (V.m a rfl a.2 (y a)) =
        (LinearMap.range θ).mkQ (Pi.single a (other (hs a) (y a))) := by
      rw [ofM_m]
      simp only [m, dite_true]
      rfl
    rw [sumMap_apply, map_sum, Finset.sum_congr rfl fun a _ => h2 a, ← map_sum]
    congr 1
    exact Finset.univ_sum_single _
  refine ⟨V, ⟨⟨fun j hj => (other hj).symm, ?_, h, ?_, ?_⟩⟩⟩
  · intro a j k hj hk hi x
    rw [ofM_m]
    simp only [m, hi, dite_false]
    rfl
  · intro y
    rw [← LinearEquiv.map_eq_zero_iff (self (i := i) (j := i) rfl), h1, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine exists_congr fun x => funext_iff.trans (forall_congr' fun a => ?_)
    rw [LinearEquiv.symm_apply_eq]; rfl
  · intro z
    obtain ⟨y, hy⟩ := (LinearMap.range θ).mkQ_surjective (self rfl z)
    refine ⟨fun a => (other (hs a)).symm (y a), (self rfl).injective ?_⟩
    rw [h1, ← hy]
    congr 1

/-! ### Indecomposable representations -/

/-- `ring.quivers.gabriel.proof`, step 2. -/
theorem indec_kernel (hs : ∀ a, Q.src a ≠ i) {V : Rep K Q} (hV : V.Indec)
    (hi : V.dimv ≠ Pi.single i 1) : ∃ V', Nonempty (Link hs V V') ∧ V'.Indec := by
  classical
  -- otherwise a complement of the image of `h` splits off
  have h : Function.Surjective (sumMap i V) := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range (sumMap i V) := by
      by_contra h'
      push Not at h'
      exact h (eq_top_iff.2 fun x _ => h' x)
    obtain ⟨l, hl, hr⟩ := Submodule.exists_le_ker_of_notMem hv
    refine hi (dimv_of_split hV hl (fun a k hj => absurd hj (hs a)) fun a j hj hk x => ?_)
    subst hj
    exact hr ⟨Pi.single (⟨a, hk⟩ : In Q i) x, sumMap_single V ⟨a, hk⟩ x⟩
  obtain ⟨V', ⟨L⟩⟩ := exists_kernel hs V h
  refine ⟨V', ⟨L⟩, fun hz => hV.1 (L.isZero.2 hz), fun X Y e => ?_⟩
  -- recover representations from the summands
  obtain ⟨e, he⟩ := e.symm
  rw [isHom_iff] at he
  have inj {x : (X.prod Y).obj i}
      (hx : ∀ a : In Q i, (X.prod Y).m a (fsrc a.2) (ftgt a.2) x = 0) : x = 0 := by
    refine (LinearEquiv.map_eq_zero_iff (e i)).1 (L.inj _ fun a => ?_)
    refine (he a _ _ (fsrc a.2) (ftgt a.2) x).trans ?_
    rw [hx a, map_zero]
  have hX : SrcInj X := fun x hx => congrArg Prod.fst (inj (x := (x, 0)) fun a => by
    rw [prod_m, hx a, map_zero]; rfl)
  have hY : SrcInj Y := fun y hy => congrArg Prod.snd (inj (x := (0, y)) fun a => by
    rw [prod_m, hy a, map_zero]; rfl)
  obtain ⟨X₀, ⟨LX⟩⟩ := exists_cokernel hs X hX
  obtain ⟨Y₀, ⟨LY⟩⟩ := exists_cokernel hs Y hY
  have := L.iso_of (LX.prod LY) (Iso.symm ⟨e, isHom_iff.2 he⟩)
  exact (hV.2 _ _ this).imp LX.isZero.1 LY.isZero.1

/-- The analogue of step 2 for the operation in the other direction. -/
theorem indec_cokernel (hs : ∀ a, Q.src a ≠ i) {V' : Rep K (Q.flip i)} (hV : V'.Indec)
    (hi : V'.dimv ≠ Pi.single i 1) : ∃ V, Nonempty (Link hs V V') ∧ V.Indec := by
  classical
  -- otherwise a vector in the kernel splits off
  have h : SrcInj V' := by
    intro v hv
    by_contra h0
    obtain ⟨l, hl, -⟩ := Submodule.exists_le_ker_of_notMem (p := ⊥) (mt (Submodule.mem_bot K).1 h0)
    refine hi (dimv_of_split hV hl (fun a k hj hk => ?_) fun a j hj hk => ?_)
    · have ha : Q.tgt a = i := by
        by_contra ha
        exact hs a ((fsrc' ha).symm.trans hj)
      obtain rfl := (ftgt ha).symm.trans hk
      exact hv ⟨a, ha⟩
    · by_cases ha : Q.tgt a = i
      · exact absurd ((ftgt ha).symm.trans hk) (hs a)
      · exact absurd ((ftgt' ha).symm.trans hk) ha
  obtain ⟨V, ⟨L⟩⟩ := exists_cokernel hs V' h
  refine ⟨V, ⟨L⟩, fun hz => hV.1 (L.isZero.1 hz), fun X Y e => ?_⟩
  obtain ⟨e₀, he⟩ := id e
  rw [isHom_iff] at he
  have hsum (y : ∀ a : In Q i, V.obj (Q.src a)) :
      e₀ i (sumMap i V y) =
        (sumMap i X fun a => (e₀ _ (y a)).1, sumMap i Y fun a => (e₀ _ (y a)).2) := by
    rw [← sumMap_prod X Y fun a => e₀ _ (y a), sumMap_apply, sumMap_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => (he a _ _ rfl a.2 (y a)).symm
  have hX : Function.Surjective (sumMap i X) := fun x => by
    obtain ⟨y, hy⟩ := L.surj ((e₀ i).symm (x, 0))
    have h1 := hsum y
    rw [hy, LinearEquiv.apply_symm_apply] at h1
    exact ⟨_, (congrArg Prod.fst h1).symm⟩
  have hY : Function.Surjective (sumMap i Y) := fun x => by
    obtain ⟨y, hy⟩ := L.surj ((e₀ i).symm (0, x))
    have h1 := hsum y
    rw [hy, LinearEquiv.apply_symm_apply] at h1
    exact ⟨_, (congrArg Prod.snd h1).symm⟩
  obtain ⟨X', ⟨LX⟩⟩ := exists_kernel hs X hX
  obtain ⟨Y', ⟨LY⟩⟩ := exists_kernel hs Y hY
  exact (hV.2 _ _ (L.iso_to (LX.prod LY) e)).imp LX.isZero.2 LY.isZero.2

end Arche.Lessons.Quivers.Reflect
