import Arche.Lessons.Quivers.Shared2

/-! Turning the arrows at one vertex around. A representation `V` of `Q` and a representation `V'`
of the turned quiver are linked if they have the same spaces at the other vertices and `V' i` is the
kernel of the surjective map `⨁ V j → V i`. -/

namespace Arche.Lessons.Quivers.Flip

open Rep

universe u
variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A}

/-- An element at one place and elements at the others give a family. -/
lemma glue {P : I → Sort*} (i : I) (x : P i) (y : ∀ j, j ≠ i → P j) :
    ∃ z : ∀ j, P j, z i = x ∧ ∀ j h, z j = y j h := by
  classical
  exact ⟨fun j => if h : j = i then h ▸ x else y j h, by simp, fun j h => by simp [h]⟩

/-! ### Maps between spaces with given names -/

/-- The map of the arrow `a`, where the ends of `a` are given by equations. -/
def _root_.Arche.Lessons.Quivers.Rep.m (V : Rep K Q) (a : A) {j k : I} (hj : Q.src a = j)
    (hk : Q.tgt a = k) :
    V.obj j →ₗ[K] V.obj k := by
  subst hj hk; exact V.map a

lemma isHom_iff {V W : Rep K Q} {f : ∀ i, V.obj i →ₗ[K] W.obj i} : IsHom V W f ↔
    ∀ a j k (hj : Q.src a = j) (hk : Q.tgt a = k) x, W.m a hj hk (f j x) = f k (V.m a hj hk x) := by
  constructor
  · rintro h a _ _ rfl rfl x; exact h a x
  · intro h a x; exact h a _ _ rfl rfl x

lemma prod_m (V W : Rep K Q) (a : A) {j k : I} (hj : Q.src a = j) (hk : Q.tgt a = k)
    (x : (V.prod W).obj j) : (V.prod W).m a hj hk x = (V.m a hj hk x.1, W.m a hj hk x.2) := by
  subst hj hk; rfl

/-- A representation that is given by maps with named ends. -/
@[reducible] def ofM (obj : I → Type u) [∀ i, AddCommGroup (obj i)] [∀ i, Module K (obj i)]
    [∀ i, FiniteDimensional K (obj i)]
    (m : ∀ a j k, Q.src a = j → Q.tgt a = k → (obj j →ₗ[K] obj k)) : Rep K Q where
  obj := obj
  map a := m a _ _ rfl rfl

lemma ofM_m (obj : I → Type u) [∀ i, AddCommGroup (obj i)] [∀ i, Module K (obj i)]
    [∀ i, FiniteDimensional K (obj i)]
    (m : ∀ a j k, Q.src a = j → Q.tgt a = k → (obj j →ₗ[K] obj k)) (a : A) {j k : I}
    (hj : Q.src a = j) (hk : Q.tgt a = k) : (ofM obj m).m a hj hk = m a j k hj hk := by
  subst hj hk; rfl

/-! ### The turned quiver -/

variable [DecidableEq I] {i : I}

/-- The arrows that arrive at `i` are turned around. -/
def _root_.Arche.Lessons.Quivers.Quiv.flip (Q : Quiv I A) (i : I) : Quiv I A where
  src a := if Q.tgt a = i then i else Q.src a
  tgt a := if Q.tgt a = i then Q.src a else Q.tgt a

lemma fsrc {a : A} (h : Q.tgt a = i) : (Q.flip i).src a = i := ite_eq_left h
lemma ftgt {a : A} (h : Q.tgt a = i) : (Q.flip i).tgt a = Q.src a := ite_eq_left h
lemma fsrc' {a : A} (h : Q.tgt a ≠ i) : (Q.flip i).src a = Q.src a := ite_eq_right h
lemma ftgt' {a : A} (h : Q.tgt a ≠ i) : (Q.flip i).tgt a = Q.tgt a := ite_eq_right h

variable [Fintype A]

variable (Q i) in
/-- The arrows that arrive at `i`. -/
abbrev In : Type := {a // Q.tgt a = i}

variable (i) in
/-- The map `h : ⨁ V j → V i`, where the sum is over the arrows `j → i`. -/
def sumMap (V : Rep K Q) : (∀ a : In Q i, V.obj (Q.src a)) →ₗ[K] V.obj i :=
  ∑ a : In Q i, V.m a rfl a.2 ∘ₗ LinearMap.proj a

lemma sumMap_apply (V : Rep K Q) (y : ∀ a : In Q i, V.obj (Q.src a)) :
    sumMap i V y = ∑ a : In Q i, V.m a rfl a.2 (y a) := by simp [sumMap]

lemma sumMap_single (V : Rep K Q) [DecidableEq A] (a : In Q i) (x : V.obj (Q.src a)) :
    sumMap i V (Pi.single a x) = V.m a rfl a.2 x := by
  rw [sumMap_apply, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero]
  · simp

lemma sumMap_prod (V W : Rep K Q) (y : ∀ a : In Q i, (V.prod W).obj (Q.src a)) :
    sumMap i (V.prod W) y = (sumMap i V fun a => (y a).1, sumMap i W fun a => (y a).2) := by
  have h (a : In Q i) := prod_m V W a rfl a.2 (y a)
  rw [sumMap_apply, sumMap_apply, sumMap_apply]
  refine (Finset.sum_congr rfl fun a _ => h a).trans ?_
  exact Prod.ext Prod.fst_sum Prod.snd_sum

/-- `V` and `V'` belong together: the spaces and maps away from `i` agree, and
`0 → V' i → ⨁ V j → V i → 0` is exact. All arrows of `Q` at `i` arrive there (`hs`). -/
structure Link (hs : ∀ a, Q.src a ≠ i) (V : Rep K Q) (V' : Rep K (Q.flip i)) where
  φ : ∀ j, j ≠ i → V'.obj j ≃ₗ[K] V.obj j
  comm : ∀ a j k (hj : Q.src a = j) (hk : Q.tgt a = k) (hi : k ≠ i) x,
    φ k hi (V'.m a ((fsrc' (hk ▸ hi)).trans hj) ((ftgt' (hk ▸ hi)).trans hk) x) =
      V.m a hj hk (φ j (hj ▸ hs a) x)
  inj : ∀ x : V'.obj i, (∀ a : In Q i, V'.m a (fsrc a.2) (ftgt a.2) x = 0) → x = 0
  exact : ∀ y : ∀ a : In Q i, V.obj (Q.src a), sumMap i V y = 0 ↔
    ∃ x, ∀ a : In Q i, φ _ (hs a) (V'.m a (fsrc a.2) (ftgt a.2) x) = y a
  surj : Function.Surjective (sumMap i V)

namespace Link

variable {hs : ∀ a, Q.src a ≠ i} {V W : Rep K Q} {V' W' : Rep K (Q.flip i)}

/-- The inclusion `V' i → ⨁ V j`. -/
def θ (L : Link hs V V') : V'.obj i →ₗ[K] ∀ a : In Q i, V.obj (Q.src a) :=
  LinearMap.pi fun a => (L.φ _ (hs a)).toLinearMap ∘ₗ V'.m a (fsrc a.2) (ftgt a.2)

lemma θ_apply (L : Link hs V V') (x : V'.obj i) (a : In Q i) :
    L.θ x a = L.φ _ (hs a) (V'.m a (fsrc a.2) (ftgt a.2) x) := rfl

lemma θ_inj (L : Link hs V V') : Function.Injective L.θ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine L.inj x fun a => ?_
  have := congrFun hx a
  rw [θ_apply] at this
  exact (LinearEquiv.map_eq_zero_iff _).1 this

lemma range_θ (L : Link hs V V') : LinearMap.range L.θ = LinearMap.ker (sumMap i V) := by
  ext y
  rw [LinearMap.mem_ker, L.exact]
  exact exists_congr fun x => funext_iff

/-- `dim V' i + dim V i = ∑ dim V j`. -/
lemma finrank_add (L : Link hs V V') : Module.finrank K (V'.obj i) + Module.finrank K (V.obj i) =
    ∑ a : In Q i, Module.finrank K (V.obj (Q.src a)) := by
  rw [← Module.finrank_pi_fintype, ← LinearMap.finrank_range_add_finrank_ker (sumMap i V),
    ← L.range_θ, LinearMap.finrank_range_of_inj L.θ_inj, LinearMap.range_eq_top.2 L.surj,
    finrank_top, add_comm]

lemma isZero (L : Link hs V V') : V.IsZero ↔ V'.IsZero := by
  constructor
  · intro h j
    by_cases hj : j = i
    · subst hj
      have : Subsingleton (∀ a : In Q j, V.obj (Q.src a)) :=
        ⟨fun x y => funext fun a => (h (Q.src a)).elim _ _⟩
      exact L.θ_inj.subsingleton
    · have := h j
      exact (L.φ j hj).injective.subsingleton
  · intro h j
    by_cases hj : j = i
    · subst hj
      have (a : In Q j) : Subsingleton (V.obj (Q.src a)) :=
        have := h (Q.src a)
        (L.φ _ (hs a)).symm.injective.subsingleton
      exact L.surj.subsingleton
    · have := h j
      exact (L.φ j hj).symm.injective.subsingleton

/-- The operation is compatible with direct sums. -/
def prod (L : Link hs V V') (M : Link hs W W') : Link hs (V.prod W) (V'.prod W') where
  φ j hj := (L.φ j hj).prodCongr (M.φ j hj)
  comm a j k hj hk hi x := by
    rw [prod_m, prod_m]
    exact Prod.ext (L.comm a j k hj hk hi x.1) (M.comm a j k hj hk hi x.2)
  inj x h := by
    have h1 (a : In Q i) := (prod_m V' W' a (fsrc a.2) (ftgt a.2) x).symm.trans (h a)
    exact Prod.ext (L.inj _ fun a => congrArg Prod.fst (h1 a))
      (M.inj _ fun a => congrArg Prod.snd (h1 a))
  exact y := by
    rw [sumMap_prod, Prod.mk_eq_zero, L.exact, M.exact]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩
      exact ⟨(x, x'), fun a => by rw [prod_m]; exact Prod.ext (hx a) (hx' a)⟩
    · rintro ⟨x, hx⟩
      have h1 (a : In Q i) := (congrArg ((L.φ _ (hs a)).prodCongr (M.φ _ (hs a)))
        (prod_m V' W' a (fsrc a.2) (ftgt a.2) x)).symm.trans (hx a)
      exact ⟨⟨x.1, fun a => congrArg Prod.fst (h1 a)⟩, ⟨x.2, fun a => congrArg Prod.snd (h1 a)⟩⟩
  surj z := by
    obtain ⟨y, hy⟩ := L.surj z.1
    obtain ⟨y', hy'⟩ := M.surj z.2
    refine ⟨fun a => (y a, y' a), ?_⟩
    rw [sumMap_prod]
    exact Prod.ext hy hy'

/-- `V i` is the cokernel of `V' i → ⨁ V j`: isomorphic representations `V'` come from isomorphic
representations `V`. -/
theorem iso_of (L : Link hs V V') (M : Link hs W W') (h : V'.Iso W') : V.Iso W := by
  classical
  obtain ⟨e', he'⟩ := h
  rw [isHom_iff] at he'
  let e0 j (hj : j ≠ i) : V.obj j ≃ₗ[K] W.obj j := (L.φ j hj).symm.trans ((e' j).trans (M.φ j hj))
  let E : (∀ a : In Q i, V.obj (Q.src a)) ≃ₗ[K] ∀ a : In Q i, W.obj (Q.src a) :=
    LinearEquiv.piCongrRight fun a => e0 _ (hs a)
  have hE x : E (L.θ x) = M.θ (e' i x) := funext fun a => by
    have := he' a _ _ (fsrc a.2) (ftgt a.2) x
    simp only [LinearEquiv.coe_toLinearMap] at this
    change (M.φ _ _) (e' _ ((L.φ _ _).symm (L.φ _ _ _))) = _
    rw [LinearEquiv.symm_apply_apply, ← this]; rfl
  have hker : LinearMap.ker (sumMap i V) = LinearMap.ker (sumMap i W ∘ₗ E.toLinearMap) := by
    ext y
    rw [← L.range_θ, LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ← M.range_θ]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, (hE x).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨(e' i).symm x, E.injective ?_⟩
      rw [hE, LinearEquiv.apply_symm_apply]; exact hx
  have hsurj : Function.Surjective (sumMap i W ∘ₗ E.toLinearMap) := M.surj.comp E.surjective
  let g : V.obj i ≃ₗ[K] W.obj i := ((sumMap i V).quotKerEquivOfSurjective L.surj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((sumMap i W ∘ₗ E.toLinearMap).quotKerEquivOfSurjective hsurj))
  have hg y : g (sumMap i V y) = sumMap i W (E y) := by
    change (LinearMap.quotKerEquivOfSurjective _ hsurj) (Submodule.quotEquivOfEq _ _ hker
      ((LinearMap.quotKerEquivOfSurjective _ L.surj).symm _)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  obtain ⟨e, hi, hne⟩ := glue i g e0
  refine ⟨e, isHom_iff.2 fun a j k hj hk x => ?_⟩
  have hj' : j ≠ i := hj ▸ hs a
  simp only [LinearEquiv.coe_toLinearMap]
  rw [hne j hj']
  by_cases hki : k = i
  · subst hki hj
    rw [hi]
    have h1 := hg (Pi.single (⟨a, hk⟩ : In Q k) x)
    have h2 : E (Pi.single (⟨a, hk⟩ : In Q k) x) = Pi.single (⟨a, hk⟩ : In Q k) (e0 _ (hs a) x) := by
      funext b
      change e0 _ (hs b) _ = _
      by_cases hb : b = ⟨a, hk⟩
      · subst hb; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb, map_zero]
    rw [h2, sumMap_single, sumMap_single] at h1
    exact h1.symm
  · rw [hne k hki]
    have h1 := L.comm a j k hj hk hki ((L.φ j hj').symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 := M.comm a j k hj hk hki (e' j ((L.φ j hj').symm x))
    have h3 := he' a _ _ ((fsrc' (hk ▸ hki)).trans hj) ((ftgt' (hk ▸ hki)).trans hk)
      ((L.φ j hj').symm x)
    simp only [LinearEquiv.coe_toLinearMap] at h3
    change W.m a hj hk (M.φ j _ (e' j _)) = M.φ k _ (e' k ((L.φ k _).symm _))
    refine h2.symm.trans ?_
    rw [h3, ← h1, LinearEquiv.symm_apply_apply]

/-- `V' i` is the kernel of `⨁ V j → V i`: isomorphic representations `V` lead to isomorphic
representations `V'`. -/
theorem iso_to (L : Link hs V V') (M : Link hs W W') (h : V.Iso W) : V'.Iso W' := by
  obtain ⟨e, he⟩ := h
  rw [isHom_iff] at he
  let e0 j (hj : j ≠ i) : V'.obj j ≃ₗ[K] W'.obj j := (L.φ j hj).trans ((e j).trans (M.φ j hj).symm)
  let E : (∀ a : In Q i, V.obj (Q.src a)) ≃ₗ[K] ∀ a : In Q i, W.obj (Q.src a) :=
    LinearEquiv.piCongrRight fun a => e _
  have hE y : sumMap i W (E y) = e i (sumMap i V y) := by
    rw [sumMap_apply, sumMap_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => he a _ _ rfl a.2 (y a)
  have hran : (LinearMap.range L.θ).map E.toLinearMap = LinearMap.range M.θ := by
    rw [L.range_θ, M.range_θ]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change sumMap i W (E y) = 0
      rw [hE, LinearMap.mem_ker.1 hy, map_zero]
    · intro hz
      refine ⟨E.symm z, (LinearEquiv.map_eq_zero_iff (e i)).1 ?_, E.apply_symm_apply z⟩
      rw [← hE, LinearEquiv.apply_symm_apply]; exact hz
  let g : V'.obj i ≃ₗ[K] W'.obj i := (LinearEquiv.ofInjective L.θ L.θ_inj).trans
    ((E.submoduleMap _).trans ((LinearEquiv.ofEq _ _ hran).trans
      (LinearEquiv.ofInjective M.θ M.θ_inj).symm))
  have hg x : M.θ (g x) = E (L.θ x) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective M.θ M.θ_inj).apply_symm_apply _)
  obtain ⟨e', hi, hne⟩ := glue i g e0
  refine ⟨e', isHom_iff.2 fun a j k hj hk x => ?_⟩
  simp only [LinearEquiv.coe_toLinearMap]
  by_cases ha : Q.tgt a = i
  · obtain rfl := (fsrc ha).symm.trans hj
    obtain rfl := (ftgt ha).symm.trans hk
    rw [hi, hne _ (hs a)]
    have h1 := congrFun (hg x) ⟨a, ha⟩
    apply (M.φ _ (hs a)).injective
    rw [← M.θ_apply (g x) ⟨a, ha⟩, h1]
    change _ = M.φ _ _ ((M.φ _ _).symm _)
    rw [LinearEquiv.apply_symm_apply]; rfl
  · have hj' := (fsrc' ha).symm.trans hj
    have hk' := (ftgt' ha).symm.trans hk
    have hki : k ≠ i := hk' ▸ ha
    have hji : j ≠ i := hj' ▸ hs a
    rw [hne j hji, hne k hki]
    apply (M.φ k hki).injective
    have h1 := M.comm a j k hj' hk' hki (e0 j hji x)
    have h2 := L.comm a j k hj' hk' hki x
    have h3 := he a j k hj' hk' (L.φ j hji x)
    simp only [LinearEquiv.coe_toLinearMap] at h3
    refine h1.trans ?_
    change W.m a hj' hk' (M.φ j _ ((M.φ j _).symm _)) = M.φ k _ ((M.φ k _).symm _)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact h3.trans (congrArg _ h2.symm)

end Link

end Arche.Lessons.Quivers.Flip
