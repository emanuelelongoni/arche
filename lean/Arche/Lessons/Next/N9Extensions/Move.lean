import Arche.Lessons.ExactSequences.Extensions

/-! `mod.glue.move.proof`: the change of the bottom or of the top of an extension.

An extension `0 → A → E → C → 0` is a pair of maps `i`, `p` with `i` injective, `p` surjective and
`Exact i p`. For an exact sequence `0 → K → P → C → 0` with the maps `k`, `π` the relation
`represents k π i p u` of `mod.exact.extensions` says that some lift `w : P → E` of `π` restricts to
`u : K → A`, that is, that the class of the extension is given by `u`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Move

open Function
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A] {E : Type*} [AddCommGroup E] [Module R E]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {A' : Type*} [AddCommGroup A'] [Module R A'] {C' : Type*} [AddCommGroup C'] [Module R C']
variable {K : Type*} [AddCommGroup K] [Module R K] {P : Type*} [AddCommGroup P] [Module R P]
variable {K' : Type*} [AddCommGroup K'] [Module R K'] {P' : Type*} [AddCommGroup P'] [Module R P']

/-! ### The two constructions -/

/-- The submodule `{(h a, -a)}` of `A' ⊕ E`. -/
abbrev relations (i : A →ₗ[R] E) (h : A →ₗ[R] A') : Submodule R (A' × E) := (h.prod (-i)).range

/-- The module `hE = (A' ⊕ E) / {(h a, -a)}`. -/
abbrev Push (i : A →ₗ[R] E) (h : A →ₗ[R] A') := (A' × E) ⧸ relations i h

/-- The class `[(a', e)]`. -/
def mk (i : A →ₗ[R] E) (h : A →ₗ[R] A') (a' : A') (e : E) : Push i h := (relations i h).mkQ (a', e)

theorem mk_eq_iff (i : A →ₗ[R] E) (h : A →ₗ[R] A') {a b : A'} {e f : E} :
    mk i h a e = mk i h b f ↔ ∃ x, h x = a - b ∧ -i x = e - f := by
  refine (Submodule.Quotient.eq _).trans (exists_congr fun x => ?_)
  rw [Prod.ext_iff]
  rfl

theorem exists_mk (i : A →ₗ[R] E) (h : A →ₗ[R] A') (z : Push i h) : ∃ a e, mk i h a e = z := by
  obtain ⟨⟨a, e⟩, rfl⟩ := (relations i h).mkQ_surjective z
  exact ⟨a, e, rfl⟩

/-- `[(0, a)] = [(h a, 0)]`. -/
theorem mk_bottom (i : A →ₗ[R] E) (h : A →ₗ[R] A') (a : A) : mk i h 0 (i a) = mk i h (h a) 0 :=
  (mk_eq_iff i h).mpr ⟨-a, by simp⟩

/-- `a' ↦ [(a', 0)]`. -/
def pushI (i : A →ₗ[R] E) (h : A →ₗ[R] A') : A' →ₗ[R] Push i h :=
  (relations i h).mkQ ∘ₗ LinearMap.inl R A' E

/-- `[(a', e)] ↦ p e`. It is well defined, because `(h a, -a)` goes to `0`. -/
def pushP (i : A →ₗ[R] E) (h : A →ₗ[R] A') (p : E →ₗ[R] C) (ex : Exact i p) : Push i h →ₗ[R] C :=
  (relations i h).liftQ (p ∘ₗ LinearMap.snd R A' E) (by
    rintro _ ⟨a, rfl⟩
    change p (-i a) = 0
    rw [map_neg, ex.apply_apply_eq_zero, neg_zero])

/-- The module `Ek = {(e, c') : p e = k c'}`. -/
abbrev Pull (p : E →ₗ[R] C) (k : C' →ₗ[R] C) : Submodule R (E × C') :=
  LinearMap.eqLocus (p ∘ₗ LinearMap.fst R E C') (k ∘ₗ LinearMap.snd R E C')

/-- `a ↦ (a, 0)`. -/
def pullI (i : A →ₗ[R] E) (p : E →ₗ[R] C) (k : C' →ₗ[R] C) (ex : Exact i p) : A →ₗ[R] Pull p k :=
  (i.prod 0).codRestrict _ fun a => by
    change p (i a) = k 0
    rw [ex.apply_apply_eq_zero, map_zero]

/-- `(e, c') ↦ c'`. -/
def pullP (p : E →ₗ[R] C) (k : C' →ₗ[R] C) : Pull p k →ₗ[R] C' :=
  LinearMap.snd R E C' ∘ₗ (Pull p k).subtype

variable {i : A →ₗ[R] E} {p : E →ₗ[R] C}

/-! ### Step 1: a new bottom -/

/-- `hE` is an extension of `C` by `A'`. -/
theorem push_extension (hi : Injective i) (ex : Exact i p) (sp : Surjective p) (h : A →ₗ[R] A') :
    Injective (pushI i h) ∧ Exact (pushI i h) (pushP i h p ex) ∧ Surjective (pushP i h p ex) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a' ha => ?_, fun z => ⟨fun hz => ?_, ?_⟩,
    fun c => ?_⟩
  · -- If `(a', 0) = (h a, -a)`, then `a = 0` and `a' = 0`.
    obtain ⟨a, h₁, h₂⟩ := (mk_eq_iff i h (b := 0) (f := 0)).mp
      (ha.trans (map_zero (relations i h).mkQ).symm)
    have a0 : a = 0 := hi (by rw [map_zero]; simpa using h₂)
    rw [a0, map_zero, sub_zero] at h₁
    exact h₁.symm
  · obtain ⟨a', e, rfl⟩ := exists_mk i h z
    obtain ⟨a, rfl⟩ := (ex e).mp hz
    -- `[(a', a)] = [(a' + h a, 0)]`
    exact ⟨a' + h a, (mk_eq_iff i h).mpr ⟨a, by simp⟩⟩
  · rintro ⟨a', rfl⟩
    exact map_zero p
  · obtain ⟨e, rfl⟩ := sp c
    exact ⟨mk i h 0 e, rfl⟩

/-- The class of `hE` is given by `h u`. -/
theorem push_represents (ex : Exact i p) (h : A →ₗ[R] A') {j : K →ₗ[R] P} {π : P →ₗ[R] C}
    {u : K →ₗ[R] A} (hu : represents j π i p u) :
    represents j π (pushI i h) (pushP i h p ex) (h ∘ₗ u) := by
  obtain ⟨w, hw, rw'⟩ := hu
  refine ⟨(relations i h).mkQ ∘ₗ LinearMap.inr R A' E ∘ₗ w, hw, fun x => ?_⟩
  change mk i h 0 (w (j x)) = mk i h (h (u x)) 0
  rw [rw', mk_bottom]

/-! ### Step 2: a new top -/

/-- `Ek` is an extension of `C'` by `A`. -/
theorem pull_extension (hi : Injective i) (ex : Exact i p) (sp : Surjective p) (k : C' →ₗ[R] C) :
    Injective (pullI i p k ex) ∧ Exact (pullI i p k ex) (pullP p k) ∧ Surjective (pullP p k) := by
  refine ⟨fun a b hab => hi (congrArg (fun z => z.1.1) hab), fun z => ⟨fun hz => ?_, ?_⟩,
    fun c' => ?_⟩
  · obtain ⟨⟨e, c'⟩, hec⟩ := z
    obtain rfl : c' = 0 := hz
    obtain ⟨a, rfl⟩ := (ex e).mp (hec.trans (map_zero k))
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    rfl
  · obtain ⟨e, he⟩ := sp (k c')
    exact ⟨⟨(e, c'), he⟩, rfl⟩

/-- A lift `k'` of `k` maps the kernel `K'` into `K`. -/
theorem exists_restriction {j : K →ₗ[R] P} {π : P →ₗ[R] C} {j' : K' →ₗ[R] P'} {π' : P' →ₗ[R] C'}
    (ij : Injective j) (ej : Exact j π) (ej' : Exact j' π') {k : C' →ₗ[R] C} {k' : P' →ₗ[R] P}
    (hk : ∀ x, π (k' x) = k (π' x)) : ∃ κ : K' →ₗ[R] K, ∀ x, j (κ x) = k' (j' x) := by
  choose f hf using fun x => (ej (k' (j' x))).mp (by
    rw [hk, ej'.apply_apply_eq_zero, map_zero])
  exact ⟨{ toFun := f
           map_add' := fun x y => ij (by simp [hf])
           map_smul' := fun r x => ij (by simp [hf]) }, hf⟩

/-- The class of `Ek` is given by `u ∘ k'`, restricted to `K'`. -/
theorem pull_represents (ex : Exact i p) {j : K →ₗ[R] P} {π : P →ₗ[R] C} {j' : K' →ₗ[R] P'}
    {π' : P' →ₗ[R] C'} (ej' : Exact j' π') {k : C' →ₗ[R] C} {k' : P' →ₗ[R] P}
    (hk : ∀ x, π (k' x) = k (π' x)) {κ : K' →ₗ[R] K} (hκ : ∀ x, j (κ x) = k' (j' x))
    {u : K →ₗ[R] A} (hu : represents j π i p u) :
    represents j' π' (pullI i p k ex) (pullP p k) (u ∘ₗ κ) := by
  obtain ⟨w, hw, rw'⟩ := hu
  -- the map `x' ↦ (w (k' x'), π' x')`
  refine ⟨((w ∘ₗ k').prod π').codRestrict _ fun x => (hw (k' x)).trans (hk x), fun _ => rfl,
    fun x => Subtype.ext (Prod.ext ?_ (ej'.apply_apply_eq_zero x))⟩
  change w (k' (j' x)) = i (u (κ x))
  rw [← hκ, rw']

/-! ### Step 3: when do they split? -/

theorem push_split (hi : Injective i) (ex : Exact i p) (sp : Surjective p) (h : A →ₗ[R] A') :
    (∃ s : C →ₗ[R] Push i h, ∀ c, pushP i h p ex (s c) = c) ↔
      ∃ g : E →ₗ[R] A', ∀ a, g (i a) = h a := by
  obtain ⟨inj, exa, sur⟩ := push_extension hi ex sp h
  -- A section and a retraction exist together (`mod.exact.split`).
  have sr : (∃ s : C →ₗ[R] Push i h, ∀ c, pushP i h p ex (s c) = c) ↔
      ∃ ρ : Push i h →ₗ[R] A', ∀ a, ρ (pushI i h a) = a := by
    have := (exa.split_tfae inj sur).out 1 2
    simpa only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.id_apply] using this
  rw [sr]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ ∘ₗ (relations i h).mkQ ∘ₗ LinearMap.inr R A' E, fun a => ?_⟩
    change ρ (mk i h 0 (i a)) = h a
    rw [mk_bottom]
    exact hρ (h a)
  · rintro ⟨g, hg⟩
    -- `[(a', e)] ↦ a' + g e`
    refine ⟨(relations i h).liftQ (LinearMap.id.coprod g) ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      change h a + g (-i a) = 0
      rw [map_neg, hg, add_neg_cancel]
    · change a + g 0 = a
      rw [map_zero, add_zero]

theorem pull_split (p : E →ₗ[R] C) (k : C' →ₗ[R] C) :
    (∃ s : C' →ₗ[R] Pull p k, ∀ c, pullP p k (s c) = c) ↔
      ∃ g : C' →ₗ[R] E, ∀ c, p (g c) = k c := by
  constructor
  · rintro ⟨s, hs⟩
    -- a section has the form `c' ↦ (g c', c')`
    refine ⟨LinearMap.fst R E C' ∘ₗ (Pull p k).subtype ∘ₗ s, fun c => ?_⟩
    exact (s c).2.trans (congrArg k (hs c))
  · rintro ⟨g, hg⟩
    exact ⟨(g.prod LinearMap.id).codRestrict _ hg, fun _ => rfl⟩

/-! ### Step 4: scalars -/

/-- Multiplication by `r`, which is linear if `r` commutes with all scalars. -/
def mul (r : R) (hr : ∀ s, r * s = s * r) (M : Type*) [AddCommGroup M] [Module R M] : M →ₗ[R] M where
  toFun x := r • x
  map_add' := smul_add r
  map_smul' s x := by rw [RingHom.id_apply, smul_smul, smul_smul, hr]

@[simp] theorem mul_apply (r : R) (hr : ∀ s, r * s = s * r) {M : Type*} [AddCommGroup M]
    [Module R M] (x : M) : mul r hr M x = r • x := rfl

/-- `r` times a class: `[u] ↦ [r u]` on `Hom(K, A) / {v|_K}`. -/
def scale (r : R) (hr : ∀ s, r * s = s * r) (j : K →ₗ[R] P) (A : Type*) [AddCommGroup A]
    [Module R A] :
    ((K →ₗ[R] A) ⧸ restrictions j A) →ₗ[ℤ] (K →ₗ[R] A) ⧸ restrictions j A :=
  (restrictions j A).mapQ (restrictions j A)
    { toFun := fun u => mul r hr A ∘ₗ u
      map_add' := fun _ _ => LinearMap.comp_add _ _ _
      map_smul' := fun n u => LinearMap.ext fun x => smul_comm r n (u x) }
    (by rintro _ ⟨v, rfl⟩; exact ⟨mul r hr A ∘ₗ v, rfl⟩)

theorem scale_mk (r : R) (hr : ∀ s, r * s = s * r) (j : K →ₗ[R] P) (u : K →ₗ[R] A) :
    scale r hr j A ((restrictions j A).mkQ u) = (restrictions j A).mkQ (mul r hr A ∘ₗ u) := rfl

/-- For `h = r` the class is given by `r u`. -/
theorem scalar_bottom (ex : Exact i p) (r : R) (hr : ∀ s, r * s = s * r) {j : K →ₗ[R] P}
    {π : P →ₗ[R] C} {u : K →ₗ[R] A} (hu : represents j π i p u) :
    represents j π (pushI i (mul r hr A)) (pushP i (mul r hr A) p ex) (mul r hr A ∘ₗ u) :=
  push_represents ex _ hu

/-- For `k = r` take `P' = P` and the lift `r` of `k`. Then `u ∘ r = r u`. -/
theorem scalar_top (ex : Exact i p) (r : R) (hr : ∀ s, r * s = s * r) {j : K →ₗ[R] P}
    {π : P →ₗ[R] C} (ej : Exact j π) {u : K →ₗ[R] A} (hu : represents j π i p u) :
    represents j π (pullI i p (mul r hr C) ex) (pullP p (mul r hr C)) (mul r hr A ∘ₗ u) := by
  have key := pull_represents ex ej (k := mul r hr C) (k' := mul r hr P) (κ := mul r hr K)
    (fun x => map_smul π r x) (fun x => map_smul j r x) hu
  rwa [show u ∘ₗ mul r hr K = mul r hr A ∘ₗ u from LinearMap.ext fun x => map_smul u r x] at key

/-- `mod.glue.move.proof`. Let `0 → A → E → C → 0` be an extension with the maps `i`, `p`, let
`0 → K → P → C → 0` be exact with `P` projective, and let the class of `E` be given by `u`.
(a) `hE` with `a' ↦ [(a',0)]` and `[(a',e)] ↦ p e` is an extension with the class of `h u`.
(b) `Ek` with `a ↦ (a,0)` and `(e,c') ↦ c'` is an extension; the map `k` has a lift `P' → P`, and
for every lift `k'` the class of `Ek` is given by `u ∘ k'` restricted to `K'`.
(c) `hE` splits exactly if `h` extends to `E`, and `Ek` splits exactly if `k` lifts to `E`.
(d) For a scalar `r` that commutes with all scalars, so for every scalar of a commutative ring, the
extensions `rE` and `Er` are equivalent, and their class is `r` times that of `E`. -/
theorem move [Module.Projective R P] [Module.Projective R P']
    (hi : Injective i) (ex : Exact i p) (sp : Surjective p)
    {j : K →ₗ[R] P} {π : P →ₗ[R] C} (ij : Injective j) (ej : Exact j π) (sπ : Surjective π)
    {u : K →ₗ[R] A} (hu : represents j π i p u)
    {j' : K' →ₗ[R] P'} {π' : P' →ₗ[R] C'} (ej' : Exact j' π')
    (h : A →ₗ[R] A') (k : C' →ₗ[R] C) :
    -- (a)
    ((∀ a', pushI i h a' = mk i h a' 0) ∧ (∀ a' e, pushP i h p ex (mk i h a' e) = p e) ∧
      Injective (pushI i h) ∧ Exact (pushI i h) (pushP i h p ex) ∧ Surjective (pushP i h p ex) ∧
      represents j π (pushI i h) (pushP i h p ex) (h ∘ₗ u)) ∧
    -- (b)
    ((∀ a, (pullI i p k ex a : E × C') = (i a, 0)) ∧ (∀ z, pullP p k z = (z : E × C').2) ∧
      Injective (pullI i p k ex) ∧ Exact (pullI i p k ex) (pullP p k) ∧ Surjective (pullP p k) ∧
      (∃ k' : P' →ₗ[R] P, ∀ x, π (k' x) = k (π' x)) ∧
      ∀ k' : P' →ₗ[R] P, (∀ x, π (k' x) = k (π' x)) → ∃ κ : K' →ₗ[R] K,
        (∀ x, j (κ x) = k' (j' x)) ∧
          represents j' π' (pullI i p k ex) (pullP p k) (u ∘ₗ κ)) ∧
    -- (c)
    (((∃ s : C →ₗ[R] Push i h, ∀ c, pushP i h p ex (s c) = c) ↔
        ∃ g : E →ₗ[R] A', ∀ a, g (i a) = h a) ∧
      ((∃ s : C' →ₗ[R] Pull p k, ∀ c, pullP p k (s c) = c) ↔
        ∃ g : C' →ₗ[R] E, ∀ c, p (g c) = k c)) ∧
    -- (d)
    ∀ (r : R) (hr : ∀ s, r * s = s * r),
      (∃ f : Push i (mul r hr A) ≃ₗ[R] Pull p (mul r hr C),
        (∀ a, f (pushI i (mul r hr A) a) = pullI i p (mul r hr C) ex a) ∧
        ∀ x, pullP p (mul r hr C) (f x) = pushP i (mul r hr A) p ex x) ∧
      (∀ v, represents j π (pushI i (mul r hr A)) (pushP i (mul r hr A) p ex) v →
        (restrictions j A).mkQ v = scale r hr j A ((restrictions j A).mkQ u)) ∧
      ∀ v, represents j π (pullI i p (mul r hr C) ex) (pullP p (mul r hr C)) v →
        (restrictions j A).mkQ v = scale r hr j A ((restrictions j A).mkQ u) := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, (push_extension hi ex sp h).1,
      (push_extension hi ex sp h).2.1, (push_extension hi ex sp h).2.2, push_represents ex h hu⟩,
    ⟨fun _ => rfl, fun _ => rfl, (pull_extension hi ex sp k).1, (pull_extension hi ex sp k).2.1,
      (pull_extension hi ex sp k).2.2, ?_, fun k' hk => ?_⟩,
    ⟨push_split hi ex sp h, pull_split p k⟩, fun r hr => ?_⟩
  · obtain ⟨k', hk⟩ := Module.projective_lifting_property π (k ∘ₗ π') sπ
    exact ⟨k', LinearMap.congr_fun hk⟩
  · obtain ⟨κ, hκ⟩ := exists_restriction ij ej ej' hk
    exact ⟨κ, hκ, pull_represents ex ej' hk hκ hu⟩
  · obtain ⟨i₁, e₁, -⟩ := push_extension hi ex sp (mul r hr A)
    obtain ⟨i₂, e₂, -⟩ := pull_extension hi ex sp (mul r hr C)
    have h₁ := scalar_bottom ex r hr hu
    have h₂ := scalar_top ex r hr ej hu
    -- The classes agree, so the extensions are equivalent (`mod.exact.extensions`).
    refine ⟨(ExactSequences.Extensions.classify j π ij ej sπ _ _ _ _ i₁ e₁ i₂ e₂ h₁ h₂).mpr rfl,
      fun v hv => ?_, fun v hv => ?_⟩
    · exact (ExactSequences.Extensions.classify j π ij ej sπ _ _ _ _ i₁ e₁ i₁ e₁ hv h₁).mp
        ⟨LinearEquiv.refl R _, fun _ => rfl, fun _ => rfl⟩
    · exact (ExactSequences.Extensions.classify j π ij ej sπ _ _ _ _ i₂ e₂ i₂ e₂ hv h₂).mp
        ⟨LinearEquiv.refl R _, fun _ => rfl, fun _ => rfl⟩

end Arche.Lessons.Next.N9Extensions.Move
