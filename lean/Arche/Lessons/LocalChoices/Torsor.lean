import Arche.Lessons.Sheaves.Cech

/-! Shared definitions for the folder: torsors under a sheaf of abelian groups, as in the atom
`top.choices.torsor`, their isomorphisms, the cocycle of a family of local sections and its class in
`Ȟ¹` of a finite cover. The group of the sheaf acts on the right, `T.act t a` is `t + a`. -/

namespace Arche.Lessons.LocalChoices
open TopologicalSpace Arche.Lessons.Sheaves

/-- A presheaf of sets on `X`. -/
structure SetPresheaf (X : Type) [TopologicalSpace X] where
  sec : Opens X → Type
  res : ∀ {U V : Opens X}, V ≤ U → sec U → sec V
  res_self : ∀ {U : Opens X} (h : U ≤ U) (s : sec U), res h s = s
  res_res : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : sec U),
    res k (res h s) = res (k.trans h) s

attribute [simp] SetPresheaf.res_self SetPresheaf.res_res

variable {X : Type} [TopologicalSpace X]

/-- The sheaf condition for sets: sections over the members of a family with the union `U` that agree
on all `W i ⊓ W j` come from exactly one section over `U`. -/
def SetPresheaf.IsSheaf (T : SetPresheaf X) : Prop :=
  ∀ (ι : Type) (W : ι → Opens X) (U : Opens X) (hW : ∀ i, W i ≤ U) (_ : U ≤ ⨆ i, W i)
    (s : ∀ i, T.sec (W i)),
    (∀ i j, T.res (inf_le_left : W i ⊓ W j ≤ W i) (s i) = T.res inf_le_right (s j)) →
    ∃! t : T.sec U, ∀ i, T.res (hW i) t = s i

lemma SetPresheaf.IsSheaf.ext {T : SetPresheaf X} (hT : T.IsSheaf) {ι : Type} {W : ι → Opens X}
    {U : Opens X} (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) {s t : T.sec U}
    (h : ∀ i, T.res (hW i) s = T.res (hW i) t) : s = t :=
  (hT ι W U hW hU (fun i => T.res (hW i) t) (fun i j => by simp)).unique h fun _ => rfl

lemma SetPresheaf.IsSheaf.glue {T : SetPresheaf X} (hT : T.IsSheaf) {ι : Type} {W : ι → Opens X}
    {U : Opens X} (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) (s : ∀ i, T.sec (W i))
    (h : ∀ i j, T.res (inf_le_left : W i ⊓ W j ≤ W i) (s i) = T.res inf_le_right (s j)) :
    ∃ t : T.sec U, ∀ i, T.res (hW i) t = s i := (hT ι W U hW hU s h).exists

/-- An `F`-torsor: a sheaf of sets on which the groups `F(U)` act, compatibly with restrictions, so
that any two sections over `U` differ by exactly one element of `F(U)`, and that has sections near
every point. -/
structure Torsor (F : Presheaf X) extends SetPresheaf X where
  isSheaf : toSetPresheaf.IsSheaf
  act : ∀ {U : Opens X}, sec U → F.sec U → sec U
  act_zero : ∀ {U : Opens X} (t : sec U), act t 0 = t
  act_act : ∀ {U : Opens X} (t : sec U) (a b : F.sec U), act (act t a) b = act t (a + b)
  res_act : ∀ {U V : Opens X} (h : V ≤ U) (t : sec U) (a : F.sec U),
    res h (act t a) = act (res h t) (F.res h a)
  exists_diff : ∀ {U : Opens X} (s t : sec U), ∃! a : F.sec U, t = act s a
  cover : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (sec U)

attribute [simp] Torsor.act_zero Torsor.act_act Torsor.res_act

variable {F : Presheaf X}

/-- The difference `t - s`: the only `a` with `t = s + a`. -/
noncomputable def Torsor.diff (T : Torsor F) {U : Opens X} (t s : T.sec U) : F.sec U :=
  (T.exists_diff s t).choose

lemma Torsor.act_diff (T : Torsor F) {U : Opens X} (t s : T.sec U) : T.act s (T.diff t s) = t :=
  (T.exists_diff s t).choose_spec.1.symm

/-- The action is free. -/
lemma Torsor.act_injective (T : Torsor F) {U : Opens X} (s : T.sec U) {a b : F.sec U}
    (h : T.act s a = T.act s b) : a = b := (T.exists_diff s (T.act s a)).unique rfl h

lemma Torsor.diff_eq_iff (T : Torsor F) {U : Opens X} {t s : T.sec U} {a : F.sec U} :
    T.diff t s = a ↔ t = T.act s a :=
  ⟨fun h => by rw [← h, T.act_diff], fun h => T.act_injective s (by rw [T.act_diff, h])⟩

/-! ### Isomorphisms -/

/-- An isomorphism of `F`-torsors: bijections that commute with restrictions and actions. -/
structure Torsor.Iso (T T' : Torsor F) where
  app : ∀ U : Opens X, T.sec U ≃ T'.sec U
  naturality : ∀ {U V : Opens X} (h : V ≤ U) (t : T.sec U), app V (T.res h t) = T'.res h (app U t)
  map_act : ∀ {U : Opens X} (t : T.sec U) (a : F.sec U), app U (T.act t a) = T'.act (app U t) a

/-- The identity. -/
def Torsor.Iso.refl (T : Torsor F) : T.Iso T :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The inverse isomorphism. -/
def Torsor.Iso.symm {T T' : Torsor F} (φ : T.Iso T') : T'.Iso T where
  app U := (φ.app U).symm
  naturality h t := by rw [Equiv.symm_apply_eq, φ.naturality, Equiv.apply_symm_apply]
  map_act t a := by rw [Equiv.symm_apply_eq, φ.map_act, Equiv.apply_symm_apply]

/-- The composition. -/
def Torsor.Iso.trans {T T' T'' : Torsor F} (φ : T.Iso T') (ψ : T'.Iso T'') : T.Iso T'' where
  app U := (φ.app U).trans (ψ.app U)
  naturality h t := by simp [φ.naturality, ψ.naturality]
  map_act t a := by simp [φ.map_act, ψ.map_act]

/-- `F` as a torsor under itself, with the action by addition. -/
def trivialTorsor (hF : F.IsSheaf) : Torsor F where
  sec := F.sec
  res h := F.res h
  res_self := F.res_self
  res_res := F.res_res
  isSheaf := hF
  act t a := t + a
  act_zero := add_zero
  act_act := add_assoc
  res_act h t a := map_add _ _ _
  exists_diff s t := ⟨t - s, by simp, fun a h => by simp [h]⟩
  cover x := ⟨⊤, trivial, ⟨0⟩⟩

/-- A global section `s` gives the isomorphism `a ↦ s|_U + a` from `F` to `T`. -/
noncomputable def isoOfSection (hF : F.IsSheaf) (T : Torsor F) (s : T.sec ⊤) :
    (trivialTorsor hF).Iso T where
  app U := Equiv.ofBijective (fun a : F.sec U => T.act (T.res le_top s) a)
    ⟨fun _ _ h => T.act_injective _ h, fun t => ⟨T.diff t _, T.act_diff _ _⟩⟩
  naturality h t := ((T.res_act h (T.res le_top s) t).trans
    (congrArg (fun u => T.act u (F.res h t)) (T.res_res _ _ _))).symm
  map_act t a := (T.act_act (T.res le_top s) t a).symm

/-- A torsor is trivial iff it has a global section. -/
theorem trivial_iff (hF : F.IsSheaf) (T : Torsor F) :
    Nonempty ((trivialTorsor hF).Iso T) ↔ Nonempty (T.sec ⊤) :=
  ⟨fun ⟨φ⟩ => ⟨φ.app ⊤ (0 : F.sec ⊤)⟩, fun ⟨s⟩ => ⟨isoOfSection hF T s⟩⟩

/-! ### The cocycle of a family of local sections -/

variable {m : ℕ} {U : Fin m → Opens X}

/-- `f` is the family of differences of the sections `t_i ∈ T(U_i)`: `t_j = t_i + f_{ij}` on
`U_i ∩ U_j`. -/
def Torsor.Differences (T : Torsor F) (t : ∀ i, T.sec (U i))
    (f : ∀ i j, F.sec (U i ⊓ U j)) : Prop :=
  ∀ i j, T.res inf_le_right (t j) = T.act (T.res inf_le_left (t i)) (f i j)

/-- The rule `t_j = t_i + f_{ij}` on any open set inside `U_i ∩ U_j`. -/
lemma Torsor.Differences.rule {T : Torsor F} {t : ∀ i, T.sec (U i)}
    {f : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f) {i j : Fin m} {V : Opens X}
    (hi : V ≤ U i) (hj : V ≤ U j) :
    T.res hj (t j) = T.act (T.res hi (t i)) (F.res (le_inf hi hj) (f i j)) := by
  have := congrArg (T.res (le_inf hi hj)) (h i j)
  simpa using this

/-- The differences satisfy the cocycle rule: on `U_i ∩ U_j ∩ U_k` we have
`t_k = t_j + f_{jk} = t_i + (f_{ij} + f_{jk})` and `t_k = t_i + f_{ik}`. -/
lemma Torsor.Differences.mem_Z1 {T : Torsor F} {t : ∀ i, T.sec (U i)}
    {f : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f) : f ∈ Z1 F U := by
  intro i j k
  have hi : U i ⊓ U j ⊓ U k ≤ U i := inf_le_left.trans inf_le_left
  have hj : U i ⊓ U j ⊓ U k ≤ U j := inf_le_left.trans inf_le_right
  have hk : U i ⊓ U j ⊓ U k ≤ U k := inf_le_right
  have h1 := h.rule hj hk
  rw [h.rule hi hj, T.act_act] at h1
  exact T.act_injective _ (h1.symm.trans (h.rule hi hk))

/-- The cocycle `f_{ij} = t_j - t_i` of a family of local sections. -/
noncomputable def Torsor.cocycle (T : Torsor F) (t : ∀ i, T.sec (U i)) : Z1 F U :=
  ⟨fun i j => T.diff (T.res inf_le_right (t j)) (T.res inf_le_left (t i)),
    Torsor.Differences.mem_Z1 (T := T) (t := t) fun _ _ => (T.act_diff _ _).symm⟩

lemma Torsor.differences_cocycle (T : Torsor F) (t : ∀ i, T.sec (U i)) :
    T.Differences t (T.cocycle t).1 := fun _ _ => (T.act_diff _ _).symm

lemma Torsor.Differences.eq {T : Torsor F} {t : ∀ i, T.sec (U i)}
    {f g : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f) (k : T.Differences t g) : f = g := by
  funext i j
  exact T.act_injective _ ((h i j).symm.trans (k i j))

/-- The class `c(T) ∈ Ȟ¹(U, F)` of a torsor with sections over the members of the cover: the class of
the cocycle of some choice. `Classes.cls_eq` shows that every choice gives the same class. -/
noncomputable def Torsor.cls (T : Torsor F) (h : ∀ i, Nonempty (T.sec (U i))) : H F U 1 :=
  Sheaves.cls F U (T.cocycle fun i => (h i).some)

end Arche.Lessons.LocalChoices
