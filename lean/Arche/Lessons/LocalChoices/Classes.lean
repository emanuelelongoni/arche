import Arche.Lessons.LocalChoices.Torsor
import Arche.Lessons.Sheaves.Exact

/-! Certificate for `top.choices.classes.proof`: the class of the differences of local sections of a
torsor, and the bijection between isomorphism classes of torsors and `Ȟ¹`. -/

namespace Arche.Lessons.LocalChoices.Classes
open TopologicalSpace Arche.Lessons.Sheaves

variable {X : Type} [TopologicalSpace X] {F : Presheaf X} {m : ℕ} {U : Fin m → Opens X}

/-! ### Step 1: the differences are a cocycle -/

/-- The coboundary `b_j - b_i` of a family `b_i ∈ F(U_i)`, as a family of pairs. -/
def bd (b : ∀ i, F.sec (U i)) : Z1 F U :=
  ⟨fun i j => F.res inf_le_right (b j) - F.res inf_le_left (b i), fun i j k => by simp⟩

/-- `bd b` is the differential `δ b` of the Čech complex. -/
lemma oneCocycle_bd (b : ∀ i, F.sec (U i)) :
    (oneCocycle F U (bd b)).1 = δ F U 0 (zeroCochain b) := by
  ext i
  rw [δ_zeroCochain]
  simp [oneCocycle, oneFun, bd]

lemma cls_add_bd (f : Z1 F U) (b : ∀ i, F.sec (U i)) :
    Sheaves.cls F U (f + bd b) = Sheaves.cls F U f :=
  (cls_eq_iff _ _).2 ⟨b, fun i j => by simp [bd]⟩

/-- There is exactly one family of differences, and it is a cocycle: `f_{ij} + f_{jk} = f_{ik}`,
`f_{ii} = 0` and `f_{ji} = -f_{ij}`. -/
lemma existsUnique_cocycle (T : Torsor F) (t : ∀ i, T.sec (U i)) :
    (∃! f : ∀ i j, F.sec (U i ⊓ U j), T.Differences t f) ∧
    ∀ f, T.Differences t f → f ∈ Z1 F U ∧ (∀ i, f i i = 0) ∧
      ∀ i j, F.res (le_inf inf_le_right inf_le_left) (f j i) = -f i j :=
  ⟨⟨_, T.differences_cocycle t, fun _ h => h.eq (T.differences_cocycle t)⟩, fun f h =>
    ⟨h.mem_Z1, Z1.self h.mem_Z1, fun i j => by
      simpa using Z1.symm h.mem_Z1 (i := i) (j := j) le_rfl (le_inf inf_le_right inf_le_left)⟩⟩

/-- The choice `t_i + b_i` has the differences `f_{ij} + b_j - b_i`. -/
lemma differences_act {T : Torsor F} {t : ∀ i, T.sec (U i)} {f : Z1 F U}
    (h : T.Differences t f.1) (b : ∀ i, F.sec (U i)) :
    T.Differences (fun i => T.act (t i) (b i)) (f + bd b).1 := fun i j => by
  change _ = T.act _ (f.1 i j + (F.res inf_le_right (b j) - F.res inf_le_left (b i)))
  rw [T.res_act, T.res_act, h i j, T.act_act, T.act_act]
  congr 1
  abel

/-- Every other choice is `t_i + b_i`, so the cocycles of all choices are the `f + δb`. -/
lemma differences_iff {T : Torsor F} {t : ∀ i, T.sec (U i)} {f : Z1 F U}
    (h : T.Differences t f.1) (f' : Z1 F U) :
    (∃ t', T.Differences t' f'.1) ↔ ∃ b : ∀ i, F.sec (U i), f' = f + bd b := by
  constructor
  · rintro ⟨t', h'⟩
    have e : t' = fun i => T.act (t i) (T.diff (t' i) (t i)) := by
      funext i; rw [T.act_diff]
    rw [e] at h'
    exact ⟨_, Subtype.ext (h'.eq (differences_act h _))⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, differences_act h b⟩

/-- The class does not depend on the choice. -/
lemma cls_eq {T : Torsor F} {t : ∀ i, T.sec (U i)} {f : Z1 F U} (h : T.Differences t f.1)
    (hT : ∀ i, Nonempty (T.sec (U i))) : T.cls hT = Sheaves.cls F U f := by
  obtain ⟨b, e⟩ := (differences_iff h _).1 ⟨_, T.differences_cocycle fun i => (hT i).some⟩
  rw [Torsor.cls, e, cls_add_bd]

/-- Every cocycle in the class of `T` is the cocycle of some choice. -/
lemma exists_choice (T : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i))) {f : Z1 F U}
    (h : Sheaves.cls F U f = T.cls hT) : ∃ t, T.Differences t f.1 := by
  obtain ⟨b, hb⟩ := (cls_eq_iff _ _).1 h
  refine (differences_iff (T.differences_cocycle fun i => (hT i).some) f).2 ⟨b, Subtype.ext ?_⟩
  funext i j
  exact sub_eq_iff_eq_add'.1 (hb i j)

/-! ### Step 2: a global section means class zero -/

lemma global_iff (hU : ⨆ i, U i = ⊤) (T : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i))) :
    Nonempty (T.sec ⊤) ↔ T.cls hT = 0 := by
  constructor
  · -- take the restrictions `t_i = t|_{U_i}`, with `f = 0`
    rintro ⟨t⟩
    rw [cls_eq (t := fun i => T.res le_top t) (f := 0) (fun i j => ?_) hT, map_zero]
    change _ = T.act _ 0
    simp
  · intro h
    obtain ⟨b, hb⟩ := (cls_eq_zero_iff _).1 h
    -- the sections `t_i + (-b_i)` have the differences `0`
    have h0 := differences_act (T.differences_cocycle fun i => (hT i).some) (fun i => -b i)
    have e : T.cocycle (fun i => (hT i).some) + bd (fun i => -b i) = 0 := by
      apply Subtype.ext
      funext i j
      change (T.cocycle fun i => (hT i).some).1 i j
        + (F.res inf_le_right (-b j) - F.res inf_le_left (-b i)) = 0
      rw [hb, map_neg, map_neg]
      abel
    rw [e] at h0
    obtain ⟨t, -⟩ := T.isSheaf.glue (fun i => (le_top : U i ≤ ⊤)) hU.ge _ fun i j =>
      ((h0 i j).trans (T.act_zero _)).symm
    exact ⟨t⟩

/-! ### Step 3: equal classes give isomorphic torsors -/

/-- An isomorphism carries choices to choices with the same differences. -/
lemma differences_iso {T T' : Torsor F} (φ : T.Iso T') {t : ∀ i, T.sec (U i)}
    {f : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f) :
    T'.Differences (fun i => φ.app _ (t i)) f := fun i j => by
  rw [← φ.naturality, ← φ.naturality, h i j, φ.map_act]

/-- `t'` is the image of `t`: where `t = t_i + a_i` on `V ∩ U_i`, we have `t' = t_i' + a_i`. -/
def Corr (T T' : Torsor F) (t : ∀ i, T.sec (U i)) (t' : ∀ i, T'.sec (U i)) {V : Opens X}
    (s : T.sec V) (s' : T'.sec V) : Prop :=
  ∀ i, ∀ a : F.sec (V ⊓ U i), T.res inf_le_left s = T.act (T.res inf_le_right (t i)) a →
    T'.res inf_le_left s' = T'.act (T'.res inf_le_right (t' i)) a

lemma le_iSup_inf (hU : ⨆ i, U i = ⊤) (V : Opens X) : V ≤ ⨆ i, V ⊓ U i := by
  rw [← inf_iSup_eq, hU, inf_top_eq]

/-- The sections `t_i' + a_i` are glued to exactly one section `φ(t)`. -/
lemma existsUnique_corr (hU : ⨆ i, U i = ⊤) {T T' : Torsor F} {t : ∀ i, T.sec (U i)}
    {t' : ∀ i, T'.sec (U i)} {f : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f)
    (h' : T'.Differences t' f) {V : Opens X} (s : T.sec V) : ∃! s', Corr T T' t t' s s' := by
  -- on `V ∩ U_i` we have `s = t_i + a_i` with exactly one `a_i`
  choose a ha hu using fun i => T.exists_diff (T.res (inf_le_right : V ⊓ U i ≤ U i) (t i))
    (T.res inf_le_left s)
  obtain ⟨s', hs', hs'u⟩ := T'.isSheaf (Fin m) (fun i => V ⊓ U i) V (fun _ => inf_le_left)
    (le_iSup_inf hU V) (fun i => T'.act (T'.res inf_le_right (t' i)) (a i)) fun i j => by
      let W := (V ⊓ U i) ⊓ (V ⊓ U j)
      have hi : W ≤ U i := inf_le_left.trans inf_le_right
      have hj : W ≤ U j := inf_le_right.trans inf_le_right
      -- `a_i = f_{ij} + a_j`
      have e : F.res (inf_le_left : W ≤ V ⊓ U i) (a i)
          = F.res (le_inf hi hj) (f i j) + F.res inf_le_right (a j) := by
        apply T.act_injective (T.res hi (t i))
        have h1 := congrArg (T.res (inf_le_left : W ≤ V ⊓ U i)) (ha i)
        have h2 := congrArg (T.res (inf_le_right : W ≤ V ⊓ U j)) (ha j)
        rw [T.res_act, T.res_res, T.res_res] at h1 h2
        rw [← T.act_act, ← h.rule hi hj]
        exact h1.symm.trans h2
      rw [T'.res_act, T'.res_act, T'.res_res, T'.res_res, h'.rule hi hj, T'.act_act]
      exact congrArg _ e
  refine ⟨s', fun i b hb => ?_, fun s'' h'' => hs'u _ fun i => h'' i _ (ha i)⟩
  rw [hu i b hb]
  exact hs' i

lemma Corr.symm {T T' : Torsor F} {t : ∀ i, T.sec (U i)} {t' : ∀ i, T'.sec (U i)} {V : Opens X}
    {s : T.sec V} {s' : T'.sec V} (h : Corr T T' t t' s s') : Corr T' T t' t s' s := by
  intro i a ha
  obtain ⟨b, hb, -⟩ := T.exists_diff (T.res (inf_le_right : V ⊓ U i ≤ U i) (t i))
    (T.res inf_le_left s)
  rwa [T'.act_injective _ (ha.symm.trans (h i b hb))]

lemma Corr.act {T T' : Torsor F} {t : ∀ i, T.sec (U i)} {t' : ∀ i, T'.sec (U i)} {V : Opens X}
    {s : T.sec V} {s' : T'.sec V} (h : Corr T T' t t' s s') (c : F.sec V) :
    Corr T T' t t' (T.act s c) (T'.act s' c) := by
  intro i a ha
  have e : T.res inf_le_left s = T.act (T.res (inf_le_right : V ⊓ U i ≤ U i) (t i))
      (a + -F.res inf_le_left c) := by
    rw [← T.act_act, ← ha]
    simp
  rw [T'.res_act, h i _ e]
  simp

lemma Corr.res {T T' : Torsor F} {t : ∀ i, T.sec (U i)} {t' : ∀ i, T'.sec (U i)}
    {V W : Opens X} (k : W ≤ V) {s : T.sec V} {s' : T'.sec V}
    (h : Corr T T' t t' s s') :
    Corr T T' t t' (T.res k s) (T'.res k s') := by
  intro i a ha
  obtain ⟨b, hb, -⟩ := T.exists_diff (T.res (inf_le_right : V ⊓ U i ≤ U i) (t i))
    (T.res inf_le_left s)
  have hk : W ⊓ U i ≤ V ⊓ U i := inf_le_inf_right _ k
  have h1 := congrArg (T.res hk) hb
  have h2 := congrArg (T'.res hk) (h i b hb)
  simp only [T.res_act, T'.res_act, T.res_res, T'.res_res] at h1 h2 ha ⊢
  rw [h2, T.act_injective _ (ha.symm.trans h1)]

/-- The isomorphism `t_i + a_i ↦ t_i' + a_i`. The same construction from `T'` to `T` is its
inverse. -/
noncomputable def isoOfDifferences (hU : ⨆ i, U i = ⊤) {T T' : Torsor F} {t : ∀ i, T.sec (U i)}
    {t' : ∀ i, T'.sec (U i)} {f : ∀ i j, F.sec (U i ⊓ U j)} (h : T.Differences t f)
    (h' : T'.Differences t' f) : T.Iso T' where
  app _ :=
    { toFun := fun s => (existsUnique_corr hU h h' s).choose
      invFun := fun s => (existsUnique_corr hU h' h s).choose
      left_inv := fun s => (existsUnique_corr hU h' h _).unique
        (existsUnique_corr hU h' h _).choose_spec.1 (existsUnique_corr hU h h' s).choose_spec.1.symm
      right_inv := fun s => (existsUnique_corr hU h h' _).unique
        (existsUnique_corr hU h h' _).choose_spec.1
        (existsUnique_corr hU h' h s).choose_spec.1.symm }
  naturality k s := (existsUnique_corr hU h h' _).unique
    (existsUnique_corr hU h h' _).choose_spec.1
    ((existsUnique_corr hU h h' s).choose_spec.1.res k)
  map_act s c := (existsUnique_corr hU h h' _).unique
    (existsUnique_corr hU h h' _).choose_spec.1 ((existsUnique_corr hU h h' s).choose_spec.1.act c)

lemma iso_iff (hU : ⨆ i, U i = ⊤) (T T' : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i)))
    (hT' : ∀ i, Nonempty (T'.sec (U i))) : Nonempty (T.Iso T') ↔ T.cls hT = T'.cls hT' := by
  constructor
  · rintro ⟨φ⟩
    exact (cls_eq (differences_iso φ (T.differences_cocycle fun i => (hT i).some)) hT').symm
  · intro h
    obtain ⟨t', h'⟩ := exists_choice T' hT' h
    exact ⟨isoOfDifferences hU (T.differences_cocycle _) h'⟩

/-! ### Step 4: every cocycle occurs -/

/-- The torsor of a cocycle `f`: `T(V)` is the set of all families `s_i ∈ F(V ∩ U_i)` with
`s_i - s_j = f_{ij}` on `V ∩ U_i ∩ U_j`. -/
def ofCocycle (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) (f : Z1 F U) : Torsor F where
  sec V := {s : ∀ i, F.sec (V ⊓ U i) // ∀ i j,
    F.res (inf_le_inf_left V inf_le_left : V ⊓ (U i ⊓ U j) ≤ V ⊓ U i) (s i)
      - F.res (inf_le_inf_left V inf_le_right) (s j) = F.res inf_le_right (f.1 i j)}
  res {V W} k s := ⟨fun i => F.res (inf_le_inf_right _ k) (s.1 i), fun i j => by
    have := congrArg (F.res (inf_le_inf_right _ k : W ⊓ (U i ⊓ U j) ≤ V ⊓ (U i ⊓ U j))) (s.2 i j)
    simpa using this⟩
  res_self k s := by apply Subtype.ext; funext i; simp
  res_res h k s := by apply Subtype.ext; funext i; simp
  isSheaf := by
    intro ι W V hW hV s hs
    have hV' : ∀ i, V ⊓ U i ≤ ⨆ a, W a ⊓ U i := fun i => by
      rw [← iSup_inf_eq]; exact inf_le_inf_right _ hV
    -- glue each entry
    have key : ∀ i, ∃! r : F.sec (V ⊓ U i), ∀ a,
        F.res (inf_le_inf_right _ (hW a) : W a ⊓ U i ≤ V ⊓ U i) r = (s a).1 i := fun i => by
      refine hF ι (fun a => W a ⊓ U i) _ (fun a => inf_le_inf_right _ (hW a)) (hV' i)
        (fun a => (s a).1 i) fun a b => ?_
      have h1 := congrFun (congrArg Subtype.val (hs a b)) i
      have h2 := congrArg (F.res (le_inf (inf_le_inf inf_le_left inf_le_left)
        (inf_le_left.trans inf_le_right) : (W a ⊓ U i) ⊓ (W b ⊓ U i) ≤ (W a ⊓ W b) ⊓ U i)) h1
      simpa using h2
    choose r hr hu using key
    refine ⟨⟨r, fun i j => ?_⟩, fun a => Subtype.ext (funext fun i => hr i a), fun t ht => ?_⟩
    · -- the condition is tested locally
      refine hF.ext (W := fun a => W a ⊓ (U i ⊓ U j)) (fun a => inf_le_inf_right _ (hW a))
        (by rw [← iSup_inf_eq]; exact inf_le_inf_right _ hV) fun a => ?_
      have h1 := (s a).2 i j
      rw [← hr i a, ← hr j a] at h1
      simpa using h1
    · exact Subtype.ext (funext fun i => hu i _ fun a =>
        congrFun (congrArg Subtype.val (ht a)) i)
  act {V} s a := ⟨fun i => s.1 i + F.res inf_le_left a, fun i j => by
    rw [← s.2 i j]; simp⟩
  act_zero s := by apply Subtype.ext; funext i; simp
  act_act s a b := by apply Subtype.ext; funext i; simp [add_assoc]
  res_act h s a := by apply Subtype.ext; funext i; simp
  exists_diff {V} s s' := by
    -- the differences `s_i' - s_i` agree on the overlaps, so they are glued
    obtain ⟨a, ha, hu⟩ := hF (Fin m) (fun i => V ⊓ U i) V (fun _ => inf_le_left)
      (le_iSup_inf hU V) (fun i => s'.1 i - s.1 i) fun i j => by
        have h1 := (s'.2 i j).trans (s.2 i j).symm
        have h2 := congrArg (F.res (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_inf inf_le_right inf_le_right) :
          (V ⊓ U i) ⊓ (V ⊓ U j) ≤ V ⊓ (U i ⊓ U j))) h1
        simp only [map_sub, F.res_res] at h2 ⊢
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact h2
    refine ⟨a, Subtype.ext (funext fun i => ?_), fun b hb => hu b fun i => ?_⟩
    · change _ = s.1 i + F.res inf_le_left a
      rw [ha i]; abel
    · have := congrFun (congrArg Subtype.val hb) i
      change s'.1 i = s.1 i + F.res inf_le_left b at this
      change _ = s'.1 i - s.1 i
      rw [this]; abel
  cover x := by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ Opens.mem_top x)
    refine ⟨U k, hk, ⟨⟨fun i => F.res (le_inf inf_le_right inf_le_left) (f.1 i k), fun i j => ?_⟩⟩⟩
    rw [F.res_res, F.res_res, sub_eq_iff_eq_add]
    exact (Z1.rule f.2 _ _ _).symm

/-- Over `U_k` there is the family `t_k = (f_{ik})_i`. -/
def ofCocycleSec (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) (f : Z1 F U) (k : Fin m) :
    (ofCocycle hF hU f).sec (U k) :=
  ⟨fun i => F.res (le_inf inf_le_right inf_le_left) (f.1 i k), fun i j => by
    rw [F.res_res, F.res_res, sub_eq_iff_eq_add]
    exact (Z1.rule f.2 _ _ _).symm⟩

/-- `t_l - t_k` has the entries `f_{il} - f_{ik} = f_{kl}`: the cocycle of these choices is `f`. -/
lemma differences_ofCocycle (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) (f : Z1 F U) :
    (ofCocycle hF hU f).Differences (ofCocycleSec hF hU f) f.1 := by
  intro k l
  apply Subtype.ext
  funext i
  change F.res _ (F.res _ (f.1 i l)) = F.res _ (F.res _ (f.1 i k)) + F.res _ (f.1 k l)
  rw [F.res_res, F.res_res]
  exact (Z1.rule f.2 _ _ _).symm

/-! ### Isomorphism classes -/

/-- The torsors with sections over all members of the cover. -/
abbrev Split (F : Presheaf X) (U : Fin m → Opens X) :=
  {T : Torsor F // ∀ i, Nonempty (T.sec (U i))}

/-- Isomorphy as an equivalence relation. -/
instance isoSetoid (F : Presheaf X) (U : Fin m → Opens X) : Setoid (Split F U) where
  r T T' := Nonempty (T.1.Iso T'.1)
  iseqv := ⟨fun T => ⟨.refl T.1⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

/-- The map `T ↦ c(T)` on isomorphism classes. -/
noncomputable def classMap (F : Presheaf X) (hU : ⨆ i, U i = ⊤) :
    Quotient (isoSetoid F U) → H F U 1 :=
  Quotient.lift (fun T => T.1.cls T.2) fun T T' h => (iso_iff hU T.1 T'.1 T.2 T'.2).1 h

lemma classMap_bijective (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) :
    Function.Bijective (classMap F hU) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h T T' => exact fun h => Quotient.sound ((iso_iff hU T.1 T'.1 T.2 T'.2).2 h)
  · intro c
    obtain ⟨f, rfl⟩ := cls_surjective F U c
    exact ⟨Quotient.mk _ ⟨ofCocycle hF hU f, fun k => ⟨ofCocycleSec hF hU f k⟩⟩,
      cls_eq (differences_ofCocycle hF hU f) _⟩

/-! ### Step 5: the lifts of a section -/

section Lifts
variable {G H : Presheaf X} {i : Hom F G} {p : Hom G H}

/-- The lifts `T_h(V) = {g ∈ G(V) : π(g) = h|_V}` with the action `g + a = g + ι(a)`. -/
def liftTorsor (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : Exact.ShortExact i p)
    (h : H.sec ⊤) : Torsor F where
  sec V := {g : G.sec V // p.app V g = H.res le_top h}
  res k g := ⟨G.res k g.1, by rw [p.naturality, g.2, H.res_res]⟩
  res_self k g := Subtype.ext (G.res_self k g.1)
  res_res k l g := Subtype.ext (G.res_res k l g.1)
  isSheaf := by
    intro ι W V hW hV s hs
    obtain ⟨g, hg, hu⟩ := hG ι W V hW hV (fun a => (s a).1) fun a b =>
      congrArg Subtype.val (hs a b)
    -- the condition `π(g) = h` is tested locally
    refine ⟨⟨g, hH.ext hW hV fun a => ?_⟩, fun a => Subtype.ext (hg a), fun t ht =>
      Subtype.ext (hu t.1 fun a => congrArg Subtype.val (ht a))⟩
    rw [← p.naturality, hg, (s a).2, H.res_res]
  act {V} g a := ⟨g.1 + i.app V a, by rw [map_add, Exact.comp_zero hH e, add_zero, g.2]⟩
  act_zero g := Subtype.ext (by simp)
  act_act g a b := Subtype.ext (by simp [add_assoc])
  res_act k g a := Subtype.ext (by simp [i.naturality])
  exists_diff {V} g g' := by
    -- the difference is in the kernel of `G(V) → H(V)`, so it is `ι(a)` for exactly one `a`
    obtain ⟨inj, ex⟩ := Exact.sections_exact hF hG hH e V
    obtain ⟨a, ha⟩ := (ex (g'.1 - g.1)).1 (by rw [map_sub, g.2, g'.2, sub_self])
    refine ⟨a, Subtype.ext ?_, fun b hb => inj ?_⟩
    · change g'.1 = g.1 + i.app V a
      rw [ha]; abel
    · have : g'.1 = g.1 + i.app V b := congrArg Subtype.val hb
      rw [ha, this]; abel
  cover x := by
    -- `π` is surjective on stalks, so `h` lifts near `x`
    obtain ⟨ι, W, hW, hV, hs⟩ := (Stalks.stalk_surjective_iff p).1 e.surj ⊤ h
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ a, W a from hV ▸ Opens.mem_top x)
    obtain ⟨g, hg⟩ := hs a
    exact ⟨W a, ha, ⟨⟨g, hg⟩⟩⟩

/-- For lifts `g_i` the cocycle of Step 1 is given by `ι(f_{ij}) = g_j - g_i`. -/
lemma compares_iff (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : Exact.ShortExact i p)
    {h : H.sec ⊤} {g : ∀ a, G.sec (U a)} (hg : Exact.Lifts p U h g) (f : Z1 F U) :
    Exact.Compares i g f ↔ (liftTorsor hF hG hH e h).Differences (fun a => ⟨g a, hg a⟩) f.1 := by
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [eq_sub_iff_add_eq']
  exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩

end Lifts

/-- Certifies `top.choices.classes.proof`. For a finite open cover `U` and a sheaf `F` of abelian
groups: (a) for an `F`-torsor `T` and a choice `t_i ∈ T(U_i)` there is exactly one family `f` with
`t_j = t_i + f_{ij}`, it is a cocycle, the cocycles of all choices are the `f + δb`, and the class of
each is `c(T)`; (b) `T(X) ≠ ∅` iff `c(T) = 0`; (c) `T ↦ c(T)` is a bijection from the isomorphism
classes of `F`-torsors with sections over all `U_i` to `Ȟ¹(U, F)`; (d) for a short exact sequence and
`h ∈ H(X)` the lifts of `h` form an `F`-torsor `liftTorsor`, and if `h` lifts over each `U_i`, its
class is the class of the cocycle `f` with `ι(f_{ij}) = g_j - g_i`, for all lifts `g_i`. -/
theorem certify (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) :
    (∀ (T : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i))),
      (∀ t : ∀ i, T.sec (U i), (∃! f : ∀ i j, F.sec (U i ⊓ U j), T.Differences t f) ∧
        (∀ f, T.Differences t f → f ∈ Z1 F U) ∧
        ∀ f : Z1 F U, T.Differences t f.1 → T.cls hT = Sheaves.cls F U f ∧
          ∀ f' : Z1 F U, (∃ t', T.Differences t' f'.1) ↔ ∃ b : C F U 0,
            (oneCocycle F U f').1 = (oneCocycle F U f).1 + δ F U 0 b) ∧
      (Nonempty (T.sec ⊤) ↔ T.cls hT = 0)) ∧
    (∃ c : Quotient (isoSetoid F U) → H F U 1, Function.Bijective c ∧
      ∀ T : Split F U, c (Quotient.mk _ T) = T.1.cls T.2) ∧
    ∀ (G H : Presheaf X) (i : Hom F G) (p : Hom G H) (hG : G.IsSheaf) (hH : H.IsSheaf)
      (e : Exact.ShortExact i p) (h : H.sec ⊤)
      (hT : ∀ a, Nonempty ((liftTorsor hF hG hH e h).sec (U a))),
      (∃ g f, Exact.Lifts p U h g ∧ Exact.Compares i g f) ∧
      ∀ g f, Exact.Lifts p U h g → Exact.Compares i g f →
        (liftTorsor hF hG hH e h).cls hT = Sheaves.cls F U f := by
  refine ⟨fun T hT => ⟨fun t => ⟨(existsUnique_cocycle T t).1,
    fun f hf => ((existsUnique_cocycle T t).2 f hf).1, fun f hf => ⟨cls_eq hf hT, fun f' => ?_⟩⟩,
    global_iff hU T hT⟩, ⟨classMap F hU, classMap_bijective hF hU, fun _ => rfl⟩, ?_⟩
  · rw [differences_iff hf]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨zeroCochain b, by rw [map_add, ← oneCocycle_bd]; rfl⟩
    · rintro ⟨b, hb⟩
      obtain ⟨b, rfl⟩ := zeroCochain_surjective b
      refine ⟨b, (oneCocycle_bijective F U).1 (Subtype.ext ?_)⟩
      rw [hb, map_add, ← oneCocycle_bd]; rfl
  · intro G H i p hG hH e h hT
    refine ⟨?_, fun g f hg hf => cls_eq ((compares_iff hF hG hH e hg f).1 hf) hT⟩
    have hg : Exact.Lifts p U h fun a => (hT a).some.1 := fun a => (hT a).some.2
    exact ⟨_, _, hg, (compares_iff hF hG hH e hg _).2 (Torsor.differences_cocycle _ _)⟩

end Arche.Lessons.LocalChoices.Classes
