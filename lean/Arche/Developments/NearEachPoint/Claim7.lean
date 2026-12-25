import Arche.Lessons.Sheaves.Stalks

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim7

open TopologicalSpace Arche.Lessons.Sheaves

/-!
Certificate for the claim `m7` of `dev.top.sheaves.sheaf.near-each-point`, stated in the problem
"The sheaves on two points".

Presheaf, sheaf, morphism, germ and stalk are those of the lessons on sheaves.
-/

/-- The set with the two points `0` and `1`. -/
inductive S : Type
  | zero
  | one

/-- The topology of `S`: a set is open if it contains `1` as soon as it contains `0`. By
`isOpen_iff` these are the sets `∅`, `{1}` and `S`. -/
instance : TopologicalSpace S where
  IsOpen U := S.zero ∈ U → S.one ∈ U
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hs := fun ⟨U, hU, h⟩ => ⟨U, hU, hs U hU h⟩

theorem isOpen_iff (U : Set S) : IsOpen U ↔ U = ∅ ∨ U = {S.one} ∨ U = Set.univ := by
  constructor
  · intro h
    by_cases h0 : S.zero ∈ U
    · exact Or.inr (Or.inr (Set.eq_univ_of_forall fun x => by cases x; exacts [h0, h h0]))
    · by_cases h1 : S.one ∈ U
      · refine Or.inr (Or.inl (Set.ext fun x => ?_))
        cases x <;> simp [h0, h1]
      · refine Or.inl (Set.eq_empty_of_forall_notMem fun x => ?_)
        cases x
        exacts [h0, h1]
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · exact fun _ => rfl
    · exact isOpen_univ

/-- The open set `{1}`. -/
def pt : Opens S := ⟨{S.one}, fun _ => rfl⟩

theorem opens_cases (U : Opens S) : U = ⊥ ∨ U = pt ∨ U = ⊤ := by
  rcases (isOpen_iff U).1 U.2 with h | h | h
  · exact Or.inl (Opens.ext h)
  · exact Or.inr (Or.inl (Opens.ext h))
  · exact Or.inr (Or.inr (Opens.ext h))

/-- Each open set around `0` is the whole space. -/
theorem top_le {U : Opens S} (h : S.zero ∈ U) : ⊤ ≤ U := fun x _ => by
  cases x
  exacts [h, U.2 h]

/-- Each open set around `1` contains `{1}`. -/
theorem pt_le {U : Opens S} (h : S.one ∈ U) : pt ≤ U := fun x hx => by
  cases x
  · exact absurd hx (by rintro ⟨⟩)
  · exact h

theorem not_top_le_pt : ¬(⊤ : Opens S) ≤ pt := fun h => by
  have h0 : S.zero ∈ pt := h (show S.zero ∈ (⊤ : Opens S) from trivial)
  exact absurd h0 (by rintro ⟨⟩)

theorem not_pt_le_bot : ¬pt ≤ (⊥ : Opens S) := fun h =>
  h (show S.one ∈ pt from rfl)

/-- A nonempty open set of `S` has a point such that each open set around it contains the whole
set. -/
theorem eq_bot_or (U : Opens S) : U = ⊥ ∨ ∃ x ∈ U, ∀ W : Opens S, x ∈ W → U ≤ W := by
  rcases opens_cases U with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨S.one, rfl, fun _ => pt_le⟩
  · exact Or.inr ⟨S.zero, trivial, fun _ => top_le⟩

/-- A presheaf on `S` is a sheaf exactly if its group over the empty set has only one element. -/
theorem isSheaf_iff (F : Presheaf S) : F.IsSheaf ↔ ∀ s : F.sec ⊥, s = 0 := by
  refine ⟨fun hF s => hF.eq_of_empty (fun _ h => h) s 0, fun h0 ι W U hW hU s hs => ?_⟩
  rcases eq_bot_or U with rfl | ⟨x, hx, hmin⟩
  · refine ⟨0, fun i => ?_, fun t _ => h0 t⟩
    exact F.res_injective_of_le (V := ⊥) bot_le (hW i) ((h0 _).trans (h0 _).symm)
  · -- one of the sets of the cover is `U` itself
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU hx)
    have hi' := hmin _ hi
    refine ⟨F.res hi' (s i), fun j => ?_, fun t ht => ?_⟩
    · have h := congrArg (F.res (le_inf ((hW j).trans hi') le_rfl : W j ≤ W i ⊓ W j)) (hs i j)
      simpa using h
    · rw [← ht i, F.res_res, F.res_self]

/-- The stalk at `0` is `F(S)`. -/
theorem germ_zero_bijective (F : Presheaf S) :
    Function.Bijective (F.germ (show S.zero ∈ (⊤ : Opens S) from trivial)) := by
  constructor
  · intro s t h
    obtain ⟨W, hx, k, _, e⟩ := (F.germ_eq_iff _ _ _ _).1 h
    exact F.res_injective_of_le k (top_le hx) e
  · intro g
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ g
    exact ⟨F.res (top_le hx) s, F.germ_res _ _ _⟩

/-- The stalk at `1` is `F({1})`. -/
theorem germ_one_bijective (F : Presheaf S) :
    Function.Bijective (F.germ (show S.one ∈ pt from rfl)) := by
  constructor
  · intro s t h
    obtain ⟨W, hx, k, _, e⟩ := (F.germ_eq_iff _ _ _ _).1 h
    exact F.res_injective_of_le k (pt_le hx) e
  · intro g
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ g
    exact ⟨F.res (pt_le hx) s, F.germ_res _ _ _⟩

section ofHom

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (r : A →+ B)

/-- The sections over `U` of the presheaf of `r : A → B`: an element `a` of `A` if `0` lies in `U`,
an element `b` of `B` if `1` lies in `U`, and `b = r a` if both do. -/
def pairs (U : Opens S) : AddSubgroup ((PLift (S.zero ∈ U) → A) × (PLift (S.one ∈ U) → B)) where
  carrier := {p | ∀ h0 h1, p.2 h1 = r (p.1 h0)}
  zero_mem' _ _ := (map_zero r).symm
  add_mem' {p q} hp hq h0 h1 := by
    change p.2 h1 + q.2 h1 = r (p.1 h0 + q.1 h0)
    rw [hp h0, hq h0, map_add]
  neg_mem' {p} hp h0 h1 := by
    change -p.2 h1 = r (-p.1 h0)
    rw [hp h0, map_neg]

/-- The presheaf of `r : A → B`. -/
def ofHom : Presheaf S where
  sec U := pairs r U
  res h := AddMonoidHom.mk' (fun p => ⟨(fun x => p.1.1 ⟨h x.1⟩, fun x => p.1.2 ⟨h x.1⟩),
    fun h0 h1 => p.2 ⟨h h0.1⟩ ⟨h h1.1⟩⟩) fun _ _ => rfl
  res_self _ _ := rfl
  res_res _ _ _ := rfl

theorem ofHom_isSheaf : (ofHom r).IsSheaf :=
  (isSheaf_iff _).2 fun _ => Subtype.ext (Prod.ext (funext fun h => h.1.elim)
    (funext fun h => h.1.elim))

/-- The sections over `S` are the elements of `A`. -/
def topEquiv : (ofHom r).sec ⊤ ≃+ A where
  toFun p := p.1.1 ⟨trivial⟩
  invFun a := ⟨(fun _ => a, fun _ => r a), fun _ _ => rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (funext fun h => (p.2 ⟨trivial⟩ h).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The sections over `{1}` are the elements of `B`. -/
def ptEquiv : (ofHom r).sec pt ≃+ B where
  toFun p := p.1.2 ⟨rfl⟩
  invFun b := ⟨(fun h => absurd h.1 (by rintro ⟨⟩), fun _ => b),
    fun h => absurd h.1 (by rintro ⟨⟩)⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun h => absurd h.1 (by rintro ⟨⟩)) rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem ptEquiv_res (s : (ofHom r).sec ⊤) :
    ptEquiv r ((ofHom r).res le_top s) = r (topEquiv r s) := s.2 _ _

end ofHom

/-- A morphism to a sheaf `G` on `S` is the same as a pair of homomorphisms over `S` and over `{1}`
that respects the restriction. -/
theorem existsUnique_hom {F G : Presheaf S} (hG : G.IsSheaf) (α : F.sec ⊤ →+ G.sec ⊤)
    (β : F.sec pt →+ G.sec pt) (h : ∀ s, G.res le_top (α s) = β (F.res le_top s)) :
    ∃! φ : Hom F G, φ.app ⊤ = α ∧ φ.app pt = β := by
  classical
  have h0 := (isSheaf_iff G).1 hG
  let app : ∀ U : Opens S, F.sec U →+ G.sec U := fun U =>
    if h1 : ⊤ ≤ U then (G.res le_top).comp (α.comp (F.res h1))
    else if h2 : pt ≤ U ∧ U ≤ pt then (G.res h2.2).comp (β.comp (F.res h2.1))
    else 0
  have a1 : app ⊤ = α := by
    ext s
    simp [app]
  have a2 : app pt = β := by
    have hne : pt ≠ ⊤ := fun e => not_top_le_pt e.ge
    ext s
    simp [app, hne]
  refine ⟨⟨app, fun {U V} k s => ?_⟩, ⟨a1, a2⟩, fun ψ ⟨h1, h2⟩ => Hom.ext' fun U s => ?_⟩
  · rcases opens_cases V with rfl | rfl | rfl
    · exact (h0 _).trans (h0 _).symm
    · rcases opens_cases U with rfl | rfl | rfl
      · exact absurd k not_pt_le_bot
      · rw [F.res_self, G.res_self]
      · rw [a1, a2]
        exact (h s).symm
    · obtain rfl : U = ⊤ := top_le_iff.1 k
      rw [F.res_self, G.res_self]
  · rcases opens_cases U with rfl | rfl | rfl
    · exact (h0 _).trans (h0 _).symm
    · exact DFunLike.congr_fun (h2.trans a2.symm) s
    · exact DFunLike.congr_fun (h1.trans a1.symm) s

/-- A morphism is surjective on both stalks exactly if it is surjective over `S` and over `{1}`. -/
theorem surjective_iff {F G : Presheaf S} (φ : Hom F G) :
    (∀ x, Function.Surjective (φ.stalk x)) ↔
      Function.Surjective (φ.app ⊤) ∧ Function.Surjective (φ.app pt) := by
  have key : ∀ (x : S) (U : Opens S) (hx : x ∈ U), Function.Bijective (F.germ hx) →
      Function.Bijective (G.germ hx) →
      (Function.Surjective (φ.stalk x) ↔ Function.Surjective (φ.app U)) := by
    intro x U hx hF hG
    have e : ∀ s, φ.stalk x (F.germ hx s) = G.germ hx (φ.app U s) := φ.stalk_germ hx
    constructor
    · intro h t
      obtain ⟨g, hg⟩ := h (G.germ hx t)
      obtain ⟨s, rfl⟩ := hF.2 g
      exact ⟨s, hG.1 ((e s).symm.trans hg)⟩
    · intro h g
      obtain ⟨t, rfl⟩ := hG.2 g
      obtain ⟨s, rfl⟩ := h t
      exact ⟨_, e s⟩
  have k0 := key S.zero ⊤ trivial (germ_zero_bijective F) (germ_zero_bijective G)
  have k1 := key S.one pt rfl (germ_one_bijective F) (germ_one_bijective G)
  refine ⟨fun h => ⟨k0.1 (h _), k1.1 (h _)⟩, fun h x => ?_⟩
  cases x
  exacts [k0.2 h.1, k1.2 h.2]

/-- The claim `m7`. -/
theorem certificate :
    -- the open sets of `S` are `∅`, `{1}` and `S`
    (∀ U : Set S, IsOpen U ↔ U = ∅ ∨ U = {S.one} ∨ U = Set.univ) ∧
    -- a presheaf is a sheaf exactly if its group over `∅` has one element
    (∀ F : Presheaf S, F.IsSheaf ↔ ∀ s : F.sec ⊥, s = 0) ∧
    -- every homomorphism `r : A → B` is the restriction `F(S) → F({1})` of a sheaf
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (r : A →+ B), ∃ F : Presheaf S, F.IsSheaf ∧
      ∃ (eA : F.sec ⊤ ≃+ A) (eB : F.sec pt ≃+ B), ∀ s, eB (F.res le_top s) = r (eA s)) ∧
    -- maps of sheaves are the pairs of homomorphisms that respect the restrictions
    (∀ F G : Presheaf S, F.IsSheaf → G.IsSheaf →
      ∀ (α : F.sec ⊤ →+ G.sec ⊤) (β : F.sec pt →+ G.sec pt),
        (∀ s, G.res le_top (α s) = β (F.res le_top s)) →
          ∃! φ : Hom F G, φ.app ⊤ = α ∧ φ.app pt = β) ∧
    -- the stalks at `0` and at `1` are `F(S)` and `F({1})`, by the maps to germs
    (∀ F : Presheaf S, Function.Bijective (F.germ (show S.zero ∈ (⊤ : Opens S) from trivial)) ∧
      Function.Bijective (F.germ (show S.one ∈ pt from rfl))) ∧
    -- surjective on the stalks means surjective over `S` and over `{1}`
    (∀ F G : Presheaf S, F.IsSheaf → G.IsSheaf → ∀ φ : Hom F G,
      (∀ x, Function.Surjective (φ.stalk x)) ↔
        Function.Surjective (φ.app ⊤) ∧ Function.Surjective (φ.app pt)) :=
  ⟨isOpen_iff, isSheaf_iff,
    fun _ _ _ _ r => ⟨ofHom r, ofHom_isSheaf r, topEquiv r, ptEquiv r, ptEquiv_res r⟩,
    fun _ _ _ hG => existsUnique_hom hG,
    fun F => ⟨germ_zero_bijective F, germ_one_bijective F⟩,
    fun _ _ _ _ => surjective_iff⟩

end Arche.Developments.NearEachPoint.Claim7
