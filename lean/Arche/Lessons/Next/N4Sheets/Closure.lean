import Arche.Lessons.Next.N4Sheets.SharedA
import Arche.Lessons.Next.N4Sheets.Roots
import Arche.Lessons.Coverings.Sheets
import Arche.Lessons.Coverings.Deck

set_option autoImplicit false

/-! `top.sheets.closure`: every finite covering lies under one whose sheets are alike. A point above
is a list of all points of a fibre of `E`. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Closure
open Set Topology
open Arche.Lessons.Coverings

universe u v

/-- The open set `U` is evenly covered by `p`, and `σ i` is the inverse of `p` on the sheet `i`. -/
structure Sections {D : Type*} {Y : Type*} [TopologicalSpace D] [TopologicalSpace Y] (p : D → Y)
    (U : Set Y) {J : Type*} (σ : J → U → D) : Prop where
  cont : ∀ i, Continuous (σ i)
  proj : ∀ i a, p (σ i a) = a
  op : ∀ i, IsOpen (range (σ i))
  all : ∀ e, p e ∈ U → ∃ i a, σ i a = e
  sep : ∀ i j a b, σ i a = σ j b → i = j

/-- If each point lies in such a set, the map is a covering. -/
lemma covering {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y] {p : D → Y}
    (cp : Continuous p) (h : ∀ y, ∃ (U : Set Y) (J : Type u) (σ : J → U → D),
      y ∈ U ∧ IsOpen U ∧ Sections p U σ) : IsCoveringMap p := by
  have opn : IsOpenMap p := by
    intro O oO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨U, J, σ, hU, oU, S⟩ := h (p e)
    obtain ⟨i, a, rfl⟩ := S.all e hU
    refine Filter.mem_of_superset ((oU.isOpenMap_subtypeVal _ (oO.preimage (S.cont i))).mem_nhds
      ⟨a, he, (S.proj i a).symm⟩) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, hb, S.proj i b⟩
  intro y
  obtain ⟨U, J, σ, hU, oU, S⟩ := h y
  refine SharedA.evenly cp opn oU (fun i => range (σ i)) S.op ?_ ?_ ?_ ?_ hU
  · rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rw [S.proj, S.proj] at e
    rw [Subtype.ext e]
  · intro i
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; rw [S.proj]; exact a.2
    · intro hz; exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, S.proj i _⟩
  · intro i j ij
    refine disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    exact ij (S.sep j i b a e).symm
  · intro e he
    obtain ⟨i, a, h⟩ := S.all e he
    exact mem_iUnion.2 ⟨i, a, h⟩

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Each point has a path connected open neighbourhood that is evenly covered. -/
lemma sections [LocallyPathConnectedSpace X] (c : IsCoveringMap p) (y : X) :
    ∃ (U : Set X) (σ : ↥(p ⁻¹' {y}) → U → E),
      y ∈ U ∧ IsOpen U ∧ PathConnectedSpace U ∧ Sections p U σ := by
  obtain ⟨disc, U₀, hy, oU₀, oP, H, hH⟩ := c y
  let U := pathComponentIn U₀ y
  have sub : U ⊆ U₀ := pathComponentIn_subset
  have oU : IsOpen U := oU₀.pathComponentIn y
  let inc : U → U₀ := inclusion sub
  let σ (i : ↥(p ⁻¹' {y})) (a : U) : E := (H.symm (inc a, i)).1
  have proj (i) (a : U) : p (σ i a) = a := by
    have := hH (H.symm (inc a, i))
    rw [H.apply_symm_apply] at this
    exact this.symm
  refine ⟨U, σ, mem_pathComponentIn_self hy, oU,
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponentIn hy), ?_, proj, ?_, ?_, ?_⟩
  · intro i
    have : Continuous inc := continuous_inclusion sub
    exact continuous_subtypeVal.comp (H.symm.continuous.comp (this.prodMk continuous_const))
  · intro i
    have o : IsOpen {z : U₀ × ↥(p ⁻¹' {y}) | z.1.1 ∈ U ∧ z.2 = i} :=
      (oU.preimage (continuous_subtypeVal.comp continuous_fst)).inter
        ((isOpen_discrete {i}).preimage continuous_snd)
    have : range (σ i) = Subtype.val '' (H.symm '' {z | z.1.1 ∈ U ∧ z.2 = i}) := by
      ext e
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, ⟨(inc a, i), ⟨a.2, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨b, j⟩, ⟨hb, hj⟩, rfl⟩, rfl⟩
        have hj : j = i := hj
        subst hj
        exact ⟨⟨b.1, hb⟩, rfl⟩
    rw [this]
    exact oP.isOpenMap_subtypeVal _ (H.symm.isOpenMap _ o)
  · intro e he
    let z := H ⟨e, sub he⟩
    refine ⟨z.2, ⟨p e, he⟩, ?_⟩
    have : (inc ⟨p e, he⟩, z.2) = z := Prod.ext (Subtype.ext (hH ⟨e, sub he⟩).symm) rfl
    change (H.symm (inc ⟨p e, he⟩, z.2)).1 = e
    rw [this, H.symm_apply_apply]
  · intro i j a b h
    exact congrArg Prod.snd (H.symm.injective (Subtype.ext h))

/-! ### Step 1 -/

section Lists
variable (p) {F : Type u} (o : F)

/-- The lists of different points of one fibre of `p`, with the places `F`. -/
abbrev Lists (F : Type u) := {l : F → E // Function.Injective l ∧ ∃ y, ∀ j, p (l j) = y}

/-- The place in `X` over which the list lies, read at the entry `o`. -/
def place (l : Lists p F) : X := p (l.1 o)

variable {p}
omit [TopologicalSpace E] [TopologicalSpace X] in
lemma place_eq (l : Lists p F) (j : F) : p (l.1 j) = place p o l := by
  obtain ⟨y, h⟩ := l.2.2
  exact (h j).trans (h o).symm

lemma place_continuous (cp : Continuous p) : Continuous (place p o) :=
  cp.comp ((continuous_apply o).comp continuous_subtypeVal)

variable {U : Set X} {J : Type*} {σ : J → U → E}

/-- The list of the points over `a` in the sheets `π j`. -/
def listOf (S : Sections p U σ) (π : {π : F → J // Function.Injective π}) (a : U) : Lists p F :=
  ⟨fun j => σ (π.1 j) a, fun _ _ h => π.2 (S.sep _ _ _ _ h), a, fun _ => S.proj _ a⟩

/-- Over an evenly covered set each list belongs to exactly one injective map `π`. -/
lemma lists [Finite F] (S : Sections p U σ) : Sections (place p o) U (listOf S (F := F)) where
  cont π := (continuous_pi fun j => S.cont (π.1 j)).subtype_mk _
  proj π a := S.proj _ a
  op π := by
    have : range (listOf S π) = ⋂ j, (fun l : Lists p F => l.1 j) ⁻¹' range (σ (π.1 j)) := by
      ext l
      rw [mem_iInter]
      constructor
      · rintro ⟨a, rfl⟩ j; exact ⟨a, rfl⟩
      · intro h
        choose a ha using h
        refine ⟨a o, Subtype.ext (funext fun j => ?_)⟩
        have : a o = a j := Subtype.ext (by
          rw [← S.proj (π.1 o) (a o), ← S.proj (π.1 j) (a j), ha, ha, place_eq o l j]; rfl)
        change σ (π.1 j) (a o) = l.1 j
        rw [this, ha]
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      (S.op _).preimage ((continuous_apply j).comp continuous_subtypeVal)
  all l hl := by
    have h (j) : ∃ i, σ i ⟨place p o l, hl⟩ = l.1 j := by
      obtain ⟨i, a, h⟩ := S.all (l.1 j) (place_eq o l j ▸ hl)
      refine ⟨i, ?_⟩
      rw [← h]; congr 1
      exact Subtype.ext (by rw [← S.proj i a, h, place_eq o l j])
    choose π hπ using h
    exact ⟨⟨π, fun j k e => l.2.1 (by rw [← hπ, ← hπ, e])⟩, ⟨_, hl⟩, Subtype.ext (funext hπ)⟩
  sep π π' a b h := Subtype.ext (funext fun j =>
    S.sep _ _ a b (congrFun (congrArg Subtype.val h) j))

/-! ### Step 2 -/

/-- The piece `Ê` of the space of lists that contains the list `l₀`. -/
abbrev Piece (l₀ : Lists p F) := {l : Lists p F // l ∈ pathComponent l₀}

variable (l₀ : Lists p F)

/-- A sheet over a path connected set lies in the piece if one of its points does. -/
lemma sheet_in [PathConnectedSpace U] (S : Sections p U σ) {π} {a : U}
    (h : listOf S π a ∈ pathComponent l₀) (b : U) : listOf S π b ∈ pathComponent l₀ := by
  have c : Continuous (listOf S π) := (continuous_pi fun j => S.cont (π.1 j)).subtype_mk _
  exact Joined.trans h ⟨(PathConnectedSpace.somePath a b).map c⟩

/-- The map `q`. -/
def q (l : Piece l₀) : X := place p o l.1
/-- The map `r`. -/
def r (l : Piece l₀) : E := l.1.1 o

lemma q_covering [Finite F] [LocallyPathConnectedSpace X] (c : IsCoveringMap p) :
    IsCoveringMap (q o l₀) := by
  refine covering.{u} ((place_continuous o c.continuous).comp continuous_subtypeVal) fun y => ?_
  obtain ⟨U, σ, hy, oU, conn, S⟩ := sections c y
  have T := lists o S (F := F)
  refine ⟨U, {π // ∀ a, listOf S π a ∈ pathComponent l₀}, fun π a => ⟨listOf S π.1 a, π.2 a⟩, hy, oU,
    ?_, fun π a => T.proj _ a, ?_, ?_, ?_⟩
  · exact fun π => (T.cont π.1).subtype_mk _
  · intro π
    convert (T.op π.1).preimage (continuous_subtypeVal (p := (· ∈ pathComponent l₀))) using 1
    ext l
    exact ⟨fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩, fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩⟩
  · rintro ⟨l, hl⟩ h
    obtain ⟨π, a, rfl⟩ := T.all l h
    exact ⟨⟨π, sheet_in l₀ S hl⟩, a, rfl⟩
  · intro π π' a b h
    exact Subtype.ext (T.sep _ _ a b (congrArg Subtype.val h))

/-- Over the sheet `V i` of `E` lie the sheets with `π o = i`. -/
lemma r_covering [Finite F] [LocallyPathConnectedSpace X] (c : IsCoveringMap p) :
    IsCoveringMap (r o l₀) := by
  refine covering.{u} ((continuous_apply o).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)) fun e => ?_
  obtain ⟨U, σ, hy, oU, conn, S⟩ := sections c (p e)
  have T := lists o S (F := F)
  obtain ⟨i, a₀, ha₀⟩ := S.all e hy
  let down (x : range (σ i)) : U := ⟨p x, by obtain ⟨_, a, rfl⟩ := x; rw [S.proj]; exact a.2⟩
  have cd : Continuous down := (c.continuous.comp continuous_subtypeVal).subtype_mk _
  have down_mk (a : U) : down ⟨σ i a, a, rfl⟩ = a := Subtype.ext (S.proj i a)
  refine ⟨range (σ i), {π // π.1 o = i ∧ ∀ a, listOf S π a ∈ pathComponent l₀},
    fun π x => ⟨listOf S π.1 (down x), π.2.2 _⟩, ⟨a₀, ha₀⟩, S.op i, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun π => ((T.cont π.1).comp cd).subtype_mk _
  · rintro π ⟨_, a, rfl⟩
    change σ (π.1.1 o) (down ⟨σ i a, a, rfl⟩) = σ i a
    rw [down_mk, π.2.1]
  · intro π
    convert (T.op π.1).preimage (continuous_subtypeVal (p := (· ∈ pathComponent l₀))) using 1
    ext l
    constructor
    · rintro ⟨x, h⟩; exact ⟨down x, congrArg Subtype.val h⟩
    · rintro ⟨a, h⟩
      refine ⟨⟨σ i a, a, rfl⟩, Subtype.ext ?_⟩
      change listOf S π.1 (down _) = _
      rw [down_mk]; exact h
  · rintro ⟨l, hl⟩ ⟨a, ha⟩
    have ha : σ i a = l.1 o := ha
    obtain ⟨π, b, rfl⟩ := T.all l (show p (l.1 o) ∈ U by rw [← ha, S.proj]; exact a.2)
    have hi : i = π.1 o := S.sep _ _ a b ha
    have ab : a = b := Subtype.ext (by rw [← S.proj i a, ha]; exact S.proj _ b)
    refine ⟨⟨π, hi.symm, sheet_in l₀ S hl⟩, ⟨σ i a, a, rfl⟩, Subtype.ext ?_⟩
    change listOf S π (down _) = _
    rw [down_mk, ab]
  · intro π π' a b h
    exact Subtype.ext (T.sep _ _ _ _ (congrArg Subtype.val h))

instance : PathConnectedSpace (Piece l₀) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent

end Lists

/-! ### Step 3 -/

/-- The group `P` of the permutations of the fibre over `x` that come from loops. -/
abbrev P (c : IsCoveringMap p) (x : X) : Subgroup (Equiv.Perm ↥(p ⁻¹' {x})) :=
  (c.monodromyPerm x).range

/-- A covering is normal if its subgroup is normal, for every choice of the base point. -/
def IsNormal (c : IsCoveringMap p) : Prop := ∀ e, (Deck.H c e).Normal

/-- It is enough to look at one base point. -/
lemma normal_all [PathConnectedSpace E] [LocallyPathConnectedSpace X] (c : IsCoveringMap p) {e₀ : E}
    (h : (Deck.H c e₀).Normal) : IsNormal c := by
  intro e
  refine (Deck.transitive c e).1 fun a b => ?_
  let δ := PathConnectedSpace.somePath a.1 e₀
  obtain ⟨β, ⟨hβ, β0⟩, -⟩ := HomotopyLifting.path c
    ((⟨p, c.continuous⟩ : C(E, X)).comp δ.toContinuousMap) b.1
    ((show p b.1 = p e from b.2).trans ((show p a.1 = p e from a.2).symm.trans
      (congrArg p δ.source.symm)))
  have end' : p (β 1) = p e₀ := (congrFun hβ 1).trans (congrArg p δ.target)
  obtain ⟨d, hd⟩ := (Deck.transitive c e₀).2 h ⟨e₀, rfl⟩ ⟨β 1, end'⟩
  have hd : d.val e₀ = β 1 := congrArg Subtype.val hd
  have := UniqueLift.uniqueLift c (d.val.continuous.comp δ.continuous) β.continuous
    (by rw [← Function.comp_assoc, d.2, hβ]; rfl) 1 ((congrArg d.val δ.target).trans hd)
  refine ⟨d, Subtype.ext ?_⟩
  exact (congrArg d.val δ.source.symm).trans ((congrFun this 0).trans β0)

section Main
variable (c : IsCoveringMap p) (e₁ : E)

/-- The list of all points of the fibre over `x = p e₁`. -/
def first : Lists p ↥(p ⁻¹' {p e₁}) :=
  ⟨Subtype.val, Subtype.val_injective, p e₁, fun j => j.2⟩
/-- The entry `e₁` of the lists. -/
def entry : ↥(p ⁻¹' {p e₁}) := ⟨e₁, rfl⟩
abbrev Eh := Piece (first (p := p) e₁)
abbrev qh : Eh (p := p) e₁ → X := q (entry e₁) (first e₁)
abbrev rh : Eh (p := p) e₁ → E := r (entry e₁) (first e₁)
def l₁ : Eh (p := p) e₁ := ⟨first e₁, mem_pathComponent_self _⟩

variable [LocallyPathConnectedSpace X] [Finite ↥(p ⁻¹' {p e₁})]

include c in
lemma cq : IsCoveringMap (qh (p := p) e₁) := q_covering _ _ c

omit [TopologicalSpace X] [LocallyPathConnectedSpace X] [Finite ↑(p ⁻¹' {p e₁})] in
lemma entry_continuous {T : Type*} [TopologicalSpace T] (g : C(T, Eh (p := p) e₁))
    (j : ↥(p ⁻¹' {p e₁})) : Continuous fun t => (g t).1.1 j :=
  (continuous_apply j).comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp g.continuous))

/-- The lift of a loop from the first list consists of the lifts from its entries. -/
lemma entries (g : FundamentalGroup X (p e₁)) (j : ↥(p ⁻¹' {p e₁})) :
    ((cq c e₁).monodromy g.toPath ⟨l₁ e₁, rfl⟩).1.1.1 j = (c.monodromy g.toPath j).1 := by
  obtain ⟨⟨γ⟩⟩ := g
  let Γ := (cq c e₁).liftPath γ.toContinuousMap (l₁ e₁) γ.source
  have hΓ : qh e₁ ∘ Γ = γ := (cq c e₁).liftPath_lifts γ.toContinuousMap (l₁ e₁) γ.source
  have h0 : Γ 0 = l₁ e₁ := (cq c e₁).liftPath_zero ..
  symm
  refine c.monodromy_eq_apply_one (γ := γ) (e := j)
    (Γ := ⟨fun t => (Γ t).1.1 j, entry_continuous e₁ Γ j⟩) (funext fun t => ?_) ?_
  · exact (place_eq (entry e₁) (Γ t).1 j).trans (congrFun hΓ t)
  · change (Γ 0).1.1 j = j.1
    rw [h0]; rfl

/-- The subgroup of `q`. -/
def Hq : Subgroup (Deck.Loops (p e₁)) := Deck.H (cq c e₁) (l₁ e₁)

/-- The subgroup of `q` consists of the loops that fix every point of the fibre. -/
lemma mem_H (g : Deck.Loops (p e₁)) :
    g ∈ Hq c e₁ ↔ c.monodromyPerm (p e₁) g.unop = 1 := by
  refine (Deck.stab (cq c e₁) (l₁ e₁) g).symm.trans ?_
  constructor
  · intro h
    refine Equiv.ext fun j => Subtype.ext ?_
    exact (entries c e₁ g.unop j).symm.trans
      (congrArg (fun z : Deck.Fib (qh (p := p) e₁) (p e₁) => z.1.1.1 j) h)
  · intro h
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun j => ?_)))
    exact (entries c e₁ g.unop j).trans (congrArg (fun π => (π j).1) h)

/-- The homomorphism onto `P` that takes `g` to the permutation `e ↦ e · g⁻¹`. -/
def θ : Deck.Loops (p e₁) →* P c (p e₁) where
  toFun g := ((c.monodromyPerm (p e₁)).rangeRestrict g.unop)⁻¹
  map_one' := by simp
  map_mul' a b := by simp

omit [LocallyPathConnectedSpace X] [Finite ↑(p ⁻¹' {p e₁})] in
lemma θ_surj : Function.Surjective (θ c e₁) := by
  intro π
  obtain ⟨g, hg⟩ := (c.monodromyPerm (p e₁)).rangeRestrict_surjective π⁻¹
  exact ⟨.op g, by change ((c.monodromyPerm (p e₁)).rangeRestrict g)⁻¹ = π; rw [hg, inv_inv]⟩

lemma θ_ker : (θ c e₁).ker = Hq c e₁ := by
  ext g
  rw [mem_H, MonoidHom.mem_ker]
  change ((c.monodromyPerm (p e₁)).rangeRestrict g.unop)⁻¹ = 1 ↔ _
  rw [inv_eq_one, Subtype.ext_iff]
  rfl

lemma H_normal : (Hq c e₁).Normal := θ_ker c e₁ ▸ (θ c e₁).normal_ker

/-- Part (b). -/
lemma deck_iso : Nonempty (deck (qh (p := p) e₁) ≃* P c (p e₁)) := by
  have nor := H_normal c e₁
  let N := Subgroup.normalizer (Hq c e₁ : Set (Deck.Loops (p e₁)))
  obtain ⟨φ⟩ : Nonempty ((N ⧸ (Hq c e₁).subgroupOf N) ≃* deck (qh (p := p) e₁)) :=
    ⟨(Deck.quotient (cq c e₁) (l₁ e₁)).choose⟩
  have top : N = ⊤ :=
    Subgroup.normalizer_eq_top_iff.2 nor
  -- each loop gives a deck transformation
  let ψ : Deck.Loops (p e₁) →* deck (qh (p := p) e₁) := φ.toMonoidHom.comp
    ((QuotientGroup.mk' _).comp ((MonoidHom.id _).codRestrict N fun g => top ▸ Subgroup.mem_top g))
  have sur : Function.Surjective ψ := by
    intro d
    obtain ⟨g, rfl⟩ := φ.surjective d
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨g.1, rfl⟩
  have ker : ψ.ker = (θ c e₁).ker := by
    rw [θ_ker]
    ext g
    rw [MonoidHom.mem_ker]
    change φ (QuotientGroup.mk _) = 1 ↔ _
    rw [map_eq_one_iff φ φ.injective, QuotientGroup.eq_one_iff]
    rfl
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective ψ sur).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective (θ c e₁) (θ_surj c e₁)))⟩

/-- Over `x` lie as many points as `P` has elements. -/
lemma card_over : Nat.card ↥(qh (p := p) e₁ ⁻¹' {p e₁}) = Nat.card (P c (p e₁)) := by
  let R := c.monodromyPerm (p e₁)
  have h := (FibreAction.cosets (cq c e₁) (l₁ e₁)).2
  have e : (FundamentalGroup.map (FibreAction.proj (cq c e₁)) (l₁ e₁)).range = R.ker := by
    ext g
    exact (mem_H c e₁ (.op g))
  exact (h.trans (congrArg Subgroup.index e)).trans (Subgroup.index_ker R)

omit [LocallyPathConnectedSpace X] [Finite ↑(p ⁻¹' {p e₁})] in
/-- `n` divides the order of `P`, because `P` has one orbit on the fibre. -/
lemma dvd_card [PathConnectedSpace E] : Nat.card ↥(p ⁻¹' {p e₁}) ∣ Nat.card (P c (p e₁)) := by
  have orb : MulAction.orbit (P c (p e₁)) (entry (p := p) e₁) = univ := by
    refine eq_univ_of_forall fun j => ?_
    obtain ⟨g, hg⟩ := FibreAction.transitive c (entry (p := p) e₁) j
    exact ⟨(c.monodromyPerm (p e₁)).rangeRestrict g, hg⟩
  have := MulAction.index_stabilizer (P c (p e₁)) (entry (p := p) e₁)
  rw [orb, ncard_univ] at this
  exact ⟨_, (this ▸ Subgroup.index_mul_card _).symm⟩

/-! ### Step 4 -/

include c in
/-- Part (c). Let `α` be a loop at `m`, and `j` a point of the fibre. There is a deck transformation
of `q'` that takes `m` to a point `m'` with `r' m' = j`, and the image of `α` under it goes to a loop at
`j`. So the lift from `j` is closed. -/
lemma smallest [PathConnectedSpace E] [PathConnectedSpace X] {E' : Type*} [TopologicalSpace E']
    (conn : ∀ a b : E', Joined a b) {q' : E' → X} (c' : IsCoveringMap q') (nor : IsNormal c')
    {r' : E' → E} (cr : Continuous r') (hr : p ∘ r' = q') :
    ∃ s : E' → Eh (p := p) e₁, Continuous s ∧ qh e₁ ∘ s = q' := by
  rcases isEmpty_or_nonempty E' with em | ⟨⟨m₀⟩⟩
  · exact ⟨fun a => em.elim a, continuous_of_const fun a => em.elim a, funext fun a => em.elim a⟩
  have : PathConnectedSpace E' := ⟨⟨m₀⟩, conn⟩
  have := Deck.localPath c'
  -- a point `m` over `x`
  obtain ⟨m, hm⟩ : ∃ m, q' m = p e₁ := by
    let β := PathConnectedSpace.somePath (q' m₀) (p e₁)
    obtain ⟨b, ⟨hb, -⟩, -⟩ := HomotopyLifting.path c' β.toContinuousMap m₀ β.source.symm
    exact ⟨b 1, (congrFun hb 1).trans β.target⟩
  have reach (j : ↥(p ⁻¹' {p e₁})) : ∃ d : deck q', r' (d.val m) = j := by
    -- the loop `g` with `f · g = j`, lifted from `m`
    let δ := PathConnectedSpace.somePath (r' m) j.1
    obtain ⟨b, ⟨hb, b0⟩, -⟩ := HomotopyLifting.path c'
      ((⟨p, c.continuous⟩ : C(E, X)).comp δ.toContinuousMap) m
      ((congrFun hr m).symm.trans (congrArg p δ.source.symm))
    have lift := UniqueLift.uniqueLift c (cr.comp b.continuous) δ.continuous
      (by rw [← Function.comp_assoc, hr]; exact hb) 0 ((congrArg r' b0).trans δ.source.symm)
    have b1 : r' (b 1) = j := (congrFun lift 1).trans δ.target
    have same : q' (b 1) = q' m := by
      rw [← hr]
      change p (r' (b 1)) = p (r' m)
      rw [b1, j.2]; exact (hm.symm.trans (congrFun hr m).symm)
    obtain ⟨d, hd⟩ := (Deck.transitive c' m).2 (nor m) ⟨m, rfl⟩ ⟨b 1, same⟩
    exact ⟨d, (congrArg r' (congrArg Subtype.val hd)).trans b1⟩
  obtain ⟨s, -, hs⟩ := (Roots.lift_iff (cq c e₁) (⟨q', c'.continuous⟩ : C(E', X)) (y := m)
    (d := l₁ e₁) hm.symm).2 (by
      intro α g g0 hg
      refine Subtype.ext (Subtype.ext (funext fun j => ?_))
      obtain ⟨d, hd⟩ := reach j
      have closed := UniqueLift.uniqueLift c (g := fun t => (g t).1.1 j)
        (h := fun t => r' (d.val (α t))) (entry_continuous e₁ g j)
        (cr.comp (d.val.continuous.comp α.continuous)) (funext fun t => by
          change p ((g t).1.1 j) = p (r' (d.val (α t)))
          rw [place_eq (entry e₁) (g t).1 j]
          exact (hg t).trans ((congrFun d.2 (α t)).symm.trans (congrFun hr _).symm)) 0 (by
          rw [g0, α.source, hd]; rfl)
      have h1 : (g 1).1.1 j = r' (d.val (α 1)) := congrFun closed 1
      have h0 : (g 0).1.1 j = r' (d.val (α 0)) := congrFun closed 0
      rw [h1, h0, α.source, α.target])
  exact ⟨s, s.continuous, hs⟩

end Main

/-- `top.sheets.closure.proof`. In (c) the space `E'` may be empty. -/
theorem closure [PathConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace E]
    (c : IsCoveringMap p) {n : ℕ} (hn : 1 ≤ n) (count : ∀ y, (p ⁻¹' {y}).ncard = n) (x : X) :
    (∃ (D : Type u) (_ : TopologicalSpace D) (q : D → X) (cq : IsCoveringMap q) (r : D → E),
      -- (a)
      (PathConnectedSpace D ∧ IsNormal cq ∧ (∀ y, (q ⁻¹' {y}).ncard = Nat.card (P c x)) ∧
        IsCoveringMap r ∧ p ∘ r = q) ∧
      -- (b)
      Nonempty (deck q ≃* P c x) ∧
      -- (c)
      ∀ (E' : Type*) [TopologicalSpace E'], (∀ a b : E', Joined a b) →
        ∀ (q' : E' → X) (c' : IsCoveringMap q'), IsNormal c' →
          ∀ r' : E' → E, Continuous r' → p ∘ r' = q' → ∃ s : E' → D, Continuous s ∧ q ∘ s = q') ∧
    n ∣ Nat.card (P c x) ∧ Nat.card (P c x) ∣ n.factorial := by
  obtain ⟨e₁, rfl⟩ : ∃ e, p e = x := 
    (nonempty_of_ncard_ne_zero (s := p ⁻¹' {x}) (by rw [count]; omega)).imp fun _ h => h
  have fin : Finite ↥(p ⁻¹' {p e₁}) :=
    (finite_of_ncard_ne_zero (by rw [count]; omega)).to_subtype
  have card : Nat.card ↥(p ⁻¹' {p e₁}) = n := count _
  refine ⟨⟨Eh (p := p) e₁, inferInstance, qh e₁, Closure.cq c e₁, rh e₁,
    ⟨inferInstance, ?_, fun y => ?_, r_covering _ _ c, rfl⟩, deck_iso c e₁, ?_⟩, ?_, ?_⟩
  · exact normal_all _ (H_normal c e₁)
  · obtain ⟨φ⟩ := Sheets.sheets (Closure.cq c e₁) y (p e₁)
    exact (Nat.card_congr φ).trans (card_over c e₁)
  · intro E' _ conn q' c' nor r' cr hr
    exact smallest c e₁ conn c' nor cr hr
  · exact card ▸ dvd_card c e₁
  · have := Subgroup.card_subgroup_dvd_card (P c (p e₁))
    rwa [Nat.card_perm, card] at this

end Arche.Lessons.Next.N4Sheets.Closure
