import Mathlib

namespace Arche.Lessons.TruthInStructures.OrderedGroups

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
universe u

private theorem assemble {L : FirstOrder.Language.{u,0}} {I : Type u}
    (p : I → L.Sentence)
    (h : ∀ s : Finset I, IsSatisfiable (p '' (s : Set I) : L.Theory)) :
    IsSatisfiable (Set.range p : L.Theory) := by
  classical
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro t ht
  choose f hf using fun a : t => (show ∃ i, p i = a.val from ht a.property)
  apply (h (t.attach.image f)).mono
  intro a ha
  exact ⟨f ⟨a,ha⟩, Finset.mem_image.mpr ⟨⟨a,ha⟩, Finset.mem_attach _ _,rfl⟩, hf ⟨a,ha⟩⟩

variable {G : Type u} [AddGroup G]

def Laws (r : G → G → Prop) (x y z : G) :=
  (r x y ∨ x = y ∨ r y x) ∧ ¬ r x x ∧
  (r x y ∧ r y z → r x z) ∧
  (r x y → r (z+x) (z+y) ∧ r (x+z) (y+z))

def Orderable (G : Type u) [AddGroup G] := ∃ r : G → G → Prop, ∀ x y z, Laws r x y z

-- Only nullary function symbols and the binary relation are used.
abbrev L (G : Type u) : FirstOrder.Language.{u,0} := ⟨fun _ => G,fun _ => Unit⟩
def c (x : G) : (L G).Term Empty := .func (l := 0) x Fin.elim0
def lt (x y : G) : (L G).Sentence :=
  FirstOrder.Language.Relations.formula (L := L G) (n := 2) () ![c x,c y]

open scoped Classical in
noncomputable def ax (p : G × G × G) : (L G).Sentence :=
  let (x,y,z) := p
  (lt x y ⊔ ((c x).equal (c y) ⊔ lt y x)) ⊓
  ((lt x x).not ⊓
  (Formula.imp (lt x y ⊓ lt y z) (lt x z) ⊓
  (Formula.imp (lt x y) (lt (z+x) (z+y) ⊓ lt (x+z) (y+z)) ⊓
   (if x = y then (c x).equal (c y) else ((c x).equal (c y)).not))))

def name (G : Type u) [AddGroup G] (M : Type u) [(L G).Structure M] (x : G) :=
  (c x).realize (default : Empty → M)

private theorem unpack (M : Type u) [(L G).Structure M] (x y z : G) :
    M ⊨ ax (x,y,z) ↔
    (M ⊨ lt x y ∨ name G M x = name G M y ∨ M ⊨ lt y x) ∧ ¬ M ⊨ lt x x ∧
    (M ⊨ lt x y ∧ M ⊨ lt y z → M ⊨ lt x z) ∧
    (M ⊨ lt x y → M ⊨ lt (z+x) (z+y) ∧ M ⊨ lt (x+z) (y+z)) ∧
    (name G M x = name G M y ↔ x = y) := by
  classical
  by_cases he : x = y
  · subst y
    simp [ax,Sentence.Realize,name]
  · simp [ax,he,Sentence.Realize,name]

private theorem finiteModel (h : ∀ H : AddSubgroup G, H.FG → Orderable H)
    (s : Finset (G × G × G)) : IsSatisfiable (ax '' (s : Set (G × G × G))) := by
  classical
  let t := s.biUnion fun p => {p.1,p.2.1,p.2.2}
  let H : AddSubgroup G := AddSubgroup.closure (t : Set G)
  obtain ⟨r,hr⟩ := h H ((AddSubgroup.fg_iff H).mpr ⟨t,rfl,t.finite_toSet⟩)
  let f : G → H := fun x => if hx : x ∈ H then ⟨x,hx⟩ else 0
  have fix (x : G) (hx : x ∈ H) : f x = ⟨x,hx⟩ := by simp [f,hx]
  let : (L G).Structure H :=
    { funMap := fun x _ => f x
      RelMap := fun {n} _ v => if hn : 2 ≤ n then r (v ⟨0,by omega⟩) (v ⟨1,hn⟩) else False }
  have model : H ⊨ (ax '' (s : Set (G × G × G)) : (L G).Theory) := by
    constructor
    rintro _ ⟨⟨x,y,z⟩,hp,rfl⟩
    have mem (a) (ha : a ∈ ({x,y,z} : Finset G)) : a ∈ H :=
      AddSubgroup.subset_closure (Finset.mem_biUnion.mpr ⟨_,hp,ha⟩)
    have hx := mem x (by simp)
    have hy := mem y (by simp)
    have hz := mem z (by simp)
    rw [unpack]
    change (r (f x) (f y) ∨ f x = f y ∨ r (f y) (f x)) ∧ ¬ r (f x) (f x) ∧
      (r (f x) (f y) ∧ r (f y) (f z) → r (f x) (f z)) ∧
      (r (f x) (f y) → r (f (z+x)) (f (z+y)) ∧ r (f (x+z)) (f (y+z))) ∧
      (f x = f y ↔ x = y)
    rw [fix x hx,fix y hy,fix z hz,fix _ (H.add_mem hz hx),fix _ (H.add_mem hz hy),
      fix _ (H.add_mem hx hz),fix _ (H.add_mem hy hz)]
    obtain ⟨a,b,d,e⟩ := hr ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨a,b,d,e,Subtype.ext_iff⟩
  exact ⟨ModelType.of _ H⟩

/-- logic.models.ordered-groups.proof (a), in additive notation. -/
theorem localOrder (h : ∀ H : AddSubgroup G, H.FG → Orderable H) : Orderable G := by
  let M := (assemble ax (finiteModel h)).some
  refine ⟨fun x y => M ⊨ lt x y,fun x y z => ?_⟩
  obtain ⟨a,b,d,e,inj⟩ := (unpack M x y z).mp
    (realize_sentence_of_mem (Set.range ax) ⟨(x,y,z),rfl⟩)
  exact ⟨a.imp_right (Or.imp_left inj.mp),b,d,e⟩

private theorem necessary (ho : Orderable G) (x : G) (n : ℕ) (hn : 0 < n)
    (hx : n • x = 0) : x = 0 := by
  obtain ⟨r,hr⟩ := ho
  have tr {a b c} (hab : r a b) (hbc : r b c) := (hr a b c).2.2.1 ⟨hab,hbc⟩
  rcases (hr x 0 0).1 with neg | eq | pos
  · have below (m : ℕ) : r ((m+1) • x) 0 := by
      induction m with
      | zero => simpa
      | succ m ih =>
        apply tr _ ih
        simpa only [succ_nsmul,add_zero] using ((hr x 0 ((m+1) • x)).2.2.2 neg).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact False.elim ((hr 0 0 0).2.1 (hx ▸ below m))
  · exact eq
  · have above (m : ℕ) : r 0 ((m+1) • x) := by
      induction m with
      | zero => simpa
      | succ m ih =>
        apply tr ih
        simpa only [succ_nsmul,add_zero] using ((hr 0 x ((m+1) • x)).2.2.2 pos).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact False.elim ((hr 0 0 0).2.1 (hx ▸ above m))

/-- logic.models.ordered-groups.proof (b), lexicographic order on each finite free group. -/
theorem criterion {A : Type u} [AddCommGroup A] :
    Orderable A ↔ ∀ x : A, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0 := by
  refine ⟨necessary,fun h => localOrder ?_⟩
  intro H fg
  have : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr fg
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.IsTorsionFree ℤ H := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro z x hz
    by_cases zero : z = 0
    · exact .inl zero
    right
    apply Subtype.ext
    apply h x z.natAbs (Int.natAbs_pos.mpr zero)
    have abs : z.natAbs • x = 0 := by
      cases z with
      | ofNat n => simpa using hz
      | negSucc n => simpa [Int.negSucc_eq] using hz
    exact congrArg Subtype.val abs
  let e := (Module.finBasis ℤ H).equivFun
  let f := fun x : H => toLex (e x)
  have add (x y) : f (x+y) = f x + f y := by unfold f; rw [map_add]; rfl
  refine ⟨fun x y => f x < f y,fun x y z => ?_⟩
  refine ⟨(lt_trichotomy (f x) (f y)).imp_right (Or.imp_left
    (fun eq => e.injective (toLex.injective eq))),lt_irrefl _,fun a => a.1.trans a.2,?_⟩
  intro a
  simp only [add]
  exact ⟨add_lt_add_right a _,add_lt_add_left a _⟩

end Arche.Lessons.TruthInStructures.OrderedGroups
