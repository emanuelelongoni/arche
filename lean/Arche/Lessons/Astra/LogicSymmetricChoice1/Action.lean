import Arche.Lessons.Astra.LogicSymmetricChoice1.Graphs

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Action
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}


lemma ren_mem (h : nm B a) (g : H) (w : M) :
    w.1 ∈ (ren B g a).1 ↔ ∃ x p : M, (pr x p).1 ∈ a.1 ∧ w = pr (ren B g x) (B.cp g p) := by
  constructor
  · intro l
    obtain ⟨x,p,y,m,t,v⟩ := Graphs.out (spec g h) l
    exact ⟨x,p,m,by rw [(lookup (nm_pair h m).1).mp t]; exact v⟩
  · rintro ⟨x,p,m,rfl⟩
    obtain ⟨y,e,t⟩ := into (spec g h) m
    rwa [(lookup (nm_pair h m).1).mp e]

lemma name_of (h : nm B a) {w : M} (e : w.1 ∈ a.1) :
    ∃ x p : M, w = pr x p ∧ (pr x p).1 ∈ a.1 := by
  obtain ⟨_,v,_⟩ := h
  obtain ⟨x,p,m,t⟩ := v w.1 e
  have u := t ▸ e
  obtain ⟨l,r⟩ := comp_mem (show pair x p ∈ a.1 from u)
  exact ⟨⟨x,l⟩,⟨p,r⟩,Subtype.ext t,u⟩

lemma ren_name (h : nm B a) (g : H) : nm B (ren B g a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    constructor
    · intro w e
      obtain ⟨x,p,m,t⟩ := (ren_mem h g (el e)).mp e
      exact ⟨_,_,B.cp_in g _ (nm_pair h m).2,congrArg (fun z : M => z.1) t⟩
    · intro b p m
      obtain ⟨u,v⟩ := comp_mem m
      obtain ⟨x,q,t,k⟩ := (ren_mem h g (pr ⟨b,u⟩ ⟨p,v⟩)).mp m
      have l := congrArg (fun z : M => z.1) (pr_inj.mp k).1
      change b = _ at l
      rw [l]
      exact ih x (mem_of_pr t).1 (nm_pair h t).1

lemma ren_one (h : nm B a) : ren B 1 a = a := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem h]
    constructor
    · rintro ⟨x,p,m,rfl⟩
      rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_one _ (nm_pair h m).2]
      exact m
    · intro l
      obtain ⟨x,p,rfl,m⟩ := name_of h l
      exact ⟨x,p,m,by rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_one _ (nm_pair h m).2]⟩

lemma ren_mul (g k : H) (h : nm B a) : ren B (g*k) a = ren B g (ren B k a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem h,ren_mem (ren_name h k)]
    constructor
    · rintro ⟨x,p,m,rfl⟩
      refine ⟨_,_,(ren_mem h k _).mpr ⟨x,p,m,rfl⟩,?_⟩
      rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_mul _ _ _ (nm_pair h m).2]
    · rintro ⟨y,q,v,rfl⟩
      obtain ⟨x,p,m,e⟩ := (ren_mem h k _).mp v
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨x,p,m,by rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_mul _ _ _ (nm_pair h m).2]⟩

lemma cancel (g : H) (h : nm B a) : ren B g⁻¹ (ren B g a) = a := by
  rw [← ren_mul _ _ h,inv_mul_cancel,ren_one h]

lemma uncancel (g : H) (h : nm B a) : ren B g (ren B g⁻¹ a) = a := by
  rw [← ren_mul _ _ h,mul_inv_cancel,ren_one h]

lemma ren_pair (ha : nm B a) (g : H) (m : (pr b p).1 ∈ a.1) :
    (pr (ren B g b) (B.cp g p)).1 ∈ (ren B g a).1 :=
  (ren_mem ha g _).mpr ⟨b,p,m,rfl⟩

lemma ren_dom (ha : nm B a) (g : H) (w : Dom a b) : Dom (ren B g a) (ren B g b) :=
  by obtain ⟨p,m⟩ := w; exact ⟨_,ren_pair ha g m⟩

lemma ren_upn (g : H) (ha : nm B a) (hb : nm B b) :
    ren B g (upn B.P a b) = upn B.P (ren B g a) (ren B g b) := by
  apply ext_iff'.mpr
  intro w
  rw [ren_mem (B := B) (isName_upn ha hb),mem_upn]
  constructor
  · rintro ⟨x,p,m,rfl⟩
    obtain ⟨y,q,e,u,k⟩ := mem_upn.mp m
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    exact ⟨_,_,rfl,u.imp (congrArg (ren B g)) (congrArg (ren B g)),B.cp_in g _ k⟩
  · rintro ⟨x,p,rfl,u,k⟩
    rcases u with rfl|rfl
    · exact ⟨a,_,mem_upn.mpr ⟨_,_,rfl,Or.inl rfl,B.cp_in g⁻¹ _ k⟩,by rw [cp_unc _ k]⟩
    · exact ⟨b,_,mem_upn.mpr ⟨_,_,rfl,Or.inr rfl,B.cp_in g⁻¹ _ k⟩,by rw [cp_unc _ k]⟩

lemma ren_opn (g : H) (ha : nm B a) (hb : nm B b) :
    ren B g (opn B.P a b) = opn B.P (ren B g a) (ren B g b) := by
  rw [opn,opn,ren_upn g (B := B) (isName_upn ha ha) (isName_upn ha hb),
    ren_upn g ha ha,ren_upn g ha hb]

lemma check_name (B : System M J H) (a : M) : nm B (chk B.P a) := isName_check _ _

lemma chk_mem (B : System M J H) (a w : M) :
    w.1 ∈ (chk B.P a).1 ↔ ∃ x p : M, x.1 ∈ a.1 ∧ p.1 ∈ B.P.1 ∧ w = pr (chk B.P x) p := by
  change w.1 ∈ check B.P.1 a.1 ↔ _
  rw [mem_check]
  constructor
  · rintro ⟨x,m,p,k,e⟩; exact ⟨el m,el k,m,k,Subtype.ext e⟩
  · rintro ⟨x,p,m,k,rfl⟩
    exact ⟨_,m,_,k,rfl⟩

lemma ren_chk (B : System M J H) (g : H) (a : M) : ren B g (chk B.P a) = chk B.P a := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem (check_name B a),chk_mem]
    constructor
    · rintro ⟨b,p,v,rfl⟩
      obtain ⟨x,q,m,k,e⟩ := (chk_mem B a _).mp v
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨x,_,m,B.cp_in g _ k,by rw [ih x (rank_lt_of_mem m)]⟩
    · rintro ⟨x,p,m,k,rfl⟩
      refine ⟨_,_,(chk_mem B a _).mpr ⟨x,_,m,B.cp_in g⁻¹ _ k,rfl⟩,?_⟩
      rw [ih x (rank_lt_of_mem m),cp_unc _ k]

end Arche.Lessons.Astra.LogicSymmetricChoice1.Action
