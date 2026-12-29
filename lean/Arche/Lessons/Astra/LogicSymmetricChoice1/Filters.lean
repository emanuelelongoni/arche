import Arche.Lessons.Astra.LogicSymmetricChoice1.Hereditary

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Filters
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}


def pull (B : System M J H) (g : H) (G : ZFSet.{u}) : ZFSet.{u} :=
  B.P.1.sep fun z => ∃ x : M, x.1 = z ∧ (B.cp g x).1 ∈ G

lemma mem_pull : p.1 ∈ pull B g G ↔ p.1 ∈ B.P.1 ∧ (B.cp g p).1 ∈ G := by
  rw [pull,mem_sep]
  exact and_congr_right fun _ => ⟨by rintro ⟨x,e,t⟩; rwa [← (Subtype.ext e : x = p)],
    fun m => ⟨_,rfl,m⟩⟩

lemma pulled (hg : Gen B G) (g : H) : Gen B (pull B g G) := by
  have back (x : M) (m : x.1 ∈ G) : (B.cp g⁻¹ x).1 ∈ pull B g G := by
    have v := hg.subset m
    exact mem_pull.mpr ⟨B.cp_in _ _ v,by rw [cp_unc _ v]; exact m⟩
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_,?_,?_⟩
  · obtain ⟨x,m⟩ := hg.nonempty
    exact ⟨_,back _ m⟩
  · intro p q m l
    exact mem_pull.mpr ⟨l.2.1,hg.up _ _ (mem_pull.mp m).2 (B.cp_le _ _ _ l)⟩
  · intro p q m n
    obtain ⟨a,u⟩ := mem_pull.mp m
    obtain ⟨b,v⟩ := mem_pull.mp n
    obtain ⟨r,t,l,d⟩ := hg.directed _ _ u v
    exact ⟨_,back _ t,by simpa only [cp_canc g a] using B.cp_le g⁻¹ _ _ l,
      by simpa only [cp_canc g b] using B.cp_le g⁻¹ _ _ d⟩
  · intro D m den
    let R (y : M) := ∃ x : M, x.1 ∈ D.1 ∧ Cond B (B.tag g) x y
    obtain ⟨A,u⟩ := separate (p := R) (by unfold R; dfb [dfCond B ?_ ?_ ?_,DfbF.const (Set.mem_univ _)]) B.P
    have s : A.1 ⊆ B.P.1 := fun _ h => ((u (el h)).mp h).1
    have d (p : M) (v : p.1 ∈ B.P.1) : ∃ q : M, q.1 ∈ A.1 ∧ Le B.P B.L q p := by
      obtain ⟨q,k,t⟩ := den _ (B.cp_in g⁻¹ p v)
      refine ⟨B.cp g q,(u _).mpr ⟨B.cp_in _ _ t.1,q,k,cond_iff.mpr ⟨t.1,rfl⟩⟩,?_⟩
      simpa only [cp_unc g v] using B.cp_le g _ _ t
    obtain ⟨p,v,z⟩ := hg.meets A s d
    obtain ⟨_,q,o,r⟩ := (u _).mp z
    obtain ⟨k,rfl⟩ := cond_iff.mp r
    exact ⟨_,mem_pull.mpr ⟨k,v⟩,o⟩

lemma mem_value {x : ZFSet.{u}} : x ∈ val G a.1 ↔
    ∃ b p : M, p.1 ∈ G ∧ (pr b p).1 ∈ a.1 ∧ val G b.1 = x := by
  rw [mem_val]
  constructor
  · rintro ⟨b,p,v,t,rfl⟩
    exact ⟨⟨b,(comp_mem t).1⟩,⟨p,(comp_mem t).2⟩,v,t,rfl⟩
  · rintro ⟨b,p,v,t,rfl⟩; exact ⟨_,_,v,t,rfl⟩

lemma val_pull (g : H) (h : nm B a) :
    val (pull B g G) a.1 = val G (ren B g a).1 := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ZFSet.ext
    intro x
    rw [mem_value,mem_value]
    constructor
    · rintro ⟨b,p,v,t,rfl⟩
      exact ⟨_,_,(mem_pull.mp v).2,ren_pair h g t,
        (ih b (rank_fst_lt t) (nm_pair h t).1).symm⟩
    · rintro ⟨b,p,v,t,rfl⟩
      obtain ⟨c,q,u,e⟩ := (ren_mem h g _).mp t
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨c,q,mem_pull.mpr ⟨(nm_pair h u).2,v⟩,u,
        ih c (rank_fst_lt u) (nm_pair h u).1⟩

lemma sameN (B : System M J H) (g : H) (G : ZFSet.{u}) : N B (pull B g G) = N B G := by
  apply ZFSet.ext; intro x
  rw [inN,inN]
  constructor
  · rintro ⟨a,u,rfl⟩; exact ⟨_,u.rename g,(val_pull g u.name).symm⟩
  · rintro ⟨a,u,rfl⟩
    exact ⟨_,u.rename g⁻¹,by rw [val_pull g (u.rename g⁻¹).name,uncancel g u.name]⟩

lemma unpull (hg : Gen B G) (g : H) : pull B g⁻¹ (pull B g G) = G := by
  apply ZFSet.ext; intro x
  constructor
  · intro h
    let p : M := el (show x ∈ B.P.1 from (mem_sep.mp h).1)
    obtain ⟨m,v⟩ := mem_pull.mp (show p.1 ∈ pull B g⁻¹ (pull B g G) from h)
    change p.1 ∈ G
    simpa only [cp_unc g m] using (mem_pull.mp v).2
  · intro h
    let p : M := el (hg.subset h)
    have m : p.1 ∈ B.P.1 := hg.subset h
    exact (mem_pull (p := p)).mpr ⟨m,mem_pull.mpr ⟨B.cp_in _ _ m,by rw [cp_unc g m]; exact h⟩⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Filters
