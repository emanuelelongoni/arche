import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Rows

/-! Witnesses for correct initial segments of the hierarchy. At a stage
b we require both inclusions in the union of Def(L_i), i < b. Thus one
rule handles zero, successors and limits, without assuming the graph is
functional. Transfinite induction proves that it is. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.History
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open Levels

def Step (X G a B : ZFSet.{u}) :=
  (∀ z ∈ B, ∃ b ∈ a, ∃ C ∈ X, pair b C ∈ G ∧ ∃ D ∈ X, Table X C D ∧ z ∈ D) ∧
  (∀ b ∈ a, ∃ C ∈ X, pair b C ∈ G ∧ ∃ D ∈ X, Table X C D ∧ ∀ z ∈ D, z ∈ B)

def Good (X a G : ZFSet.{u}) :=
  ∀ b ∈ a, ∀ B ∈ X, pair b B ∈ G → Step X G b B

def Witness (x X : ZFSet.{u}) :=
  ∃ a ∈ X, a.IsOrdinal ∧ ∃ G ∈ X, Good X a G ∧
    ∃ b ∈ a, ∃ B ∈ X, pair b B ∈ G ∧ x ∈ B

lemma identify {X G : ZFSet.{u}} {a : Ordinal.{u}} (h : Good X a.toZFSet G)
    (b : Ordinal.{u}) (hb : b < a) (B : ZFSet.{u}) (hB : B ∈ X)
    (r : pair b.toZFSet B ∈ G) : B = L b := by
  obtain ⟨f,g⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) B hB r
  ext z
  rw [mem_L]
  constructor
  · intro hz
    obtain ⟨c,hc,C,hC,p,D,_,d,k⟩ := f z hz
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
    rw [Complete.correct d, identify h i (hi.trans hb) C hC p] at k
    exact ⟨i,hi,k⟩
  · rintro ⟨i,hi,k⟩
    obtain ⟨C,hC,p,D,_,d,l⟩ := g _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    rw [Complete.correct d, identify h i (hi.trans hb) C hC p] at l
    exact l z k
termination_by b

lemma stage {x X M : ZFSet.{u}} (h : Witness x X) (ht : M.IsTransitive) (hx : X ∈ M) :
    ∃ b, x ∈ L b ∧ L b ∈ M := by
  obtain ⟨a,_,oa,G,_,hg,b,hb,B,hB,p,h⟩ := h
  obtain ⟨a,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp oa
  obtain ⟨b,hba,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  obtain rfl := identify hg b hba B hB p
  exact ⟨b,h,ht.mem_trans hB hx⟩

/-- An entire set-sized part of the hierarchy and witnesses for all its
steps can be collected into one parameter X. -/
theorem exists_witness {x : ZFSet.{u}} {a : Ordinal.{u}} (hx : x ∈ L a) :
    ∃ X, Witness x X := by
  let I := Set.Iio (a+1)
  let G := ZFSet.range (fun b : I => pair b.val.toZFSet (L b.val))
  choose T hT using fun i : I => Rows.exists_table (L i.val)
  let X : ZFSet.{u} := insert (a+1).toZFSet (insert G
    (⋃ i : I, insert (L i.val) (insert (Def (L i.val)) (T i)) : ZFSet.{u}))
  have sub (i : I) : insert (L i.val) (insert (Def (L i.val)) (T i)) ⊆ X :=
    fun _ m => mem_insert_of_mem _ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,m⟩))
  have pair_mem (i : I) : pair i.val.toZFSet (L i.val) ∈ G := mem_range.mpr ⟨i,rfl⟩
  have Cmem (i : I) : L i.val ∈ X := sub i (mem_insert _ _)
  have Dmem (i : I) : Def (L i.val) ∈ X := sub i (mem_insert_of_mem _ (mem_insert _ _))
  have tab (i : I) : Table X (L i.val) (Def (L i.val)) :=
    Rows.enlarge (hT i) (fun _ m => sub i (mem_insert_of_mem _ (mem_insert_of_mem _ m)))
  let k : I := ⟨a,lt_add_one a⟩
  refine ⟨X,_,mem_insert _ _,isOrdinal_toZFSet _,G,mem_insert_of_mem _ (mem_insert _ _),
    ?_,a.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr k.property,L a,Cmem k,pair_mem k,hx⟩
  intro b _ B _ p
  obtain ⟨i,e⟩ := mem_range.mp p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  constructor
  · intro z hz
    obtain ⟨c,hc,h⟩ := mem_L.mp hz
    let j : I := ⟨c,hc.trans i.property⟩
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hc,_,Cmem j,pair_mem j,_,Dmem j,tab j,h⟩
  · intro c hc
    obtain ⟨c,hcb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
    let j : I := ⟨c,hcb.trans i.property⟩
    exact ⟨_,Cmem j,pair_mem j,_,Dmem j,tab j,fun _ h => mem_L.mpr ⟨c,hcb,h⟩⟩

theorem recognize {M : ZFSet.{u}} (ht : M.IsTransitive) (hn : M.Nonempty)
    (h : ∀ x ∈ M, ∃ X ∈ M, Witness x X) :
    Order.IsSuccLimit M.rank ∧ M = L M.rank := by
  have cover (x) (hx : x ∈ M) : ∃ b, x ∈ L b ∧ L b ∈ M := by
    obtain ⟨X,hX,e⟩ := h _ hx
    exact stage e ht hX
  have rank_le (b : Ordinal.{u}) : b ≤ (L b).rank := by
    simpa using rank_mono (ordinals b)
  constructor
  · obtain ⟨x,hx⟩ := hn
    rw [Order.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨not_isMin_of_lt (rank_lt_of_mem hx),fun a ha => ?_⟩
    obtain ⟨y,hy,k⟩ := lt_rank_iff.mp ha
    obtain ⟨b,l,m⟩ := cover y hy
    exact (Order.succ_le_of_lt (k.trans_lt (rank_lt_of_mem l))).trans_lt (rank_lt_of_mem m)
  · ext x
    constructor
    · intro hx
      obtain ⟨b,l,m⟩ := cover x hx
      exact mono ((rank_le b).trans (rank_lt_of_mem m).le) l
    · intro hx
      obtain ⟨a,ha,d⟩ := mem_L.mp hx
      obtain ⟨y,hy,k⟩ := lt_rank_iff.mp ha
      obtain ⟨b,l,m⟩ := cover y hy
      have hb := k.trans_lt (mem_vonNeumann.mp (subset_V b l))
      exact ht.mem_trans (mem_L.mpr ⟨a,hb,d⟩) m

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.History

