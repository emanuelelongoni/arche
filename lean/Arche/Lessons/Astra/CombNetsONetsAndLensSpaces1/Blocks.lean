import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Shared

/-! Apply Jordan on a subset of the puzzle board, keeping all other places fixed. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Blocks

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


/-- A permutation available on the sub-board, fixing everything else. -/
def Acts (L : Subgroup (Perm V)) (S : Set V) (f : Perm V) : Prop :=
  f ∈ L ∧ ∀ x, f x ≠ x → x ∈ S

/-- If one point of a part lands back in it, so do all the others. -/
def Part (L : Subgroup (Perm V)) (S K : Set V) : Prop :=
  ∀ f, Acts L S f → ∀ x ∈ K, f x ∈ K → MapsTo f K K

def HasThree (L : Subgroup (Perm V)) (S : Set V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ cyc x y z ∈ L

variable {L : Subgroup (Perm V)} {S K : Set V} {f : Perm V} {l : List V}

lemma acts_cyc {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h : cyc x y z ∈ L) : Acts L S (cyc x y z) := by
  refine ⟨h,fun a ha => ?_⟩
  by_contra hn
  exact ha (cyc_other (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (by rintro rfl; contradiction))

lemma acts_round (hf : l.formPerm ∈ L) (hs : ∀ a ∈ l, a ∈ S) : Acts L S l.formPerm :=
  ⟨hf,fun a ha => hs a (List.mem_of_formPerm_apply_ne ha)⟩

lemma cover (hd : l.Nodup) (hk : MapsTo l.formPerm K K) (hu : u ∈ K) (ha : u ∈ l) :
    ∀ x ∈ l, x ∈ K := by
  intro x hx
  have hc : l.formPerm.IsCycleOn (l.toFinset : Set V) := by
    simpa using hd.isCycleOn_formPerm
  obtain ⟨n, -, e⟩ := hc.exists_pow_eq (by simpa using ha : u ∈ l.toFinset)
    (by simpa using hx : x ∈ l.toFinset)
  rw [← e, Perm.coe_pow]
  exact hk.iterate n hu

lemma part_cover (hK : Part L S K) (hf : Acts L S l.formPerm) (hd : l.Nodup)
    (hu : u ∈ K) (hfu : l.formPerm u ∈ K) (hv : v ∈ K) (ha : v ∈ l) :
    ∀ x ∈ l, x ∈ K :=
  cover hd (hK _ hf u hu hfu) hv ha

lemma extend_cyc {p : V → Prop} [DecidablePred p] (x y z : Subtype p) :
    ofSubtype (cyc x y z) = cyc x.val y.val z.val := by
  rw [cyc, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq]; rfl

variable [Finite V]

lemma lifts [DecidablePred (· ∈ S)] (hf : Acts L S f) :
    ∃ g : L.comap (ofSubtype (p := (· ∈ S))), ofSubtype g.val = f := by
  let := Fintype.ofFinite V
  have h : f ∈ (ofSubtype (p := (· ∈ S))).range :=
    mem_range_ofSubtype_iff.mpr (fun x hx => hf.2 x (mem_supportFinset_iff.mp hx))
  obtain ⟨g,e⟩ := h
  exact ⟨⟨g,show ofSubtype g ∈ L from e.symm ▸ hf.1⟩,e⟩

lemma jordan_on {a : V} (ha : a ∈ S) (move : ∃ f, Acts L S f ∧ f a ≠ a)
    (big : ∀ K, Part L S K → a ∈ K → ∀ b ∈ S, b ∈ K → b ≠ a → S ⊆ K)
    (three : HasThree L S) : Threes L S := by
  classical
  let M := L.comap (ofSubtype (p := (· ∈ S)))
  let A : S := ⟨a,ha⟩
  have act {f : Perm V} {g : M} (e : ofSubtype g.val = f) (x : S) :
      f x = (g • x : S).val := by
    rw [← e, ofSubtype_apply_of_mem _ x.property]; rfl
  have moved : A ∉ fixedPoints M S := by
    intro h
    obtain ⟨f,hf,ne⟩ := move
    obtain ⟨g,e⟩ := lifts hf
    exact ne ((act e A).trans (congrArg Subtype.val (mem_fixedPoints.mp h g)))
  have : IsPreprimitive M S := by
    apply IsPreprimitive.of_isTrivialBlock_of_notMem_fixedPoints moved
    intro B hA hB
    by_cases h : B.Subsingleton
    · exact Or.inl h
    right
    obtain ⟨b,hb,hbA⟩ := (Set.not_subsingleton_iff.mp h).exists_ne A
    let K := Subtype.val '' B
    have part : Part L S K := by
      rintro f hf _ ⟨x,hx,rfl⟩ ⟨y,hy,ey⟩ _ ⟨z,hz,rfl⟩
      obtain ⟨g,e⟩ := lifts hf
      have ex : g • x ∈ B := (show y = g • x from Subtype.ext (ey.trans (act e x))) ▸ hy
      exact ⟨g • z, (hB.smul_eq_of_mem hx ex) ▸ smul_mem_smul_set hz,(act e z).symm⟩
    have all := big K part ⟨A,hA,rfl⟩ b b.property ⟨b,hb,rfl⟩ (fun h => hbA (Subtype.ext h))
    exact eq_univ_of_forall (fun x => by
      obtain ⟨y,hy,e⟩ := all x.property
      exact (show y = x from Subtype.ext e) ▸ hy)
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hg⟩ := three
  let X : S := ⟨x,hx⟩
  let Y : S := ⟨y,hy⟩
  let Z : S := ⟨z,hz⟩
  have h : cyc X Y Z ∈ M := by
    change ofSubtype (cyc X Y Z) ∈ L
    rw [extend_cyc]; exact hg
  have all := all_cyc (fun e : X = Y => hxy (congrArg Subtype.val e))
    (fun e : X = Z => hxz (congrArg Subtype.val e))
    (fun e : Y = Z => hyz (congrArg Subtype.val e)) h
  intro i hi j hj k hk ij ik jk
  have t := all (⟨i,hi⟩ : S) ⟨j,hj⟩ ⟨k,hk⟩ (fun e => ij (congrArg Subtype.val e))
    (fun e => ik (congrArg Subtype.val e)) (fun e => jk (congrArg Subtype.val e))
  change ofSubtype (cyc (⟨i,hi⟩ : S) ⟨j,hj⟩ ⟨k,hk⟩) ∈ L at t
  rw [extend_cyc] at t
  exact t

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Blocks
