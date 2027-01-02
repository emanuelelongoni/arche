import Arche.Lessons.Astra.FreeTietze1.ElimWords
import Arche.Lessons.Astra.FreeTietze1.Moves

namespace Arche.Lessons.Astra.FreeTietze1.Elim

open Shared Set ElimWords Moves
variable {A : Type*} {X Y : Set A} {R S T : Set (W A)} {x y : A} {w : W A}

def Via (X : Set A) (R S : Set (W A)) (n : ℕ) :=
  ∃ e, Chain X R X S n e ∧ ∀ x ∈ X, e (gen X R x) = gen X S x

lemma Via.trans {n m : ℕ} (a : Via X R S n) (b : Via X S T m) : Via X R T (n+m) := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  exact ⟨_,hf.trans hg,fun x hx => (congrArg g (ef x hx)).trans (eg x hx)⟩

lemma Via.symm {n : ℕ} (a : Via X R S n) : Via X S R n := by
  obtain ⟨f,hf,ef⟩ := a
  exact ⟨_,hf.symm,fun x hx => f.symm_apply_eq.mpr (ef x hx).symm⟩

lemma okInsert (ok : Ok X R) (hw : Uses X w) : Ok X (insert w R) := by
  rintro r (rfl|hr)
  · exact hw
  · exact ok r hr

lemma okUnion (a : Ok X R) (b : Ok X S) : Ok X (R ∪ S) :=
  fun r hr => hr.elim (a r) (b r)

/-- Add a substituted word and reverse the addition of its original. Keeping the
rest of the presentation fixed also handles coincident substituted words. -/
lemma exchange (ok : Ok X T) (eq : eqn x w ∈ T) (r : W A) (hr : Uses X r)
    (hs : Uses X (sub x w r)) : Via X (insert r T) (insert (sub x w r) T) 2 := by
  by_cases unchanged : sub x w r = r
  · rw [unchanged]
    exact ⟨_,(Chain.refl _ _).weaken (by omega),fun _ _ => rfl⟩
  have a : Via X (insert r T) (insert (sub x w r) (insert r T)) 1 := by
    apply addRel (okInsert ok hr) hs
    rw [val,same (defeqn (mem_insert_of_mem r eq) : gen X (insert r T) x = val X (insert r T) w)]
    exact kill (mem_insert r T)
  have b : Via X (insert (sub x w r) T) (insert r (insert (sub x w r) T)) 1 := by
    apply addRel (okInsert ok hs) hr
    let B := insert (sub x w r) T
    rw [val,← same (defeqn (mem_insert_of_mem _ eq) : gen X B x = val X B w)]
    exact kill (mem_insert _ T)
  rw [insert_comm r] at b
  exact a.trans b.symm

lemma many (ok : Ok X T) (eq : eqn x w ∈ T) (hx : x ∈ X) (hw : Uses (X \ {x}) w)
    (fr : R.Finite) (or : Ok X R) :
    Via X (T ∪ R) (T ∪ sub x w '' R) (2 * R.ncard) := by
  induction R, fr using Set.Finite.induction_on generalizing T with
  | empty =>
    simp only [image_empty,union_empty,ncard_empty,mul_zero]
    exact ⟨_,Chain.refl _ _,fun _ _ => rfl⟩
  | @insert r R nr fr ih =>
    have hr := or r (mem_insert _ _)
    have hs := (subst_ok hx hw or _ (mem_image_of_mem _ (mem_insert r R))).mono sdiff_subset
    have oR : Ok X R := fun s h => or s (mem_insert_of_mem _ h)
    have a := exchange (okUnion ok oR) (Or.inl eq) r hr hs
    have b := ih (okInsert ok hs) (mem_insert_of_mem _ eq) oR
    rw [insert_union,insert_union] at b
    rw [union_insert,image_insert_eq,union_insert,ncard_insert_of_notMem nr fr,
      show 2 * (R.ncard + 1) = 2 + 2*R.ncard by omega]
    exact a.trans b

lemma eliminate (ok : Ok X R) (hx : x ∈ X) (hw : Uses (X \ {x}) w)
    (eq : eqn x w ∈ R) :
    ∃ σ, Specifies X R x w σ ∧
      (R.Finite → Chain X R (X \ {x}) (rest x w R) (2 * (R.ncard - 1) + 1) σ) := by
  by_cases fin : R.Finite
  · let S := R \ {eqn x w}
    have os : Ok X S := fun s h => ok s h.1
    have f := many (T := {eqn x w}) (fun r hr => ok r (by simpa using (mem_singleton_iff.mp hr).symm ▸ eq))
      (mem_singleton _) hx hw (fin.sdiff (t := {eqn x w})) os
    rw [singleton_union,insert_sdiff_singleton,insert_eq_of_mem eq,singleton_union,
      ncard_sdiff_singleton_of_mem eq] at f
    obtain ⟨e,he,keep⟩ := f
    have h : x ∉ X \ {x} := by simp
    have c := addGen (subst_ok hx hw os) h hw
    rw [insert_sdiff_singleton,insert_eq_of_mem hx] at c
    obtain ⟨d,hd,fix,drop⟩ := c
    refine ⟨e.trans d.symm,⟨?_,?_,?_⟩, fun _ => he.trans hd.symm⟩
    · exact (congrArg d.symm (keep _ hx)).trans drop
    · intro y hy
      exact (congrArg d.symm (keep _ hy.1)).trans (d.symm_apply_eq.mpr (fix _ hy).symm)
    · intro y hy
      exact e.symm_apply_eq.mpr ((fix _ hy).trans (keep _ hy.1).symm)
  · obtain ⟨σ,hσ⟩ := general ok hx hw eq
    exact ⟨σ,hσ,fun h => (fin h).elim⟩

private lemma changeDef (ok : Ok X R) (hx : x ∈ X) (hy : y ∈ X) :
    Via X (insert (eqn y [(x,true)]) R) (insert (eqn x [(y,true)]) R) 2 := by
  let t := eqn y [(x,true)]
  let s := eqn x [(y,true)]
  have ut : Uses X t := by
    intro p hp
    simp only [t,eqn,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  have us : Uses X s := by
    intro p hp
    simp only [s,eqn,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  have a : Via X (insert t R) (insert s (insert t R)) 1 := by
    apply addRel (okInsert ok ut) us
    have eq := defeqn (X := X) (mem_insert t R)
    simp [t,val] at eq
    simp [s,t,val,eq]
  have b : Via X (insert s R) (insert t (insert s R)) 1 := by
    apply addRel (okInsert ok us) ut
    have eq := defeqn (X := X) (mem_insert s R)
    simp [s,val] at eq
    simp [s,t,val,eq]
  rw [insert_comm t] at b
  exact a.trans b.symm

lemma «renaming» (ok : Ok X R) (hx : x ∈ X) (hy : y ∉ X) :
    ∃ e : P X R ≃* P (insert y (X \ {x})) (sub x [(y,true)] '' R),
      e (gen X R x) = gen _ _ y ∧
      (∀ z ∈ X \ {x}, e (gen X R z) = gen _ _ z) ∧
      (R.Finite → ∃ n, Chain X R (insert y (X \ {x})) (sub x [(y,true)] '' R) n e) := by
  have ex : y ≠ x := by rintro rfl; contradiction
  have u : Uses X [(x,true)] := by simpa [Uses] using hx
  obtain ⟨a,ha,ka,_⟩ := addGen ok hy u
  let Y := insert y X
  let s := eqn x [(y,true)]
  have inx : x ∈ Y := mem_insert_of_mem y hx
  have iny : y ∈ Y := mem_insert _ _
  obtain ⟨b,hb,kb⟩ := changeDef (ok.mono (subset_insert y X)) inx iny
  have hw : Uses (Y \ {x}) [(y,true)] := by simp [Uses,iny,ex]
  have os : Ok Y (insert s R) := by
    apply okInsert (ok.mono (subset_insert _ _))
    intro p hp
    simp only [s,eqn,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  have ns : s ∉ R := fun h => hy (ok _ h (y,true) (by simp [s,eqn]))
  have eq : Y \ {x} = insert y (X \ {x}) := by ext; simp [Y]; grind
  have rel : rest x [(y,true)] (insert s R) = sub x [(y,true)] '' R := by
    unfold rest
    rw [show eqn x [(y,true)] = s from rfl]
    congr 1
    ext
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff]
    grind
  have c := eliminate os inx hw (mem_insert s R)
  unfold Specifies at c
  rw [eq,rel] at c
  obtain ⟨d,⟨dx,dz,_⟩,hd⟩ := c
  refine ⟨(a.trans b).trans d, ?_, ?_, fun f =>
    ⟨_, (ha.trans hb).trans (hd (f.insert s))⟩⟩
  · rw [MulEquiv.trans_apply,MulEquiv.trans_apply,ka x hx,kb x inx,dx]
    simp [val]
  · intro z hz
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,ka z hz.1,kb z (mem_insert_of_mem _ hz.1)]
    exact dz z (mem_insert_of_mem _ hz)

theorem certificate (ok : Ok X R) (hx : x ∈ X) :
    (∀ w, Uses (X \ {x}) w → eqn x w ∈ R →
      ∃ σ, Specifies X R x w σ ∧
        (R.Finite → Chain X R (X \ {x}) (rest x w R) (2 * (R.ncard - 1) + 1) σ)) ∧
    (∀ y ∉ X, ∃ e : P X R ≃* P (insert y (X \ {x})) (sub x [(y,true)] '' R),
      e (gen X R x) = gen _ _ y ∧
      (∀ z ∈ X \ {x}, e (gen X R z) = gen _ _ z) ∧
      (R.Finite → ∃ n, Chain X R (insert y (X \ {x})) (sub x [(y,true)] '' R) n e)) :=
  ⟨fun _ hw he => eliminate ok hx hw he,fun _ hy => «renaming» ok hx hy⟩

end Arche.Lessons.Astra.FreeTietze1.Elim
