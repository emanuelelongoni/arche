import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Move
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Split
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Single

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Induct
noncomputable section

open Set Metric
open scoped unitInterval
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.Loops.BasePoint
open Shared
variable {E F : Set ℂ} {N M : Finset ℝ} {r : ℝ}

open Move
lemma empty_case (D : Setup E ∅ r) (b : space E ∅) (hb : b.val.im < 0) :
    Universal D b hb := by
  intro G _ g
  have cv : Convex ℝ (space E ∅) := by simpa [space,nails] using D.convex
  let := cv.contractibleSpace ⟨_,b.property⟩
  refine ⟨1,fun p => (Finset.notMem_empty _ p.property).elim,fun f _ => ?_⟩
  apply MonoidHom.ext
  intro a
  obtain ⟨p,rfl⟩ := cls_surj a
  rw [cls_eq.mpr (SimplyConnectedSpace.paths_homotopic p (Path.refl b)),cls_refl,map_one,map_one]

lemma one_case (p : ℝ) (D : Setup E {p} r) (b : space E {p}) (hb : b.val.im < 0) :
    Universal D b hb := by
  let j : ({p} : Finset ℝ) := ⟨p,by simp⟩
  apply move_univ D (rim D j 1) b (bottom D j) hb
  intro G _ g
  have eq : space E {p} = E \ {(p:ℂ)} := by simp [space,nails]
  obtain ⟨f,hf,uniq⟩ := Single.single _ E p r D.pos eq D.convex (rim D j)
    (fun z => rfl) (g p)
  have he : gen D (rim D j 1) (bottom D j) j = cls (lap D j) := by
    have e : leg D (bottom D j) (bottom D j) = Path.refl _ := by
      ext t
      change Path.segment _ _ t = _
      rw [Path.segment_same]
      rfl
    unfold gen gamma
    dsimp only
    rw [e,cls_trans,cls_trans,cls_symm,cls_refl,inv_one,one_mul,mul_one]
  refine ⟨f,fun q => ?_,fun k hk => uniq _ ?_⟩
  · have eqj : q = j := Subtype.ext (Finset.mem_singleton.mp q.property)
    rw [eqj,he]
    exact hf
  · change k (cls (lap D j)) = g p
    rw [← he]
    exact hk j

lemma opened (D : Setup E N r) : IsOpen (space E N) :=
  D.isOpen.sdiff (N.finite_toSet.image Complex.ofReal).isClosed

lemma join_case (D : Setup E N r) (p : ℝ) (hp : p ∈ N)
    (max : ∀ q ∈ N, q ≤ p) (ne : (N.erase p).Nonempty)
    (ih : ∀ {U : Set ℂ} (A : Setup U (N.erase p) r) (a : space U (N.erase p))
      (ha : a.val.im < 0), Universal A a ha)
    (b : space E N) (hb : b.val.im < 0) : Universal D b hb := by
  obtain ⟨U,V,A,B,cov,cv,z,hu,hv,neg⟩ := Split.split_strip D p hp max ne
  have su : space U (N.erase p) ⊆ space E N := cov ▸ subset_union_left
  have sv : space V {p} ⊆ space E N := cov ▸ subset_union_right
  let a : space U (N.erase p) := ⟨z,hu⟩
  let d : space V {p} := ⟨z,hv⟩
  let x : space E N := ⟨z,su hu⟩
  apply move_univ D x b neg hb
  intro G _ g
  obtain ⟨f,hf,uf⟩ := ih A a neg G g
  obtain ⟨k,hk,uk⟩ := one_case p B d neg G g
  have cu := Glue.connected A.isOpen A.convex ⟨z,hu.1⟩
    ((N.erase p).finite_toSet.image Complex.ofReal)
  have cw := Glue.connected B.isOpen B.convex ⟨z,hv.1⟩
    (({p} : Finset ℝ).finite_toSet.image Complex.ofReal)
  obtain ⟨h,⟨h₁,h₂⟩,uniq⟩ := Glue.glue su sv (opened A) (opened B) cov cu cw cv hu hv f k
  refine ⟨h,fun q => ?_,fun l hl => uniq l ⟨?_,?_⟩⟩
  · by_cases eq : q.val = p
    · let i : ({p} : Finset ℝ) := ⟨q.val,Finset.mem_singleton.mpr eq⟩
      exact (congrArg h (map_gen B D sv d neg i q rfl).symm).trans
        ((h₂ _).trans (hk i))
    · let i : N.erase p := ⟨q.val,Finset.mem_erase.mpr ⟨eq,q.property⟩⟩
      exact (congrArg h (map_gen A D su a neg i q rfl).symm).trans
        ((h₁ _).trans (hf i))
  · have eq : l.comp (FundamentalGroup.map (Glue.incl su) a) = f := by
      apply uf
      intro i
      let q : N := ⟨i.val,(Finset.mem_erase.mp i.property).2⟩
      exact (congrArg l (map_gen A D su a neg i q rfl)).trans (hl q)
    exact DFunLike.congr_fun eq
  · have eq : l.comp (FundamentalGroup.map (Glue.incl sv) d) = k := by
      apply uk
      intro i
      let q : N := ⟨i.val,by rw [Finset.mem_singleton.mp i.property]; exact hp⟩
      exact (congrArg l (map_gen B D sv d neg i q rfl)).trans (hl q)
    exact DFunLike.congr_fun eq

theorem universal (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) :
    Universal D b hb := by
  induction N using Finset.strongInductionOn generalizing E with
  | _ N ih =>
    rcases N.eq_empty_or_nonempty with h|h
    · subst N
      exact empty_case D b hb
    let p := N.max' h
    have hp : p ∈ N := N.max'_mem h
    rcases (N.erase p).eq_empty_or_nonempty with he|he
    · have eq : N = {p} := by
        calc
          N = insert p (N.erase p) := (Finset.insert_erase hp).symm
          _ = {p} := by rw [he]; rfl
      generalize hq : p = q at eq
      subst N
      exact one_case q D b hb
    · exact join_case D p hp (fun _ hx => Finset.le_max' N _ hx) he
        (fun A a ha => ih _ (Finset.erase_ssubset hp) A a ha) b hb

open MulOpposite

/-- Dualize the universal property to put the first traversed loop on the left. -/
theorem forward (D : Setup E N r) (b : space E N) (hb : b.val.im < 0)
    (G : Type) [Group G] (g : N → G) :
    ∃! h : (FundamentalGroup (space E N) b)ᵐᵒᵖ →* G,
      ∀ p : N, h (op (gen D b hb p)) = g p := by
  let v : ℝ → Gᵐᵒᵖ := fun x => if h : x ∈ N then op (g ⟨x,h⟩) else 1
  have vq (p : N) : v p = op (g p) := by simp [v,p.property]
  obtain ⟨f,hf,uniq⟩ := universal D b hb Gᵐᵒᵖ v
  let k : (FundamentalGroup (space E N) b)ᵐᵒᵖ →* G :=
    { toFun := fun x => unop (f (unop x))
      map_one' := by simp
      map_mul' := by intros; simp }
  refine ⟨k,fun p => congrArg unop ((hf p).trans (vq p)),fun h hh => ?_⟩
  let l : FundamentalGroup (space E N) b →* Gᵐᵒᵖ :=
    { toFun := fun x => op (h (op x))
      map_one' := by simp
      map_mul' := by intros; simp }
  have eq : l = f := uniq l (fun p => (congrArg op (hh p)).trans (vq p).symm)
  exact MonoidHom.ext fun x => congrArg unop (DFunLike.congr_fun eq (unop x))

def basis (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) :
    FreeGroup N ≃* (FundamentalGroup (space E N) b)ᵐᵒᵖ := by
  let g := fun p : N => op (gen D b hb p)
  let f := FreeGroup.lift g
  let ψ := (forward D b hb (FreeGroup N) FreeGroup.of).choose
  have hψ : ∀ p : N, ψ (g p) = FreeGroup.of p :=
    (forward D b hb (FreeGroup N) FreeGroup.of).choose_spec.1
  have hf (p : N) : f (FreeGroup.of p) = g p := FreeGroup.lift_apply_of
  have e : ψ.comp f = MonoidHom.id _ := by
    ext p
    rw [MonoidHom.comp_apply,hf,hψ]
    rfl
  have e' : f.comp ψ = MonoidHom.id _ :=
    (forward D b hb _ g).unique (fun p => (congrArg f (hψ p)).trans (hf p)) (fun _ => rfl)
  exact MulEquiv.mk' ⟨f,ψ,DFunLike.congr_fun e,DFunLike.congr_fun e'⟩ f.map_mul

theorem basis_letter (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) (p : N) :
    basis D b hb (FreeGroup.of p) = op (gen D b hb p) := FreeGroup.lift_apply_of


end
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Induct
