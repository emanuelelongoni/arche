import Arche.Lessons.Astra.FreeNielsenSchreier1.Shared
import Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Middle

open Arche.Lessons.Astra.FreeNielsenSchreier1.Shared
open scoped List
open FreeGroup hiding map_mul map_inv map_one
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

variable {X : Type*} [DecidableEq X] {H : Subgroup (FreeGroup X)}
  {r : Cosets H → FreeGroup X} (h : IsSchreier H r)

include h

/-- Cancel the longest common prefix of s and t. The first step of the reduced
bridge either removes the final letter of s or extends s along a prefix of t. -/
private theorem first (s t : Cosets H) {z : X × Bool}
    (hz : z ∈ ((r s)⁻¹ * r t).toWord.head?) : r s * mk [z] ∈ Set.range r := by
  let u := invRev (r s).toWord
  let v := (r t).toWord
  obtain ⟨c,hc⟩ := exists_longest u v
  obtain ⟨⟨a,b⟩,⟨⟨ha,hb⟩,_,_,hm,_⟩,_⟩ :=
    (reduced_product u v (isReduced_invRev isReduced_toWord) isReduced_toWord).2 c hc
  change invRev (r s).toWord = a ++ c at ha
  change (r t).toWord = invRev c ++ b at hb
  rw [toWord_mul,toWord_inv] at hz
  change z ∈ (reduce (u ++ v)).head? at hz
  rw [hm] at hz
  have hs : (r s).toWord = invRev c ++ invRev a := by
    rw [← invRev_append,← ha,invRev_invRev]
  cases a with
  | nil =>
    simp only [invRev_empty,List.append_nil] at hs
    obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp (show b.head? = some z from hz)
    have ht : (r t).toWord = ((r s).toWord ++ [z]) ++ l := by simp [hs,hb]
    have pref := h.pre t _ _ (ht ▸ isReduced_toWord) (by rw [← ht,mk_toWord])
    rwa [← mul_mk,mk_toWord] at pref
  | cons y l =>
    obtain rfl : y = z := by simpa using hz
    rw [invRev_cons',← List.append_assoc] at hs
    have pref := h.pre s _ _ (hs ▸ isReduced_toWord) (by rw [← hs,mk_toWord])
    have eq : r s = mk (invRev c ++ invRev l) * (mk [y])⁻¹ := by
      rw [← mk_bar,mul_mk,← hs,mk_toWord]
    rwa [eq,inv_mul_cancel_right]

/-- The nonempty bridge is checked at its two ends by reading it in both
directions. An empty bridge leaves just the two middle letters. -/
private theorem junction (s t : Cosets H) (y z : X × Bool)
    (hy : r s * mk [bar y] ∉ Set.range r) (hz : r t * mk [z] ∉ Set.range r)
    (hne : s = t → z ≠ bar y) :
    IsReduced (y :: ((r s)⁻¹ * r t).toWord ++ [z]) := by
  let m := ((r s)⁻¹ * r t).toWord
  have right : IsReduced (m ++ [z]) := by
    refine isReduced_append.mpr ⟨isReduced_toWord,IsReduced.singleton,?_⟩
    intro b hb a ha hba
    obtain rfl : z = a := by simpa using ha
    subst z
    apply hz
    apply first h t s
    rw [show (r t)⁻¹ * r s = ((r s)⁻¹ * r t)⁻¹ by simp,toWord_inv]
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hb
    change bar b ∈ (invRev m).head?
    rw [hl,invRev_concat]
    exact rfl
  change IsReduced ([y] ++ (m ++ [z]))
  refine isReduced_append.mpr ⟨IsReduced.singleton,right,?_⟩
  intro b hb a ha hba
  obtain rfl : y = b := by simpa using hb
  subst a
  by_cases hm : m = []
  · have eq : r s = r t := (inv_mul_eq_one.mp (toWord_eq_nil_iff.mp hm))
    apply hne ((h.mem s).symm.trans ((congrArg (coset H) eq).trans (h.mem t)))
    simpa [hm] using ha
  · apply hy
    apply first h s t
    change bar y ∈ m.head?
    cases he : m with
    | nil => exact (hm he).elim
    | cons => rw [he] at ha; exact ha

/-- Generation is the telescoping part of Schreier's lemma (lift_rec).
Injectivity here uses only the reduced-word criterion. -/
private theorem criterion
    (nontriv : ∀ l : List (Pairs r × Bool), IsReduced l → l ≠ [] →
      lift (fun p : Pairs r => gen r p.val.1 p.val.2) (mk l) ≠ 1) :
    ∃ b : FreeGroupBasis (Pairs r) H, ∀ p, (b p : FreeGroup X) = gen r p.val.1 p.val.2 := by
  let f : FreeGroup (Pairs r) →* H := lift fun p => ⟨gen r p.val.1 p.val.2,h.gen_mem _ _⟩
  have eval (w : FreeGroup (Pairs r)) :
      (f w : FreeGroup X) = lift (fun p : Pairs r => gen r p.val.1 p.val.2) w := by
    have eq : H.subtype.comp f = lift (fun p : Pairs r => gen r p.val.1 p.val.2) := by
      ext p
      simp [f]
    exact DFunLike.congr_fun eq w
  have inj : Function.Injective f := by
    classical
    apply (injective_iff_map_eq_one f).mpr
    intro w hw
    by_contra hn
    apply nontriv w.toWord isReduced_toWord (mt toWord_eq_nil_iff.mp hn)
    rw [mk_toWord,← eval,hw]
    rfl
  have surj : Function.Surjective f := by
    intro g
    refine ⟨rec' r g.val (coset H 1),Subtype.ext ?_⟩
    rw [eval,h.lift_rec,(move_base H g.val).mpr g.property,h.rep_one,one_mul,inv_one,mul_one]
  let e := MulEquiv.ofBijective f ⟨inj,surj⟩
  exact ⟨⟨e.symm⟩,fun p => (eval (of p)).trans lift_apply_of⟩

/-- Glue consecutive bridges at their shared letter. The output retains the
ordered list of all the middle letters as a sublist. -/
private theorem survive {P : Type*} (start stop : P → Cosets H) (letter : P → X × Bool)
    (value : P → FreeGroup X) (rel : P → P → Prop)
    (form : ∀ p, value p = r (start p) * mk [letter p] * (r (stop p))⁻¹)
    (red : ∀ p, IsReduced ((r (start p)).toWord ++ letter p :: invRev (r (stop p)).toWord))
    (out : ∀ p, r (start p) * mk [letter p] ∉ Set.range r)
    (back : ∀ p, r (stop p) * mk [bar (letter p)] ∉ Set.range r)
    (ok : ∀ p q, rel p q → stop p = start q → letter q ≠ bar (letter p))
    (l : List P) (hl : List.IsChain rel l) :
    l.map letter <+ ((l.map value).prod).toWord := by
  have aux (p : P) (ps : List P) (chain : List.IsChain rel (p :: ps)) :
      ∃ w, IsReduced (letter p :: w) ∧ ps.map letter <+ w ∧
        ((p :: ps).map value).prod = r (start p) * mk (letter p :: w) := by
    induction ps generalizing p with
    | nil =>
      refine ⟨invRev (r (stop p)).toWord,(isReduced_append.mp (red p)).2.1,List.nil_sublist _,?_⟩
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,form]
      rw [← @List.singleton_append _ (letter p) (invRev (r (stop p)).toWord),← mul_mk,← inv_mk,mk_toWord,mul_assoc]
    | cons q qs ih =>
      have hpq := (List.isChain_cons_cons.mp chain).1
      obtain ⟨w,hw,sub,eq⟩ := ih q (List.isChain_cons_cons.mp chain).2
      let m := ((r (stop p))⁻¹ * r (start q)).toWord
      refine ⟨m ++ letter q :: w, List.isChain_cons_split.mpr
        ⟨junction h _ _ _ _ (back p) (out q) (ok p q hpq),hw⟩,?_,?_⟩
      · exact (sub.cons_cons (letter q)).trans (List.sublist_append_right _ _)
      · rw [List.map_cons,List.prod_cons,eq,form,← @List.singleton_append _ (letter p) (m ++ letter q :: w),← mul_mk,← mul_mk]
        unfold m
        rw [mk_toWord]
        simp only [mul_assoc]
  cases l with
  | nil => exact List.nil_sublist _
  | cons p ps =>
    obtain ⟨w,hw,sub,eq⟩ := aux p ps hl
    have rr : IsReduced ((r (start p)).toWord ++ letter p :: w) :=
      List.isChain_split.mpr ⟨(List.isChain_split.mp (red p)).1,hw⟩
    rw [eq,show r (start p) * mk (letter p :: w) =
        mk ((r (start p)).toWord ++ letter p :: w) by rw [← mul_mk,mk_toWord],
      toWord_mk,rr.reduce_eq]
    exact (sub.cons_cons (letter p)).trans (List.sublist_append_right _ _)

abbrev AllPairs (r : Cosets H → FreeGroup X) :=
  {p : Cosets H × (X × Bool) // r p.1 * mk [p.2] ∉ Set.range r}

def dest (p : AllPairs r) := move H (mk [p.val.2]) p.val.1
def value (p : AllPairs r) := gamma r p.val.1 p.val.2

omit [DecidableEq X] in
private theorem back (p : AllPairs r) :
    r (dest p) * mk [bar p.val.2] ∉ Set.range r := by
  intro hp
  have he := (gamma_one h _ _).mpr hp
  rw [dest,gamma_bar,inv_eq_one] at he
  exact p.property ((gamma_one h _ _).mp he)

def flip (h : IsSchreier H r) (p : AllPairs r) : AllPairs r :=
  ⟨(dest p,bar p.val.2),back h p⟩

omit [DecidableEq X] in
theorem flip_flip (p : AllPairs r) : flip h (flip h p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change move H (mk [bar p.val.2]) (dest p) = p.val.1
    rw [dest,mk_bar,move_move,mul_inv_cancel,move_one]
  · exact bar_bar _

omit [DecidableEq X] in
theorem flip_value (p : AllPairs r) : value (flip h p) = (value p)⁻¹ :=
  gamma_bar r _ _

private theorem front (p : AllPairs r) :
    IsReduced ((r p.val.1).toWord ++ [p.val.2]) := by
  refine isReduced_append.mpr ⟨isReduced_toWord,IsReduced.singleton,?_⟩
  intro a ha b hb eq
  have he : p.val.2 = bar a := (show p.val.2 = b by simpa using hb).trans eq
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp ha
  have pref := h.pre _ _ _ (hl ▸ isReduced_toWord) (by rw [← hl,mk_toWord])
  apply p.property
  have t : r p.val.1 = mk l * mk [a] := by rw [mul_mk,← hl,mk_toWord]
  rwa [t,he,mk_bar,mul_inv_cancel_right]

theorem reduced (p : AllPairs r) :
    IsReduced ((r p.val.1).toWord ++ p.val.2 :: invRev (r (dest p)).toWord) := by
  refine List.isChain_split.mpr ⟨front h p,?_⟩
  have hi := isReduced_invRev (front h (flip h p))
  change IsReduced (invRev ((r (dest p)).toWord ++ [bar p.val.2])) at hi
  rwa [invRev_concat,bar_bar] at hi

theorem middle (l : List (AllPairs r)) (hl : l.IsChain (fun p q => q ≠ flip h p)) :
    l.map (fun p => p.val.2) <+ ((l.map value).prod).toWord := by
  refine survive h (fun p => p.val.1) dest (fun p => p.val.2) value _ (fun _ => rfl)
    (reduced h) (fun p => p.property) (back h) ?_ l hl
  intro p q hn hs hy
  exact hn (Subtype.ext (Prod.ext hs.symm hy))

theorem injective : Function.Injective (value (r := r)) := by
  intro p q he
  by_contra hn
  have hne : flip h q ≠ flip h p := fun e => hn
    ((flip_flip h p).symm.trans ((congrArg (flip h) e.symm).trans (flip_flip h q)))
  have two := middle h [p,flip h q] (List.isChain_pair.mpr hne)
  simp [flip_value,he] at two

def positive (p : Pairs r) : AllPairs r := ⟨(p.val.1,p.val.2,true),p.property⟩

def encode (h : IsSchreier H r) (p : Pairs r × Bool) :=
  if p.2 then positive p.1 else flip h (positive p.1)

omit [DecidableEq X] in
private theorem encode_inv (p : Pairs r × Bool) : encode h (bar p) = flip h (encode h p) := by
  rcases p with ⟨p,_|_⟩ <;> simp [encode,bar,flip_flip]

omit [DecidableEq X] in
private theorem encode_inj : Function.Injective (encode h) := by
  have pos : Function.Injective (positive (r := r)) := by
    intro p q e
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.val.1) e) (congrArg (fun z => z.val.2.1) e))
  have side (p : Pairs r × Bool) : (encode h p).val.2.2 = p.2 := by
    rcases p with ⟨p,_|_⟩ <;> rfl
  rintro ⟨p,b⟩ ⟨q,c⟩ e
  have eq : b = c := (side _).symm.trans ((congrArg (fun z => z.val.2.2) e).trans (side _))
  subst c
  refine Prod.ext ?_ rfl
  apply pos
  cases b
  · have ee := congrArg (flip h) e
    simpa [encode,flip_flip] using ee
  · exact e

theorem basis :
    ∃ b : FreeGroupBasis (Pairs r) H, ∀ p, (b p : FreeGroup X) = gen r p.val.1 p.val.2 := by
  apply criterion h
  intro l rl ne
  have chain : (l.map (encode h)).IsChain (fun p q => q ≠ flip h p) := by
    rw [List.isChain_map]
    exact List.IsChain.imp (fun a b hab => by
      rw [← encode_inv]
      exact fun he => (compatible_iff a b).mp hab (encode_inj h he)) rl
  have sub := middle h _ chain
  have eval (p : Pairs r × Bool) :
      value (encode h p) = cond p.2 (gen r p.1.val.1 p.1.val.2) (gen r p.1.val.1 p.1.val.2)⁻¹ := by
    rcases p with ⟨p,_|_⟩
    · exact flip_value h (positive p)
    · rfl
  intro he
  rw [lift_mk] at he
  rw [List.map_map,List.map_map,show value ∘ encode h = _ from funext eval,he,toWord_one] at sub
  exact ne (by simpa using sub)

theorem certificate :
    (∀ c y, gamma r c y ∈ H ∧ (gamma r c y = 1 ↔ r c * mk [y] ∈ Set.range r)) ∧
    (∀ p : AllPairs r, IsReduced ((r p.val.1).toWord ++ p.val.2 :: invRev (r (dest p)).toWord) ∧
      (flip h p).val = (dest p,bar p.val.2) ∧ value (flip h p) = (value p)⁻¹ ∧ flip h (flip h p) = p) ∧
    (∀ l : List (AllPairs r), l.IsChain (fun p q => q ≠ flip h p) →
      l.map (fun p => p.val.2) <+ ((l.map value).prod).toWord) ∧
    Function.Injective (value (r := r)) ∧
    ∃ b : FreeGroupBasis (Pairs r) H, ∀ p, (b p : FreeGroup X) = gen r p.val.1 p.val.2 :=
  ⟨fun c y => ⟨gamma_mem h c y,gamma_one h c y⟩,
    fun p => ⟨reduced h p,rfl,flip_value h p,flip_flip h p⟩,middle h,injective h,basis h⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Middle
