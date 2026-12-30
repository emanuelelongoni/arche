import Arche.Lessons.Astra.LogicComplexityHardQuestions1.Cover

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions1.Matching
noncomputable section
open Function
open Arche.Lessons.Complexity
open TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Cover (Trio)

/-- Each named element occurs in exactly one of the selected triples. -/
def Once {α δ : Type} (M : Set δ) (X : Set α) (p : δ → α → Prop) : Prop :=
  ∀ x ∈ X, ∃! t, t ∈ M ∧ p t x

def Perfect {α β γ : Type} (X : Set α) (Y : Set β) (Z : Set γ) (R : Set (α × β × γ)) :=
  ∃ M : Set (α × β × γ), M ⊆ R ∧
    Once M X (fun t x => t.1 = x) ∧ Once M Y (fun t y => t.2.1 = y) ∧
    Once M Z (fun t z => t.2.2 = z)

lemma rename_once {α β δ ε : Type} {f : δ → ε} (hf : Injective f) (g : α → β)
    (M : Set δ) (X : Set α) {p : δ → α → Prop} {q : ε → β → Prop}
    (h : ∀ t x, q (f t) (g x) ↔ p t x) :
    Once (f '' M) (g '' X) q ↔ Once M X p := by
  constructor
  · intro hm x hx
    obtain ⟨_,⟨⟨t,ht,rfl⟩,hp⟩,hu⟩ := hm _ ⟨x,hx,rfl⟩
    exact ⟨t,⟨ht,(h t x).mp hp⟩,fun s hs =>
      hf (hu (f s) ⟨⟨s,hs.1,rfl⟩,(h s x).mpr hs.2⟩)⟩
  · rintro hm _ ⟨x,hx,rfl⟩
    obtain ⟨t,⟨ht,hp⟩,hu⟩ := hm x hx
    refine ⟨f t,⟨⟨t,ht,rfl⟩,(h t x).mpr hp⟩,?_⟩
    rintro _ ⟨⟨s,hs,rfl⟩,he⟩
    exact congrArg f (hu s ⟨hs,(h s x).mp he⟩)

lemma choose_image {δ ε : Type} (f : δ → ε) (R : Set δ) (P : Set ε → Prop) :
    (∃ N, N ⊆ f '' R ∧ P N) ↔ ∃ M, M ⊆ R ∧ P (f '' M) := by
  constructor
  · rintro ⟨N,hn,hp⟩
    refine ⟨R ∩ f ⁻¹' N, Set.inter_subset_left, ?_⟩
    rwa [Set.image_inter_preimage, Set.inter_eq_self_of_subset_right hn]
  · rintro ⟨M,hm,hp⟩
    exact ⟨_,Set.image_mono hm,hp⟩

def rename {α β γ : Type} (f : α → Word) (g : β → Word) (h : γ → Word)
    (t : α × β × γ) : Trio := (f t.1,g t.2.1,h t.2.2)

lemma rename_inj {α β γ : Type} {f : α → Word} {g : β → Word} {h : γ → Word}
    (hf : Injective f) (hg : Injective g) (hh : Injective h) :
    Injective (rename f g h) := by
  rintro ⟨a,b,c⟩ ⟨d,e,k⟩
  simp only [rename, Prod.mk.injEq, hf.eq_iff, hg.eq_iff, hh.eq_iff, imp_self]

lemma renamed {α β γ : Type} {f : α → Word} {g : β → Word} {h : γ → Word}
    (hf : Injective f) (hg : Injective g) (hh : Injective h)
    (X : Set α) (Y : Set β) (Z : Set γ) (R : Set (α × β × γ)) :
    Perfect (f '' X) (g '' Y) (h '' Z) (rename f g h '' R) ↔ Perfect X Y Z R := by
  unfold Perfect
  rw [choose_image]
  have hi := rename_inj hf hg hh
  exact exists_congr fun M => and_congr_right fun _ =>
    and_congr (rename_once hi f M X (fun _ _ => hf.eq_iff))
      (and_congr (rename_once hi g M Y (fun _ _ => hg.eq_iff))
        (rename_once hi h M Z (fun _ _ => hh.eq_iff)))

abbrev Input := List Word × List Word × List Word × List Trio
def valid (D : Input) : Prop :=
  (nub D.1).length = (nub D.2.1).length ∧ (nub D.1).length = (nub D.2.2.1).length ∧
  ∀ t ∈ D.2.2.2, t.1 ∈ D.1 ∧ t.2.1 ∈ D.2.1 ∧ t.2.2 ∈ D.2.2.1

def HasMatch (D : Input) := Perfect {x | x ∈ D.1} {y | y ∈ D.2.1} {z | z ∈ D.2.2.1}
  {t | t ∈ D.2.2.2}

def encode (D : Input) := pair (listWord D.1) (pair (listWord D.2.1) (Cover.write D.2.2))
def decode (w : Word) : Input :=
  (readList (cut w).1, readList (cut (cut w).2).1, Cover.read (cut (cut w).2).2)

@[simp] lemma roundtrip (D : Input) : decode (encode D) = D := by
  simp [decode, encode, cut_pair]

def ThreeDM : Language Bool := {x | ∃ D, x = encode D ∧ valid D ∧ HasMatch D}

lemma encode_iff (D : Input) : encode D ∈ ThreeDM ↔ valid D ∧ HasMatch D := by
  constructor
  · rintro ⟨A,h,ha⟩
    have e : D = A := by simpa only [roundtrip] using congrArg decode h
    exact e.symm ▸ ha
  · exact fun h => ⟨D,rfl,h⟩

lemma invalid : [] ∉ ThreeDM := by
  rintro ⟨D,h,_⟩
  have he := congrArg List.length h
  simp [encode, pair_def, length_delim] at he
  omega
/-- Step 5. Prefix-free side tags, even when the three initial names coincide. -/
def left (x : Word) : Word := false :: x
def middle (y : Word) : Word := true :: false :: y
def right (z : Word) : Word := true :: true :: z
def tags := rename left middle right

def toCover (D : Input) : Cover.Data :=
  (D.1.map left ++ D.2.1.map middle ++ D.2.2.1.map right, D.2.2.2.map tags)

lemma valid_cover (D : Input) (hv : valid D) : Cover.valid (toCover D) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hx,hy,hz⟩ := hv.2.2 _ hs
  constructor
  · simp [Cover.points, tags, rename, left, middle, right]
  · intro a ha
    simp only [Cover.points, tags, rename, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [toCover, List.mem_append, List.mem_map]
    rcases ha with rfl | rfl | rfl
    · exact .inl (.inl ⟨_,hx,rfl⟩)
    · exact .inl (.inr ⟨_,hy,rfl⟩)
    · exact .inr ⟨_,hz,rfl⟩

lemma cover_iff (D : Input) : Cover.HasCover (toCover D) ↔ HasMatch D := by
  have ht : Injective tags := rename_inj
    (by intro a b; simp [left]) (by intro a b; simp [middle]) (by intro a b; simp [right])
  let inc (t : Trio) (x : Word) := x ∈ Cover.points t
  let X : Set Word := {x | x ∈ D.1}
  let Y : Set Word := {y | y ∈ D.2.1}
  let Z : Set Word := {z | z ∈ D.2.2.1}
  let R : Set Trio := {t | t ∈ D.2.2.2}
  have e : Cover.HasCover (toCover D) ↔ ∃ N, N ⊆ tags '' R ∧
      Once N (left '' X) inc ∧ Once N (middle '' Y) inc ∧ Once N (right '' Z) inc := by
    refine exists_congr fun N => and_congr ?_ ?_
    · simp [Set.subset_def, toCover, R]
    · simp only [Once, toCover, inc, List.mem_append, List.mem_map, Set.forall_mem_image]
      simp only [X,Y,Z, Set.mem_ofPred_eq, or_imp, forall_and, forall_exists_index,
        and_imp, and_assoc]
      grind
  rw [e, choose_image]
  unfold HasMatch Perfect
  refine exists_congr fun M => and_congr_right fun _ => ?_
  refine and_congr (rename_once ht left M X ?_)
    (and_congr (rename_once ht middle M Y ?_) (rename_once ht right M Z ?_))
  all_goals intro t x; simp [inc, Cover.points, tags, rename, left, middle, right, eq_comm]

def legal (D : Input) :=
  decide ((nub D.1).length = (nub D.2.1).length) &&
  (decide ((nub D.1).length = (nub D.2.2.1).length) &&
    D.2.2.2.all (fun t => decide (t.1 ∈ D.1) &&
      (decide (t.2.1 ∈ D.2.1) && decide (t.2.2 ∈ D.2.2.1))))

lemma legal_iff (D : Input) : legal D = true ↔ valid D := by
  simp only [legal, valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

section
variable {α : Type} [Coded α]
lemma poly_encode {d : α → Input} (h : Poly d) : Poly fun a => encode (d a) :=
  h.fst'.listWord.pair (h.snd'.fst'.listWord.pair (Cover.poly_write h.snd'.snd'))

lemma poly_decode {w : α → Word} (h : Poly w) : Poly fun a => decode (w a) :=
  h.cut.fst'.readList.prodMk (h.cut.snd'.cut.fst'.readList.prodMk
    (Cover.poly_read h.cut.snd'.cut.snd'))

lemma poly_legal {d : α → Input} (h : Poly d) : Poly fun a => legal (d a) := by
  have h₁ := h.fst'.nub.length
  have h₂ := h.snd'.fst'.nub.length
  have h₃ := h.snd'.snd'.fst'.nub.length
  refine (h₁.eq h₂).and ((h₁.eq h₃).and ?_)
  refine Poly.all h.snd'.snd'.snd' (f := fun a t => decide (t.1 ∈ (d a).1) &&
    (decide (t.2.1 ∈ (d a).2.1) && decide (t.2.2 ∈ (d a).2.2.1))) ?_
  exact (Cover.poly_word_mem (h.fst'.comp .fst) Poly.snd.fst').and
    ((Cover.poly_word_mem (h.snd'.fst'.comp .fst) Poly.snd.snd'.fst').and
      (Cover.poly_word_mem (h.snd'.snd'.fst'.comp .fst) Poly.snd.snd'.snd'))

lemma poly_toCover {d : α → Input} (h : Poly d) : Poly fun a => toCover (d a) := by
  exact Poly.prodMk
    (((Poly.map h.fst' (f := fun _ => left) (by unfold left; fun_prop)).listAppend
      (Poly.map h.snd'.fst' (f := fun _ => middle) (by unfold middle; fun_prop))).listAppend
      (Poly.map h.snd'.snd'.fst' (f := fun _ => right) (by unfold right; fun_prop)))
    (Poly.map h.snd'.snd'.snd' (f := fun _ => tags)
      (by unfold tags rename left middle right; fun_prop))
end

def translate (w : Word) :=
  let D := decode w
  if decide (encode D = w) && legal D then Cover.write (toCover D) else []

theorem reduction : PolyTimeReducible ThreeDM Cover.X3C := by
  have hd : Poly decode := poly_decode .id
  have hp : Poly translate := (((poly_encode hd).eq .id).and (poly_legal hd)).ite
    (Cover.poly_write (poly_toCover hd)) (.const _)
  refine reducible_iff_poly.mpr ⟨translate,hp,fun w => ?_⟩
  constructor
  · rintro ⟨D,rfl,hv,hm⟩
    simpa [translate, (legal_iff D).mpr hv, Cover.encode_iff, valid_cover D hv, cover_iff] using hm
  · unfold translate
    dsimp only
    split
    · rename_i h
      rw [Bool.and_eq_true, decide_eq_true_eq, legal_iff] at h
      exact fun he => ⟨decode w,h.1.symm,h.2,
        (cover_iff _).mp ((Cover.encode_iff _).mp he).2⟩
    · exact fun he => (Cover.invalid he).elim

theorem inNP : InNP ThreeDM := pullback reduction Cover.inNP

end
end Arche.Lessons.Astra.LogicComplexityHardQuestions1.Matching
