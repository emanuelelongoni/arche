import Arche.Lessons.Complexity.Words

/-!
# Lists of coded data on machines

A list is one word: before each entry stands a one, then the words of the entry, each of them
delimited. Options, folds over lists, and the usual operations.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitPrinter
open TauCeti.BitString (delim pair)
open Loops (Word)

variable {α β γ σ : Type} [Coded α] [Coded β] [Coded γ] [Coded σ]

/-! ### Options -/

instance (priority := low) : Coded (Option β) where
  Slot := Option (Slot β)
  fin := inferInstance
  enc o u := o.elim [] fun b => u.elim [true] (enc b)
  inj := by
    rintro (_ | b) (_ | c) h
    · rfl
    · simpa using congrFun h none
    · simpa using congrFun h none
    · exact congrArg some (Coded.inj (funext fun u => congrFun h (some u)))

@[fun_prop] lemma Poly.mkSome {f : α → β} (hf : Poly f) : Poly fun a => Option.some (f a) := by
  rintro (_ | u)
  · exact ⟨_, isPoly_const [true], fun _ => rfl⟩
  · exact hf u

lemma Poly.optElim {o : α → Option β} (ho : Poly o) {n : α → γ} (hn : Poly n) {s : α → β → γ}
    (hs : Poly fun p : α × β => s p.1 p.2) : Poly fun a => (o a).elim (n a) (s a) := by
  intro u
  choose o' ho' h₁ using ho
  obtain ⟨n', hn', h₂⟩ := hn u
  obtain ⟨s', hs', h₃⟩ := hs u
  refine ⟨_, printer_ifHead Option.isSome (ho' none) (printer_comp hs'
    (f := fun X v => Sum.elim (β := Slot β) X (fun u => o' (some u) X) v)
    (by rintro (v | v); exacts [isPoly_arg v, ho' _])) hn', fun a => ?_⟩
  rw [h₁ none a]
  change _ = enc ((o a).elim (n a) (s a)) u
  cases h : o a with
  | none => exact h₂ a
  | some b =>
    refine Eq.trans (congrArg s' ?_) (h₃ (a, b))
    funext v
    rcases v with v | v
    · rfl
    · exact (h₁ (Option.some v) a).trans (by rw [h]; rfl)

@[fun_prop] lemma Poly.isSome {o : α → Option β} (ho : Poly o) : Poly fun a => (o a).isSome := by
  have := ho.optElim (n := fun _ => false) (.const _) (s := fun _ _ => true) (.const _)
  convert this using 2 with a
  cases o a <;> rfl

/-! ### One word for an element -/

/-- The words of an element, delimited, one after the other. -/
noncomputable def pack (b : β) : Word := (Finset.univ : Finset (Slot β)).toList.flatMap fun u => delim (enc b u)

@[fun_prop] lemma Poly.pack {f : α → β} (hf : Poly f) : Poly fun a => pack (f a) :=
  Poly.comp (g := Complexity.pack)
    (fun _ => ⟨_, IsPoly.flatMap_const _ _ fun u _ => (isPoly_arg u).delim, fun _ => rfl⟩) hf

/-- Skip some fields. -/
def skip (n : ℕ) (w : Word) : Word := (fun w => (cut w).2)^[n] w

lemma Poly.skip (n : ℕ) : Poly (skip n) := by
  induction n with
  | zero => exact .id
  | succ n ih =>
    have : Complexity.skip (n + 1) = fun w => Complexity.skip n (Complexity.cut w).2 := rfl
    rw [this]
    exact ih.comp (Poly.cut .id).snd'

lemma skip_fields {A : Type} (f : A → Word) (l : List A) (w : Word) :
    skip l.length (l.flatMap (fun u => delim (f u)) ++ w) = w := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have : delim (f u) ++ (l.flatMap (fun u => delim (f u)) ++ w) =
      pair (f u) (l.flatMap (fun u => delim (f u)) ++ w) := rfl
    rw [List.flatMap_cons, List.append_assoc, this]
    change skip l.length (cut _).2 = w
    rw [cut_pair]; exact ih

lemma field {A : Type} [DecidableEq A] (f : A → Word) (l : List A) (w : Word) (u : A)
    (hu : u ∈ l) :
    (cut (skip (l.idxOf u) (l.flatMap (fun u => delim (f u)) ++ w))).1 = f u := by
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    have e : (v :: l).flatMap (fun u => delim (f u)) ++ w =
      pair (f v) (l.flatMap (fun u => delim (f u)) ++ w) := by
      rw [List.flatMap_cons, List.append_assoc]; rfl
    rw [e]
    by_cases h : v = u
    · subst h; simp [skip]
    · rw [List.idxOf_cons_ne _ h]
      change (cut (skip _ (cut _).2)).1 = _
      rw [cut_pair]
      exact ih ((List.mem_cons.mp hu).resolve_left (Ne.symm h))

lemma pack_inj {b c : β} {v w : Word} (h : pack b ++ v = pack c ++ w) : b = c ∧ v = w := by
  classical
  constructor
  · apply Coded.inj
    funext u
    have h₁ := field (enc b) Finset.univ.toList v u (by simp)
    have h₂ := field (enc c) Finset.univ.toList w u (by simp)
    unfold pack at h
    rw [← h₁, h, h₂]
  · have h₁ := skip_fields (enc b) Finset.univ.toList v
    have h₂ := skip_fields (enc c) Finset.univ.toList w
    unfold pack at h
    rw [← h₁, h, h₂]

/-- Two elements of a coded type can be compared. -/
@[fun_prop] lemma Poly.eq [DecidableEq β] {f g : α → β} (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a = g a) := by
  have h := Poly.eqWord hf.pack hg.pack
  convert h using 2 with a
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => (pack_inj (v := []) (w := []) (by simpa using h)).1⟩

lemma length_pack (b : β) : (pack b).length = 2 * sz b + Fintype.card (Slot β) := by
  have : (pack b).length = ∑ u : Slot β, (2 * (enc b u).length + 1) := by
    rw [pack, List.length_flatMap, ← Finset.sum_map_toList]
    simp
  rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, sz]
  simp

/-! ### Lists -/

/-- The word of a list. -/
noncomputable def listCode (l : List β) : Word := l.flatMap fun b => true :: pack b

@[simp] lemma listCode_nil : listCode ([] : List β) = [] := rfl
@[simp] lemma listCode_cons (b : β) (l : List β) :
    listCode (b :: l) = true :: (pack b ++ listCode l) := by simp [listCode]
lemma listCode_append (l m : List β) : listCode (l ++ m) = listCode l ++ listCode m := by
  simp [listCode]

noncomputable instance (priority := low) : Coded (List β) where
  Slot := Unit
  fin := inferInstance
  enc l _ := listCode l
  inj := by
    intro l m h
    replace h : listCode l = listCode m := congrFun h ()
    induction l generalizing m with
    | nil => cases m with
      | nil => rfl
      | cons c m => simp at h
    | cons b l ih => cases m with
      | nil => simp at h
      | cons c m =>
        simp only [listCode_cons, List.cons.injEq, true_and] at h
        obtain ⟨rfl, h'⟩ := pack_inj h
        rw [ih h']

variable {l : α → List β}

lemma Poly.code (hl : Poly l) : Poly fun a => listCode (l a) := fun _ => hl ()
lemma Poly.ofCode (hl : Poly fun a => listCode (l a)) : Poly l := fun _ => hl ()

lemma sz_list (l : List β) : sz l = (listCode l).length := by
  change ∑ _ : Unit, (listCode l).length = _; simp

lemma sz_cons (b : β) (l : List β) :
    sz (b :: l) = 1 + 2 * sz b + Fintype.card (Slot β) + sz l := by
  simp only [sz_list, listCode_cons, List.length_cons, List.length_append, length_pack]; omega
@[simp] lemma sz_nil : sz ([] : List β) = 0 := by simp [sz_list]
lemma sz_append (l m : List β) : sz (l ++ m) = sz l + sz m := by
  simp [sz_list, listCode_append]

lemma length_le_sz (l : List β) : l.length ≤ sz l := by
  induction l with
  | nil => simp
  | cons b l ih => rw [sz_cons, List.length_cons]; omega

lemma sz_mem {b : β} {l : List β} (h : b ∈ l) : sz b ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

lemma sz_sublist {l m : List β} (h : l.Sublist m) : sz l ≤ sz m := by
  induction h with
  | slnil => simp
  | cons b _ ih => rw [sz_cons]; omega
  | cons_cons b _ ih => rw [sz_cons, sz_cons]; omega

lemma sz_perm {l m : List β} (h : l.Perm m) : sz l = sz m := by
  induction h with
  | nil => rfl
  | cons b _ ih => rw [sz_cons, sz_cons, ih]
  | swap b c l => simp only [sz_cons]; omega
  | trans _ _ h₁ h₂ => rw [h₁, h₂]

@[fun_prop] lemma Poly.listCons {b : α → β} (hb : Poly b) (hl : Poly l) :
    Poly fun a => b a :: l a := by
  apply Poly.ofCode
  simp only [listCode_cons]
  exact Poly.cons (.const true) (hb.pack.append hl.code)

@[fun_prop] lemma Poly.listAppend {m : α → List β} (hl : Poly l) (hm : Poly m) :
    Poly fun a => l a ++ m a := by
  apply Poly.ofCode
  simp only [listCode_append]
  exact hl.code.append hm.code

/-- Head and rest of a list. -/
def uncons : List β → Option (β × List β)
  | [] => none
  | b :: l => some (b, l)

lemma poly_uncons : Poly (uncons : List β → Option (β × List β)) := by
  classical
  have key (f : Word → Word) (hf : Poly f) (u : Slot (Option (β × List β)))
      (h : ∀ l : List β, f (listCode l) = enc (uncons l) u) :
      ∃ g, IsPoly g ∧ ∀ l : List β, g (enc l) = enc (uncons l) u := by
    obtain ⟨g, hg, e⟩ := hf ()
    exact ⟨g, hg, fun l => (e (listCode l)).trans (h l)⟩
  rintro (_ | u | u)
  · refine key (fun w => if w.head?.isSome then [true] else [])
      (((Poly.ofFin Option.isSome).comp (Poly.id.head?)).ite (.const _) (.const _)) _ ?_
    rintro (_ | ⟨b, l⟩)
    · rfl
    · simp [uncons, enc]
  · refine key (fun w => (cut (skip (Finset.univ.toList.idxOf u) w.tail)).1)
      (((Poly.skip _).comp (Poly.id.tail)).cut.fst') _ ?_
    rintro (_ | ⟨b, l⟩)
    · have : ∀ n, skip n [] = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => change skip n (cut []).2 = []; rw [cut_nil]; exact ih
      simp [this, uncons, enc]
    · rw [listCode_cons, List.tail_cons, pack, field _ _ _ _ (by simp)]
      rfl
  · refine key (fun w => skip (Finset.univ : Finset (Slot β)).toList.length w.tail)
      ((Poly.skip _).comp (Poly.id.tail)) _ ?_
    rintro (_ | ⟨b, l⟩)
    · have : ∀ n, skip n [] = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => change skip n (cut []).2 = []; rw [cut_nil]; exact ih
      simp only [listCode_nil, List.tail_nil, this]; rfl
    · rw [listCode_cons, List.tail_cons, pack, skip_fields]
      rfl

/-- A fold over a list. The states must stay short on each prefix. -/
theorem Poly.foldl (hl : Poly l) {init : α → σ} (hi : Poly init) {step : α → σ → β → σ}
    (hs : Poly fun p : (α × σ) × β => step p.1.1 p.1.2 p.2)
    (hm : ∃ p : Polynomial ℕ, ∀ a pre, pre <+: l a → sz (pre.foldl (step a) (init a)) ≤
      p.eval (sz a)) : Poly fun a => (l a).foldl (step a) (init a) := by
  let F (s : α × List β × σ) : α × List β × σ :=
    (uncons s.2.1).elim s fun q => (s.1, q.2, step s.1 s.2.2 q.1)
  have hF : Poly F := by
    refine Poly.optElim (poly_uncons.comp (by fun_prop)) .id
      (s := fun (s : α × List β × σ) q => (s.1, q.2, step s.1 s.2.2 q.1)) ?_
    have h₃ : Poly fun p : (α × List β × σ) × β × List β => step p.1.1 p.1.2.2 p.2.1 :=
      hs.comp (f := fun p : (α × List β × σ) × β × List β => ((p.1.1, p.1.2.2), p.2.1))
        (by fun_prop)
    exact Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop) h₃)
  have run a i : F^[i] (a, l a, init a) =
      (a, (l a).drop i, ((l a).take i).foldl (step a) (init a)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', ih]
      by_cases h : i < (l a).length
      · rw [List.take_add_one, List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h]
        generalize (l a)[i] = b
        simp only [F, uncons, Option.elim_some, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega),
          List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rfl
  obtain ⟨p, hp⟩ := hm
  obtain ⟨q, hq⟩ := hl.size
  have key := Poly.iterate (init := fun a => (a, l a, init a)) (by fun_prop) hF hl.code
    ⟨X + q + p, fun a i _ => by
      rw [run a i]
      have h₁ := (sz_sublist (List.drop_sublist i (l a))).trans (hq a)
      have h₂ := hp a _ (List.take_prefix i (l a))
      simp only [sz_prod, eval_add, eval_X]
      omega⟩
  have h : (fun a => (l a).foldl (step a) (init a)) =
      fun a => (F^[(listCode (l a)).length] (a, l a, init a)).2.2 := by
    funext a
    rw [run a _, List.take_of_length_le]
    rw [← sz_list]; exact length_le_sz _
  rw [h]
  exact key.snd'.snd'

/-- The words of all entries, one after the other. -/
theorem Poly.joinWords (hl : Poly l) {f : α → β → Word} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).flatMap (f a) := by
  have run a (m : List β) : m.foldl (fun (s : Word) b => s ++ f a b) [] = m.flatMap (f a) := by
    induction m using List.reverseRecOn with
    | nil => rfl
    | append_singleton m b ih => simp [ih]
  obtain ⟨q, hq⟩ := hl.size
  obtain ⟨r, hr⟩ := hf.size
  have h := Poly.foldl hl (init := fun _ => ([] : Word)) (.const _)
    (step := fun a s b => s ++ f a b)
    ((Poly.append (by fun_prop) (hf.comp (f := fun p : (α × Word) × β => (p.1.1, p.2))
      (by fun_prop)))) ⟨q * r.comp (X + q), fun a pre hp => by
      rw [run, sz_word, List.length_flatMap]
      simp only [eval_mul, eval_comp, eval_add, eval_X]
      have hpre := (hp.length_le.trans (length_le_sz _)).trans (hq a)
      refine le_trans ?_ (Nat.mul_le_mul_right _ hpre)
      rw [← smul_eq_mul, ← List.length_map (f := fun b => (f a b).length)]
      apply List.sum_le_length_nsmul
      intro n hn
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
      have h₁ := hr (a, b)
      rw [sz_word, sz_prod] at h₁
      exact h₁.trans (eval_mono _ (Nat.add_le_add_left
        ((sz_mem (hp.subset hb)).trans (hq a)) _))⟩
  simpa only [run] using h

theorem Poly.flatMap (hl : Poly l) {f : α → β → List γ} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).flatMap (f a) := by
  apply Poly.ofCode
  have h := Poly.joinWords hl (f := fun a b => listCode (f a b)) hf.code
  convert h using 2 with a
  rw [listCode, List.flatMap_assoc]; rfl

theorem Poly.map (hl : Poly l) {f : α → β → γ} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).map (f a) := by
  have h := Poly.flatMap hl (f := fun a b => [f a b]) (hf.listCons (.const []))
  convert h using 2 with a
  exact List.map_eq_flatMap

theorem Poly.filter (hl : Poly l) {f : α → β → Bool} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).filter (f a) := by
  have h := Poly.flatMap hl (f := fun a b => if f a b then [b] else [])
    (hf.ite (by fun_prop) (.const _))
  convert h using 2 with a
  induction l a with
  | nil => rfl
  | cons b m ih => by_cases h : f a b <;> simp [h, ih]

theorem Poly.foldlBool (hl : Poly l) {init : α → Bool} (hi : Poly init)
    {step : α → Bool → β → Bool} (hs : Poly fun p : (α × Bool) × β => step p.1.1 p.1.2 p.2) :
    Poly fun a => (l a).foldl (step a) (init a) := by
  obtain ⟨k, hk⟩ := fin_size Bool
  exact Poly.foldl hl hi hs ⟨C k, fun a pre _ => by simpa using hk _⟩

theorem Poly.any (hl : Poly l) {f : α → β → Bool} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).any (f a) := by
  have h := Poly.foldlBool hl (init := fun _ => false) (.const _)
    (step := fun a s b => s || f a b)
    (Poly.or (by fun_prop) (hf.comp (f := fun p : (α × Bool) × β => (p.1.1, p.2)) (by fun_prop)))
  convert h using 2 with a
  have aux (m : List β) (s : Bool) : m.foldl (fun s b => s || f a b) s = (s || m.any (f a)) := by
    induction m generalizing s with
    | nil => simp
    | cons b m ih => simp [ih, Bool.or_assoc]
  simp [aux]

theorem Poly.all (hl : Poly l) {f : α → β → Bool} (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).all (f a) := by
  have h := (Poly.any hl (f := fun a b => !f a b) hf.not).not
  convert h using 2 with a
  simp [List.not_any_eq_all_not]

theorem Poly.mem [DecidableEq β] (hl : Poly l) {b : α → β} (hb : Poly b) :
    Poly fun a => decide (b a ∈ l a) := by
  have h := Poly.any hl (f := fun a c => decide (b a = c)) (Poly.eq (by fun_prop) (by fun_prop))
  convert h using 2 with a
  rw [Bool.eq_iff_iff]; simp

theorem Poly.listReverse (hl : Poly l) : Poly fun a => (l a).reverse := by
  obtain ⟨q, hq⟩ := hl.size
  have h := Poly.foldl hl (init := fun _ => ([] : List β)) (.const _) (step := fun _ s b => b :: s)
    (by fun_prop) ⟨q, fun a pre hp => by
      rw [List.foldl_flip_cons_eq_append', List.append_nil, sz_perm (List.reverse_perm _)]
      exact (sz_sublist hp.sublist).trans (hq a)⟩
  simpa using h

/-- A case distinction on a list. -/
theorem Poly.listCases (hl : Poly l) {n : α → γ} (hn : Poly n) {s : α → β → List β → γ}
    (hs : Poly fun p : α × β × List β => s p.1 p.2.1 p.2.2) :
    Poly fun a => match l a with | [] => n a | b :: m => s a b m := by
  have h := (poly_uncons.comp hl).optElim hn (s := fun a q => s a q.1 q.2) hs
  convert h using 2 with a
  cases l a <;> rfl

end Arche.Lessons.Complexity
