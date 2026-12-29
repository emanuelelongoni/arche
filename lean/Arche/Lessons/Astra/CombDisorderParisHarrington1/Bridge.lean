import Arche.Lessons.Astra.CombDisorderParisHarrington1.Shared

/-! The comparison colouring, sliding windows and passage to a common final segment. -/

noncomputable section
namespace Arche.Lessons.Astra.CombDisorderParisHarrington1.Bridge

open Finset
open scoped Classical
open Arche.Lessons.Next.N7Ramsey.Infinite (Large large_sets)
open Arche.Lessons.Astra.CombDisorderParisHarrington1 Arche.Lessons.Astra.CombDisorderParisHarrington1.Shared

variable {r q s m N : ℕ} {X A B W L : Finset ℕ} {a c : ℕ}

def sign (x y : ℕ) : Fin 3 := if x < y then 0 else if x = y then 1 else 2

def comparison (g : Finset ℕ → ℕ) (U : Finset ℕ) :=
  sign (g (U.erase (last U))) (g (U.erase (first (U.erase (first U)))))

def palette (q : ℕ) : Option (Fin q → Fin 3) ≃ Fin (3 ^ q + 1) :=
  Fintype.equivOfCardEq (by simp)

/-- Early sets get a separate colour. Otherwise shift back before comparing. -/
def colour (r s : ℕ) (f : Fin q → Finset ℕ → ℕ) (T : Finset ℕ) :
    Option (Fin q → Fin 3) :=
  if ∀ y ∈ T, s + r + 1 < y then
    some (fun j => comparison (f j) (T.image (· - (r + 1))))
  else none

/-- The counting argument for the early elements, used also for the cutoff at m. -/
lemma late_count {lo t : ℕ} (h : ∀ x ∈ X, lo < x) :
    X.card ≤ (X.filter (t < ·)).card + (t - lo) := by
  have sub : X.filter (fun x => ¬ t < x) ⊆ Ioc lo t := by
    intro x hx
    obtain ⟨hx, hxt⟩ := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨h x hx, le_of_not_gt hxt⟩
  have n := card_le_card sub
  rw [Nat.card_Ioc] at n
  exact (card_filter_add_card_filter_not (s := X) (t < ·)).symm.le.trans
    (Nat.add_le_add_left n _)

lemma late_colour (f : Fin q → Finset ℕ → ℕ)
    (hX : X ⊆ Icc 1 N) (hm : s + 2 * r + 2 ≤ X.card)
    (hub : ∀ S T : Finset ℕ, S ⊆ X → T ⊆ X → S.card = r + 1 → T.card = r + 1 →
      colour r s f S = colour r s f T) :
    (∀ x ∈ X, s + r + 1 < x) ∧ ∃ v, ∀ U ⊆ X, U.card = r + 1 → colour r s f U = some v := by
  let t := s + r + 1
  let D := X.filter (t < ·)
  have hc : X.card ≤ D.card + (t - 0) :=
    late_count fun x hx => (mem_Icc.mp (hX hx)).1
  have hd : r + 1 ≤ D.card := by dsimp [t] at hc; omega
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq hd
  have ux : U ⊆ X := hu.trans (filter_subset _ _)
  have high : ∀ y ∈ U, s + r + 1 < y := fun _ h => (mem_filter.mp (hu h)).2
  obtain ⟨v,hv⟩ : ∃ v, colour r s f U = some v := by
    rw [colour, ite_eq_left high]
    exact ⟨_,rfl⟩
  have allU (T : Finset ℕ) (ht : T ⊆ X) (nt : T.card = r + 1) :
      colour r s f T = some v := (hub T U ht ux nt huc).trans hv
  refine ⟨?_,v,allU⟩
  intro x hx
  by_contra hlo
  obtain ⟨V,hv',n⟩ := exists_subset_card_eq (show r ≤ U.card by omega)
  have out : x ∉ V := fun h => hlo (high x (hv' h))
  have no : ¬ ∀ y ∈ insert x V, s + r + 1 < y :=
    fun h => hlo (h x (mem_insert_self _ _))
  have eq := allU (insert x V) (insert_subset_iff.mpr ⟨hx,hv'.trans ux⟩)
    (by rw [card_insert_of_notMem out, n])
  rw [colour, ite_eq_right no] at eq
  contradiction

def Fixed (r : ℕ) (X : Finset ℕ) (g : Finset ℕ → ℕ) (d : Fin 3) : Prop :=
  ∀ U ⊆ X, U.card = r + 1 → comparison g U = d

/-- Step 1. Shifting gives precisely the extra r+1 places beyond the first value. -/
theorem long_set (hm : m = s + 2 * r + 2)
    (hN : ∀ F : Finset ℕ → Fin (3 ^ q + 1), Large (r + 1) m N F)
    (f : Fin q → Finset ℕ → ℕ) :
    ∃ X : Finset ℕ, (∀ x ∈ X, s < x ∧ x < N - r) ∧ m ≤ X.card ∧
      first X + r + 1 ≤ X.card ∧ ∃ v : Fin q → Fin 3, ∀ j, Fixed r X (f j) (v j) := by
  obtain ⟨Y,hy,ny,⟨yne,large⟩,col,hcol⟩ := hN (fun U => palette q (colour r s f U))
  obtain ⟨high,v,hv⟩ := late_colour (s := s) (r := r) f hy (by omega)
    (fun S T hs ht ns nt => (palette q).injective ((hcol S hs ns).trans (hcol T ht nt).symm))
  let X := Y.image (· - (r + 1))
  have undo (y : ℕ) (h : y ∈ Y) : y - (r + 1) + (r + 1) = y := by
    have := high y h
    omega
  have nX : X.card = Y.card := by
    apply card_image_of_injOn
    intro a ha b hb ab
    exact (undo a ha).symm.trans ((congrArg (· + (r + 1)) ab).trans (undo b hb))
  refine ⟨X, ?_, by omega, ?_, v, ?_⟩
  · intro x hx
    obtain ⟨y,h,rfl⟩ := mem_image.mp hx
    have := high y h
    have := (mem_Icc.mp (hy h)).2
    omega
  · have hmin := min'_mem Y yne
    have hh := high _ hmin
    have he : first X ≤ Y.min' yne - (r + 1) :=
      first_le (mem_image_of_mem _ hmin)
    omega
  · intro j U hu nu
    let T := U.image (· + (r + 1))
    have ht : T ⊆ Y := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,h,rfl⟩ := mem_image.mp (hu hx)
      rw [undo y h]
      exact h
    have nt : T.card = r + 1 :=
      (card_image_of_injective _ (fun x y h => Nat.add_right_cancel h)).trans nu
    have ht' : ∀ y ∈ T, s + r + 1 < y := fun _ h => high _ (ht h)
    have hback : T.image (· - (r + 1)) = U := by
      simp [T, image_image, Function.comp_def]
    have eq := hv T ht nt
    rw [colour, ite_eq_left ht', hback] at eq
    exact congrFun (Option.some.inj eq) j

def Before (A B : Finset ℕ) := ∀ x ∈ A, ∀ y ∈ B, x < y

/-- Cut an ordered set after the first k entries. -/
lemma cut (k : ℕ) (hk : k ≤ X.card) :
    ∃ A B, A ⊆ X ∧ B ⊆ X ∧ X = A ∪ B ∧ A.card = k ∧ B.card = X.card - k ∧ Before A B := by
  induction k generalizing X with
  | zero =>
    refine ⟨∅, X, empty_subset _, Subset.rfl, ?_, rfl, by simp, ?_⟩
    · simp
    · simp [Before]
  | succ k ih =>
    have ha := first_mem (card_pos.mp (show 0 < X.card by omega))
    have n := card_erase_of_mem ha
    obtain ⟨A,B,hA,hB,hu,na,nb,h⟩ := ih (X := X.erase (first X)) (by omega)
    have out : first X ∉ A := fun ha => notMem_erase _ _ (hA ha)
    refine ⟨insert (first X) A, B,
      insert_subset_iff.mpr ⟨ha,hA.trans (erase_subset _ _)⟩, hB.trans (erase_subset _ _),
      ?_, by rw [card_insert_of_notMem out, na], by omega, ?_⟩
    · rw [insert_union, ← hu, insert_erase ha]
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_of_erase (hB hy)
      · exact h x hx y hy

def move (W : Finset ℕ) (c : ℕ) := insert c (W.erase (first W))

structure Window (X : Finset ℕ) (r a : ℕ) (W : Finset ℕ) : Prop where
  mem : a ∈ X
  sub : W ⊆ X
  len : W.card + 1 = r
  low : ∀ x ∈ W, a < x

variable {g : Finset ℕ → ℕ} {d : Fin 3}

lemma Window.out (w : Window X r a W) : a ∉ W := fun h => lt_irrefl _ (w.low a h)

lemma Window.next (w : Window X r a W) (hr : 2 ≤ r) (hc : c ∈ X) (hi : ∀ x ∈ W, x < c) :
    Window X r a (move W c) := by
  have n := w.len
  have mem := first_mem (card_pos.mp (show 0 < W.card by omega))
  have out : c ∉ W := fun h => lt_irrefl _ (hi c h)
  refine ⟨w.mem, insert_subset_iff.mpr ⟨hc, (erase_subset _ _).trans w.sub⟩, ?_, ?_⟩
  · rw [move, card_insert_of_notMem (fun h => out (mem_of_mem_erase h)), card_erase_of_mem mem]
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact lt_trans (w.low _ mem) (hi _ mem)
    · exact w.low x (mem_of_mem_erase h)

/-- Erasing the last or the second element gives exactly the two neighbouring windows. -/
lemma slide (hr : 2 ≤ r) (h : Fixed r X g d) (w : Window X r a W) (hc : c ∈ X)
    (hi : ∀ x ∈ W, x < c) :
    sign (g (insert a W)) (g (insert a (move W c))) = d := by
  have n := w.len
  have mem := first_mem (card_pos.mp (show 0 < W.card by omega))
  have ac := lt_trans (w.low _ mem) (hi _ mem)
  have out : c ∉ W := fun h => lt_irrefl _ (hi c h)
  have hi' : ∀ x ∈ insert a W, x < c := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ac
    · exact hi x h
  have out' : c ∉ insert a W := fun h => lt_irrefl _ (hi' c h)
  have hlo : ∀ x ∈ insert c W, a < x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ac
    · exact w.low x h
  have hfst : first (insert c W) = first W := by
    apply first_of_lower (mem_insert_of_mem mem)
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact (hi _ mem).le
    · exact first_le h
  have e := h (insert c (insert a W))
    (insert_subset_iff.mpr ⟨hc,insert_subset_iff.mpr ⟨w.mem,w.sub⟩⟩)
    (by rw [card_insert_of_notMem out', card_insert_of_notMem w.out, n])
  rw [comparison, last_insert hi', erase_insert out', insert_comm c a W,
    first_insert hlo, erase_insert (fun h => lt_irrefl _ (hlo a h)), hfst,
    erase_insert_of_ne (w.low _ mem).ne, erase_insert_of_ne (hi _ mem).ne'] at e
  exact e

lemma signs {x y : ℕ} (e : sign x y = d) :
    (d = 0 → x < y) ∧ (d = 1 → x = y) ∧ (d = 2 → y < x) := by
  subst d
  unfold sign
  split_ifs <;> simp_all
  omega

/-- Count one strict change per remaining entry of B. The first coordinate stays fixed,
so all the values are at most a. -/
lemma changes (hr : 2 ≤ r) (h : Fixed r X g d) (reg : Regressive X r g)
    (w : Window X r a W) (sub : B ⊆ X) (hi : Before W B) :
    (d = 0 → g (insert a W) + B.card ≤ a) ∧ (d = 2 → B.card ≤ g (insert a W)) := by
  induction B using Finset.strongInductionOn generalizing W with
  | _ B ih =>
    by_cases ne : B.Nonempty
    · have mem := first_mem ne
      have gt : ∀ x ∈ W, x < first B := fun x hx => hi x hx _ mem
      have step := signs (slide hr h w (sub mem) gt)
      have next := w.next hr (sub mem) gt
      have later : Before (move W (first B)) (B.erase (first B)) := by
        intro x hx y hy
        rcases mem_insert.mp hx with rfl | hx
        · exact lt_of_erase hy
        · exact hi x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have more := ih _ (erase_ssubset mem) next ((erase_subset _ _).trans sub) later
      have := card_erase_of_mem mem
      have := card_pos.mpr ne
      constructor
      · intro hd
        have := step.1 hd
        have := more.1 hd
        omega
      · intro hd
        have := step.2.2 hd
        have := more.2 hd
        omega
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.add_zero]
      exact ⟨fun _ => reg _ (insert_subset_iff.mpr ⟨w.mem,w.sub⟩ : insert a W ⊆ X)
        (by rw [card_insert_of_notMem w.out, w.len]) a (mem_insert_self _ _),
        fun _ => Nat.zero_le _⟩

/-- Step 2. At least a+1 slides are required, more than either strict sign permits. -/
theorem equality (hr : 2 ≤ r) (long : first X + r + 1 ≤ X.card)
    (h : Fixed r X g d) (reg : Regressive X r g) : d = 1 := by
  have ha := first_mem (card_pos.mp (show 0 < X.card by omega))
  have nx := card_erase_of_mem ha
  obtain ⟨W,B,hw,hb,_,nw,nb,hi⟩ := cut (X := X.erase (first X)) (r-1) (by omega)
  have w : Window X r (first X) W :=
    ⟨ha,hw.trans (erase_subset _ _),by omega,fun _ h => lt_of_erase (hw h)⟩
  have bound := reg (insert (first X) W)
    (insert_subset_iff.mpr ⟨ha,w.sub⟩ : insert (first X) W ⊆ X)
    (by rw [card_insert_of_notMem w.out, w.len]) _ (mem_insert_self _ _)
  have count := changes hr h reg w (hb.trans (erase_subset _ _)) hi
  fin_cases d
  · have := count.1 rfl
    omega
  · rfl
  · have := count.2 rfl
    omega

/-- While entries of the final segment L are still missing, the smallest entry of
the moving part is one of its original entries, outside L. -/
lemma old_first (parts : X = A ∪ L) (order : Before A L)
    (w : Window X r a W) (nL : L.card + 1 = r) (diff : ¬ L ⊆ W) : first W ∉ L := by
  have someOld : ¬ W ⊆ L := by
    intro sub
    have := w.len
    exact diff (eq_of_subset_of_card_le sub (by omega)).symm.subset
  obtain ⟨x,hx,hxl⟩ := Finset.not_subset.mp someOld
  have hxA := (mem_union.mp (parts ▸ w.sub hx : x ∈ A ∪ L)).resolve_right hxl
  intro h
  exact not_lt_of_ge (first_le hx) (order x hxA _ h)

lemma missing (ho : first W ∉ L) :
    L \ move W c = (L \ W).erase c := by
  ext x
  by_cases hx : x = first W
  · subst x
    simp [ho]
  · simp only [move, mem_sdiff, mem_erase, mem_insert]
    tauto

/-- Step 3. Replace the second entry by the least missing member of L, in order. -/
lemma reach_end (hr : 2 ≤ r) (h : Fixed r X g 1) (parts : X = A ∪ L)
    (order : Before A L) (nL : L.card + 1 = r) (w : Window X r a W)
    (hi : Before W (L \ W)) : g (insert a W) = g (insert a L) := by
  generalize hn : (L \ W).card = n
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases incl : L ⊆ W
    · have := w.len
      rw [eq_of_subset_of_card_le incl (by omega)]
    obtain ⟨b,hb,out⟩ := Finset.not_subset.mp incl
    have mem := first_mem (show (L \ W).Nonempty from ⟨b,mem_sdiff.mpr ⟨hb,out⟩⟩)
    let c := first (L \ W)
    have hc : c ∈ X := by
      rw [parts]
      exact mem_union_right _ (mem_sdiff.mp mem).1
    have gt : ∀ x ∈ W, x < c := fun x hx => hi x hx c mem
    have eq := (signs (slide hr h w hc gt)).2.1 rfl
    have rem := missing (c := c) (old_first parts order w nL incl)
    have later : Before (move W c) (L \ move W c) := by
      rw [rem]
      intro x hx y hy
      rcases mem_insert.mp hx with e | hx
      · rw [e]
        exact lt_of_erase hy
      · exact hi x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    have dec : (L \ move W c).card < n := by
      rw [rem, ← hn]
      exact card_lt_card (erase_ssubset mem)
    exact eq.trans (ih _ dec (w.next hr hc gt) later rfl)

/-- Every original r-set has the same value as its canonical representative. -/
lemma to_end (hr : 2 ≤ r) (h : Fixed r X g 1) (parts : X = A ∪ L)
    (order : Before A L) (nL : L.card + 1 = r) {S : Finset ℕ} (hs : S ⊆ A) (ns : S.card = r) :
    g S = g (insert (first S) L) := by
  have ha := first_mem (card_pos.mp (show 0 < S.card by omega))
  have sx : S ⊆ X := by rw [parts]; exact hs.trans subset_union_left
  have w : Window X r (first S) (S.erase (first S)) :=
    ⟨sx ha, (erase_subset _ _).trans sx, by rw [card_erase_of_mem ha]; omega, fun _ => lt_of_erase⟩
  have e := reach_end hr h parts order nL w
    (fun x hx y hy => order x (hs (mem_of_mem_erase hx)) y (mem_sdiff.mp hy).1)
  rwa [insert_erase ha] at e

/-- comb.disorder.large-to-regressive. The size inequality is in the integers, including
the case s < r. All sets with the same minimum are compared through the *same* last r-1 entries. -/
theorem certificate (hr : 2 ≤ r) (_hq : 1 ≤ q) (_hs : 1 ≤ s) (hm : m = s + 2 * r + 2)
    (hN : ∀ F : Finset ℕ → Fin (3 ^ q + 1), Large (r + 1) m N F)
    (f : Fin q → Finset ℕ → ℕ) (reg : ∀ j, Regressive (Set.Icc 1 N) r (f j)) :
    ∃ H : Finset ℕ, (s : ℤ) - r + 1 ≤ H.card ∧
      (∀ x ∈ H, m < x ∧ x < N) ∧ ∀ j, Agree H r (f j) := by
  obtain ⟨X,hx,nx,long,v,fix⟩ := long_set hm hN f
  have sub : (X : Set ℕ) ⊆ Set.Icc 1 N := by
    intro x h
    obtain ⟨lo,hi⟩ := hx x h
    exact ⟨by omega,by omega⟩
  have eq (j : Fin q) : Fixed r X (f j) 1 := by
    have d := equality hr long (fix j) (fun S hs => reg j S (hs.trans sub))
    rw [← d]
    exact fix j
  obtain ⟨A,L,ha,_,parts,na,nl,order⟩ := cut (X := X) (X.card - (r-1)) (by omega)
  have lastLen : L.card + 1 = r := by omega
  let H := A.filter (m < ·)
  have ah : H ⊆ A := filter_subset _ _
  refine ⟨H, ?_, ?_, ?_⟩
  · have hc : A.card ≤ H.card + (m-s) := late_count fun x h => (hx x (ha h)).1
    omega
  · intro x h
    have := (hx x (ha (ah h))).2
    exact ⟨(mem_filter.mp h).2,by omega⟩
  · intro j S T hs ht ns nt e
    have es := to_end hr (eq j) parts order lastLen ((show S ⊆ H from hs).trans ah) ns
    have et := to_end hr (eq j) parts order lastLen ((show T ⊆ H from ht).trans ah) nt
    rw [es,et,e]

end Arche.Lessons.Astra.CombDisorderParisHarrington1.Bridge
