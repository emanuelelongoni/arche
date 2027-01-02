import Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Count equiprobable outcomes of the two public statements. A deal is specified
by Anna's hand and Clara's card, leaving Ben the complement. -/
namespace Arche.Lessons.Astra.ClaimsShareSecret1.Cards
open Finset CardsPlane

/-- Fixing a line and its three labels leaves all permutations of the four
remaining labels as equally likely completions. -/
def completions (i : Card) (p : Layout) : Finset Layout :=
  univ.filter fun z => ∀ x ∈ line i, z x = p x

def reports (i : Card) (p : Layout) (L : Plane) :=
  (completions i p).filter fun z => announcement z = L

private def idP : Layout := Equiv.refl _
private def total := (completions 0 idP).card
private def hits := (reports 0 idP (announcement idP)).card

private def normal (i : Card) (p : Layout) : Layout ≃ Layout where
  toFun z := ((shift i).trans z).trans ((shift i).trans p).symm
  invFun z := ((shift i).symm.trans z).trans ((shift i).trans p)
  left_inv := by intro z; ext x; simp
  right_inv := by intro z; ext x; simp

private lemma normal_mem (i : Card) (p z : Layout) :
    z ∈ completions i p ↔ normal i p z ∈ completions 0 idP := by
  simp only [completions, mem_filter, mem_univ, true_and]
  constructor
  · intro h x hx
    change ((shift i).trans p).symm (z (shift i x)) = x
    rw [h _ ((move_mem i x).mpr hx)]
    exact ((shift i).trans p).symm_apply_apply x
  · intro h x hx
    have he := h ((shift i).symm x) ((move_mem i _).mp (by simpa))
    change ((shift i).trans p).symm (z (shift i ((shift i).symm x))) = (shift i).symm x at he
    simpa using congrArg ((shift i).trans p) he

private theorem uniform_total (i : Card) (p : Layout) : (completions i p).card = total :=
  card_equiv (normal i p) (normal_mem i p)

private lemma normal_report (i : Card) (p z : Layout) :
    announcement z = announcement p ↔ announcement (normal i p z) = announcement idP := by
  let u := (shift i).trans p
  let v := (shift i).trans z
  have hu : announcement u = announcement p := (shift_sym i).announce p
  have hv : announcement v = announcement z := (shift_sym i).announce z
  rw [←hu,←hv]
  change announcement v = announcement u ↔ announcement (v.trans u.symm) = announcement idP
  constructor
  · intro h
    have hu0 : u.trans u.symm = idP := Equiv.ext fun x => u.symm_apply_apply x
    exact (CardsPlane.rename v u u.symm h).trans (congrArg announcement hu0)
  · intro h
    have e := CardsPlane.rename (v.trans u.symm) idP u h
    have key : (v.trans u.symm).trans u = v := Equiv.ext fun x => u.apply_symm_apply (v x)
    rw [key] at e
    exact e
private theorem uniform_hits (i : Card) (p r : Layout) (h : onLine p i ∈ announcement r) :
    (reports i p (announcement r)).card = hits := by
  obtain ⟨w,hw,he⟩ := compatible p r i h
  have eq : completions i p = completions i w := by
    ext z
    simp only [completions,mem_filter,mem_univ,true_and]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hw x hx]
  unfold reports
  rw [eq,← he]
  apply card_equiv (normal i w)
  intro z
  simp only [reports,mem_filter]
  exact and_congr (normal_mem i w z) (normal_report i w z)

lemma own_line {p z : Layout} {i : Card} (hz : z ∈ completions i p) :
    onLine z i = onLine p i := by
  rw [onLine,onLine]
  ext x
  simp only [mem_map,Equiv.toEmbedding_apply]
  exact exists_congr fun i => and_congr_right fun hi => by rw [(mem_filter.mp hz).2 i hi]

/-- A rule for placing the hand on a line. Only the three specified positions of
the layout are used. The rule can be chosen separately for each hand. -/
structure Rule where
  index : Hand → Card
  layout : Hand → Layout
  valid : ∀ s, s.card = 3 → onLine (layout s) (index s) = s

theorem rule_exists : Nonempty Rule := by
  classical
  have h (s : Hand) : ∃ p : Layout, s.card = 3 → onLine p 0 = s := by
    by_cases hs : s.card = 3
    · obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq (line 0) s ((line_size _).trans hs.symm)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨idP,fun h' => (hs h').elim⟩
  choose p hp using h
  exact ⟨fun _ => 0,p,hp⟩

/-- Count outcomes for a given hand under Clara's observation. A common
deal probability and the common reciprocal completion count cancel. -/
def ways (R : Rule) (c : Card) (L : Plane) (s : Hand) : ℕ :=
  if s.card = 3 ∧ c ∉ s then (reports (R.index s) (R.layout s) L).card else 0

private theorem ways_eq (R : Rule) (c : Card) (p : Layout) (s : Hand) :
    ways R c (announcement p) s = if s ∈ options (announcement p) c then hits else 0 := by
  by_cases hs : s ∈ options (announcement p) c
  · obtain ⟨h,hc⟩ := mem_filter.mp hs
    obtain ⟨i,hi⟩ := (announced _ _).mp h
    have h3 : s.card = 3 := hi ▸ size p i
    rw [ways,ite_eq_left ⟨h3,hc⟩,ite_eq_left hs]
    apply uniform_hits
    rwa [R.valid s h3]
  · rw [ite_eq_right hs,ways]
    split
    · rename_i h
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hc,he⟩ := mem_filter.mp hz
      apply hs
      refine mem_filter.mpr ⟨?_,h.2⟩
      rw [← he]
      exact (announced _ _).mpr ⟨_, (own_line hc).trans (R.valid _ h.1)⟩
    · rfl

private lemma hits_pos : 0 < hits := by
  refine card_pos.mpr ⟨idP, mem_filter.mpr ⟨?_,rfl⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩

/-- Conditional probability of an event on hands, by counting deals and completions
consistent with Clara's card and the public list. Ben announces Clara's own card. -/
noncomputable def probability (R : Rule) (c : Card) (L : Plane) (P : Hand → Prop)
    [DecidablePred P] : ℝ :=
  (∑ s ∈ univ.filter P, (ways R c L s : ℝ)) / ∑ s, (ways R c L s : ℝ)

theorem uniform (R : Rule) (c : Card) (p : Layout) (P : Hand → Prop) [DecidablePred P] :
    probability R c (announcement p) P =
      (((options (announcement p) c).filter P).card : ℝ) / 4 := by
  let S := options (announcement p) c
  have eq (T : Plane) :
      (∑ s ∈ T, (ways R c (announcement p) s : ℝ)) = ((T ∩ S).card : ℝ) * hits := by
    simp only [ways_eq,Nat.cast_ite,Nat.cast_zero,←sum_filter,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul,S]
  have inter : univ.filter P ∩ S = S.filter P := by ext; simp [and_comm]
  have pos : 0 < (hits : ℝ) := by exact_mod_cast hits_pos
  rw [probability,eq,eq,univ_inter,inter,show S.card = 4 from four p c]
  change _ = ((S.filter P).card : ℝ) / 4
  push_cast
  field_simp

def ben (s : Hand) (c : Card) : Hand := (insert c s)ᶜ

private lemma ben_size {s : Hand} {c : Card} (hs : s.card = 3) (hc : c ∉ s) :
    (ben s c).card = 3 := by
  rw [ben,card_compl,card_insert_of_notMem hc,hs]
  decide

private lemma unique_hand {p : Layout} {B : Hand} (hB : B.card = 3)
    {s t : Hand} (hs : s ∈ announcement p) (ht : t ∈ announcement p)
    (ds : Disjoint s B) (dt : Disjoint t B) : s = t := by
  obtain ⟨i,rfl⟩ := (announced _ _).mp hs
  obtain ⟨j,rfl⟩ := (announced _ _).mp ht
  by_cases he : i = j
  · rw [he]
  have h := card_union_add_card_inter (onLine p i) (onLine p j)
  rw [meet he p,size,size] at h
  have sub : onLine p i ∪ onLine p j ⊆ Bᶜ := by
    intro x hx
    exact mem_compl.mpr (Or.elim (mem_union.mp hx)
      (fun hx => disjoint_left.mp ds hx) (fun hx => disjoint_left.mp dt hx))
  have le := card_le_card sub
  rw [card_compl,hB, show Fintype.card Card = 7 by rfl] at le
  omega

/-- For every legal deal and every completion, Ben can recover Anna's hand and
then Clara's card. Anna recovers Ben's hand from Clara's card. Clara's conditional
distribution has exactly four equiprobable hands and fair individual marginals. -/
theorem seven_cards (R : Rule) (s : Hand) (c : Card) (hs : s.card = 3) (hc : c ∉ s)
    (p : Layout) (hp : p ∈ completions (R.index s) (R.layout s)) :
    let B := ben s c
    let L := announcement p
    let T := options L c
    Nonempty Rule ∧
    (∀ i z, (completions i z).Nonempty ∧
      (completions i z).card = (completions (R.index s) (R.layout s)).card) ∧
    B.card = 3 ∧ (∀ t : Hand, t ∈ L ∧ Disjoint t B ↔ t = s) ∧
    (s ∪ B)ᶜ = {c} ∧ (∀ t : Hand, Disjoint s t → (s ∪ t)ᶜ = {c} → t = B) ∧
    T.card = 4 ∧ (∀ t, 0 < ways R c L t ↔ t ∈ T) ∧
    (∀ t ∈ T, probability R c L (fun u => u = t) = 1/4) ∧
    (∀ x, x ≠ c → probability R c L (fun u => x ∈ u) = 1/2) := by
  have ha := (announced p s).mpr ⟨_, (own_line hp).trans (R.valid _ hs)⟩
  have hd : Disjoint s (ben s c) := disjoint_left.mpr fun x hx h =>
    mem_compl.mp h (mem_insert_of_mem hx)
  refine ⟨rule_exists,?_,ben_size hs hc,?_,?_,?_,four p c,?_,?_,?_⟩
  · intro i z
    refine ⟨⟨z,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩,?_⟩
    rw [uniform_total,uniform_total]
  · exact fun t => ⟨fun h => unique_hand (ben_size hs hc) h.1 ha h.2 hd,
      fun h => h.symm ▸ And.intro ha hd⟩
  · ext x
    by_cases e : x = c
    · simp [ben,e,hc]
    · simp [ben,e]
  · intro t ht he
    ext x
    have h : ¬ (x ∈ s ∨ x ∈ t) ↔ x = c := by
      simpa only [mem_compl,mem_union,mem_singleton] using
        (show x ∈ (s ∪ t)ᶜ ↔ x ∈ ({c} : Hand) by rw [he])
    simp only [ben,mem_compl,mem_insert]
    constructor
    · intro hx hn
      rcases hn with e|e
      · exact h.mpr e (.inr hx)
      · exact disjoint_left.mp ht e hx
    · intro hn
      by_contra hx
      exact hn (.inl (h.mp fun hu => hu.elim (fun e => hn (.inr e)) hx))
  · intro t
    rw [ways_eq]
    split <;> simp_all only [hits_pos,lt_self_iff_false]
  · intro t ht
    rw [uniform]
    have eq : ((options (announcement p) c).filter fun u => u = t) = {t} := by
      ext u
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun e => ⟨e.symm ▸ ht,e⟩⟩
    rw [eq,card_singleton,Nat.cast_one]
  · intro x hx
    rw [uniform,two p c x hx.symm]
    norm_num

end Arche.Lessons.Astra.ClaimsShareSecret1.Cards
