import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.OrdinalSets.Ordinals
open ZFSet
universe u
variable {a b x y : ZFSet.{u}}

lemma element (ha : a.IsOrdinal) (hx : x ∈ a) : x.IsOrdinal :=
  ⟨fun _ hy _ hz => ha.mem_trans' hz hy hx,
   fun h k l => ha.mem_trans' h k (ha.mem_trans l hx)⟩

lemma initial (ha : a.IsOrdinal) (ht : x.IsTransitive) (sub : x ⊆ a) :
    x = a ∨ x ∈ a := by
  by_cases h : ∃ z, z ∈ a ∧ z ∉ x
  · let S : Set ZFSet := {z | z ∈ a ∧ z ∉ x}
    have ne : S.Nonempty := h
    let z := mem_wf.min S ne
    have hz : z ∈ a ∧ z ∉ x := mem_wf.min_mem S ne
    have eq : x = z := by
      apply ZFSet.ext
      intro w
      constructor
      · intro hw
        let _ := (isOrdinal_iff_isWellOrder.mp ha).2
        rcases trichotomous_of (Subrel (· ∈ ·) (· ∈ a))
            ⟨w,sub hw⟩ ⟨z,hz.1⟩ with l|l|l
        · exact l
        · exact (hz.2 ((show w = z from congrArg Subtype.val l) ▸ hw)).elim
        · exact (hz.2 (ht w hw l)).elim
      · intro hw
        by_contra hn
        exact mem_wf.not_lt_min S (x := w) ⟨ha.mem_trans hw hz.1, hn⟩ hw
    exact Or.inr (eq.symm ▸ hz.1)
  · exact Or.inl (ZFSet.ext fun w => ⟨fun hw => sub hw,
      fun hw => Classical.byContradiction fun hn => h ⟨w,hw,hn⟩⟩)

lemma tri (ha : a.IsOrdinal) (hb : b.IsOrdinal) : a ∈ b ∨ a = b ∨ b ∈ a := by
  have ht : (a ∩ b).IsTransitive := by
    intro w hw z hz
    obtain ⟨u,v⟩ := ZFSet.mem_inter.mp hw
    exact ZFSet.mem_inter.mpr ⟨ha.mem_trans hz u,hb.mem_trans hz v⟩
  have l := initial ha ht (fun _ hw => (ZFSet.mem_inter.mp hw).1)
  have r := initial hb ht (fun _ hw => (ZFSet.mem_inter.mp hw).2)
  rcases l with l|l <;> rcases r with r|r
  · exact Or.inr (Or.inl (l.symm.trans r))
  · exact Or.inl (l ▸ r)
  · exact Or.inr (Or.inr (r ▸ l))
  · exact (mem_irrefl _ (ZFSet.mem_inter.mpr ⟨l,r⟩)).elim

def Family (s : ZFSet) := ∀ z ∈ s, ZFSet.IsOrdinal z

lemma least (hs : Family x) (ne : ∃ z, z ∈ x) :
    ∃ z ∈ x, ∀ w ∈ x, z = w ∨ z ∈ w := by
  obtain ⟨z,hz⟩ := ne
  suffices ∃ v ∈ x, ∀ w ∈ x, w ∉ v by
    obtain ⟨v,hv,m⟩ := this
    refine ⟨v,hv,fun w hw => ?_⟩
    rcases tri (hs v hv) (hs w hw) with h|h|h
    · exact Or.inr h
    · exact Or.inl h
    · exact (m w hw h).elim
  let S : Set ZFSet := {w | w ∈ z ∧ w ∈ x}
  by_cases h : S.Nonempty
  · have hm : mem_wf.min S h ∈ z ∧ mem_wf.min S h ∈ x := mem_wf.min_mem S h
    exact ⟨_,hm.2,fun w hw hl => mem_wf.not_lt_min S (x := w)
      ⟨(hs z hz).mem_trans hl hm.1,hw⟩ hl⟩
  · exact ⟨z,hz,fun w hw hl => h ⟨w,hl,hw⟩⟩

lemma assemble (hs : Family x) (ht : x.IsTransitive) : x.IsOrdinal :=
  ⟨ht, fun {_ _ w} h k l => (hs w l).mem_trans h k⟩

lemma unionBound (hs : Family x) :
    (⋃₀ x : ZFSet).IsOrdinal ∧ (∀ z ∈ x, z ⊆ ⋃₀ x) ∧
    ∀ b : ZFSet, b.IsOrdinal → (∀ z ∈ x, z ⊆ b) → (⋃₀ x : ZFSet) ⊆ b := by
  constructor
  · apply assemble
    · intro z hz
      obtain ⟨w,hw,k⟩ := ZFSet.mem_sUnion.mp hz
      exact element (hs w hw) k
    · intro z hz v hv
      obtain ⟨w,hw,k⟩ := ZFSet.mem_sUnion.mp hz
      exact ZFSet.mem_sUnion.mpr ⟨w,hw,(hs w hw).mem_trans hv k⟩
  · refine ⟨fun z hz _ hv => ZFSet.mem_sUnion.mpr ⟨z,hz,hv⟩, ?_⟩
    intro b _ h v hv
    obtain ⟨w,hw,k⟩ := ZFSet.mem_sUnion.mp hv
    exact h w hw k

lemma inclusion (ha : a.IsOrdinal) (hb : b.IsOrdinal) : a ⊆ b ↔ a = b ∨ a ∈ b := by
  refine ⟨initial hb ha.isTransitive, ?_⟩
  rintro (rfl|h)
  · exact fun _ hx => hx
  · exact hb.isTransitive _ h

lemma supremum (hs : Family x) :
    (⋃₀ x : ZFSet).IsOrdinal ∧ (∀ z ∈ x, z = ⋃₀ x ∨ z ∈ ⋃₀ x) ∧
    ∀ b : ZFSet, b.IsOrdinal → (∀ z ∈ x, z = b ∨ z ∈ b) → ⋃₀ x = b ∨ ⋃₀ x ∈ b := by
  obtain ⟨hu,upper,leastUpper⟩ := unionBound hs
  exact ⟨hu,fun z hz => (inclusion (hs z hz) hu).mp (upper z hz),
    fun b hb h => (inclusion hu hb).mp
      (leastUpper b hb fun z hz => (inclusion (hs z hz) hb).mpr (h z hz))⟩

variable {W : Type u} [LinearOrder W] [WellFoundedLT W]

def collapse (w : W) : ZFSet.{u} :=
  wellFounded_lt.fix (C := fun _ : W => ZFSet.{u})
    (fun i f => ZFSet.range fun j : {j // j < i} => f j j.property) w

lemma pred (w : W) (x : ZFSet.{u}) :
    x ∈ collapse w ↔ ∃ v < w, collapse v = x := by
  unfold collapse
  rw [WellFounded.fix_eq, ZFSet.mem_range]
  exact ⟨fun ⟨v,h⟩ => ⟨v,v.property,h⟩,fun ⟨v,h,k⟩ => ⟨⟨v,h⟩,k⟩⟩

lemma ord (w : W) : (collapse w).IsOrdinal := by
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    apply assemble
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := (pred w z).mp hz
      exact ih v hv
    · intro z hz y hy
      obtain ⟨v,hv,rfl⟩ := (pred w z).mp hz
      obtain ⟨i,hi,rfl⟩ := (pred v y).mp hy
      exact (pred w _).mpr ⟨i,hi.trans hv,rfl⟩

def Represents (q : ZFSet.{u} × (W → ZFSet.{u})) :=
  q.1.IsOrdinal ∧ (∀ z, z ∈ q.1 ↔ ∃ w, q.2 w = z) ∧
  Function.Injective q.2 ∧ ∀ v w, v < w → q.2 v ∈ q.2 w

lemma representation (W : Type u) [LinearOrder W] [WellFoundedLT W] :
    ∃! q : ZFSet.{u} × (W → ZFSet.{u}), Represents q := by
  let f := collapse (W := W)
  have ho : (ZFSet.range f).IsOrdinal := by
    apply assemble
    · intro z hz
      obtain ⟨w,rfl⟩ := ZFSet.mem_range.mp hz
      exact ord w
    · intro z hz y hy
      obtain ⟨w,rfl⟩ := ZFSet.mem_range.mp hz
      obtain ⟨v,_,rfl⟩ := (pred w y).mp hy
      exact ZFSet.mem_range.mpr ⟨v,rfl⟩
  have preserve : ∀ v w, v < w → f v ∈ f w :=
    fun v w h => (pred w _).mpr ⟨v,h,rfl⟩
  have inj : Function.Injective f := by
    intro v w h
    rcases lt_trichotomy v w with l|l|l
    · exact (mem_irrefl _ (h ▸ preserve v w l : f w ∈ f w)).elim
    · exact l
    · exact (mem_irrefl _ (h ▸ preserve w v l : f w ∈ f w)).elim
  refine ⟨⟨ZFSet.range f,f⟩, ⟨ho,fun _ => ZFSet.mem_range,inj,preserve⟩, ?_⟩
  rintro ⟨b,g⟩ ⟨hb,sur,_,mono⟩
  change ∀ z, z ∈ b ↔ ∃ w, g w = z at sur
  change ∀ v w, v < w → g v ∈ g w at mono
  have eq : g = f := by
    funext w
    induction w using WellFoundedLT.induction with
    | ind w ih =>
      apply ZFSet.ext
      intro z
      rw [show f w = collapse w from rfl, pred]
      constructor
      · intro hz
        obtain ⟨v,rfl⟩ := (sur z).mp (hb.mem_trans hz ((sur _).mpr ⟨w,rfl⟩))
        rcases lt_trichotomy v w with l|rfl|l
        · exact ⟨v,l,(ih v l).symm⟩
        · exact (mem_irrefl _ hz).elim
        · exact (mem_asymm hz (mono w v l)).elim
      · rintro ⟨v,l,rfl⟩
        change f v ∈ g w
        rw [← ih v l]
        exact mono v w l
  subst g
  exact Prod.ext (ZFSet.ext fun z => (sur z).trans ZFSet.mem_range.symm) rfl

/-- logic.sets.ordinals.proof. Membership, exclusive comparison, minima, unions and collapse. -/
theorem ordinals :
    (∀ a x : ZFSet.{u}, a.IsOrdinal → x ∈ a → x.IsOrdinal) ∧
    (∀ a b : ZFSet.{u}, a.IsOrdinal → b.IsOrdinal →
      (a ∈ b ∨ a = b ∨ b ∈ a) ∧ (a ∈ b → a ≠ b ∧ b ∉ a) ∧ (b ∈ a → a ≠ b)) ∧
    (∀ s : ZFSet.{u}, Family s → (∃ z, z ∈ s) → ∃ z ∈ s, ∀ w ∈ s, z = w ∨ z ∈ w) ∧
    (∀ s : ZFSet.{u}, Family s → (⋃₀ s : ZFSet).IsOrdinal ∧ (∀ z ∈ s, z = ⋃₀ s ∨ z ∈ ⋃₀ s) ∧
      ∀ b : ZFSet, b.IsOrdinal → (∀ z ∈ s, z = b ∨ z ∈ b) → ⋃₀ s = b ∨ ⋃₀ s ∈ b) ∧
    ∀ (T : Type u) [LinearOrder T] [WellFoundedLT T],
      ∃! q : ZFSet.{u} × (T → ZFSet.{u}), Represents q := by
  refine ⟨fun _ _ => element, ?_, fun _ => least, fun _ => supremum, representation⟩
  intro a b ha hb
  exact ⟨tri ha hb,fun h => ⟨by rintro rfl; exact mem_irrefl _ h,mem_asymm h⟩,
    fun h => by rintro rfl; exact mem_irrefl _ h⟩

