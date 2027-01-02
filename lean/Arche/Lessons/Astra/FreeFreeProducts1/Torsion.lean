import Mathlib
open Monoid Monoid.CoprodI
namespace Arche.Lessons.Astra.FreeFreeProducts1.Torsion
open scoped Classical
noncomputable section
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
abbrev L (G : ι → Type*) := List (Σ i, G i)
def letters (x : CoprodI G) : L G := (Word.equiv x).toList
def val (l : L G) : CoprodI G := (l.map fun a => of a.snd).prod
def Red (l : L G) := (∀ a ∈ l, a.snd ≠ 1) ∧ l.IsChain (fun a b => a.fst ≠ b.fst)
lemma red (x : CoprodI G) : Red (letters x) :=
  ⟨(Word.equiv x).ne_one, (Word.equiv x).chain_ne⟩
@[simp] lemma back (x : CoprodI G) : val (letters x) = x := Word.equiv.symm_apply_apply x
lemma normal {l : L G} (h : Red l) : letters (val l) = l :=
  congrArg Word.toList (Word.equiv.apply_symm_apply ⟨l,h.1,h.2⟩)
@[simp] lemma nil : letters (1 : CoprodI G) = [] :=
  normal (l := []) (by simp [Red])
@[simp] lemma app (a b : L G) : val (a ++ b) = val a * val b := by simp [val]
@[simp] lemma single (i : ι) (g : G i) : val [⟨i,g⟩] = of g := by simp [val]

def Edge (a b : L G) := ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, x.fst ≠ y.fst
lemma splitRed (a b : L G) : Red (a ++ b) ↔ Red a ∧ Red b ∧ Edge a b := by
  simp only [Red, List.isChain_append, List.mem_append, Edge]
  grind
lemma oneRed {i : ι} {g : G i} (h : g ≠ 1) : Red [⟨i,g⟩] := by simp [Red,h]
lemma shrink {l : L G} {i : ι} {h : G i} (r : Red (l ++ [⟨i,h⟩])) (g : G i) :
    (letters (val (l ++ [⟨i,h⟩]) * of g)).length ≤ l.length + 1 := by
  obtain ⟨hl,_,he⟩ := (splitRed ..).mp r
  rw [app, single, mul_assoc, ← map_mul]
  by_cases e : h * g = 1
  · simp [e, normal hl]
  have hr : Red (l ++ [⟨i,h*g⟩]) :=
    (splitRed ..).mpr ⟨hl,oneRed e,by simpa [Edge] using he⟩
  rw [← single i (h*g), ← app, normal hr]
  simp

def Cyclic (x : CoprodI G) :=
  (letters x).length ≤ 1 ∨ Edge (letters x) (letters x)

lemma shorten (x : CoprodI G) (h : ¬ Cyclic x) :
    ∃ a : CoprodI G, (letters (a⁻¹ * x * a)).length < (letters x).length := by
  unfold Cyclic at h
  have r := red x
  have e := back x
  generalize letters x = l at *
  cases l with
  | nil => simp at h
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil => simp at h
    | append_singleton t b _ =>
      obtain ⟨i,g⟩ := a
      obtain ⟨j,f⟩ := b
      have eq : j = i := by
        apply not_not.mp
        intro hn
        apply h
        right
        change Edge ((⟨i,g⟩ :: t) ++ [⟨j,f⟩]) _
        unfold Edge
        rw [List.getLast?_append]
        simp [hn]
      subst j
      refine ⟨of g, ?_⟩
      have hr : Red (t ++ [⟨i,f⟩]) := ((splitRed [⟨i,g⟩] _).mp r).2.1
      rw [← e]
      change (letters ((of g)⁻¹ * val ([⟨i,g⟩] ++ (t ++ [⟨i,f⟩])) * of g)).length < _
      rw [app, single, inv_mul_cancel_left]
      simpa using Nat.lt_succ_of_le (shrink hr g)

lemma reduce (x : CoprodI G) :
    ∃ u c : CoprodI G, x = u * c * u⁻¹ ∧ Cyclic c ∧ (letters c).length ≤ (letters x).length := by
  by_cases h : Cyclic x
  · exact ⟨1,x,by simp,h,le_rfl⟩
  obtain ⟨a,ha⟩ := shorten x h
  obtain ⟨u,c,he,hc,hl⟩ := reduce (a⁻¹ * x * a)
  refine ⟨a*u,c,?_,hc,hl.trans ha.le⟩
  calc x = a * (a⁻¹ * x * a) * a⁻¹ := by group
       _ = _ := by rw [he]; group
termination_by (letters x).length

lemma powers (c : CoprodI G) (hc : Cyclic c) (hk : 2 ≤ (letters c).length) :
    (∀ n : ℕ, letters (c ^ n) = (List.replicate n (letters c)).flatten ∧
      (letters (c ^ n)).length = n * (letters c).length) ∧ ¬ IsOfFinOrder c := by
  have he := hc.resolve_left (by omega)
  have hn : letters c ≠ [] := by intro e; simp [e] at hk
  have allPow (n : ℕ) : letters (c ^ n) = (List.replicate n (letters c)).flatten ∧
      (letters (c ^ n)).length = n * (letters c).length ∧ Edge (letters (c ^ n)) (letters c) := by
    induction n with
    | zero => simp [Edge]
    | succ n ih =>
      have hr := (splitRed ..).mpr ⟨red (c^n), red c, ih.2.2⟩
      have hh := normal hr
      rw [app, back, back, ← pow_succ] at hh
      rw [hh]
      refine ⟨by rw [ih.1,List.replicate_succ']; simp, by rw [List.length_append,ih.2.1,Nat.succ_mul], ?_⟩
      unfold Edge
      rw [List.getLast?_append,List.getLast?_eq_some_getLast hn]
      simpa [Edge,List.getLast?_eq_some_getLast hn] using he
  refine ⟨fun n => ⟨(allPow n).1,(allPow n).2.1⟩,fun h => ?_⟩
  have hp := Nat.mul_pos h.orderOf_pos (show 0 < (letters c).length by omega)
  rw [← (allPow _).2.1,pow_orderOf_eq_one,nil] at hp
  simp at hp

lemma conjugate (u x : CoprodI G) : orderOf (u*x*u⁻¹) = orderOf x :=
  orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective x

lemma factor (x : CoprodI G) (hx : x ≠ 1) :
    IsOfFinOrder x ↔ ∃ (i : ι) (g : G i) (u : CoprodI G),
      g ≠ 1 ∧ IsOfFinOrder g ∧ x = u * of g * u⁻¹ ∧ orderOf x = orderOf g := by
  constructor
  · intro h
    obtain ⟨u,c,e,hc,_⟩ := reduce x
    have ht : orderOf x = orderOf c := by rw [e,conjugate]
    have hl : (letters c).length < 2 := by
      by_contra! h2
      exact (powers c hc h2).2 (orderOf_pos_iff.mp (ht ▸ h.orderOf_pos))
    have hr := red c
    have hb := back c
    generalize letters c = l at hr hb hl
    cases l with
    | nil =>
      change 1 = c at hb
      simp [← hb] at e
      exact (hx e).elim
    | cons a t =>
      obtain ⟨i,g⟩ := a
      have emp : t = [] := by cases t <;> simp_all only [List.length_cons,List.length_nil]; omega
      subst t
      rw [single] at hb
      rw [← hb,orderOf_injective _ (of_injective i)] at ht
      exact ⟨i,g,u,hr.1 _ (by exact List.mem_cons_self),orderOf_pos_iff.mp (ht ▸ h.orderOf_pos),
        by rw [hb,e],ht⟩
  · rintro ⟨i,g,u,_,hg,_,ho⟩
    exact orderOf_pos_iff.mp (ho.symm ▸ hg.orderOf_pos)

lemma offCenter (z : CoprodI G) {a : Σ i, G i} {t : L G} (e : letters z = a :: t)
    {j : ι} (h : G j) (hh : h ≠ 1) (hj : j ≠ a.fst) : z ∉ Subgroup.center (CoprodI G) := by
  intro hcen
  have he : Edge [⟨j,h⟩] (letters z) := by simp [Edge,e,hj]
  have hl := normal ((splitRed ..).mpr ⟨oneRed hh,red z,he⟩)
  rw [app,single,back,Subgroup.mem_center_iff.mp hcen] at hl
  by_cases hr : Edge (letters z) [⟨j,h⟩]
  · have hs := normal ((splitRed ..).mpr ⟨red z,oneRed hh,hr⟩)
    rw [app,back,single,hl,e] at hs
    exact hj (congrArg Sigma.fst (List.cons.inj hs).1)
  have short : (letters (z * of h)).length ≤ (letters z).length := by
    have r := red z
    have b := back z
    generalize letters z = l at hr r b ⊢
    clear e hl he
    induction l using List.reverseRecOn with
    | nil => simp [Edge] at hr
    | append_singleton l y _ =>
      obtain ⟨i,g⟩ := y
      have ei : i = j := by simpa [Edge,List.getLast?_append] using hr
      subst i
      rw [← b]
      simpa using shrink r h
  simp [hl] at short

lemma pair {i j : ι} (hij : i ≠ j) (g : G i) (h : G j) (hg : g ≠ 1) (hh : h ≠ 1) :
    ¬ IsOfFinOrder (of g * of h) ∧ Infinite (CoprodI G) ∧ Subgroup.center (CoprodI G) = ⊥ := by
  have he : Edge [⟨i,g⟩] [⟨j,h⟩] := by simp [Edge,hij]
  have hn := normal ((splitRed ..).mpr ⟨oneRed hg,oneRed hh,he⟩)
  rw [app,single,single] at hn
  have ho : ¬ IsOfFinOrder (of g * of h) :=
    (powers _ (Or.inr (by rw [hn]; simp [Edge,hij.symm])) (by simp [hn])).2
  refine ⟨ho, ⟨fun hf => ho (isOfFinOrder_of_finite _)⟩, eq_bot_iff.mpr ?_⟩
  intro z hz
  change z = 1
  cases e : letters z with
  | nil => rw [← back z,e]; rfl
  | cons a t =>
    by_cases hi : i = a.fst
    · exact (offCenter z e h hh (hi ▸ hij.symm) hz).elim
    · exact (offCenter z e g hg hi hz).elim

theorem certificate (G : ι → Type*) [∀ i, Group (G i)] :
    (∀ x : CoprodI G, ∃ u c : CoprodI G, x = u * c * u⁻¹ ∧ Cyclic c ∧
      (letters c).length ≤ (letters x).length) ∧
    (∀ c : CoprodI G, Cyclic c → 2 ≤ (letters c).length →
      (∀ n : ℕ, letters (c ^ n) = (List.replicate n (letters c)).flatten ∧
        (letters (c ^ n)).length = n * (letters c).length) ∧ ¬ IsOfFinOrder c) ∧
    orderOf (1 : CoprodI G) = 1 ∧
    (∀ (i : ι) (g : G i) (u : CoprodI G), orderOf (u * of g * u⁻¹) = orderOf g) ∧
    (∀ x : CoprodI G, x ≠ 1 → (IsOfFinOrder x ↔ ∃ (i : ι) (g : G i) (u : CoprodI G),
      g ≠ 1 ∧ IsOfFinOrder g ∧ x = u * of g * u⁻¹ ∧ orderOf x = orderOf g)) ∧
    (∀ {i j : ι}, i ≠ j → ∀ (g : G i) (h : G j), g ≠ 1 → h ≠ 1 →
      ¬ IsOfFinOrder (of g * of h) ∧ Infinite (CoprodI G) ∧ Subgroup.center (CoprodI G) = ⊥) :=
  ⟨reduce,powers,orderOf_one,fun i g u => (conjugate u (of g)).trans
    (orderOf_injective _ (of_injective i) g),factor,fun {_ _} => pair⟩

end
end Arche.Lessons.Astra.FreeFreeProducts1.Torsion
