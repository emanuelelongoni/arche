import Arche.Lessons.GeoCoordinates.Translations

/-! Step 5 of geo.coordinates.scalars.proof: if (D2) holds, there is a dilatation with a given
fixed point `o` that sends a point `q` to a given point `q'` of the line `oq`. -/

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane
variable {P : Type*} {A : AffinePlane P} {l m n : Set P} {o q q' r s u x : P}


variable (A) in
open Classical in
/-- The common point `f(s)` of `os` and the parallel to `qs` through `q'`. -/
noncomputable def G (o q q' s : P) : P :=
  if h : ∃ x, x ∈ A.ln o s ∧ x ∈ A.pl (A.ln q s) q' then h.choose else s

lemma G_spec (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (oq : q ≠ o) (hs : s ∉ l) (q' : P) :
    A.G o q q' s ∈ A.ln o s ∧ A.G o q q' s ∈ A.pl (A.ln q s) q' := by
  have os := ne_of ho hs
  have qs := ne_of hq hs
  have hk := ln_line (A := A) qs
  have ex : ∃ x, x ∈ A.ln o s ∧ x ∈ A.pl (A.ln q s) q' := meet fun h => by
    have e := (par_trans (ln_line os) (pl_line hk q') hk h (pl_par hk q')).eq
      (ln_right os) (ln_right qs)
    exact hs (ln_eq hl oq hq ho ▸ ln_eq hk oq (ln_left qs) (e ▸ ln_left os) ▸ ln_right qs)
  unfold G; rw [dite_eq_left ex]; exact ex.choose_spec

lemma G_ne (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hs : s ∉ l) : A.G o q q' s ≠ o := fun e => by
  have qs := ne_of hq hs
  have hk := ln_line (A := A) qs
  have h := (G_spec hl ho hq oq hs q').2
  rw [e] at h
  have a := (ln_eq (pl_line hk q') oq' (pl_mem hk q') h).symm.trans (ln_eq hl oq' hq' ho)
  have b := (pl_par hk q').eq (a ▸ hq) (ln_left qs)
  exact hs (by rw [← a, b]; exact ln_right qs)

/-- A point of `os` that is not `o` lies outside `l`. -/
lemma ray_off (hl : l ∈ A.lines) (ho : o ∈ l) (hs : s ∉ l) (h : x ∈ A.ln o s) (n : x ≠ o) :
    x ∉ l := fun k => n (one (ln_line (ne_of ho hs)) hl
  (fun e => hs (e ▸ ln_right (ne_of ho hs))) h k (ln_left (ne_of ho hs)) ho)

lemma G_par (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hs : s ∉ l) : Par (A.ln q' (A.G o q q' s)) (A.ln q s) := by
  have hk := ln_line (A := A) (ne_of hq hs)
  have h := G_spec hl ho hq oq hs q'
  have off := ray_off hl ho hs h.1 (G_ne hl ho hq hq' oq oq' hs)
  rw [ln_eq (pl_line hk q') (ne_of hq' off) (pl_mem hk q') h.2]
  exact pl_par hk q'

lemma G_eq (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hs : s ∉ l) (a : x ∈ A.ln o s) (b : Par (A.ln q' x) (A.ln q s)) :
    A.G o q q' s = x := by
  have os := ne_of ho hs
  have qs := ne_of hq hs
  have hk := ln_line (A := A) qs
  have q'x : q' ≠ x := by
    rintro rfl
    exact ray_off hl ho hs a oq' hq'
  have c := G_spec hl ho hq oq hs q'
  rw [pl_eq hk (ln_line q'x) (ln_left q'x) b] at c
  refine one (ln_line os) (ln_line q'x) (fun e => ?_) c.1 c.2 a (ln_right q'x)
  have e' := (e ▸ b : Par (A.ln o s) (A.ln q s)).eq (ln_right os) (ln_right qs)
  exact hs (ln_eq hl oq hq ho ▸ ln_eq hk oq (ln_left qs) (e' ▸ ln_left os) ▸ ln_right qs)

lemma G_shift [D2 A] (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hs : s ∉ l) (hu : u ∉ l) (su : s ≠ u) : A.G o q q' s ≠ A.G o q q' u ∧
      Par (A.ln (A.G o q q' s) (A.G o q q' u)) (A.ln s u) := by
  have os := ne_of ho hs
  have ou := ne_of ho hu
  have qs := ne_of hq hs
  have qu := ne_of hq hu
  have fs := (G_spec hl ho hq oq hs q').1
  have fu := (G_spec hl ho hq oq hu q').1
  have ns := G_ne hl ho hq hq' oq oq' hs
  have nu := G_ne hl ho hq hq' oq oq' hu
  have ps := G_par hl ho hq hq' oq oq' hs
  have pu := G_par hl ho hq hq' oq oq' hu
  by_cases e : A.ln o s = A.ln o u
  · have eq : A.ln s u = A.ln o s := ln_eq (ln_line os) su (ln_right os) (e ▸ ln_right ou)
    have ne : A.G o q q' s ≠ A.G o q q' u := fun k => by
      rw [← k] at pu
      have c := (par_trans (ln_line qs) (ln_line (ne_of hq' (ray_off hl ho hs fs ns)))
        (ln_line qu) ps.symm pu).eq (ln_left qs) (ln_left qu)
      have d := ln_eq (ln_line qs) su (ln_right qs) (c ▸ ln_right qu)
      exact ray_off hl ho hs (eq ▸ d ▸ ln_left qs) oq hq
    refine ⟨ne, ?_⟩
    rw [ln_eq (ln_line os) ne fs (e ▸ fu), eq]
    exact Par.refl _
  · refine ⟨fun k => ns (one (ln_line os) (ln_line ou) e fs (k ▸ fu) (ln_left os) (ln_left ou)),
      ?_⟩
    exact (D2.out o l hl _ (ln_line os) _ (ln_line ou) (fun k => hs (k ▸ ln_right os))
      (fun k => hu (k ▸ ln_right ou)) e ho (ln_left os) (ln_left ou) q hq q' hq' s (ln_right os)
      _ fs u (ln_right ou) _ fu oq oq' os.symm ns ou.symm nu ps.symm pu.symm).symm

lemma G_back (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hs : s ∉ l) : A.G o q' q (A.G o q q' s) = s := by
  have h := (G_spec hl ho hq oq hs q').1
  have n := G_ne hl ho hq hq' oq oq' hs
  refine G_eq hl ho hq' hq oq' oq (ray_off hl ho hs h n) ?_
    (G_par hl ho hq hq' oq oq' hs).symm
  rw [ln_eq (ln_line (ne_of ho hs)) n.symm (ln_left (ne_of ho hs)) h]
  exact ln_right (ne_of ho hs)

lemma G_agree [D2 A] (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l) (oq : q ≠ o)
    (oq' : q' ≠ o) (hr : r ∉ l) : A.G o r (A.G o q q' r) q = q' ∧
      ∀ s, s ∉ l → s ∉ A.ln o r → A.G o q q' s = A.G o r (A.G o q q' r) s := by
  have or' := ne_of ho hr
  have h := (G_spec hl ho hq oq hr q').1
  have n := G_ne hl ho hq hq' oq oq' hr
  have hm := ln_line (A := A) or'
  have qm : q ∉ A.ln o r := fun k => ray_off hl ho hr k oq hq
  constructor
  · refine G_eq hm (ln_left or') (ln_right or') h or'.symm n qm ?_ ?_
    · rw [ln_eq hl oq.symm ho hq]; exact hq'
    · rw [ln_comm, ln_comm r]; exact G_par hl ho hq hq' oq oq' hr
  · intro s sl sm
    exact (G_eq hm (ln_left or') (ln_right or') h or'.symm n sm (G_spec hl ho hq oq sl q').1
      (G_shift hl ho hq hq' oq oq' hr sl (ne_of (ln_right or') sm)).2).symm

lemma third_line (o : P) (l m : Set P) : ∃ n ∈ A.lines, o ∈ n ∧ n ≠ l ∧ n ≠ m := by
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc, oa, ob, oc⟩ := three_lines (A := A) o
  by_contra k; push Not at k
  by_cases e : a = l
  · exact bc ((k b hb ob (e ▸ ab.symm)).trans (k c hc oc (e ▸ ac.symm)).symm)
  · have am := k a ha oa e
    by_cases f : b = l
    · exact ac (am.trans (k c hc oc fun h => bc (f.trans h.symm)).symm)
    · exact ab (am.trans (k b hb ob f).symm)

lemma other_on (hn : n ∈ A.lines) (o : P) : ∃ v ∈ n, v ≠ o := by
  obtain ⟨a, ha, b, hb, ab⟩ := two_points hn
  by_cases e : a = o
  · exact ⟨b, hb, fun k => ab (e.trans k.symm)⟩
  · exact ⟨a, ha, e⟩

/-- Step 5. Only (D2) is used here. -/
lemma exists_stretch [D2 A] (hl : l ∈ A.lines) (ho : o ∈ l) (hq : q ∈ l) (hq' : q' ∈ l)
    (oq : q ≠ o) (oq' : q' ≠ o) : ∃ σ, A.IsDil σ ∧ σ o = o ∧ σ q = q' := by
  classical
  obtain ⟨r, hr⟩ := off hl
  have or' := ne_of ho hr
  have hm := ln_line (A := A) or'
  have om := ln_left (A := A) or'
  have rm := ln_right (A := A) or'
  have rm' := (G_spec hl ho hq oq hr q').1
  have ro' := G_ne hl ho hq hq' oq oq' hr
  obtain ⟨gq, fg⟩ := G_agree hl ho hq hq' oq oq' hr
  have ml : A.ln o r ≠ l := fun e => hr (e ▸ rm)
  generalize A.G o q q' r = r' at *
  generalize A.ln o r = m at *
  have ro := or'.symm
  have dis : ∀ z ∈ l, z ≠ o → z ∉ m := fun z a b c => b (one hm hl ml c a om ho)
  -- the second map keeps `l` without `o`
  have keep : ∀ {a b}, a ∈ m → b ∈ m → a ≠ o → b ≠ o → ∀ s ∈ l, s ≠ o →
      A.G o a b s ∈ l ∧ A.G o a b s ≠ o := fun {a b} ha hb ao bo s sl so => by
    have := (G_spec hm om ha ao (dis s sl so) b).1
    rw [ln_eq hl so.symm ho sl] at this
    exact ⟨this, G_ne hm om ha hb ao bo (dis s sl so)⟩
  have out : ∀ {a b}, a ∈ l → b ∈ l → a ≠ o → b ≠ o → ∀ s, s ∉ l → A.G o a b s ∉ l :=
    fun {a b} ha hb ao bo s sl =>
      ray_off hl ho sl (G_spec hl ho ha ao sl b).1 (G_ne hl ho ha hb ao bo sl)
  let f : P → P → P → P → P → P := fun a b c d s =>
    if s = o then o else if s ∈ l then A.G o c d s else A.G o a b s
  have inv : ∀ {a b c d}, a ∈ l → b ∈ l → a ≠ o → b ≠ o → c ∈ m → d ∈ m → c ≠ o → d ≠ o →
      ∀ s, f b a d c (f a b c d s) = s := by
    intro a b c d ha hb ao bo hc hd co do' s
    by_cases so : s = o
    · simp [f, so]
    by_cases sl : s ∈ l
    · have k := keep hc hd co do' s sl so
      simp only [f, so, sl, k.1, k.2, ite_true, ite_false]
      exact G_back hm om hc hd co do' (dis s sl so)
    · have k := out ha hb ao bo s sl
      have k' : A.G o a b s ≠ o := G_ne hl ho ha hb ao bo sl
      simp only [f, so, sl, k, k', ite_false]
      exact G_back hl ho ha hb ao bo sl
  let σ : Equiv.Perm P := ⟨f q q' r r', f q' q r' r, inv hq hq' oq oq' rm rm' ro ro',
    inv hq' hq oq' oq rm' rm ro' ro⟩
  have σo : σ o = o := by change f q q' r r' o = o; simp [f]
  have fr : ∀ s, s ∉ l → σ s = A.G o q q' s := fun s h => by
    change f q q' r r' s = _
    simp [f, h, (ne_of ho h).symm]
  have gl : ∀ s, s ∈ l → s ≠ o → σ s = A.G o r r' s := fun s h k => by
    change f q q' r r' s = _
    simp [f, h, k]
  have gm : ∀ s, s ∉ m → σ s = A.G o r r' s := fun s h => by
    by_cases k : s ∈ l
    · exact gl s k (by rintro rfl; exact h om)
    · rw [fr s k, fg s k h]
  -- each line through `o` is mapped into itself
  have rays : ∀ s, o ≠ s → σ s ∈ A.ln o s ∧ σ s ≠ o := fun s os => by
    by_cases k : s ∈ l
    · have := keep rm rm' ro ro' s k os.symm
      rw [gl s k os.symm, ln_eq hl os ho k]; exact this
    · rw [fr s k]; exact ⟨(G_spec hl ho hq oq k q').1, G_ne hl ho hq hq' oq oq' k⟩
  have centre : ∀ s, o ≠ s → Par (A.ln (σ o) (σ s)) (A.ln o s) := fun s os => by
    rw [σo, ln_eq (ln_line os) (rays s os).2.symm (ln_left os) (rays s os).1]; exact Par.refl _
  have c1 : ∀ s u, s ≠ u → s ∉ l → u ∉ l → Par (A.ln (σ s) (σ u)) (A.ln s u) :=
    fun s u su a b => by rw [fr s a, fr u b]; exact (G_shift hl ho hq hq' oq oq' a b su).2
  have c2 : ∀ s u, s ≠ u → s ∉ m → u ∉ m → Par (A.ln (σ s) (σ u)) (A.ln s u) :=
    fun s u su a b => by rw [gm s a, gm u b]; exact (G_shift hm om rm rm' ro ro' a b su).2
  have mixed : ∀ s ∈ l, s ≠ o → ∀ u ∈ m, u ≠ o → Par (A.ln (σ s) (σ u)) (A.ln s u) := by
    intro s sl so u um uo
    -- a third line through `o`
    obtain ⟨n, hn, on, nl, nm⟩ : ∃ n ∈ A.lines, o ∈ n ∧ n ≠ l ∧ n ≠ m := third_line o l m
    obtain ⟨v, vn, vo⟩ : ∃ v ∈ n, v ≠ o := other_on hn o
    have vl : v ∉ l := fun k => vo (one hn hl nl vn k on ho)
    have vm : v ∉ m := fun k => vo (one hn hm nm vn k on om)
    have ul : u ∉ l := fun k => dis u k uo um
    have R := fun z (h : z ≠ o) => rays z h.symm
    exact (D2.out o n hn l hl m hm nl nm (Ne.symm ml) on ho om v vn _
      (ln_eq hn vo.symm on vn ▸ (R v vo).1) s sl _ (ln_eq hl so.symm ho sl ▸ (R s so).1)
      u um _ (ln_eq hm uo.symm om um ▸ (R u uo).1) vo (R v vo).2 so (R s so).2 uo (R u uo).2
      (c2 v s (ne_of sl vl).symm vm (dis s sl so)).symm
      (c1 v u (ne_of um vm).symm vl ul).symm).symm
  refine ⟨σ, fun s u su => ?_, σo, (gl q hq oq).trans gq⟩
  by_cases so : s = o
  · rw [so]; exact centre u fun k => su (so.trans k)
  by_cases uo : u = o
  · rw [uo, ln_comm, ln_comm s]; exact centre s (Ne.symm so)
  by_cases a : s ∈ l <;> by_cases b : u ∈ l
  · exact c2 s u su (dis s a so) (dis u b uo)
  · by_cases c : u ∈ m
    · exact mixed s a so u c uo
    · exact c2 s u su (dis s a so) c
  · by_cases c : s ∈ m
    · rw [ln_comm, ln_comm s]; exact mixed u b uo s c so
    · exact c2 s u su c (dis u b uo)
  · exact c1 s u su a b

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane
