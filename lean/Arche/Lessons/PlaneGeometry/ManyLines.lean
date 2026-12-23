import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.ManyLines
-- Local copy of the cited ordinary-line argument for independent compilation.
open Complex
open scoped Classical

def coord (a b x : ℂ) := (x-a)/(b-a)
def line (a b : ℂ) := {x | (coord a b x).im = 0}
def height (a b x : ℂ) := normSq (b-a) * (coord a b x).im^2

lemma recover {a b : ℂ} (h : a ≠ b) (x : ℂ) :
    a + coord a b x * (b-a) = x := by
  rw [coord, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring

lemma onLine {a b x : ℂ} (h : a ≠ b) (hx : x ∈ line a b) :
    a + ((coord a b x).re : ℂ)*(b-a) = x := by
  have e : ((coord a b x).re : ℂ) = coord a b x := by
    apply Complex.ext <;> simp [show (coord a b x).im = 0 from hx]
  rw [e,recover h]

lemma nearer {a b p : ℂ} (h : a ≠ b) (off : (coord a b p).im ≠ 0)
    (x y : ℝ) (ne : x ≠ y) (close : (x-y)^2 ≤ ((coord a b p).re-y)^2) :
    let X := a+(x:ℂ)*(b-a)
    let Y := a+(y:ℂ)*(b-a)
    0 < height Y p X ∧ height Y p X < height a b p := by
  let z := coord a b p
  let u := z-y
  have hi : u.im ≠ 0 := by simpa [u,z] using off
  have hu : u ≠ 0 := by intro e; apply hi; rw [e]; rfl
  have d := sub_ne_zero.mpr h.symm
  have dp : p-(a+(y:ℂ)*(b-a)) = u*(b-a) := by
    unfold u z; linear_combination -recover h p
  have dx : a+(x:ℂ)*(b-a)-(a+(y:ℂ)*(b-a)) = ((x:ℂ)-y)*(b-a) := by ring
  have strict : (x-y)^2 < normSq u := by
    rw [normSq_apply]
    have r : u.re = z.re-y := by simp [u]
    rw [r]; change _ ≤ (z.re-y)^2 at close
    nlinarith [sq_pos_of_ne_zero hi]
  have np := normSq_pos.mpr hu
  have nd := normSq_pos.mpr d
  have pos := mul_pos nd (sq_pos_of_ne_zero off)
  have f : height (a+(y:ℂ)*(b-a)) p (a+(x:ℂ)*(b-a)) =
      height a b p * (x-y)^2 / normSq u := by
    unfold height
    unfold coord at *
    rw [dp, dx, mul_div_mul_right _ _ d, normSq_mul, Complex.div_im]
    have i : u.im = ((p-a)/(b-a)).im := by simp [u,z,coord]
    rw [i]; simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    field_simp; ring
  dsimp only
  rw [f]
  exact ⟨div_pos (mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) np,
    (div_lt_iff₀ np).2 (mul_lt_mul_of_pos_left strict pos)⟩

lemma choosePair (t q : ℝ) (h : t ≠ 0) (k : t ≠ 1) :
    ∃ x ∈ ({0,1,t} : Set ℝ), ∃ y ∈ ({0,1,t} : Set ℝ),
      x ≠ y ∧ (x-y)^2 ≤ (q-y)^2 := by
  have mid (x y z : ℝ) (a : x < y) (b : y < z)
      (hx : x ∈ ({0,1,t} : Set ℝ)) (hy : y ∈ ({0,1,t} : Set ℝ))
      (hz : z ∈ ({0,1,t} : Set ℝ)) :
      ∃ u ∈ ({0,1,t} : Set ℝ), ∃ v ∈ ({0,1,t} : Set ℝ),
        u ≠ v ∧ (u-v)^2 ≤ (q-v)^2 := by
    rcases le_total q y with e|e
    · exact ⟨y,hy,z,hz,b.ne,by nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b.le)]⟩
    · exact ⟨y,hy,x,hx,a.ne',by nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr a.le)]⟩
  rcases h.lt_or_gt with a|a
  · exact mid t 0 1 a zero_lt_one (by simp) (by simp) (by simp)
  rcases k.lt_or_gt with b|b
  · exact mid 0 t 1 a b (by simp) (by simp) (by simp)
  exact mid 0 1 t zero_lt_one b (by simp) (by simp) (by simp)

/-- geo.plane.sylvester-gallai.proof. Noncollinearity is a nonincident triple. -/
theorem ordinary (M : Finset ℂ)
    (nc : ∃ a ∈ M, ∃ b ∈ M, ∃ p ∈ M, p ∉ line a b) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ∀ x ∈ M, x ∈ line a b → x=a ∨ x=b := by
  let H := fun t : ℂ × ℂ × ℂ => height t.1 t.2.1 t.2.2
  let T := (M ×ˢ M ×ˢ M).filter fun t => 0 < H t
  have nonempty : T.Nonempty := by
    obtain ⟨a,ma,b,mb,p,mp,h⟩ := nc
    have d : b ≠ a := by rintro rfl; simp [line,coord] at h
    have e : (coord a b p).im ≠ 0 := h
    exact ⟨(a,b,p), Finset.mem_filter.mpr ⟨by simp [ma,mb,mp],
      mul_pos (normSq_pos.mpr (sub_ne_zero.mpr d)) (sq_pos_of_ne_zero e)⟩⟩
  obtain ⟨⟨a,b,p⟩,ht,minimal⟩ := Finset.exists_min_image T H nonempty
  simp only [T,Finset.mem_filter,Finset.mem_product,H] at ht
  obtain ⟨⟨ma,mb,mp⟩,pos⟩ := ht
  have h : a ≠ b := by rintro rfl; simp [height] at pos
  have off : (coord a b p).im ≠ 0 := by intro e; simp [height,e] at pos
  refine ⟨a,ma,b,mb,h,?_⟩
  intro c mc hc
  by_contra bad
  let t := (coord a b c).re
  let F := fun x : ℝ => a+(x:ℂ)*(b-a)
  have e : F t = c := onLine h hc
  have f : F 0 = a := by simp [F]
  have g : F 1 = b := by simp [F]
  have mem : ∀ x ∈ ({0,1,t} : Set ℝ), F x ∈ M := by
    intro x hx; simp at hx
    rcases hx with rfl|rfl|rfl <;> simp [e,f,g,ma,mb,mc]
  obtain ⟨x,mx,y,my,ne,le⟩ := choosePair t (coord a b p).re
    (fun z => bad (.inl (e.symm.trans ((congrArg F z).trans f))))
    (fun z => bad (.inr (e.symm.trans ((congrArg F z).trans g))))
  have k := nearer h off x y ne le
  exact k.2.not_ge (minimal (F y,p,F x) (Finset.mem_filter.mpr
    ⟨by simp [mem x mx,mem y my,mp],k.1⟩))

def NC (M : Finset ℂ) := ∃ a ∈ M, ∃ b ∈ M, ∃ p ∈ M, p ∉ line a b
def lines (M : Finset ℂ) :=
  ((M ×ˢ M).filter fun z => z.1 ≠ z.2).image fun z => line z.1 z.2

lemma memLines (M : Finset ℂ) (L : Set ℂ) :
    L ∈ lines M ↔ ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ line a b = L := by
  simp [lines]; grind

lemma ends (a b : ℂ) : a ∈ line a b ∧ b ∈ line a b := by
  by_cases h : b=a
  · subst b; simp [line,coord]
  simp [line,coord,div_self (sub_ne_zero.mpr h)]

lemma along {a b x y : ℂ} (h : a ≠ b) (hx : x ∈ line a b)
    (hy : y ∈ line a b) (ne : x ≠ y) : line x y = line a b := by
  let s := (coord a b x).re
  let t := (coord a b y).re
  have ex : a+(s:ℂ)*(b-a)=x := onLine h hx
  have ey : a+(t:ℂ)*(b-a)=y := onLine h hy
  have ts : t-s ≠ 0 := by
    intro e; apply ne; rw [← ex, ← ey, sub_eq_zero.mp e]
  ext z
  have eq : coord x y z = (coord a b z - s) / ((t-s:ℝ):ℂ) := by
    have d := sub_ne_zero.mpr h.symm
    have r := sub_ne_zero.mpr ne.symm
    have u : ((t-s:ℝ):ℂ) ≠ 0 := by exact_mod_cast ts
    unfold coord
    field_simp
    rw [ofReal_sub, ← ex, ← ey]; ring
  change (coord x y z).im = 0 ↔ _
  rw [eq, Complex.div_ofReal_im]
  simp [line,ts]

lemma pencil (M : Finset ℂ) (p a b : ℂ) (ha : a ∈ M) (hb : b ∈ M)
    (h : a ≠ b) (all : ∀ x ∈ M, x ∈ line a b) (out : p ∉ line a b) :
    (lines (insert p M)).card = M.card+1 := by
  have ne (x) (hx : x ∈ M) : p ≠ x := fun e => out (e.symm ▸ all x hx)
  have f : lines (insert p M) = insert (line a b) (M.image (line p)) := by
    ext L; rw [memLines, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨x,hx,y,hy,d,rfl⟩
      rcases Finset.mem_insert.mp hx with rfl|u <;>
        rcases Finset.mem_insert.mp hy with rfl|v
      · contradiction
      · exact .inr ⟨y,v,rfl⟩
      · exact .inr ⟨x,u,along d (ends _ _).2 (ends _ _).1 d.symm⟩
      · exact .inl (along h (all x u) (all y v) d)
    · rintro (rfl|⟨x,hx,rfl⟩)
      · exact ⟨a,by simp [ha],b,by simp [hb],h,rfl⟩
      exact ⟨p,by simp,x,by simp [hx],ne x hx,rfl⟩
  have miss : line a b ∉ M.image (line p) := by
    intro e; obtain ⟨x,_,eq⟩ := Finset.mem_image.mp e
    exact out (eq ▸ (ends p x).1)
  have inj : Set.InjOn (line p) ↑M := by
    intro x hx y hy e
    by_contra d
    have yx : y ∈ line p x := by rw [e]; exact (ends _ _).2
    have k := along (ne x hx) (ends p x).2 yx d
    rw [along h (all x hx) (all y hy) d] at k
    exact out (by rw [k]; exact (ends _ _).1)
  rw [f,Finset.card_insert_of_notMem miss,Finset.card_image_iff.mpr inj]

lemma lower (M : Finset ℂ) (nc : NC M) : M.card ≤ (lines M).card := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    obtain ⟨p,mp,q,mq,d,only⟩ := ordinary M nc
    let T := M.erase p
    have sub : T ⊂ M := Finset.erase_ssubset mp
    have back : insert p T = M := Finset.insert_erase mp
    have count : M.card = T.card+1 := by
      exact back ▸ (Finset.card_insert_of_notMem (show p ∉ T by simp [T]))
    by_cases non : NC T
    · have lt : lines T ⊂ lines M := by
        apply (Finset.ssubset_iff_of_subset _).2
        · refine ⟨line p q,(memLines _ _).2 ⟨p,mp,q,mq,d,rfl⟩,?_⟩
          intro e; obtain ⟨x,hx,y,hy,ne,eq⟩ := (memLines _ _).1 e
          have one (z) (hz : z ∈ T) (onL : z ∈ line x y) : z=q :=
            (only z (sub.1 hz) (eq ▸ onL)).resolve_left (Finset.mem_erase.mp hz).1
          exact ne ((one x hx (ends _ _).1).trans (one y hy (ends _ _).2).symm)
        intro L hl; obtain ⟨x,hx,y,hy,e,rfl⟩ := (memLines _ _).1 hl
        exact (memLines _ _).2 ⟨x,sub.1 hx,y,sub.1 hy,e,rfl⟩
      have := ih T sub non
      have := Finset.card_lt_card lt
      omega
    -- This branch includes the three-point base case.
    have ex : ∃ z ∈ M, z ∉ line p q := by
      by_contra! h
      obtain ⟨x,hx,y,hy,z,hz,e⟩ := nc
      by_cases k : x=y
      · subst y; simp [line,coord] at e
      rw [along d (h x hx) (h y hy) k] at e
      exact e (h z hz)
    obtain ⟨z,mz,off⟩ := ex
    have zp : z ≠ p := by rintro rfl; exact off (ends _ _).1
    have qz : q ≠ z := by rintro rfl; exact off (ends _ _).2
    have qt : q ∈ T := Finset.mem_erase.mpr ⟨d.symm,mq⟩
    have zt : z ∈ T := Finset.mem_erase.mpr ⟨zp,mz⟩
    have out : p ∉ line q z := by
      intro e
      apply off; rw [along qz e (ends _ _).1 d]; exact (ends _ _).2
    have f := pencil T p q z qt zt qz (fun x hx => Classical.byContradiction fun u => non ⟨q,qt,z,zt,x,hx,u⟩) out
    rw [back] at f; omega

/-- x.geo.plane.many-lines.solution. Distinct lines are counted as sets. -/
theorem many (M : Finset ℂ) (nc : NC M) (n : ℕ) (hn : 3 ≤ n) :
    M.card ≤ (lines M).card ∧ ∃ N : Finset ℂ, NC N ∧ N.card=n ∧ (lines N).card=n := by
  refine ⟨lower M nc,?_⟩
  let T := (Finset.range (n-1)).image (fun i : ℕ => (i:ℂ))
  have a : (0:ℂ) ∈ T := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  have b : (1:ℂ) ∈ T := Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by omega),by simp⟩
  have all : ∀ x ∈ T, x ∈ line 0 1 := by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp [line,coord]
  have out : I ∉ line 0 1 := by simp [line,coord]
  have c : T.card=n-1 := by
    unfold T; rw [Finset.card_image_of_injective, Finset.card_range]
    exact fun i j h => by exact_mod_cast h
  refine ⟨insert I T,⟨0,by simp [a],1,by simp [b],I,by simp,out⟩,?_⟩
  rw [pencil T I 0 1 a b zero_ne_one all out,
      Finset.card_insert_of_notMem (fun h => out (all I h))]
  omega
end Arche.Lessons.PlaneGeometry.ManyLines
