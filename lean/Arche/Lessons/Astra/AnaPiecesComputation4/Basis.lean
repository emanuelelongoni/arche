import Mathlib

noncomputable section

namespace Arche.Lessons.Astra.AnaPiecesComputation4.Basis

abbrev Plane := ℝ × ℝ
abbrev Data := ℤ → ℤ → ℝ

def square (m : ℤ) := Set.Icc (0:ℝ) (m:ℝ) ×ˢ Set.Icc (0:ℝ) (m:ℝ)

def edge (m : ℤ) (z : Plane) := z.1 = 0 ∨ z.1 = m ∨ z.2 = 0 ∨ z.2 = m

def flip (f : Plane → ℝ) (z : Plane) := f (z.2,z.1)

def node (f : Plane → ℝ) (i j : ℤ) := f (i,j)

/-- On the lower triangle of a unit cell. Use the transposed version on the upper. -/
def Aff (f : Plane → ℝ) (i j : ℤ) :=
  ∃ a b c : ℝ, ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
    f (i+x,j+y) = a + b*x + c*y

def V (m : ℤ) (f : Plane → ℝ) :=
  ContinuousOn f (square m) ∧ (∀ z ∈ square m, edge m z → f z = 0) ∧
  ∀ i j : ℤ, 0 ≤ i → i < m → 0 ≤ j → j < m → Aff f i j ∧ Aff (flip f) j i

def Cell (f : Plane → ℝ) (i j : ℤ) :=
  ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
    f (i+x,j+y) = (1-x)*node f i j + (x-y)*node f (i+1) j + y*node f (i+1) (j+1)

lemma affine_iff (f : Plane → ℝ) (i j : ℤ) : Aff f i j ↔ Cell f i j := by
  constructor
  · rintro ⟨a,b,c,h⟩ x y hy hxy hx
    have e₀ := h 0 0 le_rfl le_rfl zero_le_one
    have e₁ := h 1 0 le_rfl zero_le_one le_rfl
    have e₂ := h 1 1 zero_le_one le_rfl le_rfl
    simp only [add_zero] at e₀ e₁
    rw [h x y hy hxy hx]
    unfold node
    push_cast
    rw [e₀,e₁,e₂]
    ring
  · intro h
    refine ⟨node f i j, node f (i+1) j - node f i j,
      node f (i+1) (j+1) - node f (i+1) j, fun x y hy hxy hx => ?_⟩
    rw [h x y hy hxy hx]
    ring

/-- The support hexagon is cut out by |a|, |b| and |a-b| ≤ 1. -/
def tent (a b : ℝ) := max 0 (1 - (max 0 (max a b) - min 0 (min a b)))

def phi (p q : ℤ) (z : Plane) := tent (z.1-p) (z.2-q)

lemma symm (a b : ℝ) : tent a b = tent b a := by
  unfold tent
  rw [max_comm a b, min_comm a b]

lemma far {a b : ℝ} (h : a ≤ -1 ∨ 1 ≤ a) : tent a b = 0 := by
  unfold tent
  apply max_eq_left
  rcases h with h | h
  · linarith [le_max_left (0:ℝ) (max a b), (min_le_right (0:ℝ) (min a b)).trans (min_le_left a b)]
  · linarith [min_le_left (0:ℝ) (min a b), (le_max_left a b).trans (le_max_right (0:ℝ) (max a b))]

lemma int_far (a b : ℤ) (h : a ≠ b) : (a:ℝ)-b ≤ -1 ∨ 1 ≤ (a:ℝ)-b := by
  exact_mod_cast (show a-b ≤ -1 ∨ 1 ≤ a-b by omega)

lemma nodal (p q i j : ℤ) :
    node (phi p q) i j = if p=i ∧ q=j then 1 else 0 := by
  change tent ((i:ℝ)-p) ((j:ℝ)-q) = _
  by_cases hp : p = i
  · by_cases hq : q = j
    · simp [hp,hq,tent]
    rw [symm, far (int_far _ _ (Ne.symm hq)),ite_eq_right (by simp [hq])]
  rw [far (int_far _ _ (Ne.symm hp)),ite_eq_right (by simp [hp])]

lemma outside {p i : ℤ} {x : ℝ} (h : p ≠ i) (h' : p ≠ i+1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (i:ℝ)+x-p ≤ -1 ∨ 1 ≤ (i:ℝ)+x-p := by
  rcases (show i + 2 ≤ p ∨ p + 1 ≤ i by omega) with lo | hi
  · left
    linarith [show (i:ℝ) + 2 ≤ p by exact_mod_cast lo]
  · right
    linarith [show (p:ℝ) + 1 ≤ i by exact_mod_cast hi]

lemma corners (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) :
    tent a b = 1-a ∧ tent (a-1) b = a-b ∧ tent (a-1) (b-1) = b ∧ tent a (b-1) = 0 := by
  have ha₀ := hb.trans hab
  have ha₁ : a-1 ≤ 0 := by linarith
  have hb₁ : b-1 ≤ 0 := by linarith
  unfold tent
  refine ⟨?_,?_,?_,?_⟩
  · rw [max_eq_left hab, min_eq_right hab, max_eq_right ha₀, min_eq_left hb]
    simp [sub_nonneg.mpr ha]
  · rw [max_eq_right (ha₁.trans hb), min_eq_left (ha₁.trans hb), max_eq_right hb,
      min_eq_right ha₁, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (sub_le_sub_right hab 1), min_eq_right (sub_le_sub_right hab 1),
      max_eq_left ha₁, min_eq_right hb₁, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (hb₁.trans ha₀), min_eq_right (hb₁.trans ha₀), max_eq_right ha₀,
      min_eq_right hb₁, max_eq_left (by linarith)]

lemma cell_hat (p q i j : ℤ) : Cell (phi p q) i j := by
  intro x y hy hxy hx
  rw [nodal,nodal,nodal]
  change tent ((i:ℝ)+x-p) ((j:ℝ)+y-q) = _
  rcases (corners x y hy hxy hx) with ⟨a,b,c,d⟩
  by_cases h : p = i ∨ p = i+1
  · by_cases k : q = j ∨ q = j+1
    · rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
        simp [show ∀ z t : ℝ, z+t-(z+1) = t-1 by intros; ring, a,b,c,d]
    rw [symm, far (outside (not_or.mp k).1 (not_or.mp k).2 hy (hxy.trans hx))]
    simp [(not_or.mp k).1,(not_or.mp k).2]
  rw [far (outside (not_or.mp h).1 (not_or.mp h).2 (hy.trans hxy) hx)]
  simp [(not_or.mp h).1,(not_or.mp h).2]

lemma hat_mem {m p q : ℤ} (hp : p ∈ Finset.Ioo 0 m) (hq : q ∈ Finset.Ioo 0 m) :
    V m (phi p q) := by
  refine ⟨Continuous.continuousOn (by unfold phi tent; fun_prop),?_,?_⟩
  · intro z _ h
    obtain ⟨a,b⟩ := Finset.mem_Ioo.mp hp
    obtain ⟨c,d⟩ := Finset.mem_Ioo.mp hq
    unfold phi
    rcases h with e|e|e|e
    · rw [e, ← Int.cast_zero (R := ℝ)]
      exact far (int_far _ _ a.ne)
    · rw [e]
      exact far (int_far _ _ b.ne')
    · rw [e, ← Int.cast_zero (R := ℝ), symm]
      exact far (int_far _ _ c.ne)
    · rw [e,symm]
      exact far (int_far _ _ d.ne')
  · intro i j _ _ _ _
    have flip_hat : flip (phi p q) = phi q p := by
      funext z
      exact symm _ _
    rw [flip_hat,affine_iff,affine_iff]
    exact ⟨cell_hat _ _ _ _,cell_hat _ _ _ _⟩

lemma cell_sum (s : Finset ℤ) (f : ℤ → Plane → ℝ) (i j : ℤ) (hf : ∀ p ∈ s, Cell (f p) i j) :
    Cell (fun z => ∑ p ∈ s, f p z) i j := by
  intro x y hy hxy hx
  simp only [node, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp => hf p hp x y hy hxy hx

lemma v_sum (m : ℤ) (s : Finset ℤ) (f : ℤ → Plane → ℝ) (hf : ∀ p ∈ s, V m (f p)) :
    V m (fun z => ∑ p ∈ s, f p z) := by
  refine ⟨continuousOn_finsetSum s fun p hp => (hf p hp).1,
    fun z hz he => Finset.sum_eq_zero fun p hp => (hf p hp).2.1 z hz he,?_⟩
  intro i j hi hi' hj hj'
  rw [affine_iff, affine_iff]
  exact ⟨cell_sum s f i j fun p hp => (affine_iff _ _ _).mp ((hf p hp).2.2 i j hi hi' hj hj').1,
    cell_sum s (fun p => flip (f p)) j i fun p hp =>
      (affine_iff _ _ _).mp ((hf p hp).2.2 i j hi hi' hj hj').2⟩

lemma aff_mul {f : Plane → ℝ} {i j : ℤ} (h : Aff f i j) (u : ℝ) :
    Aff (fun z => u*f z) i j := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨u*a,u*b,u*c,fun x y hy hxy hx => ?_⟩
  dsimp only
  rw [h x y hy hxy hx]
  ring

def interp (m : ℤ) (U : Data) (z : Plane) :=
  ∑ p ∈ Finset.Ioo 0 m, ∑ q ∈ Finset.Ioo 0 m, U p q * phi p q z

lemma mem (m : ℤ) (U : Data) : V m (interp m U) := by
  unfold interp
  apply v_sum
  intro p hp
  apply v_sum
  intro q hq
  have v := hat_mem hp hq
  refine ⟨continuousOn_const.mul v.1,fun z hz he => by dsimp only; rw [v.2.1 z hz he,mul_zero],?_⟩
  intro i j hi hi' hj hj'
  obtain ⟨a,b⟩ := v.2.2 i j hi hi' hj hj'
  exact ⟨aff_mul a _,aff_mul b _⟩

lemma interior (m : ℤ) (U : Data) (i j : ℤ) (hi : i ∈ Finset.Ioo 0 m) (hj : j ∈ Finset.Ioo 0 m) :
    node (interp m U) i j = U i j := by
  change (∑ p ∈ Finset.Ioo 0 m, ∑ q ∈ Finset.Ioo 0 m, U p q * node (phi p q) i j) = _
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [nodal,hj]
  · intro p _ hpi
    simp [nodal,hpi]

lemma cover {m : ℤ} (hm : 0 < m) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (m:ℝ)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < m ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z = i+x := by
  rcases hz.2.eq_or_lt with he|hl
  · exact ⟨m-1, by omega, by omega,1,zero_le_one,le_rfl,by rw [he]; push_cast; ring⟩
  refine ⟨⌊z⌋, Int.floor_nonneg.mpr hz.1, Int.floor_lt.mpr hl, z-⌊z⌋,
    sub_nonneg.mpr (Int.floor_le z),?_,by ring⟩
  linarith [Int.lt_floor_add_one z]

def ZeroEdge (m : ℤ) (U : Data) :=
  ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m →
    i = 0 ∨ i = m ∨ j = 0 ∨ j = m → U i j = 0

def Agrees (m : ℤ) (f : Plane → ℝ) (U : Data) :=
  ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m → node f i j = U i j

lemma grid_mem {m i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m) (hj : 0 ≤ j) (hj' : j ≤ m) :
    ((i:ℝ),(j:ℝ)) ∈ square m :=
  ⟨⟨by dsimp only; exact_mod_cast hi,by dsimp only; exact_mod_cast hi'⟩,⟨by dsimp only; exact_mod_cast hj,by dsimp only; exact_mod_cast hj'⟩⟩

lemma on_edge {m : ℤ} {f : Plane → ℝ} (hf : V m f) : ZeroEdge m (node f) := by
  intro i j hi hi' hj hj' h
  apply hf.2.1 _ (grid_mem hi hi' hj hj')
  simpa [edge] using h

lemma agrees {m : ℤ} {U : Data} (h : ZeroEdge m U) : Agrees m (interp m U) U := by
  intro i j hi hi' hj hj'
  by_cases e : i = 0 ∨ i = m ∨ j = 0 ∨ j = m
  · rw [on_edge (mem m U) i j hi hi' hj hj' e,h i j hi hi' hj hj' e]
  exact interior _ _ _ _ (Finset.mem_Ioo.mpr (by omega)) (Finset.mem_Ioo.mpr (by omega))

/-- The two pairs of coefficients of x,y are the cell gradients. -/
def Slopes (m : ℤ) (f : Plane → ℝ) (U : Data) :=
  ∀ i j : ℤ, 0 ≤ i → i < m → 0 ≤ j → j < m → ∀ x y : ℝ,
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (y ≤ x → f (i+x,j+y) = U i j + (U (i+1) j - U i j)*x +
      (U (i+1) (j+1) - U (i+1) j)*y) ∧
    (x ≤ y → f (i+x,j+y) = U i j + (U (i+1) (j+1) - U i (j+1))*x +
      (U i (j+1) - U i j)*y)

lemma slopes {m : ℤ} {U : Data} {f : Plane → ℝ} (hf : V m f) (hn : Agrees m f U) :
    Slopes m f U := by
  intro i j hi hi' hj hj' x y hx hx' hy hy'
  obtain ⟨a,b⟩ := hf.2.2 i j hi hi' hj hj'
  have e := hn i j hi hi'.le hj hj'.le
  have e' := hn (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)
  constructor
  · intro h
    rw [(affine_iff _ _ _).mp a x y hy h hx', e, e',
      hn (i+1) j (by omega) (by omega) hj hj'.le]
    ring
  · intro h
    have H := (affine_iff _ _ _).mp b y x hx h hy'
    have rev (p q : ℤ) : node (flip f) p q = node f q p := rfl
    rw [rev,rev,rev,e,e',hn i (j+1) hi hi'.le (by omega) (by omega)] at H
    change f (i+x,j+y) = _ at H
    rw [H]
    ring

lemma unique {m : ℤ} (hm : 0 < m) {U : Data} {f : Plane → ℝ}
    (hf : V m f) (hn : Agrees m f U) : Set.EqOn f (interp m U) (square m) := by
  have hz : ZeroEdge m U := by
    intro i j hi hi' hj hj' e
    rw [← hn i j hi hi' hj hj']
    exact on_edge hf i j hi hi' hj hj' e
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  obtain ⟨i,hi,hi',x,hx,hx',rfl⟩ := cover hm ha
  obtain ⟨j,hj,hj',y,hy,hy',rfl⟩ := cover hm hb
  have A := slopes hf hn i j hi hi' hj hj' x y hx hx' hy hy'
  have B := slopes (mem _ _) (agrees hz) i j hi hi' hj hj' x y hx hx' hy hy'
  rcases le_total x y with h|h
  · exact (A.2 h).trans (B.2 h).symm
  · exact (A.1 h).trans (B.1 h).symm

lemma repr {m : ℤ} (hm : 0 < m) {f : Plane → ℝ} (hf : V m f) (U : Data) :
    Set.EqOn f (interp m U) (square m) ↔
      ∀ i ∈ Finset.Ioo 0 m, ∀ j ∈ Finset.Ioo 0 m, U i j = node f i j := by
  constructor
  · intro he i hi j hj
    have hx := Finset.mem_Ioo.mp hi
    have hy := Finset.mem_Ioo.mp hj
    rw [← interior m U i j hi hj]
    exact (he (grid_mem hx.1.le hx.2.le hy.1.le hy.2.le)).symm
  · intro h z hz
    refine (unique (U := node f) hm hf (fun _ _ _ _ _ _ => rfl) hz).trans ?_
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
      congrArg (· * phi p q z) (h p hp q hq).symm

/-- Existence and uniqueness of the nodal expansion, with no restriction
on values of representatives outside the square. -/
def Result : Prop :=
  ∀ m : ℤ, 0 < m →
  (∀ p ∈ Finset.Ioo 0 m, ∀ q ∈ Finset.Ioo 0 m, V m (phi p q) ∧
    ∀ i j, node (phi p q) i j = if p=i ∧ q=j then 1 else 0) ∧
  (∀ U, V m (interp m U) ∧ (ZeroEdge m U →
    Agrees m (interp m U) U ∧ Slopes m (interp m U) U)) ∧
  (∀ f, V m f → ZeroEdge m (node f) ∧ Slopes m f (node f) ∧
    Set.EqOn f (interp m (node f)) (square m) ∧
    ∀ U, Set.EqOn f (interp m U) (square m) ↔
      ∀ i ∈ Finset.Ioo 0 m, ∀ j ∈ Finset.Ioo 0 m, U i j = node f i j)

theorem basis : Result := by
  intro m hm
  refine ⟨fun p hp q hq => ⟨hat_mem hp hq,nodal p q⟩,
    fun U => ⟨mem m U, fun h => ⟨agrees h, slopes (mem _ _) (agrees h)⟩⟩,?_⟩
  intro f hf
  have hn : Agrees m f (node f) := fun _ _ _ _ _ _ => rfl
  exact ⟨on_edge hf, slopes hf hn, unique hm hf hn, repr hm hf⟩

end Arche.Lessons.Astra.AnaPiecesComputation4.Basis
