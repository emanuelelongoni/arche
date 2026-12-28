import Arche.Lessons.Astra.ClaimsPolytopes1.Bisect
import Arche.Lessons.Astra.ClaimsPolytopes1.Scan
import Arche.Lessons.Astra.ClaimsPolytopes1.Sweep

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Borders

open Bisect
variable {n : ℕ} (p : Fin n → P)

def country (i : Fin n) := {x : P | ∀ j, dist x (p i) ≤ dist x (p j)}

def Edge := {ij : Fin n × Fin n // ij.1 < ij.2 ∧
    (country p ij.1 ∩ country p ij.2).Nontrivial}

noncomputable instance : Fintype (Edge p) := by
  classical
  unfold Edge
  infer_instance

def Wins (x : P) (i : Fin n) := ∀ j, score (p j) x ≤ score (p i) x

lemma centre (hp : Function.Injective p) (e : Edge p) :
    ∃ z, ∀ i, Wins p z i ↔ e.val.1 = i ∨ e.val.2 = i := by
  obtain ⟨x,hx,y,hy,hxy⟩ := e.property.2
  have eq (a : P) : score a ((2:ℝ)⁻¹ • (x+y)) = (score a x + score a y)/2 := by
    simp [score]; ring
  have a (j) := (Bisect.compare _ _ _).mp (hx.1 j)
  have b (j) := (Bisect.compare _ _ _).mp (hx.2 j)
  have c (j) := (Bisect.compare _ _ _).mp (hy.1 j)
  have d (j) := (Bisect.compare _ _ _).mp (hy.2 j)
  refine ⟨(2:ℝ)⁻¹ • (x+y),fun i => ⟨fun hi => ?_,?_⟩⟩
  · by_contra! h
    have le := hi e.val.1
    rw [eq,eq] at le
    exact triple (hp.ne e.property.1.ne) (hp.ne h.1) (hp.ne h.2) hxy
      (le_antisymm (b _) (a _)) (le_antisymm (d _) (c _))
      (by linarith [a i,c i]) (by linarith [a i,c i])
  · rintro (rfl|rfl) j <;> rw [eq,eq]
    · linarith [a j,c j]
    · linarith [b j,d j]

def slope (g : ℝ) (a : P) := a 0*g + a 1
def time (g : ℝ) (a : P) := a 0 - g*a 1

lemma generic {I J : Type} [Fintype I] [Fintype J] (v : I → P) (z : J → P)
    (hv : Function.Injective v) (hz : Function.Injective z) :
    ∃ g, Function.Injective (slope g ∘ v) ∧ Function.Injective (time g ∘ z) := by
  classical
  let s := Finset.univ.image (fun ij : I × I =>
    (v ij.2 1 - v ij.1 1)/(v ij.1 0 - v ij.2 0))
  let t := Finset.univ.image (fun ij : J × J =>
    (z ij.1 0 - z ij.2 0)/(z ij.1 1 - z ij.2 1))
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset (s ∪ t)
  refine ⟨g,?_,?_⟩
  · intro i j h
    simp only [Function.comp_apply,slope] at h
    by_cases he : v i 0 = v j 0
    · apply hv; ext k; fin_cases k
      · exact he
      · rw [he] at h; exact add_left_cancel h
    apply False.elim ∘ hg
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,(div_eq_iff (sub_ne_zero.mpr he)).mpr (by linarith)⟩)
  · intro i j h
    simp only [Function.comp_apply,time] at h
    by_cases he : z i 1 = z j 1
    · apply hz; ext k; fin_cases k
      · rw [he] at h; exact sub_left_inj.mp h
      · exact he
    apply False.elim ∘ hg
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,(div_eq_iff (sub_ne_zero.mpr he)).mpr (by linarith)⟩)

lemma skip {l r v x y z : P} {g : ℝ} (a : slope g l < slope g v)
    (b : slope g v < slope g r)
    (hx : score l x ≤ score v x ∧ score r x ≤ score v x)
    (hy : score l y ≤ score v y ∧ score r y ≤ score v y)
    (hz : score v z < score l z ∧ score v z < score r z)
    (tx : time g x ≤ time g z) (ty : time g z ≤ time g y) : False := by
  let D := fun w => (slope g r - slope g v)*(score l w - score v w)
                   + (slope g v - slope g l)*(score r w - score v w)
  let k := 2*((slope g r - slope g v)*(l 0 - v 0)+(slope g v - slope g l)*(r 0 - v 0))
  have eq (w : P) : D w - D z = k*(time g w - time g z) := by
    unfold D k slope score time
    ring
  have neg (w : P) (h : score l w ≤ score v w ∧ score r w ≤ score v w) : D w ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.le) (sub_nonpos.mpr h.1))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.le) (sub_nonpos.mpr h.2))
  have pos : 0 < D z := add_pos (mul_pos (sub_pos.mpr b) (sub_pos.mpr hz.1))
    (mul_pos (sub_pos.mpr a) (sub_pos.mpr hz.2))
  rcases le_total k 0 with h|h
  · have h' := mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr tx)
    rw [← eq] at h'
    exact (sub_neg.mpr ((neg x hx).trans_lt pos)).not_ge h'
  · have h' := mul_nonneg h (sub_nonneg.mpr ty)
    rw [← eq] at h'
    exact (sub_neg.mpr ((neg y hy).trans_lt pos)).not_ge h'

lemma scan_exists (hp : Function.Injective p) : Nonempty (Scan.SweepData (Fin n) (Edge p)) := by
  classical
  choose z hz using centre p hp
  have inj : Function.Injective z := by
    intro i j e
    have inc (v) := (hz i v).symm.trans (by rw [e]; exact hz j v :
      Wins p (z i) v ↔ j.val.1 = v ∨ j.val.2 = v)
    have hi := i.property.1
    have hj := j.property.1
    have a := (inc i.val.1).mp (Or.inl rfl)
    have b := (inc i.val.2).mp (Or.inr rfl)
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  obtain ⟨g,sep,ti⟩ := generic p z hp inj
  let B := slope g ∘ p
  have orient (e : Edge p) : ∃ l r, B l < B r ∧
      ∀ v, Wins p (z e) v ↔ l = v ∨ r = v := by
    rcases lt_or_gt_of_ne (sep.ne e.property.1.ne) with h|h
    · exact ⟨_,_,h,hz e⟩
    · exact ⟨_,_,h,fun v => (hz e v).trans or_comm⟩
  choose l r hr he using orient
  refine ⟨⟨B,l,r,time g ∘ z,sep,hr,?_,ti,?_⟩⟩
  · intro i j a b
    have inc (v) := (hz i v).symm.trans ((he i v).trans
      ((by rw [a,b]; exact (he j v).symm : l i = v ∨ r i = v ↔ Wins p (z j) v).trans (hz j v)))
    have hi := i.property.1
    have hj := j.property.1
    have c := (inc i.val.1).mp (Or.inl rfl)
    have d := (inc i.val.2).mp (Or.inr rfl)
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · intro e v a b i j u w s t
    have x := (he i v).mpr u
    have y := (he j v).mpr w
    have lt (k) (hk : Wins p (z e) k) : score (p v) (z e) < score (p k) (z e) := by
      apply lt_of_not_ge
      intro h
      rcases (he e v).mp (fun d => (hk d).trans h) with f|f
      · exact a.ne (congrArg B f)
      · exact b.ne (congrArg B f.symm)
    exact skip (g := g) (l := p (l e)) (r := p (r e)) (v := p v) a b
      ⟨x _,x _⟩ ⟨y _,y _⟩
      ⟨lt _ ((he e _).mpr (Or.inl rfl)),lt _ ((he e _).mpr (Or.inr rfl))⟩ s t

/-- Each shared nontrivial border contributes one neighbour at each end. -/
def degree (i : Fin n) : ℕ :=
  ∑ e : Edge p, ((if e.val.1 = i then 1 else 0) + if e.val.2 = i then 1 else 0)

/-- Collinear sites are allowed as well. -/
theorem borders (hp : Function.Injective p) (hn : 3 ≤ n) :
    Fintype.card (Edge p) ≤ 3*n-6 ∧
    (∑ i, degree p i : ℕ) = 2 * Fintype.card (Edge p) ∧
    ((∑ i, degree p i : ℕ) : ℝ) / n < 6 := by
  obtain ⟨A⟩ := scan_exists p hp
  have h := Sweep.bound A (by simpa using hn)
  rw [Fintype.card_fin] at h
  have eq : ∑ i, degree p i = 2 * Fintype.card (Edge p) := by
    unfold degree
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib,mul_comm]
  refine ⟨h,eq,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
  exact_mod_cast (show ∑ i, degree p i < 6 * n by omega)

end Arche.Lessons.Astra.ClaimsPolytopes1.Borders
