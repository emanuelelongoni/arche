import Arche.Lessons.RealLine.Compact
import Arche.Lessons.RiemannIntegral.Defs

noncomputable section
namespace Arche.Lessons.SecondProofs.Oscillation
open Set Filter Topology RiemannIntegral.Defs

variable {a b c d x δ ε : ℝ} {f : ℝ → ℝ}

/-- The numbers |f(y)-f(z)| with y and z in [a,b] at a distance less than δ from x. -/
def gaps (f : ℝ → ℝ) (a b x δ : ℝ) : Set ℝ :=
  {r | ∃ y ∈ Icc a b, ∃ z ∈ Icc a b, |y-x| < δ ∧ |z-x| < δ ∧ r = |f y - f z|}
/-- The number ω(x,δ). -/
def osc (f : ℝ → ℝ) (a b x δ : ℝ) : ℝ := sSup (gaps f a b x δ)
/-- The oscillation ω(x). -/
def omega (f : ℝ → ℝ) (a b x : ℝ) : ℝ := sInf (osc f a b x '' Ioi 0)

lemma gaps_bdd (h : Bounded f a b) (x δ : ℝ) : BddAbove (gaps f a b x δ) := by
  obtain ⟨M,H⟩ := h
  refine ⟨2*M, ?_⟩
  rintro _ ⟨y,hy,z,hz,_,_,rfl⟩
  linarith [abs_sub (f y) (f z), H y hy, H z hz]

lemma le_osc (h : Bounded f a b) {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (ny : |y-x| < δ) (nz : |z-x| < δ) : |f y - f z| ≤ osc f a b x δ :=
  le_csSup (gaps_bdd h x δ) ⟨y,hy,z,hz,ny,nz,rfl⟩

lemma osc_le (hx : x ∈ Icc a b) (hd : 0 < δ) {r : ℝ}
    (H : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |y-x| < δ → |z-x| < δ → |f y - f z| ≤ r) :
    osc f a b x δ ≤ r := by
  have ne : (gaps f a b x δ).Nonempty :=
    ⟨_,x,hx,x,hx,by simpa using hd,by simpa using hd,rfl⟩
  apply csSup_le ne
  rintro _ ⟨y,hy,z,hz,ny,nz,rfl⟩
  exact H y hy z hz ny nz

lemma osc_nonneg (x δ : ℝ) : 0 ≤ osc f a b x δ :=
  Real.sSup_nonneg (by rintro _ ⟨_,_,_,_,_,_,rfl⟩; exact abs_nonneg _)

/-- The number ω(x,δ) does not increase if δ becomes smaller. -/
lemma osc_mono (h : Bounded f a b) (hx : x ∈ Icc a b) {δ' : ℝ} (hd : 0 < δ') (l : δ' ≤ δ) :
    osc f a b x δ' ≤ osc f a b x δ :=
  osc_le hx hd fun _ hy _ hz ny nz => le_osc h hy hz (ny.trans_le l) (nz.trans_le l)

lemma omega_nonneg : 0 ≤ omega f a b x :=
  Real.sInf_nonneg (by rintro _ ⟨_,_,rfl⟩; exact osc_nonneg _ _)

lemma omega_le (hd : 0 < δ) : omega f a b x ≤ osc f a b x δ :=
  csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; exact osc_nonneg _ _⟩ ⟨δ,hd,rfl⟩

lemma exists_osc_lt (h : omega f a b x < ε) : ∃ δ > 0, osc f a b x δ < ε := by
  obtain ⟨_,⟨δ,hd,rfl⟩,k⟩ := exists_lt_of_csInf_lt
    (Set.nonempty_Ioi.image (osc f a b x)) h
  exact ⟨δ,hd,k⟩

/-- Step 1, part (a). -/
theorem stepOne (h : Bounded f a b) (hx : x ∈ Icc a b) :
    ContinuousWithinAt f (Icc a b) x ↔ omega f a b x = 0 := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro k
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) omega_nonneg
    obtain ⟨δ,hd,H⟩ := k (ε/2) (half_pos he)
    rw [zero_add]
    refine (omega_le hd).trans (osc_le hx hd fun y hy z hz ny nz => ?_)
    have u := H hy ny
    have v := H hz nz
    have := dist_triangle_right (f y) (f z) (f x)
    rw [← Real.dist_eq]
    linarith
  · intro k ε he
    obtain ⟨δ,hd,H⟩ := exists_osc_lt (k.trans_lt he)
    exact ⟨δ,hd,fun {y} hy ny => (le_osc h hy hx ny (by simpa using hd)).trans_lt H⟩

/-- Step 2, part (b). -/
theorem stepTwo (h : Bounded f a b) (ε : ℝ) :
    IsClosed {x | x ∈ Icc a b ∧ ε ≤ omega f a b x} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hI : x ∈ Icc a b
  · have small : omega f a b x < ε := by by_contra k; exact hx ⟨hI,not_lt.mp k⟩
    obtain ⟨δ,hd,H⟩ := exists_osc_lt small
    refine ⟨δ/2,half_pos hd,fun x' near bad => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at near
    have tri {y : ℝ} (hy : |y-x'| < δ/2) : |y-x| < δ := by
      linarith [abs_sub_le y x' x]
    have : omega f a b x' ≤ osc f a b x δ := (omega_le (half_pos hd)).trans
      (osc_le bad.1 (half_pos hd) fun y hy z hz ny nz => le_osc h hy hz (tri ny) (tri nz))
    linarith [bad.2]
  · obtain ⟨r,hr,H⟩ := Metric.isOpen_iff.mp (isClosed_Icc (a := a) (b := b)).isOpen_compl x hI
    exact ⟨r,hr,fun y hy bad => H hy bad.1⟩

/-- The property P holds for each piece [x,y] of the partition. -/
def All (P : ℝ → ℝ → Prop) : {a b : ℝ} → Partition a b → Prop
  | a, b, .one _ => P a b
  | _, _, .join p q => All P p ∧ All P q

lemma All.imp {P R : ℝ → ℝ → Prop} (H : ∀ x y, x < y → P x y → R x y) (p : Partition a b)
    (h : All P p) : All R p := by
  induction p with
  | one e => exact H _ _ e h
  | join p q l r => exact ⟨l h.1,r h.2⟩

/-- The pieces of a partition lie in the interval. -/
lemma All.inside {P : ℝ → ℝ → Prop} (p : Partition a b) (h : All P p) :
    All (fun x y => P x y ∧ a ≤ x ∧ y ≤ b) p := by
  induction p with
  | one e => exact ⟨h,le_rfl,le_rfl⟩
  | join p q l r =>
    exact ⟨All.imp (fun _ _ _ k => ⟨k.1,k.2.1,k.2.2.trans q.lt.le⟩) p (l h.1),
      All.imp (fun _ _ _ k => ⟨k.1,p.lt.le.trans k.2.1,k.2.2⟩) q (r h.2)⟩

/-- An interval can be divided into pieces of a length less than δ. -/
lemma short (hab : a < b) (hd : 0 < δ) : ∃ p : Partition a b, All (fun x y => y-x < δ) p := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    by_cases k : b-a < δ
    · exact ⟨.one hab,k⟩
    · push_cast at hn
      obtain ⟨w,l,r⟩ := exists_between (show max a (b-n*δ) < a+δ from
        max_lt (by linarith) (by linarith))
      obtain ⟨l1,l2⟩ := max_lt_iff.mp l
      obtain ⟨p,hp⟩ := ih (a := w) (by linarith) (by linarith)
      exact ⟨(Partition.one l1).join p, show w-a < δ by linarith, hp⟩

/-- Step 3, part (c). -/
theorem stepThree (h : Bounded f a b) (ac : a ≤ c) (db : d ≤ b) (cd : c < d)
    (H : ∀ x ∈ Icc c d, omega f a b x < ε) :
    ∃ p : Partition c d, All (fun x y => ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, |f u - f v| ≤ ε) p := by
  have sub : Icc c d ⊆ Icc a b := Icc_subset_Icc ac db
  choose! r r0 hr using fun x (hx : x ∈ Icc c d) => exists_osc_lt (H x hx)
  obtain ⟨F,hF⟩ := RealLine.Compact.supremum
    (fun x : Icc c d => Ioo ((x:ℝ) - r x/2) (x + r x/2)) cd.le (fun _ => isOpen_Ioo)
    (fun x hx => ⟨⟨x,hx⟩, by have := r0 x hx; constructor <;> simp only <;> linarith⟩)
  have ne : F.Nonempty := by
    obtain ⟨i,hi,_⟩ := hF c (left_mem_Icc.mpr cd.le)
    exact ⟨i,hi⟩
  obtain ⟨m,_,hmin⟩ := F.exists_min_image (fun x => r x) ne
  obtain ⟨p,hp⟩ := short cd (half_pos (r0 m m.2))
  refine ⟨p, All.imp (fun x y e k => ?_) p (All.inside p hp)⟩
  obtain ⟨len,cx,yd⟩ := k
  obtain ⟨z,zF,z1,z2⟩ := hF x ⟨cx,e.le.trans yd⟩
  have least := hmin z zF
  have near {u : ℝ} (hu : u ∈ Icc x y) : |u-z| < r z :=
    abs_lt.mpr ⟨by linarith [hu.1, r0 z z.2],by linarith [hu.2]⟩
  have inn {u : ℝ} (hu : u ∈ Icc x y) : u ∈ Icc a b := sub ⟨cx.trans hu.1,hu.2.trans yd⟩
  exact fun u hu v hv => (le_osc h (inn hu) (inn hv) (near hu) (near hv)).trans (hr z z.2).le

/-- ana.second-proofs.oscillation.proof, all three parts. -/
theorem oscillation {a b : ℝ} (_ : a < b) {f : ℝ → ℝ} (h : Bounded f a b) :
    (∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x ↔ omega f a b x = 0) ∧
    (∀ ε : ℝ, 0 < ε → IsClosed {x | x ∈ Icc a b ∧ ε ≤ omega f a b x}) ∧
    ∀ ε c d : ℝ, 0 < ε → a ≤ c → d ≤ b → c < d → (∀ x ∈ Icc c d, omega f a b x < ε) →
      ∃ p : Partition c d, All (fun x y => ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, |f u - f v| ≤ ε) p :=
  ⟨fun _ hx => stepOne h hx, fun ε _ => stepTwo h ε,
    fun _ _ _ _ ac db cd H => stepThree h ac db cd H⟩

end Arche.Lessons.SecondProofs.Oscillation
