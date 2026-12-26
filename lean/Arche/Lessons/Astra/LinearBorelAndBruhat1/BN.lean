import Arche.Lessons.Astra.LinearBorelAndBruhat1.Weyl
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Shared


namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.BN

noncomputable section
open Matrix Equiv Bruhat Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.CertFour.PermSign.Shared
open scoped Pointwise
variable {n : ℕ} {F : Type*} [Field F] {i j : Fin n} {w : Perm (Fin n)}
local notation "G" => GL (Fin n) F
abbrev X (h : i ≠ j) (c : F) := GeneralLinearGroup.transvection i j h c

lemma upper (h : i < j) (c : F) : X h.ne c ∈ B F n := by
  intro a b hab
  change transvection i j c a b = 0
  simp [transvection, Matrix.single_apply, hab.ne']
  grind

lemma swap_sq : P F (swap i j) * P F (swap i j) = 1 := by
  rw [← P_mul, Equiv.swap_mul_self, P_one]

lemma move (h : i ≠ j) (c : F) (w : Perm (Fin n)) :
    X h c * P F w = P F w * X ((w⁻¹).injective.ne h) c := by
  apply (inv_mul_eq_iff_eq_mul).mp
  rw [← mul_assoc, ← P_inv]
  apply Units.ext
  have t := Shared.conjE w⁻¹ i j c
  rw [inv_inv] at t
  exact t

lemma splitB (e : j.val = i.val + 1) (b : G) (hb : b ∈ B F n) :
    ∃ a ∈ B F n, ∃ c : F, P F (swap i j) * b =
      a * P F (swap i j) * X (show i ≠ j by omega) c := by
  have lt : i < j := by omega
  have hd := (b⁻¹).det_ne_zero
  have hu := (B F n).inv_mem hb
  rw [det_of_isUpperTriangular (show (b⁻¹).val.IsUpperTriangular from fun _ _ h => hu _ _ h)] at hd
  have nz := (Finset.prod_ne_zero_iff.mp hd) j (Finset.mem_univ _)
  let c := (b⁻¹).val i j / (b⁻¹).val j j
  let z := X lt.ne (-c) * b⁻¹
  have hz : z ∈ B F n := (B F n).mul_mem (upper lt _) hu
  have zero : z.val i j = 0 := by
    change (transvection i j (-c) * (b⁻¹).val) i j = 0
    rw [transvection_mul_apply_same, neg_mul, div_mul_cancel₀ _ nz, add_neg_cancel]
  let s := swap i j
  have hs : P F s * z * P F s ∈ B F n := by
    intro k l hl
    have eq := Shared.entry s z.val (s k) (s l)
    simp only [s, swap_apply_self, swap_inv] at eq
    refine eq.trans ?_
    by_cases h : l = i ∧ k = j
    · obtain ⟨rfl,rfl⟩ := h
      simpa using zero
    exact hz _ _ (keeps_order e hl h)
  refine ⟨(P F s * z * P F s)⁻¹, (B F n).inv_mem hs, -c, ?_⟩
  have aux : P F s * P F s = 1 := swap_sq
  change P F s * b = _
  rw [mul_assoc _ (P F s) (X _ _), eq_inv_mul_iff_mul_eq]
  rw [← mul_assoc, mul_assoc _ (P F s) (P F s), aux, mul_one, mul_assoc]
  simp [z]


lemma cushion {a b g : G} (ha : a ∈ B F n) (hb : b ∈ B F n) (hg : g ∈ cell F w) :
    a * g * b ∈ cell F w := by
  obtain ⟨d,hd,f,hf,rfl⟩ := hg
  exact ⟨_,(B F n).mul_mem ha hd,_,(B F n).mul_mem hf hb, by simp only [mul_assoc]⟩

lemma asc (e : j.val = i.val + 1) (up : w⁻¹ i < w⁻¹ j) (b : G) (hb : b ∈ B F n) :
    P F (swap i j) * b * P F w ∈ cell F (swap i j * w) := by
  obtain ⟨a,ha,c,hc⟩ := splitB e b hb
  refine ⟨_,ha,_,upper up c,?_⟩
  rw [hc, mul_assoc _ (X _ _), move, P_mul]
  simp only [mul_assoc]

lemma block (lt : i < j) {c : F} (hc : c ≠ 0) :
    ∃ d ∈ B F n, P F (swap i j) * X lt.ne c * P F (swap i j) =
      X lt.ne c⁻¹ * P F (swap i j) * d := by
  let s := Equiv.swap i j
  let y := X lt.ne' c
  have hy : P F s * X lt.ne c * P F s = y := by
    apply Units.ext
    have hh := Shared.conjE (Equiv.swap i j) i j c
    rw [swap_inv, swap_apply_left, swap_apply_right] at hh
    exact hh
  rw [hy]
  refine ⟨P F s * ((X lt.ne c⁻¹)⁻¹ * y), ?_, ?_⟩
  · intro a b hab
    have h := Shared.left s ((transvection i j (-c⁻¹)) * transvection j i c) (s a) b
    simp only [s, swap_apply_self] at h
    refine h.trans ?_
    by_cases hj : a = j
    · subst a
      rw [swap_apply_right, transvection_mul_apply_same]
      by_cases hi : b = i
      · subst b
        simp [transvection, lt.ne', hc]
      simp [transvection, Ne.symm hi, hab.ne']
    by_cases hi : a = i
    · subst a
      rw [swap_apply_left]
      rw [transvection_mul_apply_of_ne _ _ _ _ lt.ne']
      simp [transvection, show j ≠ b by omega, hab.ne']
    rw [swap_apply_of_ne_of_ne hi hj, transvection_mul_apply_of_ne _ _ _ _ hi]
    simp [transvection, Ne.symm hj, hab.ne']
  · rw [mul_assoc, ← mul_assoc (P F s), swap_sq, one_mul, mul_inv_cancel_left]


lemma downX (e : j.val = i.val + 1) (down : w⁻¹ j < w⁻¹ i) {c : F} (hc : c ≠ 0) :
    P F (swap i j) * X (show i ≠ j by omega) c * P F w ∈ cell F w := by
  have lt : i < j := by omega
  obtain ⟨d,hd,h⟩ := block lt hc
  have up : (Equiv.swap i j * w)⁻¹ i < (Equiv.swap i j * w)⁻¹ j := by
    simpa [_root_.mul_inv_rev] using down
  have h' := asc e up d hd
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h'
  have k := cushion (upper lt c⁻¹) (B F n).one_mem h'
  rw [mul_one, ← mul_assoc, ← mul_assoc, ← h, P_mul, ← mul_assoc,
    mul_assoc _ (P F (swap i j)) (P F (swap i j)), swap_sq, mul_one] at k
  exact k

lemma rep (F : Type*) [Field F] (w : Perm (Fin n)) : P F w ∈ cell F w :=
  ⟨1,(B F n).one_mem,1,(B F n).one_mem,by simp⟩

lemma desc (e : j.val = i.val + 1) (down : w⁻¹ j < w⁻¹ i) (b : G) (hb : b ∈ B F n) :
    P F (swap i j) * b * P F w ∈ cell F (swap i j * w) ∪ cell F w := by
  obtain ⟨a,ha,c,hc⟩ := splitB e b hb
  rw [hc]
  by_cases h : c = 0
  · have hx : X (show i ≠ j by omega) c = 1 := Units.ext (by
      change transvection i j c = 1
      simp [h])
    exact Or.inl ⟨a,ha,1,(B F n).one_mem,by rw [hx,mul_one,mul_one,P_mul,mul_assoc]⟩
  right
  simpa only [mul_assoc,mul_one] using cushion ha (B F n).one_mem (downX e down h)

lemma prod_sub {s : Perm (Fin n)} {S : Set G}
    (stable : ∀ a ∈ B F n, ∀ b ∈ B F n, ∀ g ∈ S, a * g * b ∈ S)
    (mid : ∀ b ∈ B F n, P F s * b * P F w ∈ S) : cell F s * cell F w ⊆ S := by
  rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,_,⟨c,hc,d,hd,rfl⟩,rfl⟩
  simpa only [mul_assoc] using stable a ha d hd _ (mid _ ((B F n).mul_mem hb hc))

lemma fill {s v : Perm (Fin n)} {b : G} (hb : b ∈ B F n)
    (hit : P F s * b * P F w ∈ cell F v) : cell F v ⊆ cell F s * cell F w := by
  obtain ⟨d,hd,f,hf,eq⟩ := hit
  rintro _ ⟨a,ha,c,hc,rfl⟩
  refine ⟨_,cushion ((B F n).mul_mem ha ((B F n).inv_mem hd)) hb (rep F s),
    _,cushion (B F n).one_mem ((B F n).mul_mem ((B F n).inv_mem hf) hc) (rep F w),?_⟩
  change a * d⁻¹ * P F s * b * (1 * P F w * (f⁻¹ * c)) = _
  rw [one_mul, ← mul_assoc, mul_assoc (a*d⁻¹) (P F s), mul_assoc (a*d⁻¹), eq]
  group


lemma rising (e : j.val = i.val + 1) (up : w⁻¹ i < w⁻¹ j) :
    cell F (swap i j) * cell F w = cell F (swap i j * w) := by
  apply Set.Subset.antisymm
  · exact prod_sub (fun _ ha _ hb _ hg => cushion ha hb hg) (asc e up)
  exact fill (B F n).one_mem (asc e up _ (B F n).one_mem)

lemma falling (e : j.val = i.val + 1) (down : w⁻¹ j < w⁻¹ i) :
    cell F (swap i j) * cell F w = cell F (swap i j * w) ∪ cell F w := by
  apply Set.Subset.antisymm
  · refine prod_sub ?_ (desc e down)
    rintro a ha b hb g (hg|hg)
    · exact Or.inl (cushion ha hb hg)
    exact Or.inr (cushion ha hb hg)
  refine Set.union_subset (fill (B F n).one_mem ?_)
    (fill (upper (show i < j by omega) 1) (downX e down one_ne_zero))
  rw [mul_one, ← P_mul]
  exact rep _ _

lemma square (e : j.val = i.val + 1) :
    cell F (swap i j) * cell F (swap i j) = (B F n : Set G) ∪ cell F (swap i j) := by
  have one : cell F (1 : Perm (Fin n)) = (B F n : Set G) := by
    ext g
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      rw [P_one, mul_one]
      exact (B F n).mul_mem ha hb
    intro hg
    exact ⟨g,hg,1,(B F n).one_mem,by simp⟩
  rw [falling e (by simpa using (show i < j by omega)), Equiv.swap_mul_self, one]

lemma subgroup (e : j.val = i.val + 1) :
    ∃ H : Subgroup G, (H : Set G) = (B F n : Set G) ∪ cell F (swap i j) := by
  refine ⟨{ carrier := (B F n : Set G) ∪ cell F (swap i j), mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },rfl⟩
  · rintro a b (ha|ha) (hb|hb)
    · exact Or.inl ((B F n).mul_mem ha hb)
    · exact Or.inr (by simpa using cushion ha (B F n).one_mem hb)
    · exact Or.inr (by simpa using cushion (B F n).one_mem hb ha)
    · exact (square (F := F) e) ▸ (show a*b ∈ cell F (swap i j) * cell F (swap i j)
        from ⟨a,ha,b,hb,rfl⟩)
  · exact Or.inl (B F n).one_mem
  · rintro g (hg|⟨a,ha,b,hb,rfl⟩)
    · exact Or.inl ((B F n).inv_mem hg)
    exact Or.inr ⟨_,(B F n).inv_mem hb,_,(B F n).inv_mem ha,
      by rw [_root_.mul_inv_rev,_root_.mul_inv_rev,← P_inv,swap_inv,mul_assoc]⟩


open Arche.Lessons.CertFour.LinEuclidean.Monomial (N W_le_N)

lemma generates : B F n ⊔ N n F = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨v,⟨a,ha,b,hb,rfl⟩,_⟩ := Bruhat.partition g
  have l : B F n ≤ B F n ⊔ N n F := le_sup_left
  have r : N n F ≤ B F n ⊔ N n F := le_sup_right
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (l ha) (r (W_le_N ⟨v,rfl⟩))) (l hb)

theorem certificate (F : Type*) [Field F] (w : Perm (Fin n)) (e : j.val = i.val + 1) :
    let s := Equiv.swap i j
    (w⁻¹ i < w⁻¹ j ↔ inv (s*w) = inv w + 1) ∧
    (w⁻¹ j < w⁻¹ i ↔ inv (s*w) + 1 = inv w) ∧
    (w⁻¹ i < w⁻¹ j →
      (∀ b ∈ B F n, P F s * b * P F w ∈ cell F (s*w)) ∧
      cell F s * cell F w = cell F (s*w)) ∧
    (w⁻¹ j < w⁻¹ i →
      (∀ b ∈ B F n, P F s * b * P F w ∈ cell F (s*w) ∪ cell F w) ∧
      P F s * P F w ∈ cell F (s*w) ∧
      P F s * X (show i ≠ j by omega) 1 * P F w ∈ cell F w ∧
      cell F s * cell F w = cell F (s*w) ∪ cell F w) ∧
    cell F s * cell F s = (B F n : Set (GL (Fin n) F)) ∪ cell F s ∧
    (∃ H : Subgroup (GL (Fin n) F), (H : Set _) = (B F n : Set _) ∪ cell F s) ∧
    B F n ⊔ N n F = ⊤ ∧ Weyl.Weyl F n ∧
    (∃ b ∈ B F n, P F s * b * P F s ∉ B F n) := by
  dsimp only
  have lt : i < j := by omega
  have ne := (w⁻¹).injective.ne lt.ne
  obtain ⟨u,d⟩ := Shared.step w e
  refine ⟨⟨u,?_⟩,⟨d,?_⟩,fun h => ⟨asc e h,rising e h⟩,
    fun h => ⟨desc e h,by rw [← P_mul]; exact rep _ _,downX e h one_ne_zero,falling e h⟩,
    square e,subgroup e,generates,Weyl.weyl F n,_,upper lt 1,?_⟩
  · intro h
    rcases ne.lt_or_gt with l|l
    · exact l
    have := d l
    omega
  · intro h
    rcases ne.lt_or_gt with l|l
    · have := u l
      omega
    exact l
  intro bad
  have k := Shared.conjE (Equiv.swap i j) i j (1:F)
  rw [swap_inv,swap_apply_left,swap_apply_right] at k
  have h := bad j i lt
  have hh : transvection j i (1:F) j i = 0 := by rw [← k]; exact h
  simp [transvection, lt.ne'] at hh

end
end Arche.Lessons.Astra.LinearBorelAndBruhat1.BN
