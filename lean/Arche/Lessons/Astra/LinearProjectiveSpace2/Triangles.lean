import Arche.Lessons.Astra.LinearProjectiveSpace2.Shared

/-! Counting ordered triangles by incidence in the seven-point plane. -/
namespace Arche.Lessons.Astra.LinearProjectiveSpace2.Triangles

open Plane Shared

/-- The remaining point on the line through two distinct points. -/
private def other {a b : P} (h : a ≠ b) : P :=
  ⟨a.val + b.val, sum_ne h⟩

private lemma left {a b : P} (h : a ≠ b) : other h ≠ a := by
  intro e
  have he : a.val + b.val = a.val := congrArg Subtype.val e
  exact b.property (add_left_cancel (he.trans (add_zero _).symm))

private lemma right {a b : P} (h : a ≠ b) : other h ≠ b := by
  intro e
  have he : a.val + b.val = b.val := congrArg Subtype.val e
  exact a.property (add_right_cancel (he.trans (zero_add _).symm))

private lemma separate {a b c : P} (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) :
    other h ≠ other k :=
  fun e => l (Subtype.ext (add_left_cancel
    (show a.val + b.val = a.val + c.val from congrArg Subtype.val e)))

/-- The second vertex differs from the first and the third is off their line. -/
private abbrev Triangle :=
  Σ a : P, Σ b : {b : P // b ≠ a}, {c : P // c ∉ ({a, b.val, other b.property.symm} : Finset P)}

private lemma count : Fintype.card Triangle = 168 := by
  have hp : Fintype.card P = 7 := by rw [← Nat.card_eq_fintype_card, points]
  have hs (a : P) : Fintype.card {b : P // b ≠ a} = 6 := by
    rw [Fintype.card_subtype_compl (fun b => b = a), hp]
    simp
  have ht (a : P) (b : {b : P // b ≠ a}) :
      Fintype.card {c : P // c ∉ ({a,b.val,other b.property.symm} : Finset P)} = 4 := by
    rw [Fintype.card_subtype_compl (fun c => c ∈ ({a,b.val,other b.property.symm} : Finset P)),
      hp, Fintype.card_coe]
    rw [Finset.card_insert_of_notMem (by simp [b.property.symm, (left b.property.symm).symm]),
        Finset.card_insert_of_notMem (by simp [(right b.property.symm).symm]),
        Finset.card_singleton]
  unfold Triangle
  simp only [Fintype.card_sigma, ht, Finset.sum_const, Finset.card_univ, hs, hp, smul_eq_mul]

private lemma line_image (f : col) {a b c : P} (h : Line {a,b,c}) :
    Line {f.val a, f.val b, f.val c} := by
  simpa only [Set.image_insert_eq, Set.image_singleton] using mem_col.mp f.property _ h

/-- Apply the inverse to any purported line through the three image points. -/
private def images (t : Triangle) (f : col) : Triangle := by
  rcases t with ⟨a, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have h : f.val a ≠ f.val b := f.val.injective.ne hb.symm
  refine ⟨f.val a, ⟨f.val b, h.symm⟩, f.val c, ?_⟩
  change f.val c ∉ ({f.val a, f.val b, other h} : Finset P)
  change c ∉ ({a, b, other hb.symm} : Finset P) at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rintro (e|e|e)
  · exact hc (.inl (f.val.injective e))
  · exact hc (.inr (.inl (f.val.injective e)))
  · have hl : Line {f.val a, f.val b, f.val c} := ⟨_, _, _, h,
      show (f.val c).val = (f.val a).val + (f.val b).val from congrArg Subtype.val e, rfl⟩
    have back : Line {a,b,c} := by
      simpa using line_image f⁻¹ hl
    exact hc (.inr (.inr (Subtype.ext (third hb.symm back))))

private lemma fixed_other (f : col) {a b : P} (h : a ≠ b)
    (ha : f.val a = a) (hb : f.val b = b) : f.val (other h) = other h := by
  have l := line_image f (show Line {a,b,other h} from ⟨a,b,other h,h,rfl,rfl⟩)
  rw [ha,hb] at l
  exact Subtype.ext (third h l)

/-- A fixed triangle forces three fixed third points on its sides, and then
the seventh on the line through the first vertex and the opposite third point. -/
private lemma fixed (f : col) (t : Triangle) (ha : f.val t.1 = t.1)
    (hb : f.val t.2.1.val = t.2.1.val) (hc : f.val t.2.2.val = t.2.2.val) :
    ∀ x : P, f.val x = x := by
  rcases t with ⟨a, ⟨b, hba⟩, ⟨c, off⟩⟩
  change c ∉ ({a,b,other hba.symm} : Finset P) at off
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at off
  have ab := hba.symm
  have ac := Ne.symm off.1
  have bc := Ne.symm off.2.1
  let d := other ab
  let e := other ac
  let p := other bc
  have dc : d ≠ c := Ne.symm off.2.2
  have eb : e ≠ b := by
    intro he
    apply dc
    apply Subtype.ext
    change a.val + b.val = c.val
    rw [← show a.val + c.val = b.val from congrArg Subtype.val he,
      ← add_assoc, Plane.add_self, zero_add]
  have pa : p ≠ a := by
    intro he
    apply dc
    apply Subtype.ext
    change a.val + b.val = c.val
    rw [← show b.val + c.val = a.val from congrArg Subtype.val he,
      add_comm b.val c.val, add_assoc, Plane.add_self, add_zero]
  let q := other pa.symm
  have dp : d ≠ p := by
    intro h
    have h' : a.val + b.val = b.val + c.val := congrArg Subtype.val h
    rw [add_comm a.val b.val] at h'
    exact ac (Subtype.ext (add_left_cancel h'))
  have ep : e ≠ p := by
    intro h
    exact ab (Subtype.ext (add_right_cancel
      (show a.val + c.val = b.val + c.val from congrArg Subtype.val h)))
  have qb : q ≠ b := by
    intro h
    apply dp
    apply Subtype.ext
    change a.val + b.val = p.val
    rw [← show a.val + p.val = b.val from congrArg Subtype.val h,
      ← add_assoc, Plane.add_self, zero_add]
  have qc : q ≠ c := by
    intro h
    apply ep
    apply Subtype.ext
    change a.val + c.val = p.val
    rw [← show a.val + p.val = c.val from congrArg Subtype.val h,
      ← add_assoc, Plane.add_self, zero_add]
  have all : ({q,p,e,d,c,b,a} : Finset P) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card, points]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨right pa.symm, separate pa.symm ac (right bc), separate pa.symm ab (left bc),
            qc, qb, left pa.symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ep.symm, dp.symm, right bc, left bc, pa⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨separate ac ab bc.symm, right ac, eb, left ac⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨dc, right ab, left ab⟩),
        Finset.card_insert_of_notMem (by simp [bc.symm, ac.symm]),
        Finset.card_insert_of_notMem (by simp [hba]), Finset.card_singleton]
  have hd : f.val d = d := fixed_other f ab ha hb
  have he : f.val e = e := fixed_other f ac ha hc
  have hp : f.val p = p := fixed_other f bc hb hc
  have hq : f.val q = q := fixed_other f pa.symm ha hp
  intro x
  have hx : x ∈ ({q,p,e,d,c,b,a} : Finset P) := all.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [hq,hp,he,hd,hc,hb,ha]

/-- At most one permutation for each of the 7 × 6 × 4 images of a fixed triangle. -/
theorem bound : Nat.card col ≤ 168 := by
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Triangle by rw [count]; decide)
  rw [← count, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective (images t)
  intro f g h
  have eq (x : P) (e : f.val x = g.val x) : (g⁻¹ * f : col).val x = x := by
    change g.val⁻¹ (f.val x) = x
    rw [e]
    exact g.val.symm_apply_apply _
  have fix := fixed (g⁻¹ * f) t
    (eq _ (congrArg (fun s : Triangle => s.1) h))
    (eq _ (congrArg (fun s : Triangle => s.2.1.val) h))
    (eq _ (congrArg (fun s : Triangle => s.2.2.val) h))
  apply Subtype.ext
  ext x : 1
  have he : g.val.symm (f.val x) = x := fix x
  exact (g.val.apply_symm_apply _).symm.trans (congrArg g.val he)

theorem certificate : Incidence ∧ Result :=
  ⟨incidence, conclude (faithful.bijective_of_nat_card_le (by rw [order]; exact bound)).2⟩

end Arche.Lessons.Astra.LinearProjectiveSpace2.Triangles
