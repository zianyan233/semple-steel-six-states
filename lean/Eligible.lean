import ForestMatching
import ThresholdArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace SempleSix.ParentForest

open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] (F : ParentForest V)

def edges : Finset V := Finset.univ.filter fun x => (F.parent x).isSome

def prev (x : V) : V := (F.parent x).getD x

lemma holds_prev {x : V} (hx : x ∈ F.edges) : F.parent x = some (F.prev x) := by
  have h := (Finset.mem_filter.mp hx).2
  cases h' : F.parent x <;> simp_all [prev]

lemma prev_ne {x : V} (hx : x ∈ F.edges) : F.prev x ≠ x := by
  have h := F.step (F.holds_prev hx)
  exact fun z => by rw [z] at h; omega

def degAt (s : Finset V) (x : V) : Nat := (s.filter (F.Incident x)).card

def deg (x : V) : Nat := F.degAt F.edges x

lemma degAt_anti {s t : Finset V} (hst : s ⊆ t) (x : V) : F.degAt s x ≤ F.degAt t x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hst)

lemma incident_eq (x : V) {e : V} (he : e ∈ F.edges) :
    F.Incident x e ↔ e = x ∨ F.prev e = x := by
  simp [Incident, F.holds_prev he]

lemma degAt_sum (s t : Finset V) (hs : s ⊆ F.edges) :
    ∑ x ∈ t, F.degAt s x =
      (s.filter fun e => e ∈ t).card + (s.filter fun e => F.prev e ∈ t).card := by
  have h (x : V) : F.degAt s x =
       (s.filter fun e => e = x).card + (s.filter fun e => F.prev e = x).card := by
    unfold degAt
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      by_cases h : e ∈ s
      · simp [h, F.incident_eq x (hs h)]
      · simp [h]
    · refine Finset.disjoint_left.mpr ?_
      intro e ha hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact F.prev_ne (hs ha'.1) (hb'.2.trans ha'.2.symm)
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter]

def high : Finset V := Finset.univ.filter fun x => F.deg x = 3
def mid : Finset V := Finset.univ.filter fun x => F.deg x = 2
def bad : Finset V := F.edges.filter fun e => e ∈ F.high ∧ F.prev e ∈ F.high

lemma card_bad (h : F.high.Nonempty) : F.bad.card + 1 ≤ F.high.card := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image F.high F.height h
  have hss : F.bad ⊆ F.high.erase v := by
    intro e he
    obtain ⟨he, ehi, phi⟩ := Finset.mem_filter.mp he
    refine Finset.mem_erase.mpr ⟨?_, ehi⟩
    intro eq
    subst e
    have hh := F.step (F.holds_prev he)
    exact Nat.not_lt_of_ge (hmin _ phi) hh
  have := Finset.card_le_card hss
  rw [Finset.card_erase_of_mem hv] at this
  have := Finset.card_pos.mpr h
  omega

lemma degree_balance (hpos : ∀ x, 1 ≤ F.deg x) (hmax : ∀ x, F.deg x ≤ 3)
    (htree : Fintype.card V = F.edges.card + 1) :
    F.edges.card = 2 * F.high.card + F.mid.card + 1 := by
  have h (x : V) : F.deg x = (1 : Nat) + (if x ∈ F.high then 2 else 0) +
        (if x ∈ F.mid then 1 else 0) := by
    have hh := hpos x
    have hm := hmax x
    simp [high, mid]
    split <;> split <;> omega
  have hsum := F.degAt_sum F.edges Finset.univ (Finset.Subset.refl _)
  simp only [Finset.mem_univ, Finset.filter_true] at hsum
  change ∑ x, F.deg x = _ at hsum
  simp_rw [h, Finset.sum_add_distrib] at hsum
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  simp [htree, Nat.mul_comm] at hsum
  omega

def leftHigh := F.edges.filter fun e => e ∈ F.high
def rightHigh := F.edges.filter fun e => F.prev e ∈ F.high
def mixed := (F.leftHigh \ F.rightHigh) ∪ (F.rightHigh \ F.leftHigh)

lemma left_inter_right : F.leftHigh ∩ F.rightHigh = F.bad := by
  ext x
  simp [leftHigh, rightHigh, bad, and_assoc, and_left_comm]

lemma mixed_count : 3 * F.high.card = F.mixed.card + 2 * F.bad.card := by
  have h := F.degAt_sum F.edges F.high (Finset.Subset.refl _)
  have eq : ∑ x ∈ F.high, F.degAt F.edges x = ∑ _x ∈ F.high, (3 : Nat) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  rw [eq] at h
  rw [Finset.sum_const] at h
  change F.high.card * 3 = F.leftHigh.card + F.rightHigh.card at h
  have d₁ := Finset.card_sdiff_add_card_inter F.leftHigh F.rightHigh
  have d₂ := Finset.card_sdiff_add_card_inter F.rightHigh F.leftHigh
  rw [Finset.inter_comm F.rightHigh F.leftHigh, F.left_inter_right] at d₂
  rw [F.left_inter_right] at d₁
  unfold mixed
  rw [Finset.card_union_of_disjoint]
  · omega
  · exact Finset.disjoint_left.mpr (fun x hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)

lemma used_bad_in_exception (ht : F.high.card = 10) (hb : F.bad.card = 9)
    {v : V} (hv : v ∈ F.high) : 1 ≤ F.degAt F.bad v := by
  by_contra! a
  have hnone : (F.bad.filter (F.Incident v)).card = 0 := by
    simpa [degAt] using a
  have hnone' : ∀ e ∈ F.bad, ¬ F.Incident v e := by
    intro e he hi
    have hh := Finset.mem_filter.mpr ⟨he,hi⟩
    rw [Finset.card_eq_zero.mp hnone] at hh
    simp at hh
  have hsize : (F.high.erase v).card = 9 := by
    rw [Finset.card_erase_of_mem hv, ht]
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (F.high.erase v) F.height
    (Finset.card_pos.mp (by omega))
  have inc : F.bad ⊆ (F.high.erase v).erase w := by
    intro e he
    obtain ⟨he', eh, ph⟩ := Finset.mem_filter.mp he
    have n₁ := hnone' e he
    have neq : e ≠ v := fun z => n₁ (Or.inl z)
    have pneq : F.prev e ≠ v := fun z => n₁ ((F.incident_eq v he').mpr (Or.inr z))
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨neq,eh⟩⟩
    intro z
    subst e
    exact (Nat.not_lt_of_ge (hmin _ (Finset.mem_erase.mpr ⟨pneq,ph⟩))) (F.step (F.holds_prev he'))
  have hle := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem hw, hsize, hb] at hle
  omega

lemma mixed_parts {e : V} (he : e ∈ F.mixed) :
    e ∈ F.edges ∧ ((e ∈ F.high ∧ F.prev e ∉ F.high) ∨
      (e ∉ F.high ∧ F.prev e ∈ F.high)) := by
  simp only [mixed, leftHigh, rightHigh, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter] at he
  tauto

def hiEnd (e : V) := if e ∈ F.high then e else F.prev e
def loEnd (e : V) := if e ∈ F.high then F.prev e else e

lemma mixed_endpt {e : V} (he : e ∈ F.mixed) :
    F.hiEnd e ∈ F.high ∧ F.loEnd e ∉ F.high ∧
    (e = F.hiEnd e ∧ F.parent e = some (F.loEnd e) ∨
      e = F.loEnd e ∧ F.parent e = some (F.hiEnd e)) := by
  obtain ⟨ee,h | h⟩ := F.mixed_parts he
  · simp [hiEnd, loEnd, h.1, h.2, F.holds_prev ee]
  · simp [hiEnd, loEnd, h.1, h.2, F.holds_prev ee]

lemma mixed_disjoint_bad : Disjoint F.mixed F.bad := by
  refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
  exact (F.mixed_parts hx).2.elim
    (fun H => H.2 (Finset.mem_filter.mp hy).2.2)
    (fun H => H.1 (Finset.mem_filter.mp hy).2.1)

lemma mixed_le_two (ht : F.high.card = 10) (hb : F.bad.card = 9)
    (hmax : ∀ v, F.deg v ≤ 3) (v : V) :
    (F.mixed.filter fun e => F.hiEnd e = v).card ≤ 2 := by
  classical
  by_cases hv : v ∈ F.high
  · have hm : (F.mixed.filter fun e => F.hiEnd e = v) ⊆ F.edges.filter (F.Incident v) := by
      intro e he
      obtain ⟨hs, hh⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨(F.mixed_parts hs).1, ?_⟩
      rcases (F.mixed_endpt hs).2.2 with ⟨h, -⟩|⟨-,h⟩
      · exact Or.inl (h.trans hh)
      · exact Or.inr (h.trans (congrArg some hh))
    have hd : Disjoint (F.mixed.filter fun e => F.hiEnd e = v)
        (F.bad.filter (F.Incident v)) :=
      F.mixed_disjoint_bad.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hf : (F.mixed.filter fun e => F.hiEnd e = v) ∪ (F.bad.filter (F.Incident v))
        ⊆ F.edges.filter (F.Incident v) :=
      Finset.union_subset hm (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h := Finset.card_le_card hf
    rw [Finset.card_union_of_disjoint hd] at h
    change _ + F.degAt F.bad v ≤ F.deg v at h
    have h₁ := F.used_bad_in_exception ht hb hv
    have h₃ := hmax v
    omega
  · have he : (F.mixed.filter fun e => F.hiEnd e = v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hs, hh⟩ := Finset.mem_filter.mp hx
      exact hv (hh ▸ (F.mixed_endpt hs).1)
    simp [he]

lemma low_injective (hpos : ∀ x, 1 ≤ F.deg x) (hmax : ∀ x, F.deg x ≤ 3)
    (hm : F.mid.card = 0) :
    Set.InjOn F.loEnd (↑F.mixed : Set V) := by
  intro x hx y hy hxy
  have hnn := (F.mixed_endpt (Finset.mem_coe.mp hx)).2.1
  have hv3 : F.deg (F.loEnd x) ≠ 3 := by simpa [high] using hnn
  have hv2 : F.deg (F.loEnd x) ≠ 2 := by
    intro he
    have ha : F.loEnd x ∈ F.mid := by simp [mid,he]
    rw [Finset.card_eq_zero.mp hm] at ha
    simp at ha
  have hle : F.deg (F.loEnd x) ≤ 1 := by have := hmax (F.loEnd x); omega
  have inc (e : V) (he : e ∈ F.mixed) : e ∈ F.edges.filter (F.Incident (F.loEnd e)) := by
    refine Finset.mem_filter.mpr ⟨(F.mixed_parts he).1, ?_⟩
    rcases (F.mixed_endpt he).2.2 with ⟨-,h⟩|⟨h,-⟩
    · exact Or.inr h
    · exact Or.inl h
  have ha := inc x (Finset.mem_coe.mp hx)
  have hb := inc y (Finset.mem_coe.mp hy)
  rw [← hxy] at hb
  exact Finset.card_le_one.mp hle x ha y hb

theorem eligible_five (hpos : ∀ x, 1 ≤ F.deg x) (hmax : ∀ x, F.deg x ≤ 3)
    (htree : Fintype.card V = F.edges.card + 1) (hlen : 21 ≤ F.edges.card) :
    ∃ m ⊆ F.edges \ F.bad, m.card = 5 ∧
      ∀ x ∈ m, ∀ y ∈ m, x ≠ y → ¬ F.EConflict x y := by
  classical
  let s := F.edges \ F.bad
  have hsub : s ⊆ F.edges := Finset.sdiff_subset
  have hbadsub : F.bad ⊆ F.edges := Finset.filter_subset _ _
  suffices hh : 13 ≤ s.card ∨ (F.high.card = 10 ∧ F.mid.card = 0 ∧ F.bad.card = 9) by
    rcases hh with h | ⟨ht, hm, hb⟩
    · exact F.five_of_thirteen s (fun p => (F.degAt_anti hsub p).trans (hmax p))
        (fun x hx => (Finset.mem_filter.mp (hsub hx)).2) h
    · have hc := F.mixed_count
      rw [ht,hb] at hc
      obtain ⟨m, hs, h5, hh⟩ := F.five_of_highLow F.mixed F.hiEnd F.loEnd
        (by omega)
        (fun x hx y hy h => (F.mixed_endpt hy).2.1 (h ▸ (F.mixed_endpt hx).1))
        (fun _ hx => (F.mixed_endpt hx).2.2)
        (F.low_injective hpos hmax hm) (F.mixed_le_two ht hb hmax)
      refine ⟨m, fun x hx => Finset.mem_sdiff.mpr ⟨(F.mixed_parts (hs hx)).1, ?_⟩, h5, hh⟩
      exact fun he => Finset.disjoint_left.mp F.mixed_disjoint_bad (hs hx) he
  have hd := Finset.card_sdiff_of_subset hbadsub
  by_cases nh : F.high.Nonempty
  · have ht := Finset.card_pos.mpr nh
    have hb := F.card_bad nh
    have hdeg := F.degree_balance hpos hmax htree
    have h := SempleSix.enough_eligible_or_exception _ _ _ F.bad.card hlen ht hdeg (by omega)
    rcases h with h | ⟨-,ht,hm,hb⟩
    · exact Or.inl (by simpa [s,hd] using h)
    · exact Or.inr ⟨ht,hm,hb⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp nh
    have hz : F.bad = ∅ := by
      unfold bad
      simp [he]
    left
    simpa [s,hz] using (show 13 ≤ F.edges.card by omega)

#print axioms degAt_sum
#print axioms card_bad
#print axioms degree_balance
#print axioms eligible_five

end SempleSix.ParentForest
