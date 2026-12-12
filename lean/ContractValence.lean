import Contract

namespace SempleSix.ParentForest.Chosen
variable {V : Type} [Fintype V] [DecidableEq V] {F : ParentForest V}
variable (M : Chosen F)

def fiber (p : M.Remain) : Finset V := Finset.univ.filter fun v => M.project v = p

def lost (p : M.Remain) : Finset V := M.drop.filter fun v => M.project v = p

lemma mem_fiber (p : M.Remain) (v : V) : v ∈ M.fiber p ↔ M.project v = p := by simp [fiber]
lemma mem_lost (p : M.Remain) (v : V) : v ∈ M.lost p ↔ v ∈ M.drop ∧ M.project v = p := by simp [lost]

lemma fiber_decomp (p : M.Remain) : M.fiber p = insert p.val (M.lost p) := by
  ext v
  rw [M.mem_fiber, Finset.mem_insert, M.mem_lost]
  by_cases h : v ∈ M.drop
  · have ne : v ≠ p.val := fun e => p.property (e ▸ h)
    simp [h,ne]
  · simpa only [h, false_and, or_false] using
      (show M.project v = p ↔ v = p.val by simp [project,h,Subtype.ext_iff])

lemma fiber_card (p : M.Remain) : (M.fiber p).card = 1 + (M.lost p).card := by
  rw [fiber_decomp, Finset.card_insert_of_notMem (fun h => p.property (M.mem_lost p p.val |>.mp h).1)]
  omega

lemma lost_le (p : M.Remain) : (M.lost p).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
  obtain ⟨hda, hpa⟩ := (M.mem_lost p a).mp ha
  obtain ⟨hdb, hpb⟩ := (M.mem_lost p b).mp hb
  by_contra ne
  apply M.unique a hda b hdb ne
  right; right
  have qa := congrArg Subtype.val hpa
  have qb := congrArg Subtype.val hpb
  rw [M.project_drop hda] at qa
  rw [M.project_drop hdb] at qb
  rw [F.holds_prev (M.subset hda), F.holds_prev (M.subset hdb), qa,qb]

lemma prev_proj {e : V} {he : e ∉ M.drop} (h : e ∈ F.edges) :
    M.smaller.prev ⟨e,he⟩ = M.project (F.prev e) := by
  unfold ParentForest.prev
  change ((F.parent e).map M.project).getD _ = _
  have H := F.holds_prev h
  conv_lhs => rw [H]
  rfl

lemma kept_edges (v : M.Remain) : v ∈ M.smaller.edges ↔ v.val ∈ F.edges := by
  simp [ParentForest.edges, smaller]

/-- Each projected vertex contains exactly one or two original vertices. -/
lemma fiber_card_cases (p : M.Remain) : (M.fiber p).card = 1 ∨ (M.fiber p).card = 2 := by
  have a := M.fiber_card p
  have b := M.lost_le p
  omega

def cutCount (p : M.Remain) : Nat :=
  ((F.edges \ M.drop).filter (fun e => M.project e = p ∨ M.project (F.prev e) = p)).card

lemma smaller_deg_count (p : M.Remain) : M.smaller.deg p = M.cutCount p := by
  unfold cutCount ParentForest.deg ParentForest.degAt
  symm
  have alive (x : V) (hx : x ∈ (F.edges \ M.drop).filter
      (fun e => M.project e = p ∨ M.project (F.prev e) = p)) : x ∉ M.drop :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  apply Finset.card_bij (fun x hx => (⟨x,alive x hx⟩ : M.Remain))
  · intro x hx
    have h := Finset.mem_filter.mp hx
    have he := (Finset.mem_sdiff.mp h.1).1
    let x' : M.Remain := ⟨x,alive x hx⟩
    have mx := (M.kept_edges x').mpr he
    refine Finset.mem_filter.mpr ⟨mx,(M.smaller.incident_eq p mx).mpr ?_⟩
    change x' = p ∨ M.smaller.prev x' = p
    rw [M.prev_proj he]
    have e : M.project x = x' := M.project_keep x'
    simpa only [e] using h.2
  · intro a ha b hb e
    exact congrArg Subtype.val e
  · intro x hx
    obtain ⟨he,hh⟩ := Finset.mem_filter.mp hx
    have H := (M.kept_edges x).mp he
    refine ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨H,x.property⟩,?_⟩,Subtype.ext rfl⟩
    rw [M.project_keep, ← M.prev_proj (he := x.property) H]
    exact (M.smaller.incident_eq p he).mp hh

lemma cover_card (p : M.Remain) :
    (∑ v ∈ M.fiber p, F.deg v) = M.smaller.deg p + 2 * (M.lost p).card := by
  classical
  have hsum := F.degAt_sum F.edges (M.fiber p) (Finset.Subset.refl _)
  change (∑ v ∈ M.fiber p, F.deg v) = _ at hsum
  simp_rw [M.mem_fiber] at hsum
  rw [hsum, M.smaller_deg_count]
  let I := F.edges.filter fun e => M.project e = p
  let J := F.edges.filter fun e => M.project (F.prev e) = p
  let D := M.lost p
  have e₁ : I ∩ J = D := by
    ext e
    simp only [I,J,D, Finset.mem_inter, Finset.mem_filter, M.mem_lost]
    constructor
    · rintro ⟨⟨eh,h₁⟩,⟨_,h₂⟩⟩
      have heq := h₁.trans h₂.symm
      have needed : e ∈ M.drop := by
        by_contra hn
        have hae : (M.project e).val = e := by simp [project,hn]
        have hheight := lt_of_le_of_lt (M.proj_height (F.prev e)) (F.step (F.holds_prev eh))
        rw [← heq,hae] at hheight
        exact Nat.lt_irrefl _ hheight
      exact ⟨needed,h₁⟩
    · rintro ⟨ed,hp⟩
      have he := M.subset ed
      have eq : M.project (F.prev e) = M.project e := by
        apply Subtype.ext
        rw [M.project_drop ed]
        simp [project,M.parent_kept ed]
      exact ⟨⟨he,hp⟩,⟨he,eq.trans hp⟩⟩
  have e₂ : (I ∪ J) \ D = (F.edges \ M.drop).filter
      (fun e => M.project e = p ∨ M.project (F.prev e) = p) := by
    ext e
    simp only [I,J,D,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter, M.mem_lost]
    by_cases hd : e ∈ M.drop
    · have eq : M.project (F.prev e) = M.project e := by
        apply Subtype.ext
        rw [M.project_drop hd]
        simp [project,M.parent_kept hd]
      simp [hd,eq]
    · tauto
  have h₁ := Finset.card_union_add_card_inter I J
  have h₂ := Finset.card_sdiff_add_card_inter (I ∪ J) D
  have hsub : D ⊆ I ∪ J := by rw [← e₁]; exact Finset.inter_subset_left.trans Finset.subset_union_left
  rw [Finset.inter_eq_right.mpr hsub, e₂] at h₂
  rw [e₁] at h₁
  change I.card + J.card = _ + 2 * D.card
  unfold cutCount
  omega

#print axioms smaller_deg_count
#print axioms cover_card
#print axioms fiber_card_cases
end SempleSix.ParentForest.Chosen
