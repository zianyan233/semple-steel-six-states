import ContractValence

namespace SempleSix.ParentForest.Chosen
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
variable {F : ParentForest V} (M : Chosen F) (pin : X → V)

private lemma pinned_eq {A B : Type} [Fintype A] [DecidableEq B] (p : A → B) (v : B) :
    pinnedCount p v = (Finset.univ.filter fun x => p x = v).card := by
  unfold pinnedCount
  congr

lemma label_available (val : ∀ v, F.deg v + pinnedCount pin v = 3)
    (eligible : M.drop ⊆ F.edges \ F.bad) :
    ∀ e : M.drop, ∃ x, pin x = e.val ∨ pin x = F.prev e.val := by
  classical
  intro e
  have notBad := (Finset.mem_sdiff.mp (eligible e.property)).2
  have he := M.subset e.property
  have low : F.deg e.val ≤ 2 ∨ F.deg (F.prev e.val) ≤ 2 := by
    by_contra! H
    have a := val e.val
    have b := val (F.prev e.val)
    apply notBad
    exact Finset.mem_filter.mpr ⟨he,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have pos {v} (h : F.deg v ≤ 2) : ∃ x, pin x = v := by
    have eq := val v
    have big : 0 < pinnedCount pin v := by omega
    rw [pinned_eq] at big
    obtain ⟨x,hx⟩ := Finset.card_pos.mp big
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  rcases low with l|l
  · obtain ⟨x,h⟩ := pos l
    exact ⟨x,Or.inl h⟩
  · obtain ⟨x,h⟩ := pos l
    exact ⟨x,Or.inr h⟩

noncomputable def removeLabel
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    M.drop → X := fun e => Classical.choose (M.label_available pin val eligible e)

lemma removeLabel_projects (val : ∀ v, F.deg v + pinnedCount pin v = 3)
    (eligible : M.drop ⊆ F.edges \ F.bad) (e : M.drop) :
    M.project (pin (M.removeLabel pin val eligible e)) = M.project e.val := by
  have he := Classical.choose_spec (M.label_available pin val eligible e)
  change pin (M.removeLabel pin val eligible e) = e.val ∨
    pin (M.removeLabel pin val eligible e) = F.prev e.val at he
  rcases he with h|h
  · rw [h]
  · rw [h]
    apply Subtype.ext
    rw [M.project_drop e.property]
    simp [project,M.parent_kept e.property]

lemma removeLabel_inj (val : ∀ v, F.deg v + pinnedCount pin v = 3)
    (eligible : M.drop ⊆ F.edges \ F.bad) :
    Function.Injective (M.removeLabel pin val eligible) := by
  intro e f he
  have ep := M.removeLabel_projects pin val eligible e
  have fp := M.removeLabel_projects pin val eligible f
  rw [he,fp] at ep
  have ea := (M.mem_lost (M.project e.val) e.val).mpr ⟨e.property,rfl⟩
  have fa := (M.mem_lost (M.project e.val) f.val).mpr ⟨f.property,ep⟩
  exact Subtype.ext (Finset.card_le_one.mp (M.lost_le _) _ ea _ fa)

noncomputable def removedTaxa (val : ∀ v, F.deg v + pinnedCount pin v = 3)
    (eligible : M.drop ⊆ F.edges \ F.bad) : Finset X :=
  M.drop.attach.map ⟨M.removeLabel pin val eligible,M.removeLabel_inj pin val eligible⟩

abbrev KeepTaxon (val : ∀ v, F.deg v + pinnedCount pin v = 3)
    (eligible : M.drop ⊆ F.edges \ F.bad) :=
  {x : X // x ∉ M.removedTaxa pin val eligible}

noncomputable def newPin
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    M.KeepTaxon pin val eligible → M.Remain :=
  fun x => M.project (pin x.val)

lemma keep_count
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    Fintype.card (M.KeepTaxon pin val eligible) = Fintype.card X - M.drop.card := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ \ M.removedTaxa pin val eligible) (by simp)]
  simp [removedTaxa, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

lemma project_pins_sum (p : M.Remain) :
    (∑ v ∈ M.fiber p, pinnedCount pin v) = (Finset.univ.filter (fun x => M.project (pin x) = p)).card := by
  classical
  simp_rw [pinned_eq]
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X) (M.fiber p) pin
  simpa only [M.mem_fiber] using h

lemma removed_at_count (p : M.Remain)
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    ((M.removedTaxa pin val eligible).filter (fun x => M.project (pin x) = p)).card =
      (M.lost p).card := by
  classical
  unfold removedTaxa
  symm
  have hv (e : V) (he : e ∈ M.lost p) : e ∈ M.drop := ((M.mem_lost p e).mp he).1
  apply Finset.card_bij (fun e he => M.removeLabel pin val eligible ⟨e,hv e he⟩)
  · intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_map.mpr ⟨⟨e,hv e he⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
    exact (M.removeLabel_projects pin val eligible _).trans ((M.mem_lost p e).mp he).2
  · intro a ha b hb h
    exact congrArg Subtype.val (M.removeLabel_inj pin val eligible h)
  · intro x hx
    obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨e,he',rfl⟩ := Finset.mem_map.mp hmem
    have hh : M.project e.val = p := (M.removeLabel_projects pin val eligible e).symm.trans he
    exact ⟨e.val,(M.mem_lost p _).mpr ⟨e.property,hh⟩,rfl⟩

lemma new_pins_count (p : M.Remain)
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    pinnedCount (M.newPin pin val eligible) p + (M.lost p).card =
      ∑ v ∈ M.fiber p, pinnedCount pin v := by
  classical
  rw [M.project_pins_sum pin, ← M.removed_at_count pin p val eligible]
  let a : Finset X := Finset.univ.filter fun x => M.project (pin x) = p
  let b : Finset X := (M.removedTaxa pin val eligible).filter fun x => M.project (pin x) = p
  have hsub : b ⊆ a := Finset.filter_subset_filter _ (Finset.subset_univ _)
  have ha : pinnedCount (M.newPin pin val eligible) p = (a \ b).card := by
    rw [pinned_eq]
    have survives (x : X) (hx : x ∈ a \ b) : x ∉ M.removedTaxa pin val eligible := by
      intro h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2⟩)
    symm
    apply Finset.card_bij (fun x hx => (⟨x,survives x hx⟩ : M.KeepTaxon pin val eligible))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2⟩
    · intro x hx y hy h
      exact congrArg Subtype.val h
    · intro x hx
      refine ⟨x.val,Finset.mem_sdiff.mpr ⟨?_,?_⟩, Subtype.ext rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
      · intro he
        exact x.property (Finset.mem_filter.mp he).1
  rw [ha,Finset.card_sdiff_add_card_eq_card hsub]

theorem contract_valence
    (val : ∀ v, F.deg v + pinnedCount pin v = 3) (eligible : M.drop ⊆ F.edges \ F.bad) :
    ∀ p, M.smaller.deg p + pinnedCount (M.newPin pin val eligible) p = 3 := by
  intro p
  have ha := M.cover_card p
  have hb := M.new_pins_count pin p val eligible
  have hc := M.fiber_card p
  have hsum : (∑ v ∈ M.fiber p, (F.deg v + pinnedCount pin v)) =
      ∑ _v ∈ M.fiber p, (3 : Nat) := Finset.sum_congr rfl (fun v _ => val v)
  rw [Finset.sum_add_distrib, ha, ← hb] at hsum
  simp only [Finset.sum_const] at hsum
  change _ = (M.fiber p).card * 3 at hsum
  omega

#print axioms removeLabel_inj
#print axioms keep_count
#print axioms contract_valence

end SempleSix.ParentForest.Chosen
