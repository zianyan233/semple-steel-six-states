import Contract
import ContractValence

namespace SempleSix.ParentForest.Chosen
open SimpleGraph
variable {V C : Type} [Fintype V] [DecidableEq V] {F : ParentForest V}
variable (M : Chosen F)

lemma project_eq_parent_iff {v p : V} (h : F.parent v = some p) :
    M.project v = M.project p ↔ v ∈ M.drop := by
  by_cases hv : v ∈ M.drop
  · have ep := Option.some.inj ((F.holds_prev (M.subset hv)).symm.trans h)
    have hp : p ∉ M.drop := ep ▸ M.parent_kept hv
    simp [project,hv,hp,ep]
  · simp only [hv, iff_false]
    intro he
    have H := lt_of_le_of_lt (M.proj_height p) (F.step h)
    have K : (M.project p).val = v := by
      simpa [project,hv] using (congrArg Subtype.val he.symm)
    rw [K] at H
    exact Nat.lt_irrefl _ H

lemma matched_adj_of_proj {a b : V} (h : F.graph.Adj a b)
    (p : M.project a = M.project b) :
    (F.parent a = some b ∧ a ∈ M.drop) ∨ (F.parent b = some a ∧ b ∈ M.drop) := by
  rcases h with h|h
  · exact Or.inl ⟨h,(M.project_eq_parent_iff h).mp p⟩
  · exact Or.inr ⟨h,(M.project_eq_parent_iff h).mp p.symm⟩

lemma matching_proper {u v w : V} (a : F.graph.Adj u v) (b : F.graph.Adj u w)
    (ne : v ≠ w) (pa : M.project u = M.project v) (pb : M.project u = M.project w) : False := by
  rcases M.matched_adj_of_proj a pa with ⟨A,hA⟩|⟨A,hA⟩ <;>
  rcases M.matched_adj_of_proj b pb with ⟨B,hB⟩|⟨B,hB⟩
  · exact ne (Option.some.inj (A.symm.trans B))
  · exact M.unique u hA w hB b.ne (Or.inr (Or.inl B))
  · exact M.unique v hA u hB a.ne.symm (Or.inl A)
  · exact M.unique v hA w hB ne (Or.inr (Or.inr (A.trans B.symm)))

lemma old_pair_eq_if_image {a b c d : V} (ha : F.graph.Adj a b) (hb : F.graph.Adj c d)
    (hA : M.project a ≠ M.project b) (hB : M.project c ≠ M.project d)
    (eq : s(M.project a,M.project b) = s(M.project c,M.project d)) :
    s(a,b) = s(c,d) := by
  have aux {v w p q : V} (h₁ : F.parent v = some w) (h₂ : F.parent p = some q)
      (nv : M.project v ≠ M.project w) (np : M.project p ≠ M.project q)
      (he : s(M.project v,M.project w) = s(M.project p,M.project q)) :
      s(v,w) = s(p,q) := by
    have av := M.edge_proj_inj (fun h => nv ((M.project_eq_parent_iff h₁).mpr h))
      (fun h => np ((M.project_eq_parent_iff h₂).mpr h)) h₁ h₂ he
    subst p
    rw [Option.some.inj (h₁.symm.trans h₂)]
  rcases ha with a₁|a₁ <;> rcases hb with b₁|b₁
  · exact aux a₁ b₁ hA hB eq
  · exact (aux a₁ b₁ hA hB.symm (eq.trans Sym2.eq_swap)).trans Sym2.eq_swap
  · exact Sym2.eq_swap.trans (aux a₁ b₁ hA.symm hB (Sym2.eq_swap.trans eq))
  · exact Sym2.eq_swap.trans ((aux a₁ b₁ hA.symm hB.symm
      (Sym2.eq_swap.trans (eq.trans Sym2.eq_swap))).trans Sym2.eq_swap)

noncomputable def liftPaint (E : EdgePaint M.smaller.graph C) : EdgePaint F.graph (Option C) where
  atEdge e := if (e.map M.project).IsDiag then none else some (E.atEdge (e.map M.project))
  proper := by
    intro u v w a b ne
    simp only [Sym2.map_pair_eq, Sym2.mk_isDiag_iff]
    by_cases ha : M.project u = M.project v <;> by_cases hb : M.project u = M.project w
    · exact (M.matching_proper a b ne ha hb).elim
    · rw [if_pos ha, if_neg hb]; exact fun h => Option.noConfusion h
    · rw [if_neg ha, if_pos hb]; exact fun h => Option.noConfusion h
    · simp only [if_neg ha, if_neg hb, Option.some.injEq]
      have A : M.smaller.graph.Adj (M.project u) (M.project v) :=
        (M.edge_project a).resolve_left (fun h => ha h.1)
      have B : M.smaller.graph.Adj (M.project u) (M.project w) :=
        (M.edge_project b).resolve_left (fun h => hb h.1)
      suffices M.project v ≠ M.project w by
        exact fun h => E.proper A B this (Option.some.inj h)
      intro h
      have z := M.old_pair_eq_if_image a b ha hb (by rw [h])
      rcases Sym2.eq_iff.mp z with h|h
      · exact ne h.2
      · exact b.ne h.1

@[simp] theorem liftPaint_eq (E : EdgePaint M.smaller.graph C) (u v : V) :
    (M.liftPaint E).atEdge s(u,v) =
      if M.project u = M.project v then none else some (E.atEdge s(M.project u,M.project v)) := by
  simp [liftPaint, Sym2.mk_isDiag_iff]

lemma paint_count_by_child (F : ParentForest V) (E : EdgePaint F.graph C) [DecidableEq C] (c : C) :
    (F.graph.edgeFinset.filter (fun e => E.atEdge e = c)).card =
      (F.edges.filter fun x => E.atEdge s(x,F.prev x) = c).card := by
  have eq :
      (F.graph.edgeFinset.filter (fun e => E.atEdge e = c)) =
        (F.edges.filter fun x => E.atEdge s(x,F.prev x) = c).image (fun x => s(x,F.prev x)) := by
    rw [F.edges_graph]
    ext e
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,h⟩
  rw [eq, Finset.card_image_of_injOn]
  exact F.edge_map_inj.mono (fun _ h => Finset.filter_subset _ _ h)

theorem liftPaint_count_none [DecidableEq C] (E : EdgePaint M.smaller.graph C) :
    (F.graph.edgeFinset.filter (fun e => (M.liftPaint E).atEdge e = none)).card = M.drop.card := by
  rw [paint_count_by_child]
  congr
  ext x
  rw [Finset.mem_filter, M.liftPaint_eq]
  refine ⟨fun ⟨hx,h⟩ => ?_,fun h => ?_⟩
  · have hp := (M.project_eq_parent_iff (F.holds_prev hx))
    by_cases a : x ∈ M.drop
    · exact a
    · rw [if_neg (hp.not.mpr a)] at h
      cases h
  · have hx := M.subset h
    exact ⟨hx,by rw [if_pos ((M.project_eq_parent_iff (F.holds_prev hx)).mpr h)]⟩

theorem liftPaint_count_some [DecidableEq C] (E : EdgePaint M.smaller.graph C) (c : C) :
    (F.graph.edgeFinset.filter (fun e => (M.liftPaint E).atEdge e = some c)).card =
      (M.smaller.graph.edgeFinset.filter (fun e => E.atEdge e = c)).card := by
  rw [paint_count_by_child, paint_count_by_child]
  have survives (a : V) (ha : a ∈ F.edges.filter (fun e =>
      (M.liftPaint E).atEdge s(e,F.prev e) = some c)) : a ∉ M.drop := by
    have hx := (Finset.mem_filter.mp ha).1
    have hh := (Finset.mem_filter.mp ha).2
    rw [M.liftPaint_eq] at hh
    intro h
    rw [if_pos ((M.project_eq_parent_iff (F.holds_prev hx)).mpr h)] at hh
    cases hh
  apply Finset.card_bij (fun a ha => (⟨a,survives a ha⟩ : M.Remain))
  · intro a ha
    have hx := (Finset.mem_filter.mp ha).1
    have hp := (M.project_eq_parent_iff (F.holds_prev hx))
    have notRemoved : a ∉ M.drop := by
      intro h
      have hh := (Finset.mem_filter.mp ha).2
      rw [M.liftPaint_eq, if_pos (hp.mpr h)] at hh
      cases hh
    refine Finset.mem_filter.mpr ⟨(M.kept_edges ⟨a,notRemoved⟩).mpr hx,?_⟩
    have hh := (Finset.mem_filter.mp ha).2
    rw [M.liftPaint_eq, if_neg (hp.not.mpr notRemoved)] at hh
    rw [M.prev_proj (he := notRemoved) hx]
    have he : M.project a = (⟨a,survives a ha⟩ : M.Remain) := by simp [project,survives a ha]
    rw [he] at hh
    exact Option.some.inj hh
  · intro a ha b hb h
    exact congrArg Subtype.val h
  · intro v hv
    have hx : v.val ∈ F.edges := (M.kept_edges v).mp (Finset.mem_filter.mp hv).1
    refine ⟨v.val, Finset.mem_filter.mpr ⟨hx,?_⟩, Subtype.ext rfl⟩
    have hh := (Finset.mem_filter.mp hv).2
    rw [M.liftPaint_eq, if_neg ((M.project_eq_parent_iff (F.holds_prev hx)).not.mpr v.property)]
    change some (E.atEdge s(M.project v.val,M.project (F.prev v.val))) = some c
    rw [M.project_keep, ← M.prev_proj (he := v.property) hx, Option.some.injEq]
    exact hh

#print axioms liftPaint_count_none
#print axioms liftPaint_count_some
#print axioms liftPaint_eq
end SempleSix.ParentForest.Chosen
