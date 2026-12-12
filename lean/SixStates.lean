import Ports

namespace SempleSix.EdgePaint
open SimpleGraph
variable {V C X : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgePaint G C)

theorem rooted_model (hG : G.IsTree) (r : V) :
    ∃ T : Tree V, T.addr r = [] ∧ (∀ u v, G.Adj u v ↔ T.Adj u v) := by
  let code := fun z : V => (Fintype.equivFin V z).val
  have hi : Function.Injective code := fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)
  refine ⟨addressTree G hG r code hi, ?_, fun _ _ => graph_adj_iff G hG r code hi⟩
  change (rootWalk G hG r r).support.tail.map code = []
  rw [← rootWalk_unique G hG r r .nil Walk.IsPath.nil]
  rfl

/-- Assign a non-root component to its shallowest vertex's deleted parent edge.
The exceptional component gets none. No connected-component counting formula
is needed. -/
theorem component_embedding [DecidableEq C] (hG : G.IsTree) (c : C) :
    Nonempty ((E.cut c).ConnectedComponent ↪
      Option ↥(G.edgeFinset.filter fun e => E.atEdge e = c)) := by
  classical
  let r := Classical.choice hG.isConnected.nonempty
  obtain ⟨T,root,adj⟩ := rooted_model hG r
  let F := T.toParentForest
  have chooseRoot (z : (E.cut c).ConnectedComponent) :
      ∃ v : V, v ∈ z.supp ∧ ∀ u ∈ z.supp, F.height v ≤ F.height u := by
    obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image z.supp.toFinset F.height
      (Set.toFinset_nonempty.mpr z.nonempty_supp)
    exact ⟨v,Set.mem_toFinset.mp hv,fun u hu => hmin u (Set.mem_toFinset.mpr hu)⟩
  choose top inside smallest using chooseRoot
  have eqTop {z w : (E.cut c).ConnectedComponent} (h : top z = top w) : z = w := by
    have hz := (z.mem_supp_iff _).mp (inside z)
    rw [h] at hz
    exact hz.symm.trans ((w.mem_supp_iff _).mp (inside w))
  have eligible (z : (E.cut c).ConnectedComponent) (hz : top z ≠ r) : top z ∈ F.edges := by
    rw [show F.edges = Finset.univ.erase r from T.root_unique root]
    exact Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩
  let D := G.edgeFinset.filter fun e => E.atEdge e = c
  have charge (z : (E.cut c).ConnectedComponent) (hz : top z ≠ r) :
      s(top z, F.prev (top z)) ∈ D := by
    have hp := F.holds_prev (eligible z hz)
    have he := (adj _ _).mpr (T.adj_iff_parent.mpr (.inr hp))
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr he),?_⟩
    by_contra ne
    have inCut : (E.cut c).Adj (top z) (F.prev (top z)) := E.cut_adj.mpr ⟨he,ne⟩
    have hb := (z.mem_supp_congr_adj inCut).mp (inside z)
    exact Nat.not_le_of_gt (F.step hp) (smallest z _ hb)
  let f : (E.cut c).ConnectedComponent → Option ↥D :=
    fun z => if h : top z = r then none else some ⟨_,charge z h⟩
  refine ⟨⟨f,?_⟩⟩
  intro z w eq
  by_cases hz : top z = r <;> by_cases hw : top w = r
  · exact eqTop (hz.trans hw.symm)
  · simp [f,hz,hw] at eq
  · simp [f,hz,hw] at eq
  · unfold f at eq
    rw [dif_neg hz,dif_neg hw] at eq
    have edges := congrArg Subtype.val (Option.some.inj eq)
    exact eqTop (F.edge_map_inj (Finset.mem_coe.mpr (eligible z hz))
      (Finset.mem_coe.mpr (eligible w hw)) edges)

theorem six_states [DecidableEq C] (hG : G.IsTree) (c : C)
    (size : (G.edgeFinset.filter fun e => E.atEdge e = c).card ≤ 5) :
    Nonempty ((E.cut c).ConnectedComponent ↪ Fin 6) := by
  obtain ⟨e⟩ := E.component_embedding hG c
  let D := G.edgeFinset.filter fun x => E.atEdge x = c
  have bound : Fintype.card (Option ↥D) ≤ Fintype.card (Fin 6) := by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_fin]
    exact Nat.succ_le_succ size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  exact ⟨e.trans f⟩

variable [Fintype X] {pin : X → V}

/-- The deepest node of any state component has at most one surviving
neighbour; if it is the root it has none. -/
theorem far_label (hG : G.IsTree)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (c : C) (z : (E.cut c).ConnectedComponent) (r : V) :
    ∃ v ∈ z.supp, 0 < pinnedCount pin v ∧ (v = r → 2 ≤ pinnedCount pin v) := by
  classical
  obtain ⟨T,root,adj⟩ := rooted_model hG r
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image z.supp.toFinset
    (fun u => (T.addr u).length) (Set.toFinset_nonempty.mpr z.nonempty_supp)
  let bad := fun w => E.atEdge s(v,w) = c
  let ns := G.neighborFinset v
  let kept := ns.filter (fun w => ¬ bad w)
  have mx : (ns.filter bad).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ha',hx⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hy⟩ := Finset.mem_filter.mp hb
    exact E.proper ((G.mem_neighborFinset _ _).mp ha') ((G.mem_neighborFinset _ _).mp hb')
      ne (Eq.trans hx (Eq.symm hy))
  have up : ∀ a ∈ kept, T.Down a v := by
    intro a ha
    obtain ⟨had,ne⟩ := Finset.mem_filter.mp ha
    have edge := (G.mem_neighborFinset _ _).mp had
    have cut : (E.cut c).Adj v a := E.cut_adj.mpr ⟨edge,ne⟩
    have inside := (z.mem_supp_congr_adj cut).mp (Set.mem_toFinset.mp hv)
    have max := hmax a (Set.mem_toFinset.mpr inside)
    rcases (adj _ _).mp edge with ⟨_,len⟩|h
    · omega
    · exact h
  have atMost : kept.card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => (up a ha).unique_parent (up b hb))
  have total : (ns.filter bad).card + kept.card = G.degree v :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := ns) bad).trans
      (G.card_neighborFinset_eq_degree v)
  have num := valence v
  refine ⟨v,Set.mem_toFinset.mp hv,by omega,?_⟩
  intro eq
  have zero : kept.card = 0 := by
    by_contra h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have le := (up a ha).2
    rw [eq,root] at le
    simp at le
  omega

/-- Every state contains at least two distinct taxa, even when some taxa
are attached at the same internal vertex. -/
theorem two_taxa (hG : G.IsTree)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (c : C) (z : (E.cut c).ConnectedComponent) :
    ∃ x y, x ≠ y ∧ pin x ∈ z.supp ∧ pin y ∈ z.supp := by
  classical
  obtain ⟨r,_⟩ := z.nonempty_supp
  obtain ⟨v,hv,nv,_⟩ := E.far_label hG valence c z r
  obtain ⟨x,hx⟩ := Tree.pin_pos pin v nv
  obtain ⟨w,hw,nw,many⟩ := E.far_label hG valence c z v
  have xin : pin x ∈ z.supp := hx ▸ hv
  by_cases eq : w = v
  · have many' : 1 < pinnedCount pin w := many eq
    have find : ∀ v : V, 1 < pinnedCount pin v → ∃ y, y ≠ x ∧ pin y = v := by
      intro u hu
      have dd : (Finset.univ.filter fun t => pin t = u).card = pinnedCount pin u := by
        unfold pinnedCount
        congr
      obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne (dd.symm ▸ hu) x
      exact ⟨y,hne,(Finset.mem_filter.mp hy).2⟩
    obtain ⟨y,ne,hy⟩ := find w many'
    exact ⟨x,y,ne.symm,xin,hy ▸ hw⟩
  · obtain ⟨y,hy⟩ := Tree.pin_pos pin w nw
    have ne : x ≠ y := by
      intro e
      exact eq (hy.symm.trans ((congrArg pin e.symm).trans hx))
    exact ⟨x,y,ne,xin,hy ▸ hw⟩

#print axioms six_states
#print axioms two_taxa
end SempleSix.EdgePaint
