import BranchCover

namespace SempleSix
open SimpleGraph
variable {V X : Type} {b : Branch} {G : SimpleGraph V} {pin : X → V}
namespace Branch

theorem edge_card (b : Branch) : Fintype.card b.Edge = b.weight := by
  let e : b.Edge ≃ ↥b.nodes.toFinset :=
    { toFun := fun x => ⟨x.val,List.mem_toFinset.mpr x.property⟩
      invFun := fun x => ⟨x.val,List.mem_toFinset.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe,List.toFinset_card_of_nodup b.nodes_nodup,
    b.weight_nodes]

theorem vertex_card (b : Branch) : Fintype.card b.Vertex = b.weight + 1 := by
  change Fintype.card (Option b.Edge) = _
  rw [Fintype.card_option, edge_card]

def graphEdge (F : b.Vertex ≃ V) (e : b.Edge) := s(F (b.origin e),F (some e))

theorem graphEdge_injective (F : b.Vertex ≃ V) : Function.Injective (graphEdge F) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨_,h₁⟩ | ⟨h₁,h₂⟩
  · exact Option.some.inj (F.injective h₁)
  · have lt₁ := b.parent_decreases (some e) (b.origin e) rfl
    have lt₂ := b.parent_decreases (some f) (b.origin f) rfl
    rw [F.injective h₁] at lt₁
    rw [← F.injective h₂] at lt₂
    omega

theorem graphEdge_disjoint (F : b.Vertex ≃ V) {colour : b.Edge → C4}
    (hp : b.IsProper colour) {e f : b.Edge} (diff : e ≠ f) (same : colour e = colour f)
    {x : V} (he : x ∈ graphEdge F e) (hf : x ∈ graphEdge F f) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := hp e f diff same
  rcases Sym2.mem_iff.mp he with a|a <;> rcases Sym2.mem_iff.mp hf with b'|b'
  · exact h₁ (F.injective (a.symm.trans b'))
  · exact h₂ (F.injective (a.symm.trans b'))
  · exact h₃ (F.injective (a.symm.trans b'))
  · exact diff (Option.some.inj (F.injective (a.symm.trans b')))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem graphEdge_image (F : b.Vertex ≃ V) (hG : G.IsTree) (hc : Tree.Cover G pin b F) :
    Finset.univ.image (graphEdge F) = G.edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hs
    exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hc.edge e))
  · rw [Finset.card_image_of_injective _ (graphEdge_injective F), Finset.card_univ,edge_card]
    have ht := hG.card_edgeFinset
    have hv := Fintype.card_congr F
    rw [vertex_card] at hv
    omega

theorem makePaint (F : b.Vertex ≃ V) (hG : G.IsTree) (hc : Tree.Cover G pin b F)
    (colour : b.Edge → C4) (proper : b.IsProper colour) :
    ∃ E : EdgePaint G C4, (∀ e, E.atEdge (graphEdge F e) = colour e) ∧
    ∀ c, (G.edgeFinset.filter (fun e => E.atEdge e = c)).card =
      (Finset.univ.filter (fun e => colour e = c)).card := by
  let χ := Function.extend (graphEdge F) colour (fun _ => 0)
  have ext : ∀ e, χ (graphEdge F e) = colour e :=
    (graphEdge_injective F).extend_apply _ _
  have onto : ∀ x ∈ G.edgeFinset, ∃ e, graphEdge F e = x := by
    intro x hx
    rw [← graphEdge_image F hG hc] at hx
    obtain ⟨e,_,h⟩ := Finset.mem_image.mp hx
    exact ⟨e,h⟩
  have proper' : ∀ {u v w}, G.Adj u v → G.Adj u w → v ≠ w → χ s(u,v) ≠ χ s(u,w) := by
    intro u v w hv hw ne eq
    obtain ⟨e,he⟩ := onto _ (mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hv))
    obtain ⟨f,hf⟩ := onto _ (mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hw))
    have diff : e ≠ f := by
      intro ef
      subst f
      rcases Sym2.eq_iff.mp (he.symm.trans hf) with same|rev
      · exact ne same.2
      · exact hv.ne rev.2.symm
    have same : colour e = colour f := by rw [← ext,← ext,he,hf,eq]
    exact graphEdge_disjoint F proper diff same (x := u)
      (by rw [he]; exact Sym2.mem_mk_left _ _) (by rw [hf]; exact Sym2.mem_mk_left _ _)
  refine ⟨⟨χ,proper'⟩,ext,?_⟩
  intro c
  symm
  apply Finset.card_bij (fun e _ => graphEdge F e)
  · intro e he
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hc.edge e)),
      (ext e).trans (Finset.mem_filter.mp he).2⟩
  · exact fun _ _ _ _ eq => graphEdge_injective F eq
  · intro x hx
    obtain ⟨e,rfl⟩ := onto x (Finset.mem_filter.mp hx).1
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ext e).symm.trans (Finset.mem_filter.mp hx).2⟩,
      rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem universal_of_allBags (F : b.Vertex ≃ V) (hG : G.IsTree) (hc : Tree.Cover G pin b F)
    {colour : b.Edge → C4} (bags : b.AllBags colour) (E : EdgePaint G C4)
    (ext : ∀ e, E.atEdge (graphEdge F e) = colour e) :
    (E.pattern hG pin).Universal := by
  intro U T M v
  let H : b.Vertex → Row T := fun x c => M.R (E.state (F x) c)
  have steps : ∀ e, Step (colour e) (H (b.origin e)) (H (some e)) := by
    intro e
    have adj := hc.edge e
    constructor
    · apply M.disjoint (s := E.state (F (b.origin e)) (colour e))
        (t := E.state (F (some e)) (colour e)) rfl
      intro eq
      exact E.path_colour_absent hG eq
        (p := adj.toWalk) (by simp [Adj.toWalk, Walk.cons_isPath_iff, adj.ne])
        (e := graphEdge F e) (by simp [graphEdge,Adj.toWalk]) (ext e)
    · intro c hne
      exact congrArg M.R (E.equal_for_adj adj (fun he => hne (he.symm.trans (ext e))))
  have labels : ∀ t, Joint (H (b.pin t)) := by
    intro t
    obtain ⟨x,hx⟩ := hc.labels t
    refine ⟨M.attach x, fun c => ?_⟩
    change (M.R (E.state (F (b.pin t)) c)).has _
    rw [← hx]
    exact M.labels x c
  obtain ⟨x,hx⟩ := F.surjective v
  subst v
  exact bags H steps labels x

end Branch

/-- All finite bases, quantified over every trivalent phylogenetic skeleton.
Neither shape enumeration nor external certificate checking is assumed. -/
theorem base_graph [Fintype V] [Fintype X] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsTree) (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (lo : 19 ≤ Fintype.card X) (hi : Fintype.card X ≤ 23) :
    ∃ E : EdgePaint G (Fin 4),
      (∀ c, 1 ≤ (G.edgeFinset.filter (fun e => E.atEdge e = c)).card ∧
         (G.edgeFinset.filter (fun e => E.atEdge e = c)).card ≤ 5) ∧
      (E.pattern hG pin).Universal := by
  have card := card_internal_eq G hG pin valence
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,F,hc⟩ := Tree.rooted_cover hG valence
  have hv := Fintype.card_congr F
  rw [Branch.vertex_card] at hv
  obtain ⟨colour, proper, bound, bags⟩ := b.base_edges (by omega) (by omega)
  obtain ⟨E,ext,hcount⟩ := Branch.makePaint F hG hc colour proper
  refine ⟨E,?_,Branch.universal_of_allBags F hG hc bags E ext⟩
  intro c
  rw [hcount]
  exact bound c

#print axioms base_graph
end SempleSix
