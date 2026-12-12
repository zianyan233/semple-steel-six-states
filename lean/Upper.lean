import BaseGraph
import ContractLabels
import LiftGraph

namespace SempleSix

open SimpleGraph

/-- An optimal proper cut-colouring in the given number of characters; the
universal bag property is strictly stronger than unique tree reconstruction. -/
def OptimalPaint {V X : Type} [Fintype V] [Fintype X] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (pin : X → V) : Prop := by
  classical
  exact ∃ (C : Type) (dim : Fintype C), Fintype.card C = characters (Fintype.card X) ∧
      ∃ E : EdgePaint G C,
        (∀ c, 1 ≤ (G.edgeFinset.filter (fun e => E.atEdge e = c)).card ∧
         (G.edgeFinset.filter (fun e => E.atEdge e = c)).card ≤ 5) ∧
        (E.pattern hG pin).Universal

private lemma rootAddr_nil {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (h : G.IsTree) (r : V) (code : V → Nat) :
    walkAddr G h r code r = [] := by
  unfold walkAddr
  rw [← rootWalk_unique G h r r (SimpleGraph.Walk.nil) (by simp)]
  rfl

private theorem transferOptimal {V X : Type} [Fintype V] [Fintype X]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (eq : H = G) (hG : G.IsTree) (hH : H.IsTree) (pin : X → V) :
    OptimalPaint H hH pin → OptimalPaint G hG pin := by
  subst H
  exact fun h => by convert h

theorem optimalPaint (n : Nat) (hn : 19 ≤ n) :
    ∀ {V X : Type} [Fintype V] [Fintype X] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (hG : G.IsTree) (pin : X → V),
        Fintype.card X = n → (∀ v, G.degree v + pinnedCount pin v = 3) →
          OptimalPaint G hG pin := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V X iV iX dV G dG hG pin cn val
    classical
    unfold OptimalPaint
    by_cases small : n ≤ 23
    · obtain ⟨E,capacity,hE⟩ := base_graph hG val (by omega) (by omega)
      refine ⟨Fin 4,inferInstance,?_,E,?_,hE⟩
      · simp only [Fintype.card_fin]; unfold characters; omega
      · exact fun c => by convert capacity c
    · let root := Classical.choice hG.isConnected.nonempty
      let code : V → Nat := fun v => (Fintype.equivFin V v).val
      have hi : Function.Injective code := fun _ _ e =>
        (Fintype.equivFin V).injective (Fin.ext e)
      let T := addressTree G hG root code hi
      let F := T.toParentForest
      have same (v w : V) : G.Adj v w ↔ T.Adj v w := graph_adj_iff G hG root code hi
      have sameG : F.graph = G := by
        ext v w
        exact (T.adj_iff_parent (u := w) (v := v)).symm.trans ((same w v).symm.trans (G.adj_comm w v))
      have hr : T.addr root = [] := rootAddr_nil G hG root code
      have root' (v : V) : F.parent v = none ↔ v = root := by
        unfold F Tree.toParentForest
        by_cases h : (T.addr v).length = 0
        · have he : v = root := T.inj ((List.length_eq_zero_iff.mp h).trans hr.symm)
          simp [he,hr]
        · have he : v ≠ root := fun e => h (by simp [e,hr])
          simp [he,h]
      have deg_eq (v : V) : F.deg v = G.degree v := T.degree_parent_eq G same v
      have hG' : F.graph.IsTree := sameG.symm ▸ hG
      have hval : ∀ v, F.deg v + pinnedCount pin v = 3 := by
        intro v; rw [deg_eq]; exact val v
      have hh : Fintype.card V = F.edges.card + 1 := by
        have h := T.root_unique hr
        rw [show F.edges = Finset.univ.erase root from h, Finset.card_erase_add_one (Finset.mem_univ root),
            Finset.card_univ]
      have cardG := card_internal_eq G hG pin val
      haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have pos (v : V) : 1 ≤ F.deg v := by
        rw [deg_eq]
        exact hG.isConnected.preconnected.degree_pos_of_nontrivial v
      have maxd (v : V) : F.deg v ≤ 3 := by have := hval v; omega
      obtain ⟨m, sub, m5, mj⟩ := F.eligible_five pos maxd hh (by omega)
      let M : ParentForest.Chosen F := ⟨m,sub.trans Finset.sdiff_subset,mj⟩
      have elig : M.drop ⊆ F.edges \ F.bad := sub
      let oldpin := M.newPin pin hval elig
      have hc : Fintype.card (M.KeepTaxon pin hval elig) = n - 5 := by
        have hm := M.keep_count pin hval elig
        change M.drop.card = 5 at m5
        omega
      have htree := M.graphSmaller_tree root'
      have val' : ∀ u, M.smaller.graph.degree u + pinnedCount oldpin u = 3 := by
        intro u
        have hd := M.smaller.degree_graph u
        rw [← hd]
        exact M.contract_valence pin hval elig u
      have oldCert := ih (n-5) (by omega) (by omega) M.smaller.graph htree oldpin hc val'
      unfold OptimalPaint at oldCert
      obtain ⟨C,dC,nC,E,cap,uE⟩ := oldCert
      letI : Fintype C := dC
      let newE := M.liftPaint E
      have newU : (newE.pattern hG' pin).Universal := M.lift_universal E hG' htree
        (fun v => by rw [← F.degree_graph v]; exact hval v) Subtype.val (fun _ => rfl) uE
      have newCap (c : Option C) :
          1 ≤ (F.graph.edgeFinset.filter (fun e => newE.atEdge e = c)).card ∧
          (F.graph.edgeFinset.filter (fun e => newE.atEdge e = c)).card ≤ 5 := by
        cases c with
        | none => rw [show newE = M.liftPaint E from rfl, M.liftPaint_count_none E]; have mE : M.drop.card = 5 := m5; exact ⟨by omega, by omega⟩
        | some c =>
          rw [show newE = M.liftPaint E from rfl, M.liftPaint_count_some E c]
          exact cap c
      have charC : Fintype.card (Option C) = characters (Fintype.card X) := by
        rw [Fintype.card_option, nC, hc, cn, character_step n (by omega)]
      have cert : OptimalPaint F.graph hG' pin := by
        refine ⟨Option C,inferInstance,charC,newE,?_,newU⟩
        exact fun c => by convert newCap c
      exact transferOptimal sameG hG hG' pin cert

#print axioms optimalPaint
end SempleSix
