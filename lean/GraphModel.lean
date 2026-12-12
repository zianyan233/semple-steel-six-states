import GraphAddress
import Lift

namespace SempleSix.Pattern

open SimpleGraph
variable {V U S C X : Type} (P : Pattern V S C X)

structure GraphModel (H : SimpleGraph U) where
  region : S → Set U
  attach : X → U
  nonempty : ∀ s, (region s).Nonempty
  conn : ∀ s, ∀ a ∈ region s, ∀ b ∈ region s,
    ∃ w : H.Walk a b, ∀ v ∈ w.support, v ∈ region s
  labels : ∀ x c, attach x ∈ region (P.K (P.pin x) c)
  disjoint : ∀ {s t}, P.col s = P.col t → s ≠ t → Disjoint (region s) (region t)

noncomputable def GraphModel.toModel [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} (M : P.GraphModel H)
    (hH : H.IsTree) (r : U) (code : U → Nat) (hc : Function.Injective code) :
    P.Model (addressTree H hH r code hc) where
  R s := regionTube H hH r code hc (M.region s) (M.nonempty s) (M.conn s)
  attach := M.attach
  labels x c := M.labels x c
  disjoint h hne := fun ⟨_,ha,hb⟩ => Set.disjoint_left.mp (M.disjoint h hne) ha hb

/-- Once an adequately coloured target has the universal bag property, the
graph statement follows over arbitrary finite competing trees. -/
theorem realizeGraph [Fintype V] [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (hG : G.IsTree) (hH : H.IsTree)
    (tight : ∀ a b, G.Adj a b → P.Tight a b)
    (hu : P.Universal) (M : P.GraphModel H) (size : Fintype.card U ≤ Fintype.card V) :
    ∃ f : G ≃g H, ∀ x, f (P.pin x) = M.attach x := by
  classical
  let r := Classical.choice hH.isConnected.nonempty
  let code : U → Nat := fun u => (Fintype.equivFin U u).val
  have hi : Function.Injective code := fun _ _ h => (Fintype.equivFin U).injective (Fin.ext h)
  let M' := M.toModel P hH r code hi
  obtain ⟨f, _, ha, he⟩ := realizeFromPoints M' (hu M') size
  have inc : G.map f.toEmbedding ≤ H := by
    apply (SimpleGraph.map_le_iff_le_comap _ _ _).mpr
    intro a b hab
    exact (graph_adj_iff H hH r code hi).mpr (he a b (tight a b hab))
  have mappedTree : (G.map f.toEmbedding).IsTree :=
    (SimpleGraph.Iso.map f G).isTree_iff.mp hG
  have eq : G.map f.toEmbedding = H := le_antisymm inc
    ((SimpleGraph.isTree_iff_minimal_connected.mp hH).le_of_le mappedTree.isConnected inc)
  refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }, ha⟩
  intro a b
  rw [← eq]
  exact SimpleGraph.map_adj_apply

#print axioms realizeGraph

end SempleSix.Pattern

namespace SempleSix

open SimpleGraph
variable {V X : Type} [Fintype V] [Fintype X]

noncomputable def pinnedCount (pin : X → V) (v : V) : Nat := by
  classical
  exact (Finset.univ.filter fun x => pin x = v).card

theorem pinnedCount_sum (pin : X → V) :
    ∑ v : V, pinnedCount pin v = Fintype.card X := by
  classical
  symm
  unfold pinnedCount
  exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))

theorem card_internal_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (pin : X → V)
    (valence : ∀ v, 3 ≤ G.degree v + pinnedCount pin v) :
    Fintype.card V + 2 ≤ Fintype.card X := by
  classical
  have hsum : ∑ _v : V, (3 : Nat) ≤ ∑ v, (G.degree v + pinnedCount pin v) :=
    Finset.sum_le_sum (fun v _ => valence v)
  rw [Finset.sum_add_distrib, pinnedCount_sum, G.sum_degrees_eq_twice_card_edges] at hsum
  have ht := hG.card_edgeFinset
  simp only [Finset.sum_const, Finset.card_univ] at hsum
  change Fintype.card V * 3 ≤ _ at hsum
  omega

theorem card_internal_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (pin : X → V)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3) :
    Fintype.card V + 2 = Fintype.card X := by
  classical
  have hsum : (∑ v, (G.degree v + pinnedCount pin v)) = ∑ _v : V, (3 : Nat) :=
    Finset.sum_congr rfl (fun v _ => valence v)
  rw [Finset.sum_add_distrib, pinnedCount_sum, G.sum_degrees_eq_twice_card_edges] at hsum
  have ht := hG.card_edgeFinset
  simp only [Finset.sum_const, Finset.card_univ] at hsum
  change _ = Fintype.card V * 3 at hsum
  omega

theorem Pattern.realizePhylogenetic {U S C : Type} [Fintype U] (P : Pattern V S C X)
    {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree)
    (valG : ∀ v, G.degree v + pinnedCount P.pin v = 3)
    (tight : ∀ a b, G.Adj a b → P.Tight a b)
    (hu : P.Universal) (M : P.GraphModel H)
    (valH : ∀ u, 3 ≤ H.degree u + pinnedCount M.attach u) :
    ∃ f : G ≃g H, ∀ x, f (P.pin x) = M.attach x := by
  apply P.realizeGraph hG hH tight hu M
  have h₁ := card_internal_eq G hG P.pin valG
  have h₂ := card_internal_le H hH M.attach valH
  omega

#print axioms card_internal_eq
#print axioms Pattern.realizePhylogenetic

end SempleSix
