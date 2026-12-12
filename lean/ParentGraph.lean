import GraphParent

namespace SempleSix.ParentForest
open SimpleGraph
variable {V : Type} (F : ParentForest V)

def graph : SimpleGraph V where
  Adj u v := F.parent u = some v ∨ F.parent v = some u
  symm := fun _ _ => Or.symm
  loopless := by
    intro u h
    exact Nat.lt_irrefl _ (F.step (h.elim id id))

instance [DecidableEq V] : DecidableRel F.graph.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ = some _ ∨ _ = some _))

lemma reach_root {r : V} (root : ∀ u, F.parent u = none ↔ u = r) (v : V) :
    F.graph.Reachable v r := by
  generalize h : F.height v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases hp : F.parent v with
    | none =>
      rw [(root v).mp hp]
    | some u =>
      exact (show F.graph.Adj v u from Or.inl hp).reachable.trans
        (ih (F.height u) (h ▸ F.step hp) u rfl)

lemma connected_of_root {r : V} (root : ∀ u, F.parent u = none ↔ u = r) :
    F.graph.Connected := by
  letI : Nonempty V := ⟨r⟩
  exact ⟨fun a b => (F.reach_root root a).trans (F.reach_root root b).symm⟩

section Finite
variable [Fintype V] [DecidableEq V]

lemma edges_graph :
    F.graph.edgeFinset = F.edges.image (fun x => s(x,F.prev x)) := by
  ext e
  induction e with
  | h a b =>
    refine ⟨?_, ?_⟩
    · have eq : s(a,b) ∈ F.graph.edgeFinset ↔ F.graph.Adj a b := by simp
      intro h
      rcases eq.mp h with h|h
      · have ha : a ∈ F.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [h]⟩
        exact Finset.mem_image.mpr ⟨a,ha,by simp [prev,h]⟩
      · have hb : b ∈ F.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [h]⟩
        exact Finset.mem_image.mpr ⟨b,hb,by simpa [prev,h] using (Sym2.eq_swap : s(b,a) = s(a,b))⟩
    · intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact SimpleGraph.mem_edgeFinset.mpr (show F.graph.Adj x (F.prev x) from Or.inl (F.holds_prev hx))

lemma edge_map_inj :
    Set.InjOn (fun x => s(x,F.prev x)) (↑F.edges : Set V) := by
  intro a ha b hb eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact h.1
  · have A := F.step (F.holds_prev (Finset.mem_coe.mp ha))
    have B := F.step (F.holds_prev (Finset.mem_coe.mp hb))
    rw [← h.1] at B
    rw [h.2] at A
    omega

theorem edge_count :
    F.graph.edgeFinset.card = F.edges.card := by
  rw [F.edges_graph, Finset.card_image_of_injOn F.edge_map_inj]

theorem graph_isTree {r : V} (root : ∀ u, F.parent u = none ↔ u = r) :
    F.graph.IsTree := by
  have h : F.edges = Finset.univ.erase r := by
    ext x
    simp only [edges, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    cases he : F.parent x
    · simp [he, (root x).mp he]
    · have ne : x ≠ r := fun e => Option.noConfusion (he.symm.trans ((root x).mpr e))
      simp [ne]
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨F.connected_of_root root,?_⟩
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [F.edge_count, h, Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ]

theorem degree_graph (x : V) : F.deg x = F.graph.degree x := by
  classical
  have he : ∀ z, z ∈ F.edges.filter (F.Incident x) ↔
      F.graph.Adj z x ∧ F.parent z = some x ∨
      z = x ∧ (F.parent x).isSome := by
    intro z
    simp only [Finset.mem_filter, ParentForest.edges, Finset.mem_univ, true_and, ParentForest.Incident]
    constructor
    · rintro ⟨hz,rfl|h⟩
      · exact Or.inr ⟨rfl,hz⟩
      · exact Or.inl ⟨Or.inl h,h⟩
    · rintro (⟨-,h⟩|⟨rfl,h⟩)
      · exact ⟨by simp [h], Or.inr h⟩
      · exact ⟨h,Or.inl rfl⟩
  let f : V → V := fun z => if z = x then F.prev x else z
  let prevOrChildren := F.edges.filter (F.Incident x)
  have bef : ∀ z ∈ prevOrChildren, f z ∈ F.graph.neighborFinset x := by
    intro z hz
    rcases (he z).mp hz with ⟨had, hpar⟩|⟨rfl,h⟩
    · simpa [f,had.ne] using (F.graph.mem_neighborFinset x z).mpr had.symm
    · have hx : z ∈ F.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hd := F.holds_prev hx
      have had := (show F.graph.Adj z (F.prev z) from Or.inl hd)
      simpa [f] using (F.graph.mem_neighborFinset z (F.prev z)).mpr had
  have inj : Set.InjOn f (↑prevOrChildren : Set V) := by
    intro y hy z hz h
    change y ∈ prevOrChildren at hy
    change z ∈ prevOrChildren at hz
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · exact hyx.trans hzx.symm
    · subst y
      have fEq : F.prev x = z := by simpa [f,hzx] using h
      have hx : x ∈ F.edges := (Finset.mem_filter.mp hy).1
      have hp := F.holds_prev hx
      have hr : F.parent z = some x := ((he z).mp hz).resolve_right
        (fun h1 => hzx h1.1) |>.2
      have a := F.step hp
      have b := F.step hr
      rw [fEq] at a
      omega
    · subst z
      have fEq : F.prev x = y := by simpa [f,hyx] using h.symm
      have hx : x ∈ F.edges := (Finset.mem_filter.mp hz).1
      have hp := F.holds_prev hx
      have hr : F.parent y = some x := ((he y).mp hy).resolve_right
        (fun h1 => hyx h1.1) |>.2
      have a := F.step hp
      have b := F.step hr
      rw [fEq] at a
      omega
    · simpa [f,hyx,hzx] using h
  have onto : ∀ z ∈ F.graph.neighborFinset x, ∃ y ∈ prevOrChildren, f y = z := by
    intro z hz
    have had := (F.graph.mem_neighborFinset x z).mp hz
    have had' : F.parent x = some z ∨ F.parent z = some x := had
    rcases had' with h|h
    · refine ⟨x,(he x).mpr (Or.inr ⟨rfl,by simp [h]⟩),?_⟩
      simp [f,ParentForest.prev,h]
    · exact ⟨z,(he z).mpr (Or.inl ⟨had.symm,h⟩),by simp [f,had.ne.symm]⟩
  have him : prevOrChildren.image f = F.graph.neighborFinset x := by
    ext z
    exact ⟨fun h => by obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h; exact bef y hy,
      fun h => Finset.mem_image.mpr (onto z h)⟩
  change prevOrChildren.card = (F.graph.neighborFinset x).card
  rw [← him, Finset.card_image_of_injOn inj]

#print axioms graph_isTree
#print axioms degree_graph

end Finite
end SempleSix.ParentForest
