import BranchCover
import Contract

/-!
The two routes needed by the universal lift. At an unpinned vertex there are
three internal directions. After removing the fresh matching at least two
remain. Root the old (larger) graph at that vertex. Each direction can then
be followed strictly downwards until a taxon is reached. A fibre consists of
one node, or two adjacent nodes, so the projected route cannot revisit the
projected root.
-/
namespace SempleSix
open SimpleGraph

namespace EdgePaint
variable {V X C : Type} [Fintype V] [DecidableEq V] [Fintype X]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgePaint G C) (c : C) {pin : X → V}

theorem two_surviving (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (u : V) (h : ¬ ∃ x, pin x = u) :
    ∃ v w, v ≠ w ∧ G.Adj u v ∧ G.Adj u w ∧
      E.atEdge s(u,v) ≠ c ∧ E.atEdge s(u,w) ≠ c := by
  classical
  let bad : V → Prop := fun v => E.atEdge s(u,v) = c
  let ns := G.neighborFinset u
  have mx : (ns.filter bad).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    by_contra ne
    obtain ⟨hv',hx⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw',hy⟩ := Finset.mem_filter.mp hw
    exact E.proper ((G.mem_neighborFinset _ _).mp hv') ((G.mem_neighborFinset _ _).mp hw')
      ne (Eq.trans hx (Eq.symm hy))
  have hd : ns.card = 3 := by
    have hz : ¬ 0 < pinnedCount pin u := fun hp => h (Tree.pin_pos pin u hp)
    have hh := valence u
    unfold ns
    rw [card_neighborFinset_eq_degree]
    omega
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s := ns) bad
  have non : 1 < (ns.filter (fun v => ¬ bad v)).card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one non)
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_ne non v
  obtain ⟨hv',hx⟩ := Finset.mem_filter.mp hv
  obtain ⟨hw',hy⟩ := Finset.mem_filter.mp hw
  exact ⟨v,w,ne.symm,(G.mem_neighborFinset _ _).mp hv',
     (G.mem_neighborFinset _ _).mp hw',hx,hy⟩

end EdgePaint

namespace ParentForest.Chosen
variable {V X Y C : Type} [Fintype V] [DecidableEq V] {F : ParentForest V}
    (M : Chosen F)

theorem fibre_adj {u v : V} (ne : u ≠ v) (h : M.project u = M.project v) :
    F.graph.Adj u v := by
  have eq := congrArg Subtype.val h
  by_cases hu : u ∈ M.drop
  · rw [M.project_drop hu] at eq
    by_cases hv : v ∈ M.drop
    · rw [M.project_drop hv] at eq
      exact False.elim (M.unique u hu v hv ne (Or.inr (Or.inr (by
        rw [F.holds_prev (M.subset hu), F.holds_prev (M.subset hv),eq]))))
    · have h' : F.prev u = v := by simpa [project,hv] using eq
      exact Or.inl (h' ▸ F.holds_prev (M.subset hu))
  · by_cases hv : v ∈ M.drop
    · rw [M.project_drop hv] at eq
      have h' : F.prev v = u := by simpa [project,hu] using eq.symm
      exact Or.inr (h' ▸ F.holds_prev (M.subset hv))
    · exact False.elim (ne (by simpa [project,hu,hv] using eq))

variable (E : EdgePaint M.smaller.graph C) (N : EdgePaint F.graph (Option C))

def Agrees : Prop :=
  ∀ {u v}, F.graph.Adj u v → N.atEdge s(u,v) =
    if M.project u = M.project v then none else some (E.atEdge s(M.project u,M.project v))

theorem survives (paint : M.Agrees E N) {u v : V} (h : F.graph.Adj u v)
    (good : N.atEdge s(u,v) ≠ none) : M.smaller.graph.Adj (M.project u) (M.project v) := by
  rcases M.edge_project h with ⟨eq,_⟩|edge
  · exact False.elim (good ((paint h).trans (if_pos eq)))
  · exact edge

theorem away_project {T : Tree V} (adj : ∀ a b, F.graph.Adj a b ↔ T.Adj a b)
    {u w : V} (root : T.addr u = []) (deep : 2 ≤ (T.addr w).length) :
    M.project u ≠ M.project w := by
  intro h
  have ne : u ≠ w := by intro eq; rw [← eq, root] at deep; simp at deep
  rcases (adj _ _).mp (M.fibre_adj ne h) with ⟨_,eq⟩|⟨_,eq⟩ <;>
    rw [root] at eq <;> simp only [List.length_nil] at eq <;> omega

variable [Fintype Y] {pin : Y → V}
theorem side_taxon (paint : M.Agrees E N)
    (valence : ∀ v, F.graph.degree v + pinnedCount pin v = 3)
    (hsmall : M.smaller.graph.IsTree) (oldpin : X → M.Remain)
    {T : Tree V} (adj : ∀ a b, F.graph.Adj a b ↔ T.Adj a b)
    {u z : V} (root : T.addr u = []) (start : T.Down u z)
    (good : N.atEdge s(u,z) ≠ none) :
    ∃ x, N.state (pin x) none = N.state u none ∧
      (E.pattern hsmall oldpin).Avoid (M.project u) (M.project (pin x)) (M.project z) := by
  obtain ⟨top,_,htop⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun w => (T.addr w).length) ⟨u,Finset.mem_univ _⟩
  let P := E.pattern hsmall oldpin
  have aux : ∀ n : Nat, ∀ p v, T.Down p v → M.project u ≠ M.project v →
      N.state v none = N.state u none → (T.addr top).length ≤ (T.addr v).length + n →
      ∃ x, N.state (pin x) none = N.state u none ∧
        P.Avoid (M.project u) (M.project (pin x)) (M.project v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p v pv uv st lim
      by_cases present : ∃ x, pin x = v
      · obtain ⟨x,hx⟩ := present
        exact ⟨x,by rw [hx]; exact st,by rw [hx]; exact .refl _⟩
      obtain ⟨a,b,diff,ha,hb,ga,gb⟩ := N.two_surviving none valence v present
      have next : ∃ w, F.graph.Adj v w ∧ N.atEdge s(v,w) ≠ none ∧ w ≠ p := by
        by_cases h : a = p
        · exact ⟨b,hb,gb, h ▸ diff.symm⟩
        · exact ⟨a,ha,ga,h⟩
      obtain ⟨w,vw,nw,wp⟩ := next
      have down : T.Down v w := (Tree.child_iff adj pv w).mp
        (Finset.mem_erase.mpr ⟨wp, (F.graph.mem_neighborFinset _ _).mpr vw⟩)
      have len := down.2
      have deep : 2 ≤ (T.addr w).length := by have := pv.2; omega
      have uw := M.away_project adj root deep
      have wt : N.state w none = N.state u none := (N.equal_for_adj vw nw).symm.trans st
      have bound := htop w (Finset.mem_univ w)
      obtain ⟨x,hx,walk⟩ := ih (n-1) (by omega) v w down uw wt (by omega)
      have small := M.survives E N paint vw nw
      exact ⟨x,hx,.snoc walk (E.tight hsmall oldpin small.symm) uw uv⟩
  have hz := (adj _ _).mpr start.adj
  exact aux _ u z start (M.survives E N paint hz good).ne
    (N.equal_for_adj hz good).symm (Nat.le_add_left _ _)

/-- This is the geometric input required for Lift.ports, with the true
connected-component states of the two edge colourings. -/
theorem ports (paint : M.Agrees E N)
    (valence : ∀ v, F.graph.degree v + pinnedCount pin v = 3)
    (hbig : F.graph.IsTree) (hsmall : M.smaller.graph.IsTree) (oldpin : X → M.Remain)
    (u : V) : ∃ x y j k,
      N.state (pin x) none = N.state u none ∧ N.state (pin y) none = N.state u none ∧
      (E.pattern hsmall oldpin).Avoid (M.project u) (M.project (pin x)) j ∧
      (E.pattern hsmall oldpin).Avoid (M.project u) (M.project (pin y)) k ∧
      ∀ c, E.state j c = E.state (M.project u) c ∨ E.state k c = E.state (M.project u) c := by
  by_cases present : ∃ x, pin x = u
  · obtain ⟨x,hx⟩ := present
    exact ⟨x,x,M.project u,M.project u,by rw [hx],by rw [hx],
      by rw [hx]; exact .refl _, by rw [hx]; exact .refl _,fun _ => .inl rfl⟩
  obtain ⟨a,b,ne,ha,hb,ga,gb⟩ := N.two_surviving none valence u present
  let code := fun z : V => (Fintype.equivFin V z).val
  have hi : Function.Injective code := fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)
  let T := addressTree F.graph hbig u code hi
  have adj : ∀ a b, F.graph.Adj a b ↔ T.Adj a b :=
    fun _ _ => graph_adj_iff F.graph hbig u code hi
  have empty : T.addr u = [] := by
    change (rootWalk F.graph hbig u u).support.tail.map code = []
    rw [← rootWalk_unique F.graph hbig u u .nil Walk.IsPath.nil]
    rfl
  have down : ∀ z, F.graph.Adj u z → T.Down u z := by
    intro z hz
    rcases (adj _ _).mp hz with h|h
    · exact h
    · have bad := h.2; rw [empty] at bad; simp at bad
  have da := down a ha
  have db := down b hb
  obtain ⟨x,hx,hj⟩ := M.side_taxon E N paint valence hsmall oldpin adj empty da ga
  obtain ⟨y,hy,hk⟩ := M.side_taxon E N paint valence hsmall oldpin adj empty db gb
  refine ⟨x,y,M.project a,M.project b,hx,hy,hj,hk,?_⟩
  have sep : M.project a ≠ M.project b := by
    intro eq
    have eqLen := da.2.trans db.2.symm
    rcases (adj _ _).mp (M.fibre_adj ne eq) with ⟨_,len⟩|⟨_,len⟩ <;> omega
  have e₁ := M.survives E N paint ha ga
  have e₂ := M.survives E N paint hb gb
  intro c
  by_cases first : E.atEdge s(M.project u,M.project a) = c
  · exact .inr (E.equal_for_adj e₂ (fun second => E.proper e₁ e₂ sep
      (first.trans second.symm))).symm
  · exact .inl (E.equal_for_adj e₁ first).symm

#print axioms ports
end ParentForest.Chosen
end SempleSix
