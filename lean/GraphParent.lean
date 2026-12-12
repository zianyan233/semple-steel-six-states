import GraphAddress
import Eligible

namespace SempleSix
open SimpleGraph

namespace Tree
variable {U : Type} (T : Tree U)

noncomputable def predAt (v : U) : U :=
  Classical.choose (T.closed v _ (List.take_prefix ((T.addr v).length-1) (T.addr v)))

lemma predAt_addr (v : U) :
    T.addr (T.predAt v) = (T.addr v).take ((T.addr v).length-1) :=
  Classical.choose_spec (T.closed v _ (List.take_prefix ((T.addr v).length-1) (T.addr v)))

noncomputable def toParentForest : ParentForest U where
  parent v := if (T.addr v).length = 0 then none else some (T.predAt v)
  height v := (T.addr v).length
  step := by
    intro v p h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      rw [← h, T.predAt_addr, List.length_take]
      omega

lemma toParent_edge {u v : U} :
    T.toParentForest.parent v = some u ↔
      T.addr u <+: T.addr v ∧ (T.addr v).length = (T.addr u).length + 1 := by
  unfold toParentForest
  by_cases z : (T.addr v).length = 0
  · simp [z]
  simp only [if_neg z, Option.some.injEq]
  have ha := T.predAt_addr v
  have hl : (T.addr (T.predAt v)).length = (T.addr v).length - 1 := by
    rw [ha,List.length_take]
    omega
  have hp : T.addr (T.predAt v) <+: T.addr v := ha.symm ▸ List.take_prefix _ _
  refine ⟨fun h => ⟨h ▸ hp, by rw [← h, hl]; omega⟩, ?_⟩
  intro ⟨pre,len⟩
  exact T.inj ((List.prefix_of_prefix_length_le hp pre (by omega)).eq_of_length (by omega))

lemma adj_iff_parent {u v : U} :
    T.Adj u v ↔ T.toParentForest.parent v = some u ∨ T.toParentForest.parent u = some v := by
  simp [Tree.Adj, toParent_edge]

section Finite
variable [Fintype U] [DecidableEq U]

lemma root_unique {r : U} (hr : T.addr r = []) :
    T.toParentForest.edges = Finset.univ.erase r := by
  ext v
  simp only [ParentForest.edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  unfold toParentForest
  by_cases h : (T.addr v).length = 0
  · have he := T.inj ((List.length_eq_zero_iff.mp h).trans hr.symm)
    simp [he,hr]
  · have ne : v ≠ r := fun e => h (by simpa [e,hr])
    simp [h,ne]

theorem degree_parent_eq (G : SimpleGraph U) [DecidableRel G.Adj]
    (same : ∀ u v, G.Adj u v ↔ T.Adj u v) (x : U) :
    T.toParentForest.deg x = G.degree x := by
  classical
  let F := T.toParentForest
  have he : ∀ z, z ∈ F.edges.filter (F.Incident x) ↔
      G.Adj z x ∧ F.parent z = some x ∨
      z = x ∧ (F.parent x).isSome := by
    intro z
    simp only [Finset.mem_filter, ParentForest.edges, Finset.mem_univ, true_and, ParentForest.Incident]
    constructor
    · rintro ⟨hz,rfl|h⟩
      · exact Or.inr ⟨rfl,hz⟩
      · exact Or.inl ⟨(same z x).mpr (T.adj_iff_parent.mpr (Or.inr h)),h⟩
    · rintro (⟨-,h⟩|⟨rfl,h⟩)
      · exact ⟨by simp [h], Or.inr h⟩
      · exact ⟨h,Or.inl rfl⟩
  let f : U → U := fun z => if z = x then F.prev x else z
  let prevOrChildren := F.edges.filter (F.Incident x)
  have bef : ∀ z ∈ prevOrChildren, f z ∈ G.neighborFinset x := by
    intro z hz
    rcases (he z).mp hz with ⟨had, hpar⟩|⟨rfl,h⟩
    · simpa [f,had.ne] using (G.mem_neighborFinset x z).mpr had.symm
    · have hx : z ∈ F.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hd := F.holds_prev hx
      have had := (same z (F.prev z)).mpr (T.adj_iff_parent.mpr (Or.inr hd))
      simpa [f] using (G.mem_neighborFinset z (F.prev z)).mpr had
  have inj : Set.InjOn f (↑prevOrChildren : Set U) := by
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
  have onto : ∀ z ∈ G.neighborFinset x, ∃ y ∈ prevOrChildren, f y = z := by
    intro z hz
    have had := (G.mem_neighborFinset x z).mp hz
    rcases T.adj_iff_parent.mp ((same x z).mp had) with h|h
    · exact ⟨z,(he z).mpr (Or.inl ⟨had.symm,h⟩),by simp [f,had.ne.symm]⟩
    · change F.parent x = some z at h
      refine ⟨x,(he x).mpr (Or.inr ⟨rfl,by simp [h]⟩),?_⟩
      simp [f,ParentForest.prev,h]
  have him : prevOrChildren.image f = G.neighborFinset x := by
    ext z
    exact ⟨fun h => by obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h; exact bef y hy,
      fun h => Finset.mem_image.mpr (onto z h)⟩
  change prevOrChildren.card = (G.neighborFinset x).card
  rw [← him, Finset.card_image_of_injOn inj]
end Finite

#print axioms adj_iff_parent
#print axioms degree_parent_eq
end Tree
end SempleSix
