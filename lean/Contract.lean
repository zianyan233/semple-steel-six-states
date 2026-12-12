import ParentGraph
import ColorGraph

namespace SempleSix.ParentForest
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {F : ParentForest V}

/-- A matching written as the set of child ends of its edges. -/
structure Chosen (F : ParentForest V) where
  drop : Finset V
  subset : drop ⊆ F.edges
  unique : ∀ x ∈ drop, ∀ y ∈ drop, x ≠ y → ¬F.EConflict x y

namespace Chosen
variable (M : Chosen F)
abbrev Remain := {v : V // v ∉ M.drop}

lemma parent_kept {v : V} (hv : v ∈ M.drop) :
    F.prev v ∉ M.drop := by
  intro hu
  exact M.unique v hv (F.prev v) hu (F.prev_ne (M.subset hv)).symm
    (Or.inl (F.holds_prev (M.subset hv)))

/-- Project each retained vertex to itself, and each removed vertex to its retained parent. -/
def project (v : V) : M.Remain :=
  if h : v ∈ M.drop then ⟨F.prev v,M.parent_kept h⟩ else ⟨v,h⟩

lemma project_drop {v : V} (h : v ∈ M.drop) :
    (M.project v).val = F.prev v := by simp [project,h]

@[simp] lemma project_keep (v : M.Remain) : M.project v.val = v := by simp [project,v.property]

lemma proj_height (v : V) : F.height (M.project v).val ≤ F.height v := by
  by_cases h : v ∈ M.drop
  · rw [M.project_drop h]
    exact (F.step (F.holds_prev (M.subset h))).le
  · simp [project,h]

def smaller : ParentForest M.Remain where
  parent v := (F.parent v.val).map M.project
  height v := F.height v.val
  step := by
    intro v p h
    cases e : F.parent v.val with
    | none => simp [e] at h
    | some u =>
      have t : M.project u = p := by simpa [e] using h
      exact t ▸ lt_of_le_of_lt (M.proj_height u) (F.step e)

lemma smaller_root {r : V} (root : ∀ u, F.parent u = none ↔ u = r) :
    ∃ (hr : r ∉ M.drop), ∀ v, M.smaller.parent v = none ↔ v = (⟨r,hr⟩ : M.Remain) := by
  have hr : r ∉ M.drop := by
    intro h
    have e := F.holds_prev (M.subset h)
    rw [(root r).mpr rfl] at e
    cases e
  refine ⟨hr,?_⟩
  intro v
  simp [smaller, root, Subtype.ext_iff]

theorem graphSmaller_tree {r : V} (root : ∀ u, F.parent u = none ↔ u = r) :
    M.smaller.graph.IsTree := by
  classical
  obtain ⟨hr, h⟩ := M.smaller_root root
  exact M.smaller.graph_isTree h

lemma same_projection {a b : V} (ha : a ∉ M.drop) (hab : F.parent a = some b) :
    M.smaller.parent ⟨a,ha⟩ = some (M.project b) := by simp [smaller,hab]

lemma edge_project {a b : V} (hab : F.graph.Adj a b) :
    (M.project a = M.project b ∧ (a ∈ M.drop ∨ b ∈ M.drop)) ∨
      M.smaller.graph.Adj (M.project a) (M.project b) := by
  have aux {v p} (h : F.parent v = some p) :
      (M.project v = M.project p ∧ (v ∈ M.drop ∨ p ∈ M.drop)) ∨
       M.smaller.graph.Adj (M.project v) (M.project p) := by
    by_cases hv : v ∈ M.drop
    · left
      have he : v ∈ F.edges := M.subset hv
      have eq : F.prev v = p := Option.some.inj ((F.holds_prev he).symm.trans h)
      have hp : p ∉ M.drop := eq ▸ M.parent_kept hv
      refine ⟨Subtype.ext ?_,Or.inl hv⟩
      simp [project,hv,hp,eq]
    · right
      left
      have h' : M.project v = ⟨v,hv⟩ := by simp [project,hv]
      rw [h']
      exact M.same_projection hv h
  rcases hab with h|h
  · exact aux h
  · rcases aux h with ⟨e,q⟩|q
    · exact Or.inl ⟨e.symm,q.symm⟩
    · exact Or.inr q.symm

/-- An edge that survives is uniquely indexed by the retained original child;
this proves no parallel edges surreptitiously appear after projection. -/
lemma edge_proj_inj {a b p q : V} (ha : a ∉ M.drop) (hb : b ∉ M.drop)
    (ap : F.parent a = some p) (bq : F.parent b = some q)
    (h : s(M.project a,M.project p) = s(M.project b,M.project q)) : a = b := by
  rcases Sym2.eq_iff.mp h with ⟨e,-⟩ | ⟨e₁,e₂⟩
  · simpa [project,ha,hb] using (congrArg Subtype.val e)
  · have e₁' : (M.project q).val = a := by
      simpa [project,ha] using (congrArg Subtype.val e₁.symm)
    have e₂' : (M.project p).val = b := by
      simpa [project,hb] using (congrArg Subtype.val e₂)
    have h₁ := lt_of_le_of_lt (M.proj_height p) (F.step ap)
    have h₂ := lt_of_le_of_lt (M.proj_height q) (F.step bq)
    rw [e₂'] at h₁
    rw [e₁'] at h₂
    omega

#print axioms graphSmaller_tree
#print axioms edge_proj_inj
end Chosen
end SempleSix.ParentForest
