import Ports
import ContractPaint

namespace SempleSix
open SimpleGraph
namespace EdgePaint
variable {V C : Type} {G : SimpleGraph V} (E : EdgePaint G C)

theorem state_onto (s : E.States) : ∃ v, E.state v s.1 = s := by
  obtain ⟨c,B⟩ := s
  induction B using ConnectedComponent.ind with
  | h v => exact ⟨v,rfl⟩

noncomputable def nodeOf (s : E.States) : V := (E.state_onto s).choose

theorem nodeOf_eq (s : E.States) : E.state (E.nodeOf s) s.1 = s := (E.state_onto s).choose_spec
end EdgePaint

namespace ParentForest.Chosen
variable {V X Y C : Type} [Fintype V] [DecidableEq V] {F : ParentForest V}
    (M : Chosen F) (E : EdgePaint M.smaller.graph C)

/-- The quotient map sends a walk avoiding an old colour to a walk avoiding
that same colour, allowing stuttering on a contracted edge. -/
theorem project_state {u v : V} {c : C}
    (h : (M.liftPaint E).state u (some c) = (M.liftPaint E).state v (some c)) :
    E.state (M.project u) c = E.state (M.project v) c := by
  obtain ⟨p⟩ := (M.liftPaint E).state_eq_iff.mp h
  clear h
  induction p with
  | nil => rfl
  | @cons a b z hab rest ih =>
    obtain ⟨adj,ne⟩ := (M.liftPaint E).cut_adj.mp hab
    rcases M.edge_project adj with ⟨eq,_⟩|small
    · rw [eq]; exact ih
    · rw [M.liftPaint_eq,if_neg small.ne] at ne
      exact (E.equal_for_adj small (fun he => ne (congrArg some he))).trans ih

/-- The reverse inclusion: both endpoints in a contracted fibre automatically
keep the same value in every old character. -/
theorem fibre_state (u : V) (c : C) :
    (M.liftPaint E).state u (some c) =
      (M.liftPaint E).state (M.project u).val (some c) := by
  by_cases eq : u = (M.project u).val
  · exact congrArg (fun z => (M.liftPaint E).state z (some c)) eq
  · have adj := M.fibre_adj eq (M.project_keep (M.project u)).symm
    apply (M.liftPaint E).equal_for_adj adj
    rw [M.liftPaint_eq,M.project_keep,if_pos rfl]
    simp

theorem small_parent_state {a b : M.Remain} (h : M.smaller.parent a = some b)
    {c : C} (ne : E.atEdge s(a,b) ≠ c) :
    (M.liftPaint E).state a.val (some c) = (M.liftPaint E).state b.val (some c) := by
  cases hd : F.parent a.val with
  | none => simp [smaller,hd] at h
  | some z =>
    have hz : M.project z = b := by simpa [smaller,hd] using h
    have big : F.graph.Adj a.val z := Or.inl hd
    have small : M.smaller.graph.Adj a b := Or.inl h
    have ee : (M.liftPaint E).atEdge s(a.val,z) ≠ some c := by
      rw [M.liftPaint_eq,M.project_keep,hz,if_neg small.ne]
      exact fun e => ne (Option.some.inj e)
    have edge := (M.liftPaint E).equal_for_adj big ee
    have mid := M.fibre_state E z c
    rw [hz] at mid
    exact edge.trans mid

theorem lift_state {a b : M.Remain} {c : C} (h : E.state a c = E.state b c) :
    (M.liftPaint E).state a.val (some c) = (M.liftPaint E).state b.val (some c) := by
  obtain ⟨p⟩ := E.state_eq_iff.mp h
  clear h
  induction p with
  | nil => rfl
  | @cons a b z hab rest ih =>
    obtain ⟨adj,ne⟩ := E.cut_adj.mp hab
    rcases adj with ab|ba
    · exact (M.small_parent_state E ab ne).trans ih
    · have rev : E.atEdge s(b,a) ≠ c := by
        rw [show s(b,a) = s(a,b) from Sym2.eq_swap]; exact ne
      exact (M.small_parent_state E ba rev).symm.trans ih

theorem projection_iff (u v : V) (c : C) :
    (M.liftPaint E).state u (some c) = (M.liftPaint E).state v (some c) ↔
      E.state (M.project u) c = E.state (M.project v) c :=
  ⟨M.project_state E, fun h =>
    (M.fibre_state E u c).trans ((M.lift_state E h).trans (M.fibre_state E v c).symm)⟩

/-- Embed every old state, not only the ones occurring at the retained labels. -/
noncomputable def oldState (s : E.States) : (M.liftPaint E).States :=
  (M.liftPaint E).state (E.nodeOf s).val (some s.1)

theorem oldState_inj : Function.Injective (M.oldState E) := by
  intro s t eq
  have label : s.1 = t.1 := Option.some.inj (congrArg Sigma.fst eq)
  change (M.liftPaint E).state (E.nodeOf s).val (some s.1) =
      (M.liftPaint E).state (E.nodeOf t).val (some t.1) at eq
  rw [label] at eq
  have h := M.project_state E eq
  rw [M.project_keep,M.project_keep,← label,E.nodeOf_eq,label,E.nodeOf_eq] at h
  exact h

theorem lift_at (v : V) (c : C) :
    M.oldState E (E.state (M.project v) c) = (M.liftPaint E).state v (some c) := by
  apply (M.projection_iff E _ v c).mpr
  rw [M.project_keep]
  exact E.nodeOf_eq (E.state (M.project v) c)

variable {pin : Y → V} {oldpin : X → M.Remain}

noncomputable def forgetModel (hbig : F.graph.IsTree) (hsmall : M.smaller.graph.IsTree)
    (retain : X → Y) (retains : ∀ x, M.project (pin (retain x)) = oldpin x)
    {U : Type} {T : Tree U} (N : ((M.liftPaint E).pattern hbig pin).Model T) :
    (E.pattern hsmall oldpin).Model T where
  R s := N.R (M.oldState E s)
  attach x := N.attach (retain x)
  labels x c := by
    change (N.R (M.oldState E (E.state (oldpin x) c))).has _
    rw [← retains, M.lift_at]
    exact N.labels (retain x) (some c)
  disjoint := by
    intro s t same ne
    apply N.disjoint
    · exact congrArg some same
    · exact (M.oldState_inj E).ne ne

/-- The whole graph-level transfer, with the true cut-component states of
both trees, no extra witness or region assumptions. -/
theorem lift_universal [Fintype C] [Fintype Y]
    (hbig : F.graph.IsTree) (hsmall : M.smaller.graph.IsTree)
    (valence : ∀ v, F.graph.degree v + pinnedCount pin v = 3)
    (retain : X → Y) (retains : ∀ x, M.project (pin (retain x)) = oldpin x)
    (h : (E.pattern hsmall oldpin).Universal) :
    ((M.liftPaint E).pattern hbig pin).Universal := by
  intro U T N w
  let B := N.R ((M.liftPaint E).state w none)
  let A := M.forgetModel E hbig hsmall retain retains N
  have enter : ∀ y, (M.liftPaint E).state (pin y) none = (M.liftPaint E).state w none →
      Pattern.Hits A B (M.project (pin y)) := by
    intro y hy
    refine ⟨N.attach y, ?_, ?_⟩
    · change (N.R ((M.liftPaint E).state w none)).has (N.attach y)
      rw [← hy]
      exact N.labels y none
    · intro c
      change (N.R (M.oldState E (E.state (M.project (pin y)) c))).has (N.attach y)
      rw [M.lift_at]
      exact N.labels y (some c)
  have compat : M.Agrees E (M.liftPaint E) := fun {_ _} _ => M.liftPaint_eq E _ _
  obtain ⟨x,y,j,k,hx,hy,left,right,cover⟩ :=
    M.ports E (M.liftPaint E) compat valence hbig hsmall oldpin w
  obtain ⟨u,hnew,hold⟩ := Pattern.two_approaches A (h A)
    (enter x hx) (enter y hy) left right cover
  refine ⟨u,?_⟩
  intro c
  cases c with
  | none => exact hnew
  | some c =>
    have found := hold c
    change (N.R (M.oldState E (E.state (M.project w) c))).has u at found
    rw [M.lift_at] at found
    exact found

#print axioms projection_iff
#print axioms lift_universal
end ParentForest.Chosen
end SempleSix
