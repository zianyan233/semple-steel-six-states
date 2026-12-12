import GraphModel
namespace SempleSix

open SimpleGraph

variable {V C X : Type} {G : SimpleGraph V}

structure EdgePaint (G : SimpleGraph V) (C : Type) where
  atEdge : Sym2 V → C
  proper : ∀ {u v w}, G.Adj u v → G.Adj u w → v ≠ w →
    atEdge s(u,v) ≠ atEdge s(u,w)

namespace EdgePaint

variable (E : EdgePaint G C)
def cut (c : C) : SimpleGraph V := G.deleteEdges {e | E.atEdge e = c}

lemma cut_le (c : C) : E.cut c ≤ G := G.deleteEdges_le _

@[simp] lemma cut_adj {c : C} {a b : V} :
    (E.cut c).Adj a b ↔ G.Adj a b ∧ E.atEdge s(a,b) ≠ c := by
  simp [cut]

abbrev States := Σ c : C, (E.cut c).ConnectedComponent

def state (v : V) (c : C) : E.States := ⟨c, (E.cut c).connectedComponentMk v⟩

lemma state_eq_iff {a b : V} {c : C} :
    E.state a c = E.state b c ↔ (E.cut c).Reachable a b := by
  classical
  unfold state
  simp [ConnectedComponent.eq]

lemma cut_walk_colour {a b : V} {c : C} (p : (E.cut c).Walk a b)
    (e : Sym2 V) (he : e ∈ p.edges) : E.atEdge e ≠ c := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl|he
    · exact (E.cut_adj.mp h).2
    · exact ih he

lemma path_colour_absent (hT : G.IsTree) {a b : V} {c : C}
    (h : E.state a c = E.state b c) {p : G.Walk a b} (hp : p.IsPath)
    {e : Sym2 V} (he : e ∈ p.edges) : E.atEdge e ≠ c := by
  obtain ⟨q, hq⟩ := (E.state_eq_iff.mp h).exists_isPath
  have eq := hT.IsAcyclic.path_unique ⟨q.mapLe (E.cut_le c), hq.mapLe (E.cut_le c)⟩ ⟨p,hp⟩
  have eq' := congrArg Walk.edges (congrArg Subtype.val eq)
  simp only [Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at eq'
  exact E.cut_walk_colour q e (eq'.symm ▸ he)

lemma equal_for_adj {a b : V} {c : C} (hab : G.Adj a b)
    (h : E.atEdge s(a,b) ≠ c) : E.state a c = E.state b c := by
  exact E.state_eq_iff.mpr ((E.cut_adj.mpr ⟨hab,h⟩).reachable)

theorem distinguish (hT : G.IsTree) : Function.Injective E.state := by
  intro a b eq
  by_contra hne
  obtain ⟨p,hp⟩ := hT.isConnected.exists_isPath a b
  cases p with
  | nil => exact hne rfl
  | @cons a v b h p =>
    exact (E.path_colour_absent hT (congrFun eq _) hp (e := s(a,v)) (by simp)) rfl

def pattern (hT : G.IsTree) (pin : X → V) : Pattern V E.States C X where
  col := Sigma.fst
  K := E.state
  pin := pin
  typed _ _ := rfl
  distinguish := E.distinguish hT

lemma one_colour_length {a b : V} {c : C} (p : G.Walk a b)
    (hp : p.IsPath) (only : ∀ e ∈ p.edges, E.atEdge e = c) : p.length ≤ 1 := by
  cases p with
  | nil => simp
  | @cons a v b huv q =>
    cases q with
    | nil => simp
    | @cons v w b hvw z =>
      have hw : a ≠ w := by
        iterate 2 rw [Walk.cons_isPath_iff] at hp
        have h := hp.2
        simp only [Walk.support_cons, List.mem_cons, not_or] at h
        exact fun he => h.2 (he.symm ▸ z.start_mem_support)
      have eq₁ := only s(a,v) (by simp)
      have eq₂ := only s(v,w) (by simp)
      have rev : s(v,a) = s(a,v) := Sym2.eq_swap
      exact False.elim ((E.proper huv.symm hvw hw) (by rw [rev]; exact eq₁.trans eq₂.symm))

theorem tight (hT : G.IsTree) (pin : X → V) {a b : V} (hab : G.Adj a b) :
    (E.pattern hT pin).Tight a b := by
  classical
  refine ⟨hab.ne,?_⟩
  intro z h
  change (∀ c, E.state a c = E.state b c → E.state a c = E.state z c) at h
  let k := E.atEdge s(a,b)
  have only (p : G.Walk a z) (hp : p.IsPath) (e : Sym2 V) (he : e ∈ p.edges) :
      E.atEdge e = k := by
    by_contra hh
    exact E.path_colour_absent hT (h _ (E.equal_for_adj hab (Ne.symm hh))) hp he rfl
  obtain ⟨p,hp⟩ := hT.isConnected.exists_isPath a z
  have le := E.one_colour_length p hp (only p hp)
  cases p with
  | nil => exact Or.inl rfl
  | cons hq r =>
    cases r with
    | cons _ _ => simp at le
    | nil =>
      -- Both a-z and a-b have the same colour; propriety identifies the endpoints.
      right
      by_contra hn
      exact E.proper hq hab hn (only _ hp _ (by simp))

#print axioms tight
end EdgePaint
end SempleSix
