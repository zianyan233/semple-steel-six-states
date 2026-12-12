import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic

/-!
A soundness kernel for state-intersection certificates on unrooted trees.

Root the internal tree of a competitor at an arbitrary internal vertex,
and number each node's children by distinct naturals. The resulting
addresses are prefix closed. A connected nonempty subtree has a unique
shallowest vertex and contains all segments from that vertex to its nodes.
No branching-degree or binary assumption is imposed on the competitor here.

A leaf is represented by its *internal* neighbour. This is correct for
state blocks with at least two leaves: their minimal spanning subtrees
contain all those neighbours. All cuts used in the accompanying construction
are matchings of internal edges, so no singleton blocks arise.
-/

namespace SempleSix

variable {U V S C X : Type}

/-- An arbitrary rooted internal tree, encoded by prefix-closed addresses. -/
structure Tree (U : Type) where
  addr : U → List ℕ
  inj : Function.Injective addr
  closed : ∀ v w, w <+: addr v → ∃ u, addr u = w

def Tree.Adj (T : Tree U) (u v : U) : Prop :=
  (T.addr u <+: T.addr v ∧ (T.addr v).length = (T.addr u).length + 1) ∨
  (T.addr v <+: T.addr u ∧ (T.addr u).length = (T.addr v).length + 1)

/-- A nonempty connected set of internal nodes. -/
structure Tube (T : Tree U) where
  has : U → Prop
  top : U
  here : has top
  above : ∀ {v}, has v → T.addr top <+: T.addr v
  segment : ∀ {u v}, has v → T.addr top <+: T.addr u → T.addr u <+: T.addr v → has u

namespace Tube
variable {T : Tree U}
def meets (A B : Tube T) : Prop := ∃ v, A.has v ∧ B.has v

theorem symm {A B : Tube T} (h : A.meets B) : B.meets A := by
  obtain ⟨v, h₁, h₂⟩ := h
  exact ⟨v, h₂, h₁⟩

theorem deeper_top {A B : Tube T} (h : A.meets B)
    (le : (T.addr A.top).length ≤ (T.addr B.top).length) : A.has B.top := by
  obtain ⟨v, ha, hb⟩ := h
  exact A.segment ha (List.prefix_of_prefix_length_le (A.above ha) (B.above hb) le) (B.above hb)

/-- Two tubes which each touch two mutually disjoint tubes must touch one another.
This is the actual inference applied in replay.py. -/
theorem bridge (A B D E : Tube T) (disj : ¬ D.meets E)
    (ad : A.meets D) (ae : A.meets E) (bd : B.meets D) (be : B.meets E) :
    A.meets B := by
  by_cases h : (T.addr A.top).length ≤ (T.addr B.top).length
  · by_cases hd : (T.addr B.top).length ≤ (T.addr D.top).length
    · exact ⟨D.top, deeper_top ad (le_trans h hd), deeper_top bd hd⟩
    by_cases he : (T.addr B.top).length ≤ (T.addr E.top).length
    · exact ⟨E.top, deeper_top ae (le_trans h he), deeper_top be he⟩
    exact False.elim (disj ⟨B.top, deeper_top (symm bd) (le_of_not_ge hd),
      deeper_top (symm be) (le_of_not_ge he)⟩)
  · have h' := le_of_not_ge h
    by_cases hd : (T.addr A.top).length ≤ (T.addr D.top).length
    · exact ⟨D.top, deeper_top ad hd, deeper_top bd (le_trans h' hd)⟩
    by_cases he : (T.addr A.top).length ≤ (T.addr E.top).length
    · exact ⟨E.top, deeper_top ae he, deeper_top be (le_trans h' he)⟩
    exact False.elim (disj ⟨A.top, deeper_top (symm ad) (le_of_not_ge hd),
      deeper_top (symm ae) (le_of_not_ge he)⟩)

/-- Finite Helly theorem for subtrees. -/
theorem helly [Fintype C] [Nonempty C] (R : C → Tube T)
    (pairwise : ∀ i j, (R i).meets (R j)) : ∃ v, ∀ i, (R i).has v := by
  obtain ⟨j, _, h⟩ := Finset.exists_max_image Finset.univ
    (fun i => (T.addr (R i).top).length) Finset.univ_nonempty
  exact ⟨(R j).top, fun i => deeper_top (pairwise i j) (h i (Finset.mem_univ i))⟩

/-- Two distinct nonadjacent nodes have a third node in every connected
subtree containing them. We exhibit the parent of the deeper endpoint. -/
theorem middle_aux {a b : U} (hne : a ≠ b) (h : ¬ T.Adj a b)
    (le : (T.addr a).length ≤ (T.addr b).length) :
    ∃ w, w ≠ a ∧ w ≠ b ∧ ∀ R : Tube T, R.has a → R.has b → R.has w := by
  have hnot : ¬ T.addr b <+: T.addr a := fun hp =>
    hne (T.inj (hp.eq_of_length_le le).symm)
  have pos : 0 < (T.addr b).length := by
    by_contra hz
    have hzero : (T.addr b).length = 0 := by omega
    have hempty : T.addr b = [] := List.length_eq_zero_iff.mp hzero
    exact hnot (by simp [hempty])
  obtain ⟨w, hw⟩ := T.closed b _ (List.take_prefix ((T.addr b).length - 1) (T.addr b))
  have hwlen : (T.addr w).length = (T.addr b).length - 1 := by
    rw [hw, List.length_take, min_eq_left (by omega)]
  have hwp : T.addr w <+: T.addr b := hw.symm ▸ List.take_prefix _ _
  refine ⟨w, ?_, ?_, ?_⟩
  · intro heq; subst w; exact h (Or.inl ⟨hwp, by omega⟩)
  · intro heq; subst w; omega
  · intro R ha hb
    have h₁ := R.above ha
    have h₂ := R.above hb
    have h₃ := h₂.length_le
    have h₄ : (T.addr R.top).length ≠ (T.addr b).length := by
      intro heq
      exact hnot ((h₂.eq_of_length heq) ▸ h₁)
    exact R.segment hb (List.prefix_of_prefix_length_le h₂ hwp (by omega)) hwp

theorem middle {a b : U} (hne : a ≠ b) (h : ¬ T.Adj a b) :
    ∃ w, w ≠ a ∧ w ≠ b ∧ ∀ R : Tube T, R.has a → R.has b → R.has w := by
  rcases le_total (T.addr a).length (T.addr b).length with le|le
  · exact middle_aux hne h le
  obtain ⟨w, h₁, h₂, h₃⟩ := middle_aux hne.symm (T := T) (fun hadj => h hadj.symm) le
  exact ⟨w, h₂, h₁, fun R ha hb => h₃ R hb ha⟩
end Tube

/-- The claimed states at every internal vertex of the target.
col identifies a state with its character, pin identifies a taxon's neighbour. -/
structure Pattern (V S C X : Type) where
  col : S → C
  K : V → C → S
  pin : X → V
  typed : ∀ v c, col (K v c) = c
  distinguish : Function.Injective K

namespace Pattern
variable (P : Pattern V S C X)

/-- A leaf co-occurrence or an iterated four-cycle inference. -/
inductive Forced : S → S → Prop where
  | leaf (x : X) (c d : C) : Forced (P.K (P.pin x) c) (P.K (P.pin x) d)
  | bridge {a b d e : S} (same : P.col d = P.col e) (diff : d ≠ e)
      (ad : Forced a d) (ae : Forced a e) (bd : Forced b d) (be : Forced b e) : Forced a b

/-- An arbitrary assignment of connected state regions in a competing tree. -/
structure Model (T : Tree U) where
  R : S → Tube T
  attach : X → U
  labels : ∀ x c, (R (P.K (P.pin x) c)).has (attach x)
  disjoint : ∀ {s t}, P.col s = P.col t → s ≠ t → ¬ (R s).meets (R t)

variable {P} {T : Tree U}
theorem sound (M : P.Model T) {a b : S} (h : P.Forced a b) :
    (M.R a).meets (M.R b) := by
  induction h with
  | leaf x c d => exact ⟨M.attach x, M.labels x c, M.labels x d⟩
  | bridge same diff _ _ _ _ ad ae bd be =>
    exact Tube.bridge _ _ _ _ (M.disjoint same diff) ad ae bd be

def Clique (P : Pattern V S C X) : Prop :=
  ∀ v c d, P.Forced (P.K v c) (P.K v d)

def Occupies (M : P.Model T) (v : V) (u : U) : Prop :=
  ∀ c, (M.R (P.K v c)).has u

theorem clique_points [Fintype C] [Nonempty C] (h : P.Clique) (M : P.Model T) :
    ∀ v, ∃ u, Occupies M v u := by
  intro v
  exact Tube.helly (fun c => M.R (P.K v c)) (fun c d => sound M (h v c d))

theorem unique_bag (M : P.Model T) {v w : V} {u : U}
    (a : Occupies M v u) (b : Occupies M w u) : v = w := by
  apply P.distinguish
  funext c
  by_contra hn
  exact M.disjoint ((P.typed v c).trans (P.typed w c).symm) hn ⟨u, a c, b c⟩

/-- Any third target vertex differs on a coordinate common to the two given
endpoints. For a properly coloured tree this holds along every edge: a path
using just its colour has length at most one. -/
def Tight (P : Pattern V S C X) (v w : V) : Prop :=
  v ≠ w ∧ ∀ z, (∀ c, P.K v c = P.K w c → P.K v c = P.K z c) → z = v ∨ z = w

/-- Soundness through identification of all internal vertices, taxon placements
and target internal edges. Competitors need only have at most as many internal
vertices; they need not be binary. No assumption of clique points in a competitor. -/
theorem realizeFromPoints [Fintype U] [Fintype V]
    (M : P.Model T) (points : ∀ v, ∃ u, Occupies M v u) (size : Fintype.card U ≤ Fintype.card V) :
    ∃ f : V ≃ U, (∀ v, Occupies M v (f v)) ∧
      (∀ x, f (P.pin x) = M.attach x) ∧
      ∀ v w, P.Tight v w → T.Adj (f v) (f w) := by
  choose g hg using points
  have inj : Function.Injective g := by
    intro v w hvw
    exact unique_bag M (hvw ▸ hg v : Occupies M v (g w)) (hg w)
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective g inj) size⟩
  refine ⟨Equiv.ofBijective g bij, hg, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := bij.2 (M.attach x)
    have hpin : P.pin x = v := unique_bag M (M.labels x)
      (hv ▸ hg v : Occupies M v (M.attach x))
    change g (P.pin x) = _
    exact (congrArg g hpin).trans hv
  · intro v w tight
    change T.Adj (g v) (g w)
    by_contra hn
    obtain ⟨u, hv, hw, hu⟩ := Tube.middle (fun eq => tight.1 (inj eq)) hn
    obtain ⟨z, hz⟩ := bij.2 u
    subst u
    have agrees : ∀ c, P.K v c = P.K w c → P.K v c = P.K z c := by
      intro c hcw
      have wt : (M.R (P.K v c)).has (g w) := hcw.symm ▸ hg w c
      have zt := hu _ (hg v c) wt
      by_contra hne
      exact M.disjoint ((P.typed v c).trans (P.typed z c).symm) hne
        ⟨g z, zt, hg z c⟩
    rcases tight.2 z agrees with eq | eq
    · exact hv (congrArg g eq)
    · exact hw (congrArg g eq)

theorem realize [Fintype U] [Fintype V] [Fintype C] [Nonempty C]
    (h : P.Clique) (M : P.Model T) (size : Fintype.card U ≤ Fintype.card V) :
    ∃ f : V ≃ U, (∀ v, Occupies M v (f v)) ∧
      (∀ x, f (P.pin x) = M.attach x) ∧
      ∀ v w, P.Tight v w → T.Adj (f v) (f w) := by
  exact realizeFromPoints M (clique_points h M) size

#print axioms realizeFromPoints
#print axioms Tube.bridge
#print axioms Tube.helly
#print axioms Tube.middle
#print axioms sound
#print axioms clique_points
#print axioms realize
end Pattern
end SempleSix
