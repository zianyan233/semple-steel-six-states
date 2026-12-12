import Closure
import Mathlib.Data.Fintype.Option

/-!
The universal common-bag invariant is preserved by adding a character
whenever two witnesses can walk to the neighbourhood of each target bag.
No assumption on the degrees of the competing host, or on the size of
the state regions, is made. See PROOF.md §4 for the combinatorial construction
of the two walks from a matching in a binary tree.
-/
namespace SempleSix

variable {U V S C X Y W D : Type}
namespace Tube
variable {T : Tree U}

theorem union_left (A B : Tube T) (h : A.meets B)
    (le : (T.addr A.top).length ≤ (T.addr B.top).length) :
    ∃ Q : Tube T, ∀ x, Q.has x ↔ A.has x ∨ B.has x := by
  have ha := deeper_top h le
  refine ⟨⟨fun x => A.has x ∨ B.has x, A.top, Or.inl A.here, ?_, ?_⟩, fun x => .rfl⟩
  · intro v hv
    rcases hv with a|b
    · exact A.above a
    · exact (A.above ha).trans (B.above b)
  · intro u v hv topu uv
    rcases hv with a|b
    · exact Or.inl (A.segment a topu uv)
    rcases List.prefix_or_prefix_of_prefix uv (B.above b) with h₁|h₂
    · exact Or.inl (A.segment ha topu h₁)
    · exact Or.inr (B.segment b h₂ uv)

theorem join (A B : Tube T) (h : A.meets B) :
    ∃ Q : Tube T, ∀ x, Q.has x ↔ A.has x ∨ B.has x := by
  rcases le_total (T.addr A.top).length (T.addr B.top).length with le|le
  · exact union_left A B h le
  obtain ⟨Q, hQ⟩ := union_left B A (symm h) le
  exact ⟨Q, fun x => (hQ x).trans or_comm⟩

theorem helly_extra [Fintype C] (R : C → Tube T) (B : Tube T)
    (joint : ∃ x, ∀ c, (R c).has x) (touch : ∀ c, B.meets (R c)) :
    ∃ x, B.has x ∧ ∀ c, (R c).has x := by
  obtain ⟨u, hu⟩ := joint
  let A : Option C → Tube T := fun z => match z with
    | none => B
    | some c => R c
  have paired : ∀ i j, (A i).meets (A j) := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact ⟨B.top, B.here, B.here⟩
      | some d => exact touch d
    | some c =>
      cases j with
      | none => exact symm (touch c)
      | some d => exact ⟨u, hu c, hu d⟩
  obtain ⟨x,hx⟩ := helly A paired
  exact ⟨x, hx none, fun c => hx (some c)⟩
end Tube

namespace Pattern

/-- A statement about every host, not merely a small or binary competitor. -/
def Universal (P : Pattern V S C X) : Prop :=
  ∀ {U : Type} {T : Tree U} (M : P.Model T), ∀ v, ∃ u, Occupies M v u

theorem universal_of_clique [Fintype C] [Nonempty C] {P : Pattern V S C X}
    (h : P.Clique) : P.Universal := by
  intro U T M
  exact clique_points h M

/-- Follow tight target edges avoiding the specified bag p. -/
inductive Avoid (P : Pattern V S C X) (p : V) : V → V → Prop where
  | refl (x) : Avoid P p x x
  | snoc {x y z} (walk : Avoid P p x y) (edge : P.Tight y z)
      (left : p ≠ y) (right : p ≠ z) : Avoid P p x z

variable {P : Pattern V S C X} {T : Tree U}

def Hits (M : P.Model T) (B : Tube T) (p : V) : Prop :=
  ∃ u, B.has u ∧ Occupies M p u

theorem separating {p y z : V} (tight : P.Tight y z) (left : p ≠ y) (right : p ≠ z) :
    ∃ c, P.K y c = P.K z c ∧ P.K y c ≠ P.K p c := by
  by_contra h
  have agrees : ∀ c, P.K y c = P.K z c → P.K y c = P.K p c := by
    intro c hc
    by_contra hne
    exact h ⟨c, hc, hne⟩
  exact (tight.2 p agrees).elim left right

/-- Push a connected witness back along a tight path while staying disjoint
from the forbidden bag p. -/
theorem extend_avoiding (M : P.Model T) (all : ∀ v, ∃ u, Occupies M v u)
    {p x j : V} (walk : P.Avoid p x j) {B : Tube T}
    (start : Hits M B x) (miss : ¬ Hits M B p) :
    ∃ Q : Tube T, (∀ u, B.has u → Q.has u) ∧ Hits M Q j ∧ ¬ Hits M Q p := by
  induction walk with
  | refl => exact ⟨B, fun _ h => h, start, miss⟩
  | @snoc y z _ edge left right ih =>
    obtain ⟨A, sub, ⟨u, hu, uy⟩, ha⟩ := ih
    obtain ⟨c, eq, diff⟩ := separating edge left right
    obtain ⟨Q, hQ⟩ := Tube.join A (M.R (P.K y c)) ⟨u, hu, uy c⟩
    refine ⟨Q, fun v h => (hQ v).mpr (.inl (sub v h)), ?_, ?_⟩
    · obtain ⟨v,hv⟩ := all z
      exact ⟨v, (hQ v).mpr (.inr (eq.symm ▸ hv c)), hv⟩
    · rintro ⟨v, h, hv⟩
      rcases (hQ v).mp h with a|b
      · exact ha ⟨v, a, hv⟩
      · exact M.disjoint ((P.typed y c).trans (P.typed p c).symm) diff ⟨v, b, hv c⟩

/-- Two independent approaches to p force B to hit the common intersection,
not just to touch individual states on opposite sides of the tree. -/
theorem two_approaches [Fintype C] (M : P.Model T)
    (all : ∀ v, ∃ u, Occupies M v u) {B : Tube T} {p x y j k : V}
    (hx : Hits M B x) (hy : Hits M B y)
    (left : P.Avoid p x j) (right : P.Avoid p y k)
    (cover : ∀ c, P.K j c = P.K p c ∨ P.K k c = P.K p c) :
    Hits M B p := by
  by_contra miss
  obtain ⟨Q, sub, ⟨u, hu, uj⟩, disj⟩ := extend_avoiding M all left hx miss
  obtain ⟨v, hv, vy⟩ := hy
  have hy' : Hits M Q y := ⟨v, sub v hv, vy⟩
  obtain ⟨R, sup, ⟨w, hw, wk⟩, fail⟩ := extend_avoiding M all right hy' disj
  apply fail
  apply Tube.helly_extra (fun c => M.R (P.K p c)) R (all p)
  intro c
  rcases cover c with eq|eq
  · exact ⟨u, sup u hu, eq ▸ uj c⟩
  · exact ⟨w, hw, eq ▸ wk c⟩

/-- Combinatorial certificate for expansion with one fresh colour.
The old colour alphabet is C. The fresh colour is none, states in D.
The primary witness is a pair of paths with endpoints in complementary
directions; both endpoints may be p when a label is attached directly. -/
structure Lift (P : Pattern V S C X) (Q : Pattern W (S ⊕ D) (Option C) Y) where
  proj : W → V
  retain : X → Y
  old_attach : ∀ x, proj (Q.pin (retain x)) = P.pin x
  old_colour : ∀ s, Q.col (.inl s) = some (P.col s)
  old_states : ∀ w c, Q.K w (some c) = .inl (P.K (proj w) c)
  ports : ∀ w, ∃ x y j k,
    Q.K (Q.pin x) none = Q.K w none ∧ Q.K (Q.pin y) none = Q.K w none ∧
    P.Avoid (proj w) (proj (Q.pin x)) j ∧ P.Avoid (proj w) (proj (Q.pin y)) k ∧
    ∀ c, P.K j c = P.K (proj w) c ∨ P.K k c = P.K (proj w) c

variable {Q : Pattern W (S ⊕ D) (Option C) Y}
def Lift.forget (L : Lift P Q) (M : Q.Model T) : P.Model T where
  R s := M.R (.inl s)
  attach x := M.attach (L.retain x)
  labels x c := by
    have h := M.labels (L.retain x) (some c)
    rw [L.old_states, L.old_attach] at h
    exact h
  disjoint := by
    intro s t same diff
    exact M.disjoint (by rw [L.old_colour, L.old_colour, same]) (fun h => diff (Sum.inl.inj h))

theorem Lift.universal [Fintype C] (L : Lift P Q) (h : P.Universal) :
    Q.Universal := by
  intro U T M w
  let B := M.R (Q.K w none)
  have enter : ∀ x, Q.K (Q.pin x) none = Q.K w none →
      Hits (L.forget M) B (L.proj (Q.pin x)) := by
    intro x hx
    refine ⟨M.attach x, ?_, ?_⟩
    · change (M.R (Q.K w none)).has (M.attach x)
      rw [← hx]
      exact M.labels x none
    · intro c
      have hold := M.labels x (some c)
      rw [L.old_states] at hold
      exact hold
  obtain ⟨x,y,j,k,hx,hy,left,right,cover⟩ := L.ports w
  obtain ⟨u,hnew,hold⟩ := two_approaches (L.forget M) (h (L.forget M))
    (enter x hx) (enter y hy) left right cover
  refine ⟨u, ?_⟩
  intro c
  cases c with
  | none => exact hnew
  | some c =>
    rw [L.old_states]
    exact hold c

/-- The lifted bag condition identifies the larger tree. -/
theorem Lift.reconstruct [Fintype C] [Fintype U] [Fintype W]
    (L : Lift P Q) (h : P.Universal) (M : Q.Model T)
    (size : Fintype.card U ≤ Fintype.card W) :
    ∃ f : W ≃ U, (∀ w, Occupies M w (f w)) ∧
      (∀ y, f (Q.pin y) = M.attach y) ∧
      ∀ v w, Q.Tight v w → T.Adj (f v) (f w) := by
  exact realizeFromPoints M (L.universal h M) size

#print axioms Lift.reconstruct
#print axioms Tube.join
#print axioms Tube.helly_extra
#print axioms universal_of_clique
#print axioms extend_avoiding
#print axioms two_approaches
#print axioms Lift.universal
end Pattern
end SempleSix
