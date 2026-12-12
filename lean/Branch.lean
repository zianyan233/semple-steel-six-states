import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

namespace SempleSix

/-- Root at a cherry. Its two labels are external to this branch.
Every fork supplies one internal vertex and its incoming edge. -/
inductive Branch where
  | leaf
  | fork (l r : Branch)
deriving DecidableEq, Repr

namespace Branch
abbrev Path := List Bool

def weight : Branch → Nat
  | .leaf => 0
  | .fork l r => 1 + weight l + weight r

/-- Paths are read from the root toward the tip. -/
def nodes : Branch → List Path
  | .leaf => []
  | .fork l r => [] :: (l.nodes.map (false :: ·) ++ r.nodes.map (true :: ·))

def tips : Branch → List Path
  | .leaf => [[]]
  | .fork l r => l.tips.map (false :: ·) ++ r.tips.map (true :: ·)

abbrev Edge (b : Branch) := {p : Path // p ∈ b.nodes}
abbrev Vertex (b : Branch) := Option b.Edge
abbrev Tip (b : Branch) := {p : Path // p ∈ b.tips}
abbrev Label (b : Branch) := Bool ⊕ b.Tip

def lookup (b : Branch) (p : Path) : b.Vertex :=
  if h : p ∈ b.nodes then some ⟨p,h⟩ else none

def parentPath (b : Branch) (p : Path) : b.Vertex :=
  if p = [] then none else b.lookup p.dropLast

def origin (b : Branch) (e : b.Edge) : b.Vertex := b.parentPath e.val

def parent (b : Branch) : b.Vertex → Option b.Vertex
  | none => none
  | some e => some (b.origin e)

def height (b : Branch) : b.Vertex → Nat
  | none => 0
  | some e => e.val.length+1

def pin (b : Branch) : b.Label → b.Vertex
  | .inl _ => none
  | .inr t => b.parentPath t.val

theorem weight_nodes (b : Branch) : b.nodes.length = b.weight := by
  induction b with
  | leaf => rfl
  | fork l r hl hr => simp [nodes,weight,hl,hr]; omega

theorem weight_tips (b : Branch) : b.tips.length = b.weight+1 := by
  induction b with
  | leaf => rfl
  | fork l r hl hr => simp [tips,weight,hl,hr]; omega

theorem parent_decreases (b : Branch) (x y : b.Vertex) (h : b.parent x = some y) :
    b.height y < b.height x := by
  cases x with
  | none => simp [parent] at h
  | some e =>
    simp only [parent, Option.some.injEq] at h
    subst y
    unfold origin parentPath
    split
    · simp [height]
    · unfold lookup
      split
      · simp [height]; have hn : e.val.length ≠ 0 := by simpa using ‹e.val ≠ []›
        omega
      · simp [height]

end Branch
end SempleSix
