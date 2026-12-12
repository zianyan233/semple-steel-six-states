import DP
import Mathlib.Tactic.FinCases
namespace SempleSix.Branch
variable {U : Type} {T : Tree U}

theorem Step.fromAbove {v w : Row T} {a i j : C4} (h : Step a v w)
    (hv : Joint v) (hi : i ≠ a) (hj : j ≠ a) : (w i).meets (w j) := by
  obtain ⟨x,hx⟩ := hv
  rw [← h.2 i hi, ← h.2 j hj]
  exact ⟨x,hx i,hx j⟩

theorem weight_zero_eq (b : Branch) (h : b.weight = 0) : b = leaf := by
  cases b with
  | leaf => rfl
  | fork l r => simp only [weight] at h; omega

theorem both_joins {l r : Branch} {a b out : Sig} (p q : Chart)
    (left : l.Has a) (right : r.Has b)
    (colours : 0 ≠ p 0 ∧ 0 ≠ q 0 ∧ p 0 ≠ q 0)
    (count : ∀ c : C4, (if (0 : C4) = c then 1 else 0) +
       a.w (p.symm c) + b.w (q.symm c) = out.w c)
    (localProof : l = leaf ∨ r = leaf ∨ Transfer a.mask b.mask out.mask p q) :
    (fork l r).Has out ∧ (fork r l).Has out := by
  refine ⟨join_has p q left right colours count localProof, ?_⟩
  refine join_has q p right left ⟨colours.2.1,colours.1,Ne.symm colours.2.2⟩ ?_ ?_
  · intro c; rw [Nat.add_right_comm]; exact count c
  · rcases localProof with l0|r0|h
    · exact .inr (.inl l0)
    · exact .inl r0
    · right; right
      intro U T prev v L R hv hl hr kl kr
      exact h prev v R L hv hr hl kr kl

def four {α : Type} (a b c d : α) (x : C4) : α :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem joint_of_full {v : Row T} (h : Known 63 v) : Joint v := by
  apply Tube.helly
  intro i j
  by_cases he : i = j
  · subst j; exact ⟨(v i).top, (v i).here, (v i).here⟩
  have test : ∀ i j : C4, i ≠ j → (63 : Nat).testBit (pairCode i j) = true := by decide
  exact h i j (test i j he)

theorem mask_of_pairs {v : Row T} {m : Nat}
    (h01 : m.testBit 0 = true → (v 0).meets (v 1))
    (h02 : m.testBit 1 = true → (v 0).meets (v 2))
    (h03 : m.testBit 2 = true → (v 0).meets (v 3))
    (h12 : m.testBit 3 = true → (v 1).meets (v 2))
    (h13 : m.testBit 4 = true → (v 1).meets (v 3))
    (h23 : m.testBit 5 = true → (v 2).meets (v 3)) :
    Known m v := by
  intro i j h
  fin_cases i <;> fin_cases j
  · exact ⟨(v 0).top,(v 0).here,(v 0).here⟩
  · exact h01 h
  · exact h02 h
  · exact h03 h
  · exact Tube.symm (h01 h)
  · exact ⟨(v 1).top,(v 1).here,(v 1).here⟩
  · exact h12 h
  · exact h13 h
  · exact Tube.symm (h02 h)
  · exact Tube.symm (h12 h)
  · exact ⟨(v 2).top,(v 2).here,(v 2).here⟩
  · exact h23 h
  · exact Tube.symm (h03 h)
  · exact Tube.symm (h13 h)
  · exact Tube.symm (h23 h)
  · exact ⟨(v 3).top,(v 3).here,(v 3).here⟩

end SempleSix.Branch
