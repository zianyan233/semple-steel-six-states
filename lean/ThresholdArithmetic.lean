import Mathlib.Data.Nat.Basic

namespace SempleSix

def characters (n : Nat) : Nat := (n + 1) / 5

/-- Above the five initial residues, going down by five removes one character. -/
theorem character_step (n : Nat) (hn : 24 ≤ n) :
    characters n = characters (n-5) + 1 := by
  unfold characters
  omega

/-- A structural five-leaf reduction and certificates on the five residues
suffice for the entire eventual threshold. -/
theorem eventual_of_five {P : Nat → Prop}
    (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (hlift : ∀ n, 24 ≤ n → P (n-5) → P n) :
    ∀ n, 19 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases h24 : 24 ≤ n
    · exact hlift n h24 (ih (n-5) (by omega) (by omega))
    · have hv : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact h19
      · exact h20
      · exact h21
      · exact h22
      · exact h23

/-- Audit of the arithmetic in the eligible-edge matching argument.
For m internal edges, t degree-3 internal vertices and s degree-2 internal vertices,
m=2t+s+1; at most t−1 edges are in the induced forest of high-degree vertices. -/
theorem enough_eligible_or_exception (m t s bad : Nat)
    (hm : 21 ≤ m) (ht : 1 ≤ t) (hdeg : m = 2*t+s+1) (hbad : bad ≤ t-1) :
    13 ≤ m-bad ∨ (m = 21 ∧ t = 10 ∧ s = 0 ∧ bad = 9) := by
  omega

/-- With >=13 edges split into three matchings, one has >=5 edges. -/
theorem large_color (a b c : Nat) (h : 13 ≤ a+b+c) :
    5 ≤ a ∨ 5 ≤ b ∨ 5 ≤ c := by omega

#print axioms character_step
#print axioms eventual_of_five
#print axioms enough_eligible_or_exception
#print axioms large_color

end SempleSix
