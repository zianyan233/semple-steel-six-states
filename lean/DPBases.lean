import DPTable
/- Finite induction on all rooted branches, not sample enumeration. -/
namespace SempleSix.Branch

theorem branch_s0 (B : Branch) (h : B.weight = 0) : B.Has s0 := by
  rw [weight_zero_eq B h]
  exact leaf_has s0 (by decide)
theorem step_s1_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 0) :
    (fork l r).Has s1 ∧ (fork r l).Has s1 := by
  exact both_joins (out := s1) p3120 p2130 (branch_s0 l hl) (branch_s0 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem branch_s1 (B : Branch) (h : B.weight = 1) : B.Has s1 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 1 at h
    have split : l.weight = 0 := by omega
    rcases split with hi
    · exact (step_s1_0 l r (by omega) (by omega)).1
theorem step_s2_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 1) :
    (fork l r).Has s2 ∧ (fork r l).Has s2 := by
  exact both_joins (out := s2) p2130 p3120 (branch_s0 l hl) (branch_s1 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem branch_s2 (B : Branch) (h : B.weight = 2) : B.Has s2 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 2 at h
    have split : l.weight = 0 ∨ l.weight = 1 := by omega
    rcases split with hi|hi
    · exact (step_s2_0 l r hi (by omega)).1
    · exact (step_s2_0 r l (by omega) hi).2
theorem step_s3_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 2) :
    (fork l r).Has s3 ∧ (fork r l).Has s3 := by
  exact both_joins (out := s3) p3120 p2103 (branch_s0 l hl) (branch_s2 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s3_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 1) :
    (fork l r).Has s3 ∧ (fork r l).Has s3 := by
  exact both_joins (out := s3) p3120 p2130 (branch_s1 l hl) (branch_s1 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer0))
theorem branch_s3 (B : Branch) (h : B.weight = 3) : B.Has s3 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 3 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 := by omega
    rcases split with hi|hi|hi
    · exact (step_s3_0 l r hi (by omega)).1
    · exact (step_s3_1 l r hi (by omega)).1
    · exact (step_s3_0 r l (by omega) hi).2
theorem step_s4_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 3) :
    (fork l r).Has s4 ∧ (fork r l).Has s4 := by
  exact both_joins (out := s4) p3120 p2013 (branch_s0 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s4_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 2) :
    (fork l r).Has s4 ∧ (fork r l).Has s4 := by
  exact both_joins (out := s4) p3120 p2301 (branch_s1 l hl) (branch_s2 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer1))
theorem branch_s4 (B : Branch) (h : B.weight = 4) : B.Has s4 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 4 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 := by omega
    rcases split with hi|hi|hi|hi
    · exact (step_s4_0 l r hi (by omega)).1
    · exact (step_s4_1 l r hi (by omega)).1
    · exact (step_s4_1 r l (by omega) hi).2
    · exact (step_s4_0 r l (by omega) hi).2
theorem step_s5_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 3) :
    (fork l r).Has s5 ∧ (fork r l).Has s5 := by
  exact both_joins (out := s5) p3120 p2130 (branch_s0 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s5_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 2) :
    (fork l r).Has s5 ∧ (fork r l).Has s5 := by
  exact both_joins (out := s5) p3120 p2130 (branch_s1 l hl) (branch_s2 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer0))
theorem branch_s5 (B : Branch) (h : B.weight = 4) : B.Has s5 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 4 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 := by omega
    rcases split with hi|hi|hi|hi
    · exact (step_s5_0 l r hi (by omega)).1
    · exact (step_s5_1 l r hi (by omega)).1
    · exact (step_s5_1 r l (by omega) hi).2
    · exact (step_s5_0 r l (by omega) hi).2
theorem step_s6_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 4) :
    (fork l r).Has s6 ∧ (fork r l).Has s6 := by
  exact both_joins (out := s6) p2130 p3120 (branch_s0 l hl) (branch_s5 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s6_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 3) :
    (fork l r).Has s6 ∧ (fork r l).Has s6 := by
  exact both_joins (out := s6) p3120 p2130 (branch_s1 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer2))
theorem step_s6_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 2) :
    (fork l r).Has s6 ∧ (fork r l).Has s6 := by
  exact both_joins (out := s6) p3120 p2103 (branch_s2 l hl) (branch_s2 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer3))
theorem branch_s6 (B : Branch) (h : B.weight = 5) : B.Has s6 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 5 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 := by omega
    rcases split with hi|hi|hi|hi|hi
    · exact (step_s6_0 l r hi (by omega)).1
    · exact (step_s6_1 l r hi (by omega)).1
    · exact (step_s6_2 l r hi (by omega)).1
    · exact (step_s6_1 r l (by omega) hi).2
    · exact (step_s6_0 r l (by omega) hi).2
theorem step_s7_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 4) :
    (fork l r).Has s7 ∧ (fork r l).Has s7 := by
  exact both_joins (out := s7) p3120 p2130 (branch_s0 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s7_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 3) :
    (fork l r).Has s7 ∧ (fork r l).Has s7 := by
  exact both_joins (out := s7) p3120 p2310 (branch_s1 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer4))
theorem step_s7_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 2) :
    (fork l r).Has s7 ∧ (fork r l).Has s7 := by
  exact both_joins (out := s7) p3120 p2301 (branch_s2 l hl) (branch_s2 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer1))
theorem branch_s7 (B : Branch) (h : B.weight = 5) : B.Has s7 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 5 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 := by omega
    rcases split with hi|hi|hi|hi|hi
    · exact (step_s7_0 l r hi (by omega)).1
    · exact (step_s7_1 l r hi (by omega)).1
    · exact (step_s7_2 l r hi (by omega)).1
    · exact (step_s7_1 r l (by omega) hi).2
    · exact (step_s7_0 r l (by omega) hi).2
theorem step_s8_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 5) :
    (fork l r).Has s8 ∧ (fork r l).Has s8 := by
  exact both_joins (out := s8) p3120 p2103 (branch_s0 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s8_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 4) :
    (fork l r).Has s8 ∧ (fork r l).Has s8 := by
  exact both_joins (out := s8) p3120 p2130 (branch_s1 l hl) (branch_s5 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer2))
theorem step_s8_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 3) :
    (fork l r).Has s8 ∧ (fork r l).Has s8 := by
  exact both_joins (out := s8) p3102 p2130 (branch_s2 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer5))
theorem branch_s8 (B : Branch) (h : B.weight = 6) : B.Has s8 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 6 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 := by omega
    rcases split with hi|hi|hi|hi|hi|hi
    · exact (step_s8_0 l r hi (by omega)).1
    · exact (step_s8_1 l r hi (by omega)).1
    · exact (step_s8_2 l r hi (by omega)).1
    · exact (step_s8_2 r l (by omega) hi).2
    · exact (step_s8_1 r l (by omega) hi).2
    · exact (step_s8_0 r l (by omega) hi).2
theorem step_s9_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 5) :
    (fork l r).Has s9 ∧ (fork r l).Has s9 := by
  exact both_joins (out := s9) p2130 p3120 (branch_s0 l hl) (branch_s7 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s9_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 4) :
    (fork l r).Has s9 ∧ (fork r l).Has s9 := by
  exact both_joins (out := s9) p3120 p2310 (branch_s1 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer4))
theorem step_s9_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 3) :
    (fork l r).Has s9 ∧ (fork r l).Has s9 := by
  exact both_joins (out := s9) p2103 p3210 (branch_s2 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer6))
theorem branch_s9 (B : Branch) (h : B.weight = 6) : B.Has s9 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 6 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 := by omega
    rcases split with hi|hi|hi|hi|hi|hi
    · exact (step_s9_0 l r hi (by omega)).1
    · exact (step_s9_1 l r hi (by omega)).1
    · exact (step_s9_2 l r hi (by omega)).1
    · exact (step_s9_2 r l (by omega) hi).2
    · exact (step_s9_1 r l (by omega) hi).2
    · exact (step_s9_0 r l (by omega) hi).2
theorem step_s10_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 6) :
    (fork l r).Has s10 ∧ (fork r l).Has s10 := by
  exact both_joins (out := s10) p3120 p2103 (branch_s0 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s10_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 5) :
    (fork l r).Has s10 ∧ (fork r l).Has s10 := by
  exact both_joins (out := s10) p1230 p3102 (branch_s1 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer7))
theorem step_s10_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 4) :
    (fork l r).Has s10 ∧ (fork r l).Has s10 := by
  exact both_joins (out := s10) p3102 p2310 (branch_s2 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer8))
theorem step_s10_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 3) :
    (fork l r).Has s10 ∧ (fork r l).Has s10 := by
  exact both_joins (out := s10) p3120 p1023 (branch_s3 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer9))
theorem branch_s10 (B : Branch) (h : B.weight = 7) : B.Has s10 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 7 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi
    · exact (step_s10_0 l r hi (by omega)).1
    · exact (step_s10_1 l r hi (by omega)).1
    · exact (step_s10_2 l r hi (by omega)).1
    · exact (step_s10_3 l r hi (by omega)).1
    · exact (step_s10_2 r l (by omega) hi).2
    · exact (step_s10_1 r l (by omega) hi).2
    · exact (step_s10_0 r l (by omega) hi).2
theorem step_s11_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 6) :
    (fork l r).Has s11 ∧ (fork r l).Has s11 := by
  exact both_joins (out := s11) p2130 p3120 (branch_s0 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s11_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 5) :
    (fork l r).Has s11 ∧ (fork r l).Has s11 := by
  exact both_joins (out := s11) p2130 p3210 (branch_s1 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer10))
theorem step_s11_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 4) :
    (fork l r).Has s11 ∧ (fork r l).Has s11 := by
  exact both_joins (out := s11) p3120 p2310 (branch_s2 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer11))
theorem step_s11_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 3) :
    (fork l r).Has s11 ∧ (fork r l).Has s11 := by
  exact both_joins (out := s11) p2130 p1230 (branch_s3 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer12))
theorem branch_s11 (B : Branch) (h : B.weight = 7) : B.Has s11 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 7 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi
    · exact (step_s11_0 l r hi (by omega)).1
    · exact (step_s11_1 l r hi (by omega)).1
    · exact (step_s11_2 l r hi (by omega)).1
    · exact (step_s11_3 l r hi (by omega)).1
    · exact (step_s11_2 r l (by omega) hi).2
    · exact (step_s11_1 r l (by omega) hi).2
    · exact (step_s11_0 r l (by omega) hi).2
theorem step_s12_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 6) :
    (fork l r).Has s12 ∧ (fork r l).Has s12 := by
  exact both_joins (out := s12) p2130 p3120 (branch_s0 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s12_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 5) :
    (fork l r).Has s12 ∧ (fork r l).Has s12 := by
  exact both_joins (out := s12) p2130 p3210 (branch_s1 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer13))
theorem step_s12_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 4) :
    (fork l r).Has s12 ∧ (fork r l).Has s12 := by
  exact both_joins (out := s12) p3120 p2130 (branch_s2 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer2))
theorem step_s12_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 3) :
    (fork l r).Has s12 ∧ (fork r l).Has s12 := by
  exact both_joins (out := s12) p2130 p3210 (branch_s3 l hl) (branch_s3 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer14))
theorem branch_s12 (B : Branch) (h : B.weight = 7) : B.Has s12 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 7 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi
    · exact (step_s12_0 l r hi (by omega)).1
    · exact (step_s12_1 l r hi (by omega)).1
    · exact (step_s12_2 l r hi (by omega)).1
    · exact (step_s12_3 l r hi (by omega)).1
    · exact (step_s12_2 r l (by omega) hi).2
    · exact (step_s12_1 r l (by omega) hi).2
    · exact (step_s12_0 r l (by omega) hi).2
theorem step_s13_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 7) :
    (fork l r).Has s13 ∧ (fork r l).Has s13 := by
  exact both_joins (out := s13) p2130 p3102 (branch_s0 l hl) (branch_s11 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s13_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 6) :
    (fork l r).Has s13 ∧ (fork r l).Has s13 := by
  exact both_joins (out := s13) p3120 p2103 (branch_s1 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer15))
theorem step_s13_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 5) :
    (fork l r).Has s13 ∧ (fork r l).Has s13 := by
  exact both_joins (out := s13) p1203 p2103 (branch_s2 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer16))
theorem step_s13_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 4) :
    (fork l r).Has s13 ∧ (fork r l).Has s13 := by
  exact both_joins (out := s13) p2130 p3012 (branch_s3 l hl) (branch_s5 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer17))
theorem branch_s13 (B : Branch) (h : B.weight = 8) : B.Has s13 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 8 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s13_0 l r hi (by omega)).1
    · exact (step_s13_1 l r hi (by omega)).1
    · exact (step_s13_2 l r hi (by omega)).1
    · exact (step_s13_3 l r hi (by omega)).1
    · exact (step_s13_3 r l (by omega) hi).2
    · exact (step_s13_2 r l (by omega) hi).2
    · exact (step_s13_1 r l (by omega) hi).2
    · exact (step_s13_0 r l (by omega) hi).2
theorem step_s14_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 7) :
    (fork l r).Has s14 ∧ (fork r l).Has s14 := by
  exact both_joins (out := s14) p3120 p2013 (branch_s0 l hl) (branch_s10 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s14_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 6) :
    (fork l r).Has s14 ∧ (fork r l).Has s14 := by
  exact both_joins (out := s14) p3120 p2301 (branch_s1 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer18))
theorem step_s14_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 5) :
    (fork l r).Has s14 ∧ (fork r l).Has s14 := by
  exact both_joins (out := s14) p3120 p2031 (branch_s2 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer19))
theorem step_s14_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 4) :
    (fork l r).Has s14 ∧ (fork r l).Has s14 := by
  exact both_joins (out := s14) p2013 p3210 (branch_s3 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer20))
theorem branch_s14 (B : Branch) (h : B.weight = 8) : B.Has s14 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 8 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s14_0 l r hi (by omega)).1
    · exact (step_s14_1 l r hi (by omega)).1
    · exact (step_s14_2 l r hi (by omega)).1
    · exact (step_s14_3 l r hi (by omega)).1
    · exact (step_s14_3 r l (by omega) hi).2
    · exact (step_s14_2 r l (by omega) hi).2
    · exact (step_s14_1 r l (by omega) hi).2
    · exact (step_s14_0 r l (by omega) hi).2
theorem step_s15_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 7) :
    (fork l r).Has s15 ∧ (fork r l).Has s15 := by
  exact both_joins (out := s15) p3120 p2130 (branch_s0 l hl) (branch_s10 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s15_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 6) :
    (fork l r).Has s15 ∧ (fork r l).Has s15 := by
  exact both_joins (out := s15) p1230 p3120 (branch_s1 l hl) (branch_s8 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer21))
theorem step_s15_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 5) :
    (fork l r).Has s15 ∧ (fork r l).Has s15 := by
  exact both_joins (out := s15) p1230 p3102 (branch_s2 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer22))
theorem step_s15_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 4) :
    (fork l r).Has s15 ∧ (fork r l).Has s15 := by
  exact both_joins (out := s15) p3120 p1320 (branch_s3 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer23))
theorem branch_s15 (B : Branch) (h : B.weight = 8) : B.Has s15 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 8 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s15_0 l r hi (by omega)).1
    · exact (step_s15_1 l r hi (by omega)).1
    · exact (step_s15_2 l r hi (by omega)).1
    · exact (step_s15_3 l r hi (by omega)).1
    · exact (step_s15_3 r l (by omega) hi).2
    · exact (step_s15_2 r l (by omega) hi).2
    · exact (step_s15_1 r l (by omega) hi).2
    · exact (step_s15_0 r l (by omega) hi).2
theorem step_s16_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 8) :
    (fork l r).Has s16 ∧ (fork r l).Has s16 := by
  exact both_joins (out := s16) p3120 p2130 (branch_s0 l hl) (branch_s14 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s16_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 7) :
    (fork l r).Has s16 ∧ (fork r l).Has s16 := by
  exact both_joins (out := s16) p3120 p2310 (branch_s1 l hl) (branch_s10 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer24))
theorem step_s16_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 6) :
    (fork l r).Has s16 ∧ (fork r l).Has s16 := by
  exact both_joins (out := s16) p3120 p2301 (branch_s2 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer25))
theorem step_s16_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 5) :
    (fork l r).Has s16 ∧ (fork r l).Has s16 := by
  exact both_joins (out := s16) p3210 p2130 (branch_s3 l hl) (branch_s7 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer26))
theorem step_s16_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 4) :
    (fork l r).Has s16 ∧ (fork r l).Has s16 := by
  exact both_joins (out := s16) p2130 p3210 (branch_s4 l hl) (branch_s4 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer14))
theorem branch_s16 (B : Branch) (h : B.weight = 9) : B.Has s16 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 9 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s16_0 l r hi (by omega)).1
    · exact (step_s16_1 l r hi (by omega)).1
    · exact (step_s16_2 l r hi (by omega)).1
    · exact (step_s16_3 l r hi (by omega)).1
    · exact (step_s16_4 l r hi (by omega)).1
    · exact (step_s16_3 r l (by omega) hi).2
    · exact (step_s16_2 r l (by omega) hi).2
    · exact (step_s16_1 r l (by omega) hi).2
    · exact (step_s16_0 r l (by omega) hi).2
theorem step_s17_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 9) :
    (fork l r).Has s17 ∧ (fork r l).Has s17 := by
  exact both_joins (out := s17) p2130 p3120 (branch_s0 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s17_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 8) :
    (fork l r).Has s17 ∧ (fork r l).Has s17 := by
  exact both_joins (out := s17) p3120 p2130 (branch_s1 l hl) (branch_s14 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer27))
theorem step_s17_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 7) :
    (fork l r).Has s17 ∧ (fork r l).Has s17 := by
  exact both_joins (out := s17) p3201 p2130 (branch_s2 l hl) (branch_s10 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer28))
theorem step_s17_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 6) :
    (fork l r).Has s17 ∧ (fork r l).Has s17 := by
  exact both_joins (out := s17) p2130 p3201 (branch_s3 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer29))
theorem step_s17_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 5) :
    (fork l r).Has s17 ∧ (fork r l).Has s17 := by
  exact both_joins (out := s17) p2130 p3210 (branch_s4 l hl) (branch_s7 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer14))
theorem branch_s17 (B : Branch) (h : B.weight = 10) : B.Has s17 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 10 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s17_0 l r hi (by omega)).1
    · exact (step_s17_1 l r hi (by omega)).1
    · exact (step_s17_2 l r hi (by omega)).1
    · exact (step_s17_3 l r hi (by omega)).1
    · exact (step_s17_4 l r hi (by omega)).1
    · exact (step_s17_4 r l (by omega) hi).2
    · exact (step_s17_3 r l (by omega) hi).2
    · exact (step_s17_2 r l (by omega) hi).2
    · exact (step_s17_1 r l (by omega) hi).2
    · exact (step_s17_0 r l (by omega) hi).2
theorem step_s18_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 9) :
    (fork l r).Has s18 ∧ (fork r l).Has s18 := by
  exact both_joins (out := s18) p2130 p3120 (branch_s0 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s18_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 8) :
    (fork l r).Has s18 ∧ (fork r l).Has s18 := by
  exact both_joins (out := s18) p2310 p1203 (branch_s1 l hl) (branch_s13 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer30))
theorem step_s18_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 7) :
    (fork l r).Has s18 ∧ (fork r l).Has s18 := by
  exact both_joins (out := s18) p2103 p1230 (branch_s2 l hl) (branch_s10 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer31))
theorem step_s18_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 6) :
    (fork l r).Has s18 ∧ (fork r l).Has s18 := by
  exact both_joins (out := s18) p2130 p1203 (branch_s3 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer32))
theorem step_s18_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 5) :
    (fork l r).Has s18 ∧ (fork r l).Has s18 := by
  exact both_joins (out := s18) p2130 p1203 (branch_s5 l hl) (branch_s6 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer33))
theorem branch_s18 (B : Branch) (h : B.weight = 10) : B.Has s18 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 10 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s18_0 l r hi (by omega)).1
    · exact (step_s18_1 l r hi (by omega)).1
    · exact (step_s18_2 l r hi (by omega)).1
    · exact (step_s18_3 l r hi (by omega)).1
    · exact (step_s18_4 l r hi (by omega)).1
    · exact (step_s18_4 r l (by omega) hi).2
    · exact (step_s18_3 r l (by omega) hi).2
    · exact (step_s18_2 r l (by omega) hi).2
    · exact (step_s18_1 r l (by omega) hi).2
    · exact (step_s18_0 r l (by omega) hi).2
theorem step_s19_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 10) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p3120 p2103 (branch_s0 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s19_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 9) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p3120 p2310 (branch_s1 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer34))
theorem step_s19_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 8) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p3102 p2130 (branch_s2 l hl) (branch_s14 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer35))
theorem step_s19_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 7) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p3210 p2103 (branch_s3 l hl) (branch_s11 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer36))
theorem step_s19_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 6) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p3210 p2103 (branch_s4 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer37))
theorem step_s19_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 5) :
    (fork l r).Has s19 ∧ (fork r l).Has s19 := by
  exact both_joins (out := s19) p2130 p3210 (branch_s7 l hl) (branch_s7 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer14))
theorem branch_s19 (B : Branch) (h : B.weight = 11) : B.Has s19 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 11 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s19_0 l r hi (by omega)).1
    · exact (step_s19_1 l r hi (by omega)).1
    · exact (step_s19_2 l r hi (by omega)).1
    · exact (step_s19_3 l r hi (by omega)).1
    · exact (step_s19_4 l r hi (by omega)).1
    · exact (step_s19_5 l r hi (by omega)).1
    · exact (step_s19_4 r l (by omega) hi).2
    · exact (step_s19_3 r l (by omega) hi).2
    · exact (step_s19_2 r l (by omega) hi).2
    · exact (step_s19_1 r l (by omega) hi).2
    · exact (step_s19_0 r l (by omega) hi).2
theorem step_s20_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 11) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3120 p2013 (branch_s0 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s20_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 10) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3120 p2301 (branch_s1 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer38))
theorem step_s20_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 9) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3201 p2310 (branch_s2 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer39))
theorem step_s20_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 8) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3210 p2031 (branch_s3 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer40))
theorem step_s20_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 7) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3210 p2301 (branch_s5 l hl) (branch_s12 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer41))
theorem step_s20_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 6) :
    (fork l r).Has s20 ∧ (fork r l).Has s20 := by
  exact both_joins (out := s20) p3210 p2301 (branch_s7 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer42))
theorem branch_s20 (B : Branch) (h : B.weight = 12) : B.Has s20 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 12 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s20_0 l r hi (by omega)).1
    · exact (step_s20_1 l r hi (by omega)).1
    · exact (step_s20_2 l r hi (by omega)).1
    · exact (step_s20_3 l r hi (by omega)).1
    · exact (step_s20_4 l r hi (by omega)).1
    · exact (step_s20_5 l r hi (by omega)).1
    · exact (step_s20_5 r l (by omega) hi).2
    · exact (step_s20_4 r l (by omega) hi).2
    · exact (step_s20_3 r l (by omega) hi).2
    · exact (step_s20_2 r l (by omega) hi).2
    · exact (step_s20_1 r l (by omega) hi).2
    · exact (step_s20_0 r l (by omega) hi).2
theorem step_s21_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 11) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3120 p2130 (branch_s0 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s21_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 10) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3120 p2310 (branch_s1 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer43))
theorem step_s21_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 9) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3120 p2310 (branch_s2 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer43))
theorem step_s21_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 8) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3210 p2130 (branch_s3 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer44))
theorem step_s21_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 7) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3210 p2310 (branch_s5 l hl) (branch_s12 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer45))
theorem step_s21_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 6) :
    (fork l r).Has s21 ∧ (fork r l).Has s21 := by
  exact both_joins (out := s21) p3210 p2310 (branch_s7 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer46))
theorem branch_s21 (B : Branch) (h : B.weight = 12) : B.Has s21 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 12 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s21_0 l r hi (by omega)).1
    · exact (step_s21_1 l r hi (by omega)).1
    · exact (step_s21_2 l r hi (by omega)).1
    · exact (step_s21_3 l r hi (by omega)).1
    · exact (step_s21_4 l r hi (by omega)).1
    · exact (step_s21_5 l r hi (by omega)).1
    · exact (step_s21_5 r l (by omega) hi).2
    · exact (step_s21_4 r l (by omega) hi).2
    · exact (step_s21_3 r l (by omega) hi).2
    · exact (step_s21_2 r l (by omega) hi).2
    · exact (step_s21_1 r l (by omega) hi).2
    · exact (step_s21_0 r l (by omega) hi).2
theorem step_s22_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 12) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3120 p2130 (branch_s0 l hl) (branch_s20 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s22_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 11) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3120 p2310 (branch_s1 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer34))
theorem step_s22_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 10) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3120 p2301 (branch_s2 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer47))
theorem step_s22_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 9) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3210 p2310 (branch_s3 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer48))
theorem step_s22_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 8) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3210 p2130 (branch_s4 l hl) (branch_s14 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer49))
theorem step_s22_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 7) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p3210 p2301 (branch_s6 l hl) (branch_s11 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer50))
theorem step_s22_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 6) :
    (fork l r).Has s22 ∧ (fork r l).Has s22 := by
  exact both_joins (out := s22) p2130 p3201 (branch_s9 l hl) (branch_s9 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer29))
theorem branch_s22 (B : Branch) (h : B.weight = 13) : B.Has s22 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 13 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s22_0 l r hi (by omega)).1
    · exact (step_s22_1 l r hi (by omega)).1
    · exact (step_s22_2 l r hi (by omega)).1
    · exact (step_s22_3 l r hi (by omega)).1
    · exact (step_s22_4 l r hi (by omega)).1
    · exact (step_s22_5 l r hi (by omega)).1
    · exact (step_s22_6 l r hi (by omega)).1
    · exact (step_s22_5 r l (by omega) hi).2
    · exact (step_s22_4 r l (by omega) hi).2
    · exact (step_s22_3 r l (by omega) hi).2
    · exact (step_s22_2 r l (by omega) hi).2
    · exact (step_s22_1 r l (by omega) hi).2
    · exact (step_s22_0 r l (by omega) hi).2
theorem step_s23_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 13) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p2130 p3120 (branch_s0 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s23_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 12) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p3120 p2310 (branch_s1 l hl) (branch_s20 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer4))
theorem step_s23_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 11) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p2103 p3210 (branch_s2 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer51))
theorem step_s23_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 10) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p3210 p2103 (branch_s3 l hl) (branch_s18 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer52))
theorem step_s23_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 9) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p2310 p3210 (branch_s4 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer53))
theorem step_s23_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 8) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p3210 p2031 (branch_s6 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer54))
theorem step_s23_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 7) :
    (fork l r).Has s23 ∧ (fork r l).Has s23 := by
  exact both_joins (out := s23) p2310 p3201 (branch_s9 l hl) (branch_s12 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer55))
theorem branch_s23 (B : Branch) (h : B.weight = 14) : B.Has s23 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 14 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s23_0 l r hi (by omega)).1
    · exact (step_s23_1 l r hi (by omega)).1
    · exact (step_s23_2 l r hi (by omega)).1
    · exact (step_s23_3 l r hi (by omega)).1
    · exact (step_s23_4 l r hi (by omega)).1
    · exact (step_s23_5 l r hi (by omega)).1
    · exact (step_s23_6 l r hi (by omega)).1
    · exact (step_s23_6 r l (by omega) hi).2
    · exact (step_s23_5 r l (by omega) hi).2
    · exact (step_s23_4 r l (by omega) hi).2
    · exact (step_s23_3 r l (by omega) hi).2
    · exact (step_s23_2 r l (by omega) hi).2
    · exact (step_s23_1 r l (by omega) hi).2
    · exact (step_s23_0 r l (by omega) hi).2
theorem step_s24_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 14) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3120 p2103 (branch_s0 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s24_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 13) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3120 p2310 (branch_s1 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer56))
theorem step_s24_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 12) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3102 p2310 (branch_s2 l hl) (branch_s20 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer8))
theorem step_s24_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 11) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3120 p1023 (branch_s3 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer57))
theorem step_s24_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 10) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3210 p2013 (branch_s4 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer58))
theorem step_s24_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 9) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3102 p1023 (branch_s6 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer59))
theorem step_s24_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 8) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p3120 p1032 (branch_s8 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer60))
theorem step_s24_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 7) :
    (fork l r).Has s24 ∧ (fork r l).Has s24 := by
  exact both_joins (out := s24) p1302 p3102 (branch_s10 l hl) (branch_s12 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer61))
theorem branch_s24 (B : Branch) (h : B.weight = 15) : B.Has s24 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 15 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s24_0 l r hi (by omega)).1
    · exact (step_s24_1 l r hi (by omega)).1
    · exact (step_s24_2 l r hi (by omega)).1
    · exact (step_s24_3 l r hi (by omega)).1
    · exact (step_s24_4 l r hi (by omega)).1
    · exact (step_s24_5 l r hi (by omega)).1
    · exact (step_s24_6 l r hi (by omega)).1
    · exact (step_s24_7 l r hi (by omega)).1
    · exact (step_s24_6 r l (by omega) hi).2
    · exact (step_s24_5 r l (by omega) hi).2
    · exact (step_s24_4 r l (by omega) hi).2
    · exact (step_s24_3 r l (by omega) hi).2
    · exact (step_s24_2 r l (by omega) hi).2
    · exact (step_s24_1 r l (by omega) hi).2
    · exact (step_s24_0 r l (by omega) hi).2
theorem step_s25_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 15) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p3120 p2130 (branch_s0 l hl) (branch_s24 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s25_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 14) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p3120 p2130 (branch_s1 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer2))
theorem step_s25_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 13) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p3120 p2310 (branch_s2 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer34))
theorem step_s25_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 12) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p2130 p3210 (branch_s3 l hl) (branch_s20 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer14))
theorem step_s25_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 11) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p2130 p3210 (branch_s5 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer62))
theorem step_s25_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 10) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p2130 p3210 (branch_s7 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer62))
theorem step_s25_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 9) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p2130 p3210 (branch_s9 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer62))
theorem step_s25_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 8) :
    (fork l r).Has s25 ∧ (fork r l).Has s25 := by
  exact both_joins (out := s25) p2310 p3120 (branch_s10 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer63))
theorem branch_s25 (B : Branch) (h : B.weight = 16) : B.Has s25 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 16 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 ∨ l.weight = 15 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s25_0 l r hi (by omega)).1
    · exact (step_s25_1 l r hi (by omega)).1
    · exact (step_s25_2 l r hi (by omega)).1
    · exact (step_s25_3 l r hi (by omega)).1
    · exact (step_s25_4 l r hi (by omega)).1
    · exact (step_s25_5 l r hi (by omega)).1
    · exact (step_s25_6 l r hi (by omega)).1
    · exact (step_s25_7 l r hi (by omega)).1
    · exact (step_s25_7 r l (by omega) hi).2
    · exact (step_s25_6 r l (by omega) hi).2
    · exact (step_s25_5 r l (by omega) hi).2
    · exact (step_s25_4 r l (by omega) hi).2
    · exact (step_s25_3 r l (by omega) hi).2
    · exact (step_s25_2 r l (by omega) hi).2
    · exact (step_s25_1 r l (by omega) hi).2
    · exact (step_s25_0 r l (by omega) hi).2
theorem step_s26_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 16) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2130 p3012 (branch_s0 l hl) (branch_s25 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s26_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 15) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p3120 p2031 (branch_s1 l hl) (branch_s24 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer64))
theorem step_s26_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 14) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2103 p3201 (branch_s2 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer65))
theorem step_s26_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 13) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2013 p3210 (branch_s3 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer66))
theorem step_s26_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 12) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p3210 p2013 (branch_s5 l hl) (branch_s21 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer67))
theorem step_s26_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 11) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2013 p3210 (branch_s6 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer68))
theorem step_s26_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 10) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2013 p3210 (branch_s8 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer68))
theorem step_s26_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 9) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2031 p3210 (branch_s10 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer69))
theorem step_s26_8 (l r : Branch) (hl : l.weight = 8) (hr : r.weight = 8) :
    (fork l r).Has s26 ∧ (fork r l).Has s26 := by
  exact both_joins (out := s26) p2301 p3021 (branch_s14 l hl) (branch_s15 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer70))
theorem branch_s26 (B : Branch) (h : B.weight = 17) : B.Has s26 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 17 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 ∨ l.weight = 15 ∨ l.weight = 16 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s26_0 l r hi (by omega)).1
    · exact (step_s26_1 l r hi (by omega)).1
    · exact (step_s26_2 l r hi (by omega)).1
    · exact (step_s26_3 l r hi (by omega)).1
    · exact (step_s26_4 l r hi (by omega)).1
    · exact (step_s26_5 l r hi (by omega)).1
    · exact (step_s26_6 l r hi (by omega)).1
    · exact (step_s26_7 l r hi (by omega)).1
    · exact (step_s26_8 l r hi (by omega)).1
    · exact (step_s26_7 r l (by omega) hi).2
    · exact (step_s26_6 r l (by omega) hi).2
    · exact (step_s26_5 r l (by omega) hi).2
    · exact (step_s26_4 r l (by omega) hi).2
    · exact (step_s26_3 r l (by omega) hi).2
    · exact (step_s26_2 r l (by omega) hi).2
    · exact (step_s26_1 r l (by omega) hi).2
    · exact (step_s26_0 r l (by omega) hi).2
theorem step_s27_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 17) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p3120 p2103 (branch_s0 l hl) (branch_s26 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s27_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 16) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2130 p3210 (branch_s1 l hl) (branch_s25 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer13))
theorem step_s27_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 15) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p3201 p2130 (branch_s2 l hl) (branch_s24 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer28))
theorem step_s27_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 14) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2130 p3201 (branch_s3 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer29))
theorem step_s27_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 13) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2130 p3210 (branch_s4 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer62))
theorem step_s27_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 12) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p3201 p2130 (branch_s6 l hl) (branch_s21 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer71))
theorem step_s27_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 11) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2103 p3210 (branch_s9 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer72))
theorem step_s27_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 10) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2130 p3201 (branch_s10 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer73))
theorem step_s27_8 (l r : Branch) (hl : l.weight = 8) (hr : r.weight = 9) :
    (fork l r).Has s27 ∧ (fork r l).Has s27 := by
  exact both_joins (out := s27) p2130 p3210 (branch_s14 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer74))
theorem branch_s27 (B : Branch) (h : B.weight = 18) : B.Has s27 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 18 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 ∨ l.weight = 15 ∨ l.weight = 16 ∨ l.weight = 17 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s27_0 l r hi (by omega)).1
    · exact (step_s27_1 l r hi (by omega)).1
    · exact (step_s27_2 l r hi (by omega)).1
    · exact (step_s27_3 l r hi (by omega)).1
    · exact (step_s27_4 l r hi (by omega)).1
    · exact (step_s27_5 l r hi (by omega)).1
    · exact (step_s27_6 l r hi (by omega)).1
    · exact (step_s27_7 l r hi (by omega)).1
    · exact (step_s27_8 l r hi (by omega)).1
    · exact (step_s27_8 r l (by omega) hi).2
    · exact (step_s27_7 r l (by omega) hi).2
    · exact (step_s27_6 r l (by omega) hi).2
    · exact (step_s27_5 r l (by omega) hi).2
    · exact (step_s27_4 r l (by omega) hi).2
    · exact (step_s27_3 r l (by omega) hi).2
    · exact (step_s27_2 r l (by omega) hi).2
    · exact (step_s27_1 r l (by omega) hi).2
    · exact (step_s27_0 r l (by omega) hi).2
theorem step_s28_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 18) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3120 p2103 (branch_s0 l hl) (branch_s27 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s28_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 17) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3210 p1302 (branch_s1 l hl) (branch_s26 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer75))
theorem step_s28_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 16) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3120 p2013 (branch_s2 l hl) (branch_s25 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer76))
theorem step_s28_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 15) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3120 p1032 (branch_s3 l hl) (branch_s24 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer77))
theorem step_s28_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 14) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3210 p2013 (branch_s4 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer67))
theorem step_s28_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 13) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3102 p1023 (branch_s6 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer59))
theorem step_s28_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 12) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3120 p1023 (branch_s8 l hl) (branch_s21 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer78))
theorem step_s28_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 11) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p1032 p3120 (branch_s10 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer79))
theorem step_s28_8 (l r : Branch) (hl : l.weight = 8) (hr : r.weight = 10) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p1302 p3102 (branch_s14 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer61))
theorem step_s28_9 (l r : Branch) (hl : l.weight = 9) (hr : r.weight = 9) :
    (fork l r).Has s28 ∧ (fork r l).Has s28 := by
  exact both_joins (out := s28) p3210 p2013 (branch_s16 l hl) (branch_s16 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer80))
theorem branch_s28 (B : Branch) (h : B.weight = 19) : B.Has s28 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 19 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 ∨ l.weight = 15 ∨ l.weight = 16 ∨ l.weight = 17 ∨ l.weight = 18 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s28_0 l r hi (by omega)).1
    · exact (step_s28_1 l r hi (by omega)).1
    · exact (step_s28_2 l r hi (by omega)).1
    · exact (step_s28_3 l r hi (by omega)).1
    · exact (step_s28_4 l r hi (by omega)).1
    · exact (step_s28_5 l r hi (by omega)).1
    · exact (step_s28_6 l r hi (by omega)).1
    · exact (step_s28_7 l r hi (by omega)).1
    · exact (step_s28_8 l r hi (by omega)).1
    · exact (step_s28_9 l r hi (by omega)).1
    · exact (step_s28_8 r l (by omega) hi).2
    · exact (step_s28_7 r l (by omega) hi).2
    · exact (step_s28_6 r l (by omega) hi).2
    · exact (step_s28_5 r l (by omega) hi).2
    · exact (step_s28_4 r l (by omega) hi).2
    · exact (step_s28_3 r l (by omega) hi).2
    · exact (step_s28_2 r l (by omega) hi).2
    · exact (step_s28_1 r l (by omega) hi).2
    · exact (step_s28_0 r l (by omega) hi).2
theorem step_s29_0 (l r : Branch) (hl : l.weight = 0) (hr : r.weight = 19) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3120 p2013 (branch_s0 l hl) (branch_s28 r hr)
    (by decide) (by decide) (Or.inl (weight_zero_eq l hl))
theorem step_s29_1 (l r : Branch) (hl : l.weight = 1) (hr : r.weight = 18) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3120 p2301 (branch_s1 l hl) (branch_s27 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer81))
theorem step_s29_2 (l r : Branch) (hl : l.weight = 2) (hr : r.weight = 17) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3102 p2301 (branch_s2 l hl) (branch_s26 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer82))
theorem step_s29_3 (l r : Branch) (hl : l.weight = 3) (hr : r.weight = 16) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3210 p2013 (branch_s3 l hl) (branch_s25 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer58))
theorem step_s29_4 (l r : Branch) (hl : l.weight = 4) (hr : r.weight = 15) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3210 p2031 (branch_s4 l hl) (branch_s24 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer83))
theorem step_s29_5 (l r : Branch) (hl : l.weight = 5) (hr : r.weight = 14) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p2031 p3210 (branch_s6 l hl) (branch_s23 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer84))
theorem step_s29_6 (l r : Branch) (hl : l.weight = 6) (hr : r.weight = 13) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3201 p2310 (branch_s9 l hl) (branch_s22 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer85))
theorem step_s29_7 (l r : Branch) (hl : l.weight = 7) (hr : r.weight = 12) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p2031 p3210 (branch_s10 l hl) (branch_s20 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer86))
theorem step_s29_8 (l r : Branch) (hl : l.weight = 8) (hr : r.weight = 11) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3021 p2310 (branch_s15 l hl) (branch_s19 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer87))
theorem step_s29_9 (l r : Branch) (hl : l.weight = 9) (hr : r.weight = 10) :
    (fork l r).Has s29 ∧ (fork r l).Has s29 := by
  exact both_joins (out := s29) p3210 p2031 (branch_s16 l hl) (branch_s17 r hr)
    (by decide) (by decide) (Or.inr (Or.inr transfer88))
theorem branch_s29 (B : Branch) (h : B.weight = 20) : B.Has s29 := by
  cases B with
  | leaf => simp [weight] at h
  | fork l r =>
    change 1 + l.weight + r.weight = 20 at h
    have split : l.weight = 0 ∨ l.weight = 1 ∨ l.weight = 2 ∨ l.weight = 3 ∨ l.weight = 4 ∨ l.weight = 5 ∨ l.weight = 6 ∨ l.weight = 7 ∨ l.weight = 8 ∨ l.weight = 9 ∨ l.weight = 10 ∨ l.weight = 11 ∨ l.weight = 12 ∨ l.weight = 13 ∨ l.weight = 14 ∨ l.weight = 15 ∨ l.weight = 16 ∨ l.weight = 17 ∨ l.weight = 18 ∨ l.weight = 19 := by omega
    rcases split with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
    · exact (step_s29_0 l r hi (by omega)).1
    · exact (step_s29_1 l r hi (by omega)).1
    · exact (step_s29_2 l r hi (by omega)).1
    · exact (step_s29_3 l r hi (by omega)).1
    · exact (step_s29_4 l r hi (by omega)).1
    · exact (step_s29_5 l r hi (by omega)).1
    · exact (step_s29_6 l r hi (by omega)).1
    · exact (step_s29_7 l r hi (by omega)).1
    · exact (step_s29_8 l r hi (by omega)).1
    · exact (step_s29_9 l r hi (by omega)).1
    · exact (step_s29_9 r l (by omega) hi).2
    · exact (step_s29_8 r l (by omega) hi).2
    · exact (step_s29_7 r l (by omega) hi).2
    · exact (step_s29_6 r l (by omega) hi).2
    · exact (step_s29_5 r l (by omega) hi).2
    · exact (step_s29_4 r l (by omega) hi).2
    · exact (step_s29_3 r l (by omega) hi).2
    · exact (step_s29_2 r l (by omega) hi).2
    · exact (step_s29_1 r l (by omega) hi).2
    · exact (step_s29_0 r l (by omega) hi).2

/-- At most five uses per colour, enough to force every branch bag. -/
def Certified (b : Branch) : Prop :=
  ∃ f : Paint, b.Proper f ∧ (∀ c, 1 ≤ b.population f c ∧ b.population f c ≤ 5) ∧
    ∀ {U : Type} {T : Tree U} (prev : Row T) (H : Path → Row T),
      b.Valid f prev H → Joint prev → b.Complete H

theorem certify {b : Branch} {s : Sig} (h : b.Has s)
    (counts : ∀ c, 1 ≤ s.w c ∧ s.w c ≤ 5) : b.Certified := by
  obtain ⟨f,hp,_,hw,ok⟩ := h (Equiv.refl _)
  refine ⟨f,hp,?_,?_⟩
  · intro c
    have e : b.population f c = s.w c := hw c
    rw [e]; exact counts c
  · intro U T prev H hvalid
    exact (ok prev H hvalid).2

theorem base_certificate (b : Branch) (lo : 16 ≤ b.weight) (hi : b.weight ≤ 20) :
    b.Certified := by
  have h : b.weight = 16 ∨ b.weight = 17 ∨ b.weight = 18 ∨ b.weight = 19 ∨ b.weight = 20 := by omega
  rcases h with h|h|h|h|h
  · exact certify (branch_s25 b h) (by decide)
  · exact certify (branch_s26 b h) (by decide)
  · exact certify (branch_s27 b h) (by decide)
  · exact certify (branch_s28 b h) (by decide)
  · exact certify (branch_s29 b h) (by decide)
#print axioms base_certificate
end SempleSix.Branch
