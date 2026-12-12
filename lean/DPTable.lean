import DPTools
/- Machine-generated local proofs: every inference below is checked by Lean. -/
namespace SempleSix.Branch

def p1023 : Chart :=
  { toFun := four 1 0 2 3
    invFun := four 1 0 2 3
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p1032 : Chart :=
  { toFun := four 1 0 3 2
    invFun := four 1 0 3 2
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p1203 : Chart :=
  { toFun := four 1 2 0 3
    invFun := four 2 0 1 3
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p1230 : Chart :=
  { toFun := four 1 2 3 0
    invFun := four 3 0 1 2
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p1302 : Chart :=
  { toFun := four 1 3 0 2
    invFun := four 2 0 3 1
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p1320 : Chart :=
  { toFun := four 1 3 2 0
    invFun := four 3 0 2 1
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2013 : Chart :=
  { toFun := four 2 0 1 3
    invFun := four 1 2 0 3
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2031 : Chart :=
  { toFun := four 2 0 3 1
    invFun := four 1 3 0 2
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2103 : Chart :=
  { toFun := four 2 1 0 3
    invFun := four 2 1 0 3
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2130 : Chart :=
  { toFun := four 2 1 3 0
    invFun := four 3 1 0 2
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2301 : Chart :=
  { toFun := four 2 3 0 1
    invFun := four 2 3 0 1
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p2310 : Chart :=
  { toFun := four 2 3 1 0
    invFun := four 3 2 0 1
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3012 : Chart :=
  { toFun := four 3 0 1 2
    invFun := four 1 2 3 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3021 : Chart :=
  { toFun := four 3 0 2 1
    invFun := four 1 3 2 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3102 : Chart :=
  { toFun := four 3 1 0 2
    invFun := four 2 1 3 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3120 : Chart :=
  { toFun := four 3 1 2 0
    invFun := four 3 1 2 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3201 : Chart :=
  { toFun := four 3 2 0 1
    invFun := four 2 3 1 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def p3210 : Chart :=
  { toFun := four 3 2 1 0
    invFun := four 3 2 1 0
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def s0 : Sig := ⟨four 0 0 0 0, 63⟩
def s1 : Sig := ⟨four 1 0 0 0, 63⟩
def s2 : Sig := ⟨four 1 0 0 1, 63⟩
def s3 : Sig := ⟨four 1 0 1 1, 31⟩
def s4 : Sig := ⟨four 1 1 1 1, 31⟩
def s5 : Sig := ⟨four 2 0 1 1, 31⟩
def s6 : Sig := ⟨four 2 0 1 2, 27⟩
def s7 : Sig := ⟨four 2 1 1 1, 31⟩
def s8 : Sig := ⟨four 2 0 2 2, 27⟩
def s9 : Sig := ⟨four 2 1 1 2, 31⟩
def s10 : Sig := ⟨four 2 1 2 2, 15⟩
def s11 : Sig := ⟨four 3 1 1 2, 23⟩
def s12 : Sig := ⟨four 3 1 1 2, 27⟩
def s13 : Sig := ⟨four 2 1 2 3, 19⟩
def s14 : Sig := ⟨four 2 2 2 2, 15⟩
def s15 : Sig := ⟨four 3 1 2 2, 47⟩
def s16 : Sig := ⟨four 3 2 2 2, 27⟩
def s17 : Sig := ⟨four 3 2 2 3, 27⟩
def s18 : Sig := ⟨four 3 2 2 3, 53⟩
def s19 : Sig := ⟨four 3 2 3 3, 27⟩
def s20 : Sig := ⟨four 3 3 3 3, 31⟩
def s21 : Sig := ⟨four 4 2 3 3, 31⟩
def s22 : Sig := ⟨four 4 3 3 3, 27⟩
def s23 : Sig := ⟨four 4 3 3 4, 31⟩
def s24 : Sig := ⟨four 4 3 4 4, 15⟩
def s25 : Sig := ⟨four 5 3 4 4, 27⟩
def s26 : Sig := ⟨four 4 4 4 5, 15⟩
def s27 : Sig := ⟨four 5 4 4 5, 27⟩
def s28 : Sig := ⟨four 5 4 5 5, 15⟩
def s29 : Sig := ⟨four 5 5 5 5, 15⟩

theorem transfer0 : Transfer 63 63 31 p3120 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer1 : Transfer 63 63 31 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer2 : Transfer 63 31 27 p3120 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer3 : Transfer 63 63 27 p3120 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer4 : Transfer 63 31 31 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer5 : Transfer 63 31 27 p3102 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer6 : Transfer 63 31 31 p2103 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer7 : Transfer 63 27 15 p1230 p3102 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e23 : (v 2).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer8 : Transfer 63 31 15 p3102 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer9 : Transfer 31 31 15 p3120 p1023 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer10 : Transfer 63 27 23 p2130 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 23)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer11 : Transfer 63 31 23 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 23)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer12 : Transfer 31 31 23 p2130 p1230 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 23)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer13 : Transfer 63 27 27 p2130 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer14 : Transfer 31 31 27 p2130 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer15 : Transfer 63 31 19 p3120 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 19)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 2 0 (by decide)) (kR 3 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer16 : Transfer 63 27 19 p1203 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e23 : (v 2).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 19)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer17 : Transfer 31 31 19 p2130 p3012 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 19)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer18 : Transfer 63 31 15 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer19 : Transfer 63 27 15 p3120 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer20 : Transfer 31 31 15 p2013 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer21 : Transfer 63 27 47 p1230 p3120 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e23 : (v 2).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 47)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e23), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer22 : Transfer 63 27 47 p1230 p3102 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e23 : (v 2).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 47)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e23), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer23 : Transfer 31 31 47 p3120 p1320 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.bridge (by decide) (by decide) e03 e23 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 47)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e23), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer24 : Transfer 63 15 27 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 1 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer25 : Transfer 63 31 27 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer26 : Transfer 31 31 27 p3210 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer27 : Transfer 63 15 27 p3120 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer28 : Transfer 63 15 27 p3201 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer29 : Transfer 31 31 27 p2130 p3201 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer30 : Transfer 63 19 53 p2310 p1203 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 53)
      (fun _ => e01)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun _ => e23), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  have e02 : (v 0).meets (v 2) := hR.bridge (by decide) (by decide) e01 (Tube.symm e12) (kR 2 0 (by decide)) (kR 1 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer31 : Transfer 63 15 53 p2103 p1230 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 53)
      (fun _ => e01)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun _ => e23), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  have e02 : (v 0).meets (v 2) := hR.bridge (by decide) (by decide) e01 (Tube.symm e12) (kR 3 0 (by decide)) (kR 1 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer32 : Transfer 31 31 53 p2130 p1203 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 53)
      (fun _ => e01)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun _ => e23), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer33 : Transfer 31 27 53 p2130 p1203 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 53)
      (fun _ => e01)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e03)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e13)
      (fun _ => e23), ?_⟩
  intro hp
  have e12 : (v 1).meets (v 2) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer34 : Transfer 63 27 27 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer35 : Transfer 63 15 27 p3102 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer36 : Transfer 31 23 27 p3210 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e01 : (v 0).meets (v 1) := hR.bridge (by decide) (by decide) e02 e12 (kR 2 0 (by decide)) (kR 1 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 2 0 (by decide)) (kR 3 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer37 : Transfer 31 31 27 p3210 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 2 0 (by decide)) (kR 3 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer38 : Transfer 63 27 31 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer39 : Transfer 63 27 31 p3201 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer40 : Transfer 31 47 31 p3210 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer41 : Transfer 31 27 31 p3210 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer42 : Transfer 31 31 31 p3210 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer43 : Transfer 63 27 31 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer44 : Transfer 31 47 31 p3210 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer45 : Transfer 31 27 31 p3210 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer46 : Transfer 31 31 31 p3210 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer47 : Transfer 63 27 27 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer48 : Transfer 31 27 27 p3210 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer49 : Transfer 31 15 27 p3210 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.bridge (by decide) (by decide) e02 e12 (kR 3 0 (by decide)) (kR 1 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer50 : Transfer 27 23 27 p3210 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.bridge (by decide) (by decide) e02 e12 (kR 2 0 (by decide)) (kR 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 2 0 (by decide)) (kR 1 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer51 : Transfer 63 27 31 p2103 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer52 : Transfer 31 53 31 p3210 p2103 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer53 : Transfer 31 27 31 p2310 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer54 : Transfer 27 47 31 p3210 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.bridge (by decide) (by decide) e02 e12 (kR 1 0 (by decide)) (kR 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer55 : Transfer 31 27 31 p2310 p3201 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 31)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer56 : Transfer 63 27 15 p3120 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer57 : Transfer 31 27 15 p3120 p1023 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer58 : Transfer 31 27 15 p3210 p2013 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer59 : Transfer 27 27 15 p3102 p1023 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer60 : Transfer 27 47 15 p3120 p1032 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e23 : (v 2).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.bridge (by decide) (by decide) e01 (Tube.symm e12) (kR 1 0 (by decide)) (kR 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer61 : Transfer 15 27 15 p1302 p3102 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hL.bridge (by decide) (by decide) e01 (Tube.symm e12) (kL 2 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer62 : Transfer 31 27 27 p2130 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer63 : Transfer 15 47 27 p2310 p3120 := by
  intro U T prev v L R hv hL hR kL kR
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 3 0 (by decide)) (kL 2 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 1 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer64 : Transfer 63 15 15 p3120 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer65 : Transfer 63 31 15 p2103 p3201 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer66 : Transfer 31 27 15 p2013 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer67 : Transfer 31 31 15 p3210 p2013 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer68 : Transfer 27 27 15 p2013 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer69 : Transfer 15 27 15 p2031 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 1 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer70 : Transfer 15 47 15 p2301 p3021 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 2 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 2 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer71 : Transfer 27 31 27 p3201 p2130 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hR.bridge (by decide) (by decide) e02 (Tube.symm e23) (kR 3 0 (by decide)) (kR 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer72 : Transfer 31 27 27 p2103 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 2 0 (by decide)) (kL 3 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer73 : Transfer 15 27 27 p2130 p3201 := by
  intro U T prev v L R hv hL hR kL kR
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 3 0 (by decide)) (kL 1 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer74 : Transfer 15 27 27 p2130 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e13 : (v 1).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 3 0 (by decide)) (kL 1 0 (by decide))
  refine ⟨mask_of_pairs (m := 27)
      (fun _ => e01)
      (fun _ => e02)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun _ => e12)
      (fun _ => e13)
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e03 : (v 0).meets (v 3) := hL.bridge (by decide) (by decide) e02 (Tube.symm e23) (kL 3 0 (by decide)) (kL 2 0 (by decide))
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer75 : Transfer 63 15 15 p3210 p1302 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer76 : Transfer 63 27 15 p3120 p2013 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer77 : Transfer 31 15 15 p3120 p1032 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.bridge (by decide) (by decide) e01 (Tube.symm e12) (kR 1 0 (by decide)) (kR 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer78 : Transfer 27 31 15 p3120 p1023 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer79 : Transfer 15 27 15 p1032 p3120 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hL.bridge (by decide) (by decide) e01 (Tube.symm e12) (kL 1 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer80 : Transfer 27 27 15 p3210 p2013 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer81 : Transfer 63 27 15 p3120 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer82 : Transfer 63 15 15 p3102 p2301 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 3 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer83 : Transfer 31 15 15 p3210 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  have e01 : (v 0).meets (v 1) := hR.bridge (by decide) (by decide) e02 e12 (kR 1 0 (by decide)) (kR 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer84 : Transfer 27 31 15 p2031 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e01 : (v 0).meets (v 1) := hL.contact (by decide) (by decide) (kL 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer85 : Transfer 31 27 15 p3201 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 2 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer86 : Transfer 15 31 15 p2031 p3210 := by
  intro U T prev v L R hv hL hR kL kR
  have e03 : (v 0).meets (v 3) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e02 : (v 0).meets (v 2) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e02 e12 (kL 1 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer87 : Transfer 47 27 15 p3021 p2310 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 1 2 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 2 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 3 1 (by decide))
  have e13 : (v 1).meets (v 3) := hR.contact (by decide) (by decide) (kR 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hL.bridge (by decide) (by decide) e03 e13 (kL 1 0 (by decide)) (kL 3 0 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))

theorem transfer88 : Transfer 27 27 15 p3210 p2031 := by
  intro U T prev v L R hv hL hR kL kR
  have e02 : (v 0).meets (v 2) := hL.contact (by decide) (by decide) (kL 3 1 (by decide))
  have e12 : (v 1).meets (v 2) := hL.contact (by decide) (by decide) (kL 2 1 (by decide))
  have e01 : (v 0).meets (v 1) := hR.contact (by decide) (by decide) (kR 1 3 (by decide))
  have e03 : (v 0).meets (v 3) := hR.contact (by decide) (by decide) (kR 1 2 (by decide))
  refine ⟨mask_of_pairs (m := 15)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun bad => False.elim (absurd bad (by decide)))
      (fun bad => False.elim (absurd bad (by decide))), ?_⟩
  intro hp
  have e13 : (v 1).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  have e23 : (v 2).meets (v 3) := hv.fromAbove hp (by decide) (by decide)
  exact joint_of_full (mask_of_pairs (m := 63)
      (fun _ => e01)
      (fun _ => e02)
      (fun _ => e03)
      (fun _ => e12)
      (fun _ => e13)
      (fun _ => e23))
end SempleSix.Branch
