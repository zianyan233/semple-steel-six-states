import Branch
import Lift

/-!
A compositional finite-state certificate for rooted branches. At a branch
root, up to a permutation of four colours, a signature records the four
edge counts and which of six pairs of state regions are already forced to
meet without information from outside the branch. The other obligation is
that a joint point at the predecessor implies joint points for **all**
nodes in the branch.
-/

namespace SempleSix.Branch
abbrev C4 := Fin 4
abbrev Paint := Path → C4
abbrev Chart := C4 ≃ C4

def shift {α : Type} (f : Path → α) (b : Bool) : Path → α := fun p => f (b::p)

def paint (x : C4) (l r : Paint) : Paint
  | [] => x
  | false::p => l p
  | true::p => r p

def Proper : Branch → Paint → Prop
  | .leaf, _ => True
  | .fork l r, f =>
      f [] ≠ f [false] ∧ f [] ≠ f [true] ∧ f [false] ≠ f [true] ∧
        l.Proper (shift f false) ∧ r.Proper (shift f true)

def population : Branch → Paint → C4 → Nat
  | .leaf, _, _ => 0
  | .fork l r, f, c => (if f [] = c then 1 else 0) +
      l.population (shift f false) c + r.population (shift f true) c

variable {U : Type} {T : Tree U}
abbrev Row (T : Tree U) := C4 → Tube T
def Joint (f : Row T) : Prop := ∃ u, ∀ c, (f c).has u

def Step (a : C4) (v w : Row T) : Prop :=
  (¬ (v a).meets (w a)) ∧ ∀ c, c ≠ a → v c = w c

def Valid : Branch → Paint → Row T → (Path → Row T) → Prop
  | .leaf, _, v, _ => Joint v
  | .fork l r, f, v, H =>
      Step (f []) v (H []) ∧
      l.Valid (shift f false) (H []) (shift H false) ∧
      r.Valid (shift f true) (H []) (shift H true)

def Complete (b : Branch) (H : Path → Row T) : Prop :=
  ∀ p ∈ b.nodes, Joint (H p)

def pairCode (a b : C4) : Nat :=
  match a.val, b.val with
  | 0,1 | 1,0 => 0
  | 0,2 | 2,0 => 1
  | 0,3 | 3,0 => 2
  | 1,2 | 2,1 => 3
  | 1,3 | 3,1 => 4
  | 2,3 | 3,2 => 5
  | _,_ => 6

def Known (mask : Nat) (v : Row T) : Prop :=
  ∀ i j : C4, mask.testBit (pairCode i j) = true → (v i).meets (v j)

theorem Joint.known {v : Row T} (h : Joint v) (m : Nat) : Known m v := by
  obtain ⟨x,hx⟩ := h
  exact fun i j _ => ⟨x,hx i,hx j⟩

theorem Joint.reindex {v : Row T} (h : Joint v) (p : Chart) : Joint (v ∘ p) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun i => hx (p i)⟩

theorem Joint.of_reindex {v : Row T} {p : Chart} (h : Joint (v ∘ p)) : Joint v := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x, fun i => ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx (p.symm i)

theorem Step.reindex {v w : Row T} {a : C4} {p : Chart}
    (h : Step (p a) v w) : Step a (v ∘ p) (w ∘ p) := by
  exact ⟨h.1, fun i hi => h.2 (p i) (p.injective.ne hi)⟩

theorem Step.contact {v w : Row T} {a i j : C4} (h : Step a v w)
    (hi : i ≠ a) (hj : j ≠ a) (hm : (w i).meets (w j)) : (v i).meets (v j) := by
  rw [h.2 i hi, h.2 j hj]
  exact hm

theorem Step.bridge {v w : Row T} {a i j : C4} (h : Step a v w)
    (hi : i ≠ a) (hj : j ≠ a)
    (pia : (v i).meets (v a)) (pja : (v j).meets (v a))
    (wia : (w i).meets (w a)) (wja : (w j).meets (w a)) : (v i).meets (v j) := by
  apply Tube.bridge _ _ _ _ h.1 pia _ pja _
  · rw [h.2 i hi]; exact wia
  · rw [h.2 j hj]; exact wja

/-- An orientation-independent signature: the first coordinate is the
incoming colour, the other three may be renamed arbitrarily. -/
structure Sig where
  w : C4 → Nat
  mask : Nat

def Has (b : Branch) (s : Sig) : Prop :=
  ∀ σ : Chart, ∃ f : Paint, b.Proper f ∧ f [] = σ 0 ∧
    (∀ c, b.population f (σ c) = s.w c) ∧
    ∀ {U : Type} {T : Tree U} (prev : Row T) (H : Path → Row T),
      b.Valid f prev H →
      (b ≠ .leaf → Known s.mask (H [] ∘ σ)) ∧ (Joint prev → b.Complete H)

def Transfer (l r out : Nat) (p q : Chart) : Prop :=
  ∀ {U : Type} {T : Tree U} (prev v L R : Row T),
    Step 0 prev v → Step (p 0) v L → Step (q 0) v R →
    Known l (L ∘ p) → Known r (R ∘ q) →
    Known out v ∧ (Joint prev → Joint v)

theorem leaf_has (s : Sig) (h : ∀ i, s.w i = 0) : leaf.Has s := by
  intro σ
  refine ⟨fun _ => σ 0, trivial, rfl, fun c => (h c).symm, ?_⟩
  intro U T prev H _
  exact ⟨fun bad => False.elim (bad rfl), fun _ p hp => by simp [nodes] at hp⟩

theorem valid_step {b : Branch} {f : Paint} {v : Row T} {H : Path → Row T}
    (h : b.Valid f v H) (hB : b ≠ .leaf) : Step (f []) v (H []) := by
  cases b with
  | leaf => contradiction
  | fork => exact h.1

theorem complete_fork {l r : Branch} {H : Path → Row T}
    (h : Joint (H [])) (L : l.Complete (shift H false)) (R : r.Complete (shift H true)) :
    (fork l r).Complete H := by
  intro p hp
  simp only [nodes,List.mem_cons,List.mem_append,List.mem_map] at hp
  rcases hp with rfl|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
  · exact h
  · exact L q hq
  · exact R q hq

theorem join_has {l r : Branch} {a b out : Sig} (p q : Chart)
    (left : l.Has a) (right : r.Has b)
    (colours : 0 ≠ p 0 ∧ 0 ≠ q 0 ∧ p 0 ≠ q 0)
    (count : ∀ c : C4, (if (0 : C4) = c then 1 else 0) +
       a.w (p.symm c) + b.w (q.symm c) = out.w c)
    (localProof : l = leaf ∨ r = leaf ∨ Transfer a.mask b.mask out.mask p q) :
    (fork l r).Has out := by
  intro σ
  obtain ⟨fl, pl, il, cl, hl⟩ := left (p.trans σ)
  obtain ⟨fr, pr, ir, cr, hr⟩ := right (q.trans σ)
  let f := paint (σ 0) fl fr
  change fl [] = σ (p 0) at il
  change fr [] = σ (q 0) at ir
  refine ⟨f, ?_, rfl, ?_, ?_⟩
  · change σ 0 ≠ fl [] ∧ σ 0 ≠ fr [] ∧ fl [] ≠ fr [] ∧ l.Proper fl ∧ r.Proper fr
    rw [il,ir]
    exact ⟨σ.injective.ne colours.1, σ.injective.ne colours.2.1,
        σ.injective.ne colours.2.2, pl, pr⟩
  · intro c
    have lc := cl (p.symm c)
    have rc := cr (q.symm c)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at lc rc
    change (if σ 0 = σ c then 1 else 0) + l.population fl (σ c) +
      r.population fr (σ c) = out.w c
    simp only [lc,rc,σ.injective.eq_iff]
    exact count c
  · intro U T prev H input
    have hv : Step (σ 0) prev (H []) := input.1
    have vl : l.Valid fl (H []) (shift H false) := input.2.1
    have vr : r.Valid fr (H []) (shift H true) := input.2.2
    obtain ⟨ml, dl⟩ := hl _ _ vl
    obtain ⟨mr, dr⟩ := hr _ _ vr
    have mid : Known out.mask (H [] ∘ σ) ∧ (Joint prev → Joint (H [])) := by
      by_cases le : l = leaf
      · subst l
        have h : Joint (H []) := vl
        exact ⟨(h.reindex σ).known _, fun _ => h⟩
      by_cases re : r = leaf
      · subst r
        have h : Joint (H []) := vr
        exact ⟨(h.reindex σ).known _, fun _ => h⟩
      have sl := valid_step vl le
      have sr := valid_step vr re
      rw [il] at sl
      rw [ir] at sr

      obtain ⟨action, full⟩ := ((localProof.resolve_left le).resolve_left re) (prev ∘ σ) (H [] ∘ σ) (H [false] ∘ σ) (H [true] ∘ σ)
        (Step.reindex hv) (Step.reindex sl) (Step.reindex sr) (ml le) (mr re)
      exact ⟨action, fun h => Joint.of_reindex (full (h.reindex σ))⟩
    exact ⟨fun _ => mid.1, fun h =>
      complete_fork (mid.2 h) (dl (mid.2 h)) (dr (mid.2 h))⟩

#print axioms join_has
end SempleSix.Branch
