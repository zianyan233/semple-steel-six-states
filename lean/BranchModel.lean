import DPBases

namespace SempleSix.Branch
variable {U : Type} {T : Tree U}

def above (base : Row T) (H : Path → Row T) (p : Path) :=
  if p = [] then base else H p.dropLast

theorem above_cons (base : Row T) (H : Path → Row T) (d : Bool) (p : Path) :
    above base H (d::p) = above (H []) (shift H d) p := by
  cases p with
  | nil => rfl
  | cons e xs => rfl

theorem valid_of_rows (b : Branch) (f : Paint) (base : Row T) (H : Path → Row T)
    (edges : ∀ p ∈ b.nodes, Step (f p) (above base H p) (H p))
    (labels : ∀ p ∈ b.tips, Joint (above base H p)) : b.Valid f base H := by
  induction b generalizing f base H with
  | leaf => exact labels [] (by simp [tips])
  | fork l r il ir =>
    refine ⟨edges [] (by simp [nodes]), il _ _ _ ?_ ?_, ir _ _ _ ?_ ?_⟩
    · intro p hp
      rw [← above_cons base H false p]
      exact edges _ (by simp [nodes,hp])
    · intro p hp
      rw [← above_cons base H false p]
      exact labels _ (by simp [tips,hp])
    · intro p hp
      rw [← above_cons base H true p]
      exact edges _ (by simp [nodes,hp])
    · intro p hp
      rw [← above_cons base H true p]
      exact labels _ (by simp [tips,hp])

@[simp] theorem lookup_nodes (b : Branch) {p : Path} (hp : p ∈ b.nodes) :
    b.lookup p = some ⟨p,hp⟩ := dif_pos hp

theorem above_lookup (b : Branch) (H : b.Vertex → Row T) (p : Path) :
    above (H none) (H ∘ b.lookup) p = H (b.parentPath p) := by
  by_cases h : p = []
  · simp [above,parentPath,h]
  · simp [above,parentPath,h]

/-- An arbitrary realisation on the skeleton with the prescribed edge changes. -/
def AllBags (b : Branch) (colour : b.Edge → C4) : Prop :=
  ∀ {U : Type} {T : Tree U} (H : b.Vertex → Row T),
    (∀ e, Step (colour e) (H (b.origin e)) (H (some e))) →
    (∀ x, Joint (H (b.pin x))) → ∀ v, Joint (H v)

theorem bags_of_valid (b : Branch) (f : Paint)
    (h : ∀ {U : Type} {T : Tree U} (prev : Row T) (H : Path → Row T),
      b.Valid f prev H → Joint prev → b.Complete H) :
    b.AllBags (fun e => f e.val) := by
  intro U T H step labels
  have base : Joint (H none) := labels (.inl false)
  have valid : b.Valid f (H none) (H ∘ b.lookup) := by
    apply valid_of_rows
    · intro p hp
      rw [above_lookup, Function.comp_apply,lookup_nodes _ hp]
      exact step ⟨p,hp⟩
    · intro p hp
      rw [above_lookup]
      exact labels (.inr ⟨p,hp⟩)
  have done := h _ _ valid base
  intro v
  cases v with
  | none => exact base
  | some e =>
    have point := done e.val e.property
    simpa only [Function.comp_apply,lookup_nodes _ e.property] using point

/-- Distinct equal-coloured edges have disjoint endpoint sets. -/
def IsProper (b : Branch) (colour : b.Edge → C4) : Prop :=
  ∀ e f, e ≠ f → colour e = colour f →
    b.origin e ≠ b.origin f ∧ b.origin e ≠ some f ∧ some e ≠ b.origin f

theorem Proper.at_node {b : Branch} {f : Paint} (h : b.Proper f)
    (p : Path) (hp : p ∈ b.nodes) :
    (∀ d : Bool, f p ≠ f (p ++ [d])) ∧ f (p ++ [false]) ≠ f (p ++ [true]) := by
  induction b generalizing p f with
  | leaf => simp [nodes] at hp
  | fork l r il ir =>
    simp only [nodes,List.mem_cons,List.mem_append,List.mem_map] at hp
    rcases hp with rfl|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · refine ⟨?_,h.2.2.1⟩; intro d; cases d
      · exact h.1
      · exact h.2.1
    · exact il h.2.2.2.1 q hq
    · exact ir h.2.2.2.2 q hq

theorem parent_in_nodes {b : Branch} {p : Path} (hp : p ∈ b.nodes) (hn : p ≠ []) :
    p.dropLast ∈ b.nodes := by
  induction b generalizing p with
  | leaf => simp [nodes] at hp
  | fork l r il ir =>
    simp only [nodes,List.mem_cons,List.mem_append,List.mem_map] at hp
    rcases hp with rfl|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · contradiction
    · by_cases h0 : q = []
      · simp [nodes,h0]
      · rw [List.dropLast_cons_of_ne_nil h0]; simp [nodes, il hq h0]
    · by_cases h0 : q = []
      · simp [nodes,h0]
      · rw [List.dropLast_cons_of_ne_nil h0]; simp [nodes, ir hq h0]

theorem origin_some {b : Branch} {e f : b.Edge} (h : b.origin e = some f) :
    ∃ d : Bool, e.val = f.val ++ [d] := by
  have he : e.val ≠ [] := by
    intro emp
    simp [origin,parentPath,emp] at h
  have key : (⟨e.val.dropLast, parent_in_nodes e.property he⟩ : b.Edge) = f := by
    apply Option.some.inj
    rw [← h]; unfold origin parentPath
    rw [if_neg he,lookup_nodes _ (parent_in_nodes e.property he)]
  subst f
  exact ⟨e.val.getLast he,(List.dropLast_append_getLast he).symm⟩

theorem origin_none {b : Branch} {e : b.Edge} (h : b.origin e = none) : e.val = [] := by
  by_contra hn
  unfold origin parentPath at h
  rw [if_neg hn,lookup_nodes _ (parent_in_nodes e.property hn)] at h
  contradiction

theorem Proper.proper {b : Branch} {f : Paint} (h : b.Proper f) :
    b.IsProper (fun e => f e.val) := by
  intro e g diff same
  change f e.val = f g.val at same
  constructor
  · intro eq
    cases he : b.origin e with
    | none =>
      have h₁ := origin_none he
      have h₂ := origin_none (eq.symm.trans he)
      exact diff (Subtype.ext (h₁.trans h₂.symm))
    | some z =>
      obtain ⟨d,h₁⟩ := origin_some he
      obtain ⟨t,h₂⟩ := origin_some (eq.symm.trans he)
      by_cases dte : d = t
      · subst t; exact diff (Subtype.ext (h₁.trans h₂.symm))
      rw [h₁,h₂] at same
      have cross := (h.at_node z.val z.property).2
      cases d <;> cases t
      · contradiction
      · exact cross same
      · exact cross same.symm
      · contradiction
  constructor
  · intro eq
    obtain ⟨d,hd⟩ := origin_some eq
    rw [hd] at same
    exact (h.at_node g.val g.property).1 d same.symm
  · intro eq
    obtain ⟨d,hd⟩ := origin_some eq.symm
    rw [hd] at same
    exact (h.at_node e.val e.property).1 d same

theorem disjoint_sides {l r : List Path} (hl : l.Nodup) (hr : r.Nodup) :
    (l.map (false :: ·) ++ r.map (true :: ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hl.map (fun _ _ h => (List.cons.inj h).2), hr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
  intro a ha b hb
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
  simp

theorem nodes_nodup (b : Branch) : b.nodes.Nodup := by
  induction b with
  | leaf => simp [nodes]
  | fork l r il ir =>
    exact List.nodup_cons.mpr ⟨by simp, disjoint_sides il ir⟩

theorem tips_nodup (b : Branch) : b.tips.Nodup := by
  induction b with
  | leaf => simp [tips]
  | fork l r il ir => exact disjoint_sides il ir

theorem population_filter (b : Branch) (f : Paint) (c : C4) :
    b.population f c = b.nodes.countP (fun p => decide (f p = c)) := by
  induction b generalizing f with
  | leaf => simp [nodes,population]
  | fork l r il ir =>
    simp only [nodes,population,il,ir,List.countP_cons,List.countP_append,List.countP_map,
      Function.comp_def, shift,decide_eq_true_eq]
    rw [Nat.add_assoc, Nat.add_comm]

theorem population_card (b : Branch) (f : Paint) (c : C4) :
    b.population f c = (Finset.univ.filter (fun e : b.Edge => f e.val = c)).card := by
  rw [population_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (b.nodes_nodup.filter _)]
  symm
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨e.property,
      decide_eq_true (Finset.mem_filter.mp he).2⟩)
  · intro e _ g _ eq
    exact Subtype.ext eq
  · intro p hp
    obtain ⟨hn,hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact ⟨⟨p,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true hc⟩,rfl⟩

theorem base_edges (b : Branch) (lo : 16 ≤ b.weight) (hi : b.weight ≤ 20) :
    ∃ colour : b.Edge → C4, b.IsProper colour ∧
      (∀ c, 1 ≤ (Finset.univ.filter (fun e => colour e = c)).card ∧
             (Finset.univ.filter (fun e => colour e = c)).card ≤ 5) ∧
      b.AllBags colour := by
  obtain ⟨f,hproper,hcounts,hbags⟩ := base_certificate b lo hi
  refine ⟨fun e => f e.val,hproper.proper,?_,bags_of_valid b f hbags⟩
  intro c
  rw [← population_card]; exact hcounts c

#print axioms base_edges
end SempleSix.Branch
