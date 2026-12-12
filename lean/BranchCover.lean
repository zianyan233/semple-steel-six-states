import BranchModel
import ColorGraph

namespace SempleSix
open SimpleGraph

variable {V X : Type}

namespace Tree

/-- Orientation away from the root. -/
def Down (T : Tree V) (u v : V) : Prop :=
  T.addr u <+: T.addr v ∧ (T.addr v).length = (T.addr u).length + 1

def Cone (T : Tree V) (u v : V) : Prop := T.addr u <+: T.addr v

variable {T : Tree V} {a b c d : V}
theorem Down.adj (h : T.Down a b) : T.Adj a b := Or.inl h

theorem Down.ne (h : T.Down a b) : a ≠ b := by
  intro eq
  have hl := h.2
  rw [eq] at hl
  omega

theorem Down.unique_parent (h : T.Down a b) (h' : T.Down c b) : a = c := by
  have ht : (T.addr a).length = (T.addr c).length := Nat.succ.inj (h.2.symm.trans h'.2)
  exact T.inj ((List.prefix_of_prefix_length_le h.1 h'.1 ht.le).eq_of_length ht)

theorem Down.unique_child (h : T.Down a b) (h' : T.Down a c)
    (x : T.Cone b d) (y : T.Cone c d) : b = c := by
  have ht := h.2.trans h'.2.symm
  exact T.inj ((List.prefix_of_prefix_length_le x y ht.le).eq_of_length ht)

theorem Down.proper (h : T.Down a b) : ¬ T.Cone b a := by
  intro bad
  have h₁ := h.2
  have h₂ := List.IsPrefix.length_le bad
  omega

theorem cone_split (T : Tree V) (a z : V) :
    T.Cone a z ↔ z = a ∨ ∃ b, T.Down a b ∧ T.Cone b z := by
  constructor
  · intro hz
    by_cases eq : z = a
    · exact Or.inl eq
    have lt : (T.addr a).length < (T.addr z).length := by
      by_contra! h
      exact eq (T.inj ((List.IsPrefix.eq_of_length_le hz h).symm))
    obtain ⟨b,hb⟩ := T.closed z _ (List.take_prefix ((T.addr a).length+1) _)
    have len : (T.addr b).length = (T.addr a).length+1 := by
      rw [hb, List.length_take, min_eq_left lt]
    have pre : T.addr b <+: T.addr z := by rw [hb]; exact List.take_prefix _ _
    exact Or.inr ⟨b,⟨List.prefix_of_prefix_length_le hz pre (by omega),len⟩,pre⟩
  · rintro (rfl|⟨b,hb,hz⟩)
    · exact List.prefix_refl _
    · exact hb.1.trans hz

/-- Empty child positions are occupied by labels, not omitted edges. -/
structure Planted (T : Tree V) (pin : X → V) (base : V) (region : V → Prop)
    (b : Branch) (F : Branch.Path → V) : Prop where
  step : ∀ p ∈ b.nodes, T.Down (if p = [] then base else F p.dropLast) (F p)
  labels : ∀ p ∈ b.tips, ∃ x, pin x = (if p = [] then base else F p.dropLast)
  inside : ∀ p ∈ b.nodes, region (F p)
  covers : ∀ z, region z → ∃ p ∈ b.nodes, F p = z
  inj : ∀ p ∈ b.nodes, ∀ q ∈ b.nodes, F p = F q → p = q

def HasPlan (T : Tree V) (pin : X → V) (base : V) (region : V → Prop) : Prop :=
  ∃ b F, T.Planted pin base region b F

theorem empty_plan (T : Tree V) (pin : X → V) (base : V)
    (h : ∃ x, pin x = base) : T.HasPlan pin base (fun _ => False) := by
  refine ⟨.leaf,fun _ => base,?_,?_,?_,?_,?_⟩
  · simp [Branch.nodes]
  · intro p _; simpa using h
  · simp [Branch.nodes]
  · simp
  · simp [Branch.nodes]

def combine (v : V) (L R : Branch.Path → V) : Branch.Path → V
  | [] => v
  | false :: p => L p
  | true :: p => R p

theorem push_left (v : V) (L R : Branch.Path → V) (p : Branch.Path) :
    combine v L R (false::p).dropLast = (if p = [] then v else L p.dropLast) := by
  cases p <;> rfl

theorem push_right (v : V) (L R : Branch.Path → V) (p : Branch.Path) :
    combine v L R (true::p).dropLast = (if p = [] then v else R p.dropLast) := by
  cases p <;> rfl

theorem joint_plan {pin : X → V} {base v : V} {A B : V → Prop}
    (hv : T.Down base v)
    (left : T.HasPlan pin v A) (right : T.HasPlan pin v B)
    (ha : ¬ A v) (hb : ¬ B v) (sep : ∀ z, A z → B z → False)
    (union : ∀ z, T.Cone v z ↔ z = v ∨ A z ∨ B z) :
    T.HasPlan pin base (T.Cone v) := by
  obtain ⟨l,L,hL⟩ := left
  obtain ⟨r,R,hR⟩ := right
  refine ⟨.fork l r, combine v L R,?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [Branch.nodes,List.mem_cons,List.mem_append,List.mem_map] at hp
    rcases hp with rfl|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact hv
    · simp only [List.cons_ne_nil, if_false, push_left]
      exact hL.step p hp
    · simp only [List.cons_ne_nil, if_false, push_right]
      exact hR.step p hp
  · intro p hp
    simp only [Branch.tips,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · simp only [List.cons_ne_nil,if_false,push_left]; exact hL.labels p hp
    · simp only [List.cons_ne_nil,if_false,push_right]; exact hR.labels p hp
  · intro p hp
    rw [union]
    simp only [Branch.nodes,List.mem_cons,List.mem_append,List.mem_map] at hp
    rcases hp with rfl|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hL.inside p hp))
    · exact Or.inr (Or.inr (hR.inside p hp))
  · intro z hz
    rcases (union z).mp hz with rfl|hl|hr
    · exact ⟨[],by simp [Branch.nodes], rfl⟩
    · obtain ⟨p,hp,he⟩ := hL.covers z hl
      exact ⟨false::p, by simp [Branch.nodes,hp], he⟩
    · obtain ⟨p,hp,he⟩ := hR.covers z hr
      exact ⟨true::p, by simp [Branch.nodes,hp], he⟩
  · intro p hp q hq he
    simp only [Branch.nodes,List.mem_cons,List.mem_append,List.mem_map] at hp hq
    rcases hp with rfl|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩ <;>
      rcases hq with rfl|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩ <;> simp only [combine] at he
    · rfl
    · exact False.elim (ha (he.symm ▸ hL.inside q hq))
    · exact False.elim (hb (he.symm ▸ hR.inside q hq))
    · exact False.elim (ha (he ▸ hL.inside p hp))
    · exact congrArg (List.cons false) (hL.inj p hp q hq he)
    · exact False.elim (sep _ (hL.inside _ hp) (he.symm ▸ hR.inside q hq))
    · exact False.elim (hb (he ▸ hR.inside p hp))
    · exact False.elim (sep _ (hL.inside _ hq) (he ▸ hR.inside p hp))
    · exact congrArg (List.cons true) (hR.inj p hp q hq he)

theorem pin_pos [Fintype X] (pin : X → V) (v : V) (hp : 0 < pinnedCount pin v) :
    ∃ x, pin x = v := by
  classical
  unfold pinnedCount at hp
  obtain ⟨x,_,h⟩ := Finset.filter_nonempty_iff.mp (Finset.card_pos.mp hp)
  exact ⟨x,h⟩

variable [Fintype V] [Fintype X] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {pin : X → V}

theorem child_iff (adj : ∀ a b, G.Adj a b ↔ T.Adj a b)
    {p v : V} (hv : T.Down p v) (x : V) :
    x ∈ (G.neighborFinset v).erase p ↔ T.Down v x := by
  rw [Finset.mem_erase, G.mem_neighborFinset, adj]
  constructor
  · rintro ⟨hne, h|h⟩
    · exact h
    · exact False.elim (hne (Down.unique_parent h hv))
  · intro h
    refine ⟨?_,h.adj⟩
    intro eq
    have e₁ := h.2
    have e₂ := hv.2
    rw [eq] at e₁
    omega

theorem choose_children (adj : ∀ a b, G.Adj a b ↔ T.Adj a b)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    {p v : V} (hv : T.Down p v)
    (ih : ∀ u, T.Down v u → T.HasPlan pin v (T.Cone u)) :
    T.HasPlan pin p (T.Cone v) := by
  let kids := (G.neighborFinset v).erase p
  have hp : p ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr
    (((adj _ _).mpr hv.adj).symm)
  have hnum : kids.card + pinnedCount pin v = 2 := by
    have hs := Finset.card_erase_add_one hp
    rw [G.card_neighborFinset_eq_degree] at hs
    change kids.card + 1 = _ at hs
    have hh := valence v
    omega
  have empty : kids.card < 2 → T.HasPlan pin v (fun _ => False) := by
    intro hk
    apply empty_plan
    have hp : 0 < pinnedCount pin v := by omega
    exact pin_pos pin v hp
  have mem : ∀ x, x ∈ kids ↔ T.Down v x := child_iff adj hv
  have choices : kids.card = 0 ∨ kids.card = 1 ∨ kids.card = 2 := by omega
  rcases choices with k0|k1|k2
  · apply joint_plan hv (empty (by omega)) (empty (by omega)) id id (fun _ h => h.elim)
    intro z
    rw [cone_split]
    have none : ∀ x, ¬ T.Down v x := by
      intro x; rw [← mem,Finset.card_eq_zero.mp k0]; simp
    simp [none]
  · obtain ⟨a,ka⟩ := Finset.card_eq_one.mp k1
    have uni : ∀ x, T.Down v x ↔ x = a := by
      intro x; rw [← mem,ka]; simp
    have ha := (uni a).mpr rfl
    apply joint_plan hv (ih a ha) (empty (by omega)) ha.proper id (fun _ _ h => h.elim)
    intro z
    rw [cone_split]
    simp [uni]
  · obtain ⟨a,b,diff,kab⟩ := Finset.card_eq_two.mp k2
    have two : ∀ x, T.Down v x ↔ x = a ∨ x = b := by
      intro x; rw [← mem,kab]; simp
    have ha := (two a).mpr (.inl rfl)
    have hb := (two b).mpr (.inr rfl)
    apply joint_plan hv (ih a ha) (ih b hb) ha.proper hb.proper
      (fun _ x y => diff (ha.unique_child hb x y))
    intro z
    rw [cone_split]
    simp only [two, or_and_right, exists_or, exists_eq_left]

theorem plan_of_nonroot (adj : ∀ a b, G.Adj a b ↔ T.Adj a b)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    {p v : V} (hv : T.Down p v) :
    T.HasPlan pin p (T.Cone v) := by
  obtain ⟨top,_,htop⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun z => (T.addr z).length) ⟨v,Finset.mem_univ v⟩
  suffices aux : ∀ n : Nat, ∀ p v, T.Down p v →
      (T.addr top).length ≤ (T.addr v).length + n → T.HasPlan pin p (T.Cone v) by
    exact aux _ p v hv (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro p v hv h
    apply choose_children adj valence hv
    intro z hz
    have hb := htop z (Finset.mem_univ _)
    have hh := hz.2
    omega
  | succ n ih =>
    intro p v hv h
    apply choose_children adj valence hv
    intro z hz
    exact ih v z hz (by have := hz.2; omega)

/-- Whole-tree representation at a cherry. Only incidence of at least one
label per missing branch is needed; label multiplicity remains unchanged. -/
structure Cover (G : SimpleGraph V) (pin : X → V) (b : Branch) (F : b.Vertex ≃ V) : Prop where
  edge : ∀ e, G.Adj (F (b.origin e)) (F (some e))
  labels : ∀ t, ∃ x, pin x = F (b.pin t)

theorem cover_of_plan {p v : V} {b : Branch} {F : Branch.Path → V}
    (adj : ∀ a b, G.Adj a b ↔ T.Adj a b)
    (root : ∃ x, pin x = p) (region : ∀ z, T.Cone v z ↔ z ≠ p)
    (h : T.Planted pin p (T.Cone v) b F) :
    ∃ E : b.Vertex ≃ V, Cover G pin b E := by
  let g : b.Vertex → V := fun u => match u with
    | none => p
    | some e => F e.val
  have ne : ∀ e : b.Edge, F e.val ≠ p :=
    fun e => (region _).mp (h.inside _ e.property)
  have bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some e => exact False.elim (ne e hxy.symm)
      | some e =>
        cases y with
        | none => exact False.elim (ne e hxy)
        | some f => exact congrArg some (Subtype.ext
              (h.inj e.val e.property f.val f.property hxy))
    · intro z
      by_cases eq : z = p
      · exact ⟨none,eq.symm⟩
      obtain ⟨q,hq,hz⟩ := h.covers z ((region z).mpr eq)
      exact ⟨some ⟨q,hq⟩,hz⟩
  have up (q : Branch.Path) (hq : q ∈ b.nodes ∨ q ∈ b.tips) :
      g (b.parentPath q) = if q = [] then p else F q.dropLast := by
    by_cases h0 : q = []
    · simp [Branch.parentPath,h0,g]
    have inn : q.dropLast ∈ b.nodes := by
      rcases hq with hn|ht
      · exact Branch.parent_in_nodes hn h0
      clear h ne bij
      induction b generalizing q with
      | leaf => simp [Branch.tips] at ht; contradiction
      | fork l r il ir =>
        simp only [Branch.tips,List.mem_append,List.mem_map] at ht
        rcases ht with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
        · by_cases ht : q = []
          · simp [Branch.nodes,ht]
          · rw [List.dropLast_cons_of_ne_nil ht]; simp [Branch.nodes,il _ ht hq]
        · by_cases ht : q = []
          · simp [Branch.nodes,ht]
          · rw [List.dropLast_cons_of_ne_nil ht]; simp [Branch.nodes,ir _ ht hq]
    unfold Branch.parentPath
    rw [if_neg h0, if_neg h0, Branch.lookup_nodes _ inn]
  refine ⟨Equiv.ofBijective g bij, ?_, ?_⟩
  · intro e
    change G.Adj (g (b.parentPath e.val)) (F e.val)
    rw [up e.val (.inl e.property)]
    exact (adj _ _).mpr (h.step _ e.property).adj
  · intro t
    cases t with
    | inl _ => exact root
    | inr t =>
      change ∃ x, pin x = g (b.parentPath t.val)
      rw [up _ (.inr t.property)]
      exact h.labels _ t.property

theorem rooted_cover (hT : G.IsTree) (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    [Nontrivial V] : ∃ b : Branch, ∃ E : b.Vertex ≃ V, Cover G pin b E := by
  obtain ⟨p,hp⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨v,hadj,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hp
  let code := fun z : V => (Fintype.equivFin V z).val
  have hi : Function.Injective code := fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)
  let T := addressTree G hT p code hi
  have adj : ∀ a b, G.Adj a b ↔ T.Adj a b := fun _ _ => graph_adj_iff G hT p code hi
  have empty : T.addr p = [] := by
    change (rootWalk G hT p p).support.tail.map code = []
    rw [← rootWalk_unique G hT p p (.nil) Walk.IsPath.nil]
    rfl
  have hv : T.Down p v := by
    rcases (adj _ _).mp hadj with h|h
    · exact h
    · have bad := h.2; rw [empty] at bad; simp at bad
  have zreg : ∀ z, T.Cone v z ↔ z ≠ p := by
    intro z
    constructor
    · rintro h rfl; exact hv.proper h
    · intro hz
      have rootAll : T.Cone p z := by simp [Cone,empty]
      obtain ⟨a,ha,hit⟩ := ((T.cone_split p z).mp rootAll).resolve_left hz
      have ae := huniq a ((adj _ _).mpr ha.adj)
      exact ae ▸ hit
  have pin_at : ∃ x, pin x = p := by
    have hp' : 0 < pinnedCount pin p := by have hh := valence p; omega
    exact pin_pos pin p hp'
  obtain ⟨b,F,h⟩ := plan_of_nonroot adj valence hv
  exact ⟨b,cover_of_plan adj pin_at zreg h⟩

#print axioms rooted_cover
end Tree
end SempleSix
