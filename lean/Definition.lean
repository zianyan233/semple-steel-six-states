import SixStates
import Upper

/-!
Exact geometric formulation. An unrooted phylogenetic tree is stored by its
internal skeleton G and the attachment map pin : X → V; one pendant edge is
added for each member of X. Its valence at v is degree(v)+pinnedCount(pin,v).
A six-state character is a map X → Fin 6, not required to be onto.

The internal part of the minimal subtree of a state equals the union of paths
between attachment vertices of distinct taxa of that state. For singleton
states that set is empty. The pendant vertices are disjoint automatically.
Thus the disjointness condition below is the usual convexity condition,
including characters with singletons and trees with multifurcations.
-/
namespace SempleSix
open SimpleGraph
variable {V U X C : Type} {G : SimpleGraph V} {H : SimpleGraph U}

abbrev Character (X : Type) := X → Fin 6

def StateSpan (G : SimpleGraph V) (pin : X → V) (χ : Character X) (i : Fin 6) : Set V :=
  {v | ∃ x y, x ≠ y ∧ χ x = i ∧ χ y = i ∧
    ∃ p : G.Walk (pin x) (pin y), p.IsPath ∧ v ∈ p.support}

def ConvexOn (G : SimpleGraph V) (pin : X → V) (χ : Character X) : Prop :=
  ∀ i j, i ≠ j → Disjoint (StateSpan G pin χ i) (StateSpan G pin χ j)

/-- A defining family is convex on the target. Every other tree, including
nonbinary competitors with the very same taxon set, on which the family is
convex is label-preservingly isomorphic to the target. -/
def Defines [Fintype X] (G : SimpleGraph V) (pin : X → V) (family : C → Character X) : Prop :=
  (∀ c, ConvexOn G pin (family c)) ∧
  ∀ {U : Type} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj] (attach : X → U),
    H.IsTree → (∀ u, 3 ≤ H.degree u + pinnedCount attach u) →
    (∀ c, ConvexOn H attach (family c)) → ∃ f : G ≃g H, ∀ x, f (pin x) = attach x

theorem span_connected (hG : G.IsTree) (pin : X → V) (χ : Character X) (i : Fin 6)
    (a : V) (ha : a ∈ StateSpan G pin χ i) (b : V) (hb : b ∈ StateSpan G pin χ i) :
    ∃ w : G.Walk a b, ∀ v ∈ w.support, v ∈ StateSpan G pin χ i := by
  classical
  obtain ⟨x,y,ne,hx,hy,p,hp,hpa⟩ := ha
  obtain ⟨z,t,ne',hz,ht,q,hq,hqb⟩ := hb
  have left : ∀ v ∈ (p.takeUntil a hpa).reverse.support, v ∈ StateSpan G pin χ i := by
    intro v hv
    rw [Walk.support_reverse,List.mem_reverse] at hv
    exact ⟨x,y,ne,hx,hy,p,hp,p.support_takeUntil_subset hpa hv⟩
  have right : ∀ v ∈ (q.takeUntil b hqb).support, v ∈ StateSpan G pin χ i := by
    intro v hv
    exact ⟨z,t,ne',hz,ht,q,hq,q.support_takeUntil_subset hqb hv⟩
  by_cases h : x = z
  · subst z
    refine ⟨(p.takeUntil a hpa).reverse.append (q.takeUntil b hqb),?_⟩
    intro v hv
    rw [Walk.mem_support_append_iff] at hv
    exact hv.elim (left v) (right v)
  · obtain ⟨m,hm⟩ := hG.isConnected.exists_isPath (pin x) (pin z)
    refine ⟨((p.takeUntil a hpa).reverse.append m).append (q.takeUntil b hqb),?_⟩
    intro v hv
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff] at hv
    exact hv.elim (fun h' => h'.elim (left v) (fun hvm => ⟨x,z,h,hx,hz,m,hm,hvm⟩)) (right v)

theorem Defines.relabel [Fintype X] {C' : Type} {pin : X → V}
    {family : C → Character X} (h : Defines G pin family) (e : C' ≃ C) :
    Defines G pin (family ∘ e) := by
  refine ⟨fun c => h.1 _,?_⟩
  intro U iU H dH attach tree val all
  apply h.2 H attach tree val
  intro c
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using all (e.symm c)

namespace EdgePaint
variable (E : EdgePaint G C)
abbrev Alphabet := ∀ c, (E.cut c).ConnectedComponent ↪ Fin 6
def character (code : E.Alphabet) (pin : X → V) (c : C) : Character X :=
  fun x => code c ((E.cut c).connectedComponentMk (pin x))

theorem convex (code : E.Alphabet) (pin : X → V) (hG : G.IsTree) (c : C) :
    ConvexOn G pin (E.character code pin c) := by
  classical
  have constant {i : Fin 6} {a : V} (h : a ∈ StateSpan G pin (E.character code pin c) i) :
      code c ((E.cut c).connectedComponentMk a) = i := by
    obtain ⟨x,y,ne,hx,hy,p,hp,ha⟩ := h
    have eq : (E.cut c).connectedComponentMk (pin x) =
        (E.cut c).connectedComponentMk (pin y) := (code c).injective (hx.trans hy.symm)
    obtain ⟨q,hq⟩ := (ConnectedComponent.eq.mp eq).exists_isPath
    have same := hG.IsAcyclic.path_unique ⟨q.mapLe (E.cut_le c),hq.mapLe _⟩ ⟨p,hp⟩
    have he := congrArg Walk.support (congrArg Subtype.val same)
    simp only [Walk.support_map,SimpleGraph.Hom.coe_ofLE,List.map_id_fun,id_eq] at he
    have inq : a ∈ q.support := he.symm ▸ ha
    have first : (E.cut c).connectedComponentMk (pin x) = (E.cut c).connectedComponentMk a :=
      ConnectedComponent.eq.mpr (q.takeUntil a inq).reachable
    rw [← first]
    exact hx
  intro i j ne
  exact Set.disjoint_left.mpr (fun _ ha hb => ne ((constant ha).symm.trans (constant hb)))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype X] {pin : X → V}

theorem encoded_pair (code : E.Alphabet) (hG : G.IsTree)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (c : C) (z : (E.cut c).ConnectedComponent) :
    ∃ x y, x ≠ y ∧ E.character code pin c x = code c z ∧ E.character code pin c y = code c z := by
  obtain ⟨x,y,ne,hx,hy⟩ := E.two_taxa hG valence c z
  exact ⟨x,y,ne,congrArg (code c) ((z.mem_supp_iff _).mp hx),
    congrArg (code c) ((z.mem_supp_iff _).mp hy)⟩

def fromConvex (code : E.Alphabet) (hG : G.IsTree)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (hH : H.IsTree) (attach : X → U)
    (ok : ∀ c, ConvexOn H attach (E.character code pin c)) :
    (E.pattern hG pin).GraphModel H where
  region s := StateSpan H attach (E.character code pin s.1) (code s.1 s.2)
  attach := attach
  nonempty := by
    rintro ⟨c,z⟩
    obtain ⟨x,y,ne,hx,hy⟩ := E.encoded_pair code hG valence c z
    obtain ⟨p,hp⟩ := hH.isConnected.exists_isPath (attach x) (attach y)
    exact ⟨attach x,x,y,ne,hx,hy,p,hp,p.start_mem_support⟩
  conn s := span_connected hH attach _ _
  labels x c := by
    obtain ⟨a,b,ne,ha,hb⟩ := E.encoded_pair code hG valence c
      ((E.cut c).connectedComponentMk (pin x))
    obtain ⟨y,neq,hy⟩ : ∃ y, x ≠ y ∧ E.character code pin c y = E.character code pin c x := by
      by_cases h : x = a
      · exact ⟨b,fun he => ne (h.symm.trans he),hb⟩
      · exact ⟨a,h,ha⟩
    obtain ⟨p,hp⟩ := hH.isConnected.exists_isPath (attach x) (attach y)
    exact ⟨x,y,neq,rfl,hy,p,hp,p.start_mem_support⟩
  disjoint := by
    rintro ⟨c,z⟩ ⟨d,t⟩ eq ne
    change c = d at eq
    subst d
    apply ok c _ _
    exact fun eq => ne (congrArg (fun s => (⟨c,s⟩ : E.States)) ((code c).injective eq))

theorem defines (code : E.Alphabet) (hG : G.IsTree)
    (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (univ : (E.pattern hG pin).Universal) :
    Defines G pin (E.character code pin) := by
  refine ⟨E.convex code pin hG,?_⟩
  intro U u H dH attach hH valH ok
  let model := E.fromConvex code hG valence hH attach ok
  exact (E.pattern hG pin).realizePhylogenetic hG hH valence
    (fun _ _ he => E.tight hG pin he) univ model valH

end EdgePaint

/-- The desired upper bound, directly in terms of six-state taxon characters
and disjoint minimal subtree spans on every possible competing tree. -/
theorem upper_six [Fintype V] [Fintype X] [DecidableRel G.Adj]
    (hG : G.IsTree) (pin : X → V) (valence : ∀ v, G.degree v + pinnedCount pin v = 3)
    (lo : 19 ≤ Fintype.card X) :
    ∃ family : Fin (characters (Fintype.card X)) → Character X, Defines G pin family := by
  classical
  obtain ⟨C,iC,hc,E,capacity,all⟩ := optimalPaint _ lo G hG pin rfl valence
  letI : Fintype C := iC
  have codes : Nonempty E.Alphabet := by
    exact ⟨fun c => Classical.choice (E.six_states hG c (capacity c).2)⟩
  obtain ⟨code⟩ := codes
  exact ⟨_,(E.defines code hG valence all).relabel (Fintype.equivFinOfCardEq hc).symm⟩

#print axioms span_connected
#print axioms upper_six
end SempleSix
