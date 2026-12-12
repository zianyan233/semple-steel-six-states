import Closure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
open SimpleGraph

namespace SempleSix

variable {V : Type} (G : SimpleGraph V) (hG : G.IsTree) (r : V)
noncomputable def rootWalk (v : V) : G.Walk r v :=
  Classical.choose (hG.existsUnique_path r v)

theorem rootWalk_path (v : V) : (rootWalk G hG r v).IsPath :=
  (Classical.choose_spec (hG.existsUnique_path r v)).1

theorem rootWalk_unique (v : V) (p : G.Walk r v) (hp : p.IsPath) :
    p = rootWalk G hG r v :=
  (Classical.choose_spec (hG.existsUnique_path r v)).2 p hp

lemma walk_support_cons_tail {v : V} (p : G.Walk r v) :
    r :: p.support.tail = p.support := by cases p <;> rfl

variable (code : V → Nat) (hc : Function.Injective code)

noncomputable def walkAddr (v : V) : List Nat :=
  (rootWalk G hG r v).support.tail.map code

include hc in
lemma walkAddr_injective : Function.Injective (walkAddr G hG r code) := by
  intro v w he
  have hh : (rootWalk G hG r v).support.tail = (rootWalk G hG r w).support.tail :=
    List.map_injective_iff.mpr hc he
  have heq : (rootWalk G hG r v).support = (rootWalk G hG r w).support := by
    rw [← walk_support_cons_tail G r (rootWalk G hG r v), ← walk_support_cons_tail G r (rootWalk G hG r w), hh]
  have hend (v : V) : (rootWalk G hG r v).support.getLast? = some v := by
    rw [List.getLast?_eq_some_getLast (rootWalk G hG r v).support_ne_nil, Walk.getLast_support]
  rw [← Option.some_inj, ← hend v, ← hend w, heq]

variable [DecidableEq V]
lemma path_support_prefix {v u : V} (hu : u ∈ (rootWalk G hG r v).support) :
    (rootWalk G hG r u).support <+: (rootWalk G hG r v).support := by
  let p := rootWalk G hG r v
  have hu' : u ∈ p.support := hu
  have hq : p.takeUntil u hu' = rootWalk G hG r u :=
    rootWalk_unique G hG r u _ ((rootWalk_path G hG r v).takeUntil hu')
  rw [← hq]
  have hh := Walk.take_spec p hu'
  change (p.takeUntil u hu').support <+: p.support
  have he := congrArg Walk.support hh
  rw [Walk.support_append] at he
  exact he ▸ List.prefix_append _ _

lemma path_peel (v : V) (a : List Nat) (ha : a <+: walkAddr G hG r code v) :
    ∃ u, walkAddr G hG r code u = a := by
  let p := rootWalk G hG r v
  have hlen : a.length ≤ p.length := by
    have h := ha.length_le
    simpa [walkAddr, p, List.length_tail, Walk.length_support] using h
  have hm : p.getVert a.length ∈ p.support := p.getVert_mem_support _
  have hp := path_support_prefix G hG r hm
  have hpa : walkAddr G hG r code (p.getVert a.length) <+: walkAddr G hG r code v := by
    apply List.IsPrefix.map
    have hh := hp
    rw [← walk_support_cons_tail G r (rootWalk G hG r (p.getVert a.length)),
      ← walk_support_cons_tail G r p] at hh
    exact (List.prefix_cons_inj r).mp hh
  refine ⟨p.getVert a.length, ?_⟩
  apply List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le hpa ha ?_) ?_
  all_goals
    have h1 : (rootWalk G hG r (p.getVert a.length)).length = a.length := by
      -- getVert index is the length of the initial path up to that vertex.
      have h2 := (rootWalk_path G hG r v).takeUntil hm
      have h3 := rootWalk_unique G hG r (p.getVert a.length) _ h2
      rw [← h3]
      let m := (p.takeUntil (p.getVert a.length) hm).length
      have hmle : m ≤ p.length := p.length_takeUntil_le hm
      have eq := p.getVert_length_takeUntil hm
      have j : Function.Injective (p.support.get ·) :=
        p.isPath_iff_injective_get_support.mp (rootWalk_path G hG r v)
      have he : (⟨m, by rw [p.length_support]; omega⟩ : Fin p.support.length) =
          ⟨a.length, by rw [p.length_support]; omega⟩ := by
        apply j
        simpa only [List.get_eq_getElem, ← Walk.getVert_eq_support_getElem p hmle,
          ← Walk.getVert_eq_support_getElem p hlen] using eq
      exact congrArg Fin.val he
    simp [walkAddr, List.length_tail, Walk.length_support, h1]

noncomputable def addressTree : Tree V where
  addr := walkAddr G hG r code
  inj := walkAddr_injective G hG r code hc
  closed := path_peel G hG r code

#print axioms addressTree


lemma walkAddr_len (v : V) : (walkAddr G hG r code v).length = (rootWalk G hG r v).length := by
  simp [walkAddr, List.length_tail, Walk.length_support]

lemma rootWalk_lt_of_mem {v u : V} (hm : u ∈ (rootWalk G hG r v).support)
    (hne : u ≠ v) : (rootWalk G hG r u).length < (rootWalk G hG r v).length := by
  rw [← rootWalk_unique G hG r u _ ((rootWalk_path G hG r v).takeUntil hm)]
  exact Walk.length_takeUntil_lt hm hne

lemma address_adj_forward {u v : V} (huv : G.Adj u v) :
    (addressTree G hG r code hc).Adj u v := by
  have prep {a b : V} (hab : G.Adj a b) (h : b ∉ (rootWalk G hG r a).support) :
      walkAddr G hG r code a <+: walkAddr G hG r code b ∧
      (walkAddr G hG r code b).length = (walkAddr G hG r code a).length + 1 := by
    have key := rootWalk_unique G hG r b ((rootWalk G hG r a).concat hab)
      ((rootWalk_path G hG r a).concat h hab)
    have E : walkAddr G hG r code b = walkAddr G hG r code a ++ [code b] := by
      unfold walkAddr
      rw [← key, Walk.support_concat, List.concat_eq_append, List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.map_append]
      rfl
    exact ⟨E ▸ List.prefix_append _ _, by simp [E]⟩
  by_cases hm : v ∈ (rootWalk G hG r u).support
  · refine Or.inr (prep huv.symm ?_)
    intro hm'
    have h₁ := rootWalk_lt_of_mem G hG r hm huv.ne.symm
    have h₂ := rootWalk_lt_of_mem G hG r hm' huv.ne
    omega
  · exact Or.inl (prep huv hm)

include hc in
lemma raw_prefix_of_addr {u v : V}
    (hp : walkAddr G hG r code u <+: walkAddr G hG r code v) :
    (rootWalk G hG r u).support <+: (rootWalk G hG r v).support := by
  unfold walkAddr at hp
  obtain ⟨l, hl, he⟩ := List.prefix_map_iff.mp hp
  have eq : l = (rootWalk G hG r u).support.tail :=
    List.map_injective_iff.mpr hc he.symm
  rw [walk_support_cons_tail G r (rootWalk G hG r u) |>.symm,
    walk_support_cons_tail G r (rootWalk G hG r v) |>.symm, ← eq]
  exact (List.prefix_cons_inj r).mpr hl

theorem graph_adj_iff {u v : V} :
    G.Adj u v ↔ (addressTree G hG r code hc).Adj u v := by
  refine ⟨address_adj_forward G hG r code hc, ?_⟩
  have aux {a b : V} (hp : walkAddr G hG r code a <+: walkAddr G hG r code b)
      (hlen : (walkAddr G hG r code b).length = (walkAddr G hG r code a).length + 1) :
      G.Adj a b := by
    let p := rootWalk G hG r a
    let q := rootWalk G hG r b
    have H : q.length = p.length + 1 := by simpa [walkAddr_len, p, q] using hlen
    have hpre := raw_prefix_of_addr G hG r code hc hp
    have hm : a ∈ q.support := hpre.subset p.end_mem_support
    have he := rootWalk_unique G hG r a _ ((rootWalk_path G hG r b).takeUntil hm)
    have hv : q.getVert p.length = a := by
      change q.takeUntil a hm = p at he
      rw [← he]
      exact q.getVert_length_takeUntil hm
    have hq : q.getVert (p.length + 1) = b := q.getVert_of_length_le (by omega)
    have ha := q.adj_getVert_succ (i := p.length) (by omega)
    simpa only [hv, hq] using ha
  intro h
  rcases h with ⟨hp, hl⟩|⟨hp,hl⟩
  · exact aux hp hl
  · exact (aux hp hl).symm

#print axioms graph_adj_iff


include hc in
lemma cone_exit_step {p : List Nat} {a b : V}
    (hab : G.Adj a b) (ha : p <+: walkAddr G hG r code a)
    (hb : ¬ p <+: walkAddr G hG r code b) :
    walkAddr G hG r code a = p ∧ (walkAddr G hG r code b).length < p.length := by
  rcases address_adj_forward G hG r code hc hab with ⟨hpre, hlen⟩ | ⟨hpre, hlen⟩
  · exact (hb (ha.trans hpre)).elim
  · change walkAddr G hG r code b <+: walkAddr G hG r code a at hpre
    change (walkAddr G hG r code a).length = (walkAddr G hG r code b).length + 1 at hlen
    have hlt : (walkAddr G hG r code b).length < p.length := by
      by_contra! hn
      exact hb (List.prefix_of_prefix_length_le ha hpre hn)
    exact ⟨(ha.eq_of_length (by have := ha.length_le; omega)).symm, hlt⟩

include hc in
lemma cone_exit_walk {p : List Nat} {a b : V} (w : G.Walk a b)
    (ha : p <+: walkAddr G hG r code a) (hb : ¬ p <+: walkAddr G hG r code b) :
    ∃ x y, x ∈ w.support ∧ y ∈ w.support ∧
      walkAddr G hG r code x = p ∧ (walkAddr G hG r code y).length < p.length := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons a v b e w ih =>
    by_cases h : p <+: walkAddr G hG r code v
    · obtain ⟨x, y, hx, hy, he, hlt⟩ := ih h hb
      exact ⟨x,y,by simp [hx],by simp [hy],he,hlt⟩
    · obtain ⟨he,hlt⟩ := cone_exit_step G hG r code hc e ha h
      exact ⟨a,v,by simp,by simp [w.start_mem_support],he,hlt⟩

/-- A region can be represented by a Tube as soon as it is nonempty and
connected in the ordinary graph-theoretic sense. -/
noncomputable def regionTube [Fintype V] (S : Set V) (h₀ : S.Nonempty)
    (conn : ∀ a ∈ S, ∀ b ∈ S, ∃ w : G.Walk a b, ∀ v ∈ w.support, v ∈ S) :
    Tube (addressTree G hG r code hc) := by
  classical
  let s := Finset.univ.filter fun u => u ∈ S
  have he : ∀ u : V, u ∈ s ↔ u ∈ S := by intro u; simp [s]
  have hEx := Finset.exists_min_image s
    (fun x => (walkAddr G hG r code x).length) (h₀.imp (fun x hx => (he x).mpr hx))
  let top := Classical.choose hEx
  have ht := (Classical.choose_spec hEx).1
  have hmin := (Classical.choose_spec hEx).2
  refine ⟨(· ∈ S),top,(he top).mp ht,?_,?_⟩
  · intro v hv
    change walkAddr G hG r code top <+: walkAddr G hG r code v
    by_contra hn
    obtain ⟨w, hw⟩ := conn top ((he top).mp ht) v hv
    obtain ⟨_, y, _, hy, _, hlt⟩ := cone_exit_walk G hG r code hc w (List.prefix_rfl) hn
    exact (Nat.not_lt_of_ge (hmin y ((he y).mpr (hw y hy)))) hlt
  · intro u v hv htu huv
    change walkAddr G hG r code top <+: walkAddr G hG r code u at htu
    change walkAddr G hG r code u <+: walkAddr G hG r code v at huv
    by_cases hut : walkAddr G hG r code u <+: walkAddr G hG r code top
    · have hh := walkAddr_injective G hG r code hc (hut.eq_of_length (Nat.le_antisymm hut.length_le htu.length_le))
      exact hh.symm ▸ (he top).mp ht
    · obtain ⟨w,hw⟩ := conn v hv top ((he top).mp ht)
      obtain ⟨x, y, hx, _, eq, _⟩ := cone_exit_walk G hG r code hc w huv hut
      exact (walkAddr_injective G hG r code hc eq) ▸ hw x hx

#print axioms regionTube

end SempleSix
