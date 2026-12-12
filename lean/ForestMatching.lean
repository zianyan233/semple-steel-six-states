import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SempleSix

/-- A forest with edges indexed by the child endpoint. Root vertices index no edge. -/
structure ParentForest (V : Type) where
  parent : V → Option V
  height : V → Nat
  step : ∀ {v p}, parent v = some p → height p < height v

namespace ParentForest

variable {V : Type} [DecidableEq V] (F : ParentForest V)

def EConflict (x y : V) : Prop :=
  F.parent x = some y ∨ F.parent y = some x ∨ F.parent x = F.parent y

def Incident (p e : V) : Prop := e = p ∨ F.parent e = some p
instance (p : V) : DecidablePred (F.Incident p) := fun e =>
  inferInstanceAs (Decidable (e = p ∨ F.parent e = some p))

/-- Three colours suffice for any subset of edges from a subcubic rooted forest.
Take out a maximum-depth edge; all its remaining conflicts are at its parent. -/
theorem color_subset (s : Finset V)
    (deg : ∀ p, (s.filter (F.Incident p)).card ≤ 3)
    (nr : ∀ x ∈ s, (F.parent x).isSome) :
    ∃ c : V → Fin 3, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → F.EConflict x y → c x ≠ c y := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases h0 : s.Nonempty
  · obtain ⟨v, hv, maxv⟩ := Finset.exists_max_image s F.height h0
    obtain ⟨p, hp⟩ : ∃ p, F.parent v = some p := by
      have h := nr v hv
      cases e : F.parent v with
      | none => simp [e] at h
      | some p => exact ⟨p, rfl⟩
    let s' := s.erase v
    have hs : s' ⊂ s := Finset.erase_ssubset hv
    obtain ⟨c, hc⟩ := ih s' hs
      (fun p => (Finset.card_le_card (Finset.filter_subset_filter _ hs.subset)).trans (deg p))
      (fun x hx => nr x (hs.subset hx))
    let b := (s'.filter (F.Incident p)).image c
    have hvp : v ∈ s.filter (F.Incident p) := by simp [hv, Incident, hp]
    have he : s'.filter (F.Incident p) = (s.filter (F.Incident p)).erase v := by
      ext x; simp [s']; aesop
    have hb : b.card ≤ 2 := by
      have hw := Finset.card_erase_of_mem hvp
      have h3 := deg p
      have hu : b.card ≤ (s'.filter (F.Incident p)).card := Finset.card_image_le
      rw [he] at hu
      omega
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, a ∉ b := by
      by_contra! hh
      have hle : (Finset.univ : Finset (Fin 3)).card ≤ b.card :=
        Finset.card_le_card (fun x _ => hh x)
      simp at hle
      omega
    let c' := Function.update c v a
    have bad_at_parent : ∀ x ∈ s', F.EConflict v x → x ∈ s'.filter (F.Incident p) := by
      intro x hx h
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      rcases h with h | h | h
      · exact Or.inl (Option.some.inj (h.symm.trans hp))
      · exact (Nat.not_lt_of_ge (maxv x (hs.subset hx)) (F.step h)).elim
      · exact Or.inr (h.symm.trans hp)
    have bad : ∀ x ∈ s', F.EConflict v x → a ≠ c x := by
      intro x hx h heq
      apply ha
      rw [heq]
      exact Finset.mem_image_of_mem _ (bad_at_parent x hx h)
    refine ⟨c', ?_⟩
    intro x hx y hy hne h
    by_cases ex : x = v
    · subst x
      have hy' : y ∈ s' := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
      simpa [c', Function.update_of_ne hne.symm] using bad y hy' h
    by_cases ey : y = v
    · subst y
      have hx' : x ∈ s' := Finset.mem_erase.mpr ⟨hne, hx⟩
      have hh : F.EConflict v x := by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      simpa [c', Function.update_of_ne hne] using (bad x hx' hh).symm
    have hx' : x ∈ s' := Finset.mem_erase.mpr ⟨ex, hx⟩
    have hy' : y ∈ s' := Finset.mem_erase.mpr ⟨ey, hy⟩
    simpa [c', Function.update_of_ne ex, Function.update_of_ne ey] using hc x hx' y hy' hne h
  · refine ⟨fun _ => 0, ?_⟩
    intro x hx
    exact (h0 ⟨x, hx⟩).elim

/-- A finite family of candidate edges with at least 13 members has a
five-edge matching if at most three meet at any vertex. -/
theorem five_of_thirteen (s : Finset V)
    (deg : ∀ p, (s.filter (F.Incident p)).card ≤ 3)
    (nr : ∀ x ∈ s, (F.parent x).isSome) (h13 : 13 ≤ s.card) :
    ∃ m ⊆ s, m.card = 5 ∧ ∀ x ∈ m, ∀ y ∈ m, x ≠ y → ¬ F.EConflict x y := by
  classical
  obtain ⟨c, hc⟩ := F.color_subset s deg nr
  have hsum : s.card = ∑ i : Fin 3, (s.filter fun e => c e = i).card :=
    Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hex : ∃ i : Fin 3, 5 ≤ (s.filter fun e => c e = i).card := by
    by_contra! h
    have H : ∑ i : Fin 3, (s.filter fun e => c e = i).card ≤ ∑ _ : Fin 3, (4 : Nat) :=
      Finset.sum_le_sum (fun i _ => by have := h i; omega)
    simp at H
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm, hc5⟩ := Finset.exists_subset_card_eq hi
  refine ⟨m, hm.trans (Finset.filter_subset _ _), hc5, ?_⟩
  intro x hx y hy hne he
  obtain ⟨hx', ecx⟩ := Finset.mem_filter.mp (hm hx)
  obtain ⟨hy', ecy⟩ := Finset.mem_filter.mp (hm hy)
  exact hc x hx' y hy' hne he (ecx.trans ecy.symm)

/-- If 12 edges go between low and high vertices, no two use the same low
vertex, and each high vertex is used at most twice, there is a 5-matching. -/
theorem five_of_highLow (s : Finset V) (hi lo : V → V)
    (h12 : 12 ≤ s.card) (part : ∀ x ∈ s, ∀ y ∈ s, hi x ≠ lo y)
    (endpts : ∀ x ∈ s, x = hi x ∧ F.parent x = some (lo x) ∨
      x = lo x ∧ F.parent x = some (hi x))
    (low : Set.InjOn lo (↑s : Set V))
    (high : ∀ v, (s.filter fun x => hi x = v).card ≤ 2) :
    ∃ m ⊆ s, m.card = 5 ∧ ∀ x ∈ m, ∀ y ∈ m, x ≠ y → ¬ F.EConflict x y := by
  classical
  have hsum : s.card = ∑ j ∈ s.image hi, (s.filter fun x => hi x = j).card :=
    Finset.card_eq_sum_card_image hi s
  have h2 : s.card ≤ 2 * (s.image hi).card := by
    rw [hsum]
    calc
      _ ≤ ∑ _ ∈ s.image hi, (2 : Nat) := Finset.sum_le_sum (fun j _ => high j)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨p, hp, hp5⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (s.image hi).card by omega)
  have hex : ∀ j : p, ∃ e : V, e ∈ s ∧ hi e = j.val :=
    fun j => Finset.mem_image.mp (hp j.property)
  choose f hf using hex
  have inj : Function.Injective f := fun x y h => Subtype.ext
    ((hf x).2.symm.trans ((congrArg hi h).trans (hf y).2))
  let m := p.attach.map ⟨f, inj⟩
  refine ⟨m, ?_, by simpa [m] using hp5, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact (hf i).1
  · intro x hx y hy hne he
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    have hsx := (hf i).1
    have hsy := (hf j).1
    have neqH : hi (f i) ≠ hi (f j) := by
      rw [(hf i).2, (hf j).2]
      intro h
      exact hne (congrArg f (Subtype.ext h))
    have neqL : lo (f i) ≠ lo (f j) := fun h => hne (low hsx hsy h)
    have neqHL := part (f i) hsx (f j) hsy
    have neqLH := (part (f j) hsy (f i) hsx).symm
    change F.EConflict (f i) (f j) at he
    rcases endpts (f i) hsx with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases endpts (f j) hsy with ⟨c,d⟩|⟨c,d⟩ <;>
      unfold EConflict at he <;> grind

#print axioms color_subset
#print axioms five_of_thirteen
#print axioms five_of_highLow
end ParentForest
end SempleSix
