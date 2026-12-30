import ReachBins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

lemma reach_budget {size hits silent h j o s w : ℕ}
    (n : size = h + 2 * j + 3 * o) (sum : hits + silent = size)
    (hs : s ≤ h) (wj : w ≤ j) (lo : 2 * s ≤ j + 2 * o) (hi : w ≤ h)
    (rem : silent ≤ s + w + (j + 2 * o)) :
    h ≤ 2 * hits ∧ j ≤ 2 * hits ∧ o ≤ hits ∧ size ≤ 6 * hits + 3 * o ∧ size ≤ 9 * hits := by
  omega

theorem ninth_budget (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (h : FourNames m n u v) :
    let Q := (reachBins R F a b).card
    entries F a b u u + entries F a b v v ≤ 2 * Q ∧
    entries F a b u v + entries F a b v u ≤ 2 * Q ∧
    entries F a b n m ≤ Q ∧ F.card ≤ 6 * Q + 3 * entries F a b n m ∧ F.card ≤ 9 * Q := by
  have sub : mute R F a b ⊆ F := Finset.filter_subset _ _
  exact reach_budget (grid_identity r k h) (silent_account R F a b)
    (Nat.add_le_add (entries_le sub a b u u) (entries_le sub a b v v))
    (Nat.add_le_add (entries_le sub a b u v) (entries_le sub a b v u))
    (silent_lower r k h) (silent_upper k h) (limited_silence r k h)

/-- At least a ninth of the records have a two-colour path between the ends.
    Both middle names stay fixed. Each record is counted at most once. -/
theorem fixed_ninth (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F) :
    F.card ≤ 9 * (reachBins R F a b).card := by
  by_cases t : F.Nonempty
  · obtain ⟨f,h⟩ := t
    have e := adj_tone (k.valid f h) r.mid
    rw [k.fixC _ h,k.fixD _ h] at e
    obtain ⟨u,v,n⟩ := choose_names e
    exact (ninth_budget r k n).2.2.2.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp t,Finset.card_empty]
    exact Nat.zero_le _

theorem fixed_route (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (t : F.Nonempty) : ∃ f ∈ F, hasPair R a b f := by
  have e := fixed_ninth r k
  have j := Finset.card_pos.mpr t
  obtain ⟨f,h⟩ : (reachBins R F a b).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨f,Finset.mem_filter.mp h⟩

end Xinghan.Plane
