import MixSupport

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]

variable [Fintype V]


structure Seats (L : Network D V) (w : D → ℚ) (s : V → D) : Prop where
  own : ∀ i, L.src (s i) = i
  good : ∀ i, 0 < w (s i)
  twice : Involutive (L.dst ∘ s)

def lower (L : Network D V) (s : V → D) (i : V) :=
  Fintype.equivFin V i < Fintype.equivFin V (L.dst (s i))

def align (L : Network D V) (s : V → D) (i : V) :=
  if lower L s i then s i else L.rev (s (L.dst (s i)))

variable {s : V → D}

lemma seats_found (p : Feasible L w) : ∃ s, Seats L w s := by
  obtain ⟨N,t⟩ := find_match p
  have e (i : V) : ∃ x, L.src x = i ∧ 0 < w x ∧ N.Adj i (L.dst x) := by
    obtain ⟨j,a,_⟩ := t.1 (t.2 i)
    obtain ⟨x,r,u,v⟩ := (show (support p.toUnitLoad).Adj i j from N.adj_sub a)
    exact ⟨x,u,r,by rw [v];exact a⟩
  choose s a b c using e
  exact ⟨s,a,b,fun i => t.1.eq_of_adj_left (c (L.dst (s i))) (c i).symm⟩

omit [Fintype D] [Fintype V] in
lemma Seats.dst (t : Seats L w s) (i : V) : L.dst (s (L.dst (s i))) = i := t.twice _

omit [Fintype D] in
lemma Seats.owner (t : Seats L w s) (i : V) : L.src (align L s i) = i := by
  rw [align]
  split
  · exact t.own _
  exact t.dst i

omit [Fintype D] in
lemma Seats.other (t : Seats L w s) (i : V) : L.dst (align L s i) = L.dst (s i) := by
  rw [align]
  split
  · rfl
  rw [L.back,t.own]

lemma Seats.active (t : Seats L w s) (p : UnitLoad L w) (i : V) :
    0 < w (align L s i) := by
  rw [align]
  split
  · exact t.good _
  rw [p.symm]
  exact t.good _

lemma Seats.orient (t : Seats L w s) (p : UnitLoad L w) (i : V) :
    align L s (L.dst (align L s i)) = L.rev (align L s i) := by
  rw [t.other,align,align]
  unfold lower
  rw [t.dst]
  have d : Fintype.equivFin V i ≠ Fintype.equivFin V (L.dst (s i)) := by
    intro z
    exact (t.good i).ne' (p.loop _ ((t.own i).trans ((Fintype.equivFin V).injective z)))
  rcases lt_or_gt_of_ne d with a|a
  · rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a]
  rw [ite_eq_left a,ite_eq_right (not_lt.mpr a.le),L.undo]

end Marginal

end Xinghan.Plane
