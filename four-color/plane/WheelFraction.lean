import ThreeFifths

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {i x : V} {A : Reduction.Graph V}
open Shadow (Seat)
open Shadow.Seat
variable {y : Seat → V} {S : Finset V}

lemma crosses_at_wheel (k : Fixed.Wheel A x y) :
    Noncrossing (Reduction.cut A x).edge (y p) (y q) (y s) (y t) ∧
    Noncrossing (Reduction.cut A x).edge (y q) (y r) (y s) (y t) := by
  have nd := k.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact Reduction.five_noncrossing_both k.planar (k.spoke p) (k.spoke q) (k.spoke r)
    (k.spoke s) (k.spoke t) (k.ring p) (k.ring q) (k.ring r) (k.ring s) (k.ring t)
    pr ps qs qt rt

theorem wheel_arc (k : Fixed.Wheel A x y) :
    ArcFour (Reduction.cut A x).edge (y q) (y r) (y s) (y t) :=
  ⟨.inl (k.edge q),.inl (k.edge r),.inl (k.edge s),(crosses_at_wheel k).2⟩

theorem full_at_wheel (k : Fixed.Wheel A x y) (bad : ¬Boundary.Colorable A.edge) :
    FullFive (Reduction.cut A x).edge (y q) (y r) (y s) (y t) (y p) := by
  refine ⟨wheel_arc k,?_,(crosses_at_wheel (k.view q)).1,?_,
    Kempe.Adj.symm (.inl (k.edge p)),Kempe.Adj.symm (.inl (k.edge t))⟩
  · intro f h u
    by_contra no
    refine bad (Reduction.restore (G:=A) (v:=x) (k:=u) (c:=f) (fun _ _ e => h e) ?_)
    intro j e t
    have p := (k.rim.2 j).mpr e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl|rfl|rfl <;> tauto
  · rintro ⟨P,Q,l,s,w⟩
    exact (crosses_at_wheel k).1 ⟨Q,P,Reduction.reverse_walk s,Reduction.reverse_walk l,
      fun j u v => w j v u⟩

theorem wheel_ends (k : Fixed.Wheel A x y) (st : StableAt A x F) :
    atEnds (Reduction.cut A x).edge (y q) (y r) (y s) (y t) F := by
  refine ⟨fun f h => fun ⦃_ _⦄ e => st.valid f h _ _ e,?_⟩
  intro f t j h u v _ _
  exact st.closed f t j (h.elim (fun e => e.symm ▸ k.spoke q)
    (fun e => e.symm ▸ k.spoke Shadow.Seat.t)) u v

theorem ninth_wheel (k : Fixed.Wheel A x y) (st : StableAt A x F) :
    F.card ≤ 9 * (reachBins (Reduction.cut A x).edge F (y q) (y t)).card :=
  one_ninth (wheel_arc k) (wheel_ends k st)

theorem fraction_wheel (k : Fixed.Wheel A x y) (st : StableAt A x F)
    (bad : ¬ Boundary.Colorable A.edge) :
    5 * (reachBins (Reduction.cut A x).edge F (y q) (y t)).card = 3 * F.card :=
  three_fifths (full_at_wheel k bad) (wheel_ends k st)

end Xinghan.Plane
