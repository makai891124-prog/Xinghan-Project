import FirstSweep

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {g y : V → Hue} {l t : ℕ}

def spread (R : V → V → Prop) (a c d b : V) (f : V → Hue) (u v : Hue) (g : V → Hue) :=
  if g a = v then sweep R a v (f d) u g else sweep R b u (f c) v g

lemma equal_palette (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : g a = g b) : g a = u ∨ g a = v := by
  obtain ⟨z,l,s⟩ := h.valid p
  rcases four_cover w (g a) with y|y|y|y
  · exact (adj_tone z r.left (y.trans l.symm)).elim
  · exact (adj_tone z r.right (s.trans (y.symm.trans e))).elim
  · exact .inl y
  · exact .inr y

theorem trace_spread (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : g a = g b) (no : noArrival R a c d b f (t+2)) :
    let k := spread R a c d b f u v g
    MovesAt R a c d b f (t+2) k ∧ binPair a b u v k ∧
      (Link R k (f c) v b c ↔ g a = v) := by
  dsimp only [spread]
  split
  next l =>
    obtain ⟨j,s,q⟩ := first_sweep r p w h ⟨l,e.symm.trans l⟩ no
    exact ⟨j,s,iff_of_true q l⟩
  next l =>
    have m := (equal_palette r p w h e).resolve_right l
    have t : FourNames (f d) (f c) v u :=
      ⟨w.mn.symm,w.nv,w.nu,w.mv,w.mu,w.uv.symm⟩
    obtain ⟨j,s,q⟩ := first_sweep (arc_reverse r) p t h.swapEnds
      ⟨e.symm.trans m,m⟩ no.same_from_back
    exact ⟨j.swapEnds,⟨s.2,s.1⟩,
      iff_of_false (no_two_pairs r w.mn.symm w.nv w.mu.symm w.uv q) l⟩

theorem spread_distinct (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g) (e : g a = g b)
    (j : MovesAt R a c d b f t y) (s : y a = y b) (no : noArrival R a c d b f (t+2))
    (q : spread R a c d b f u v g = spread R a c d b f u v y) : g = y := by
  have l := (trace_spread r p w h e no).2.2
  have m := (trace_spread r p w j s no).2.2
  rw [q] at l
  have cnd := l.symm.trans m
  unfold spread at q
  by_cases u' : g a = v
  · rw [ite_eq_left u',ite_eq_left (cnd.mp u')] at q
    exact sweep_inj _ _ _ _ _ q
  · rw [ite_eq_right u',ite_eq_right (mt cnd.mpr u')] at q
    exact sweep_inj _ _ _ _ _ q

def arriveAt (R : V → V → Prop) (a c d b : V) (f : V → Hue) (u v : Hue) (g : V → Hue) :=
  switchAt R (spread R a c d b f u v g) u v a

theorem three_moves (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : g a = g b) (no : noArrival R a c d b f (t+2)) :
    let k := arriveAt R a c d b f u v g
    MovesAt R a c d b f (t+3) k ∧ binPair a b v v k := by
  obtain ⟨j,s,_⟩ := trace_spread r p w h e no
  have l := j.valid p
  have away : ¬Link R (spread R a c d b f u v g) u v a b := fun t => no _ j ⟨_,_,t⟩
  exact ⟨.take j (.inl rfl)
    ((keep_off _ l.2.1 w.mu.symm w.mv.symm).trans l.2.1.symm)
    ((keep_off _ l.2.2 w.nu.symm w.nv.symm).trans l.2.2.symm),
    (switch_read _ _ _ _).mpr s.1,(keep_far away).trans s.2⟩

end Xinghan.Plane
