import ThirteenPulseGates

/-! 首段或次段在第一格或第三格不能用 A 时，中间的读数。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Follows)
variable {g h i k : Time → Ink}

theorem firstArc.from_c (p : firstArc g) (a : g 0 = C) (b : g 4 = A)
    (u : g 1 ≠ A ∨ g 3 ≠ A) : g 1 = D ∧ g 2 = B := by
  have := Ink.options (g 1)
  have := Ink.options (g 2)
  have := Ink.options (g 3)
  simp only [firstArc,Follows] at p
  grind only

theorem firstArc.from_a (p : firstArc g) (a : g 0 = A) (b : g 4 = D)
    (u : g 1 ≠ A ∨ g 3 ≠ A) : g 1 = D ∧ g 2 = B := by
  have := Ink.options (g 1)
  have := Ink.options (g 2)
  have := Ink.options (g 3)
  simp only [firstArc,Follows] at p
  grind only

theorem ViewPair.either_tick (a : x.readout g h) (p : firstArc g) (q : firstArc h)
    (m : x.atAC ∨ x.atDB) :
    (g 1 = A ∧ h 1 = A) ∨ (g 3 = A ∧ h 3 = A) := by
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · have b := p.forced.2.2.1 (a.1 u).1 (a.2.2.2.2.1 v).1
    have c := q.forced.2.2.2.1 (a.2.2.2.2.1 v).2 (a.1 u).2.1
    simp only [prefix5,List.cons.injEq] at b c
    exact .inl ⟨b.2.1,c.2.1⟩
  have b := p.forced.2.2.2.2.2.1 (a.2.1 u).1 (a.2.2.2.2.2.1 v).1
  have c := q.forced.2.2.2.2.2.2.1 (a.2.2.2.2.2.1 v).2 (a.2.1 u).2.1
  simp only [prefix5,List.cons.injEq] at b c
  exact .inr ⟨b.2.2.2.1,c.2.2.2.1⟩

theorem ViewPair.ca_ticks (a : x.readout g h) (b : y.readout i k)
    (p : firstArc g) (q : firstArc h) (r : firstArc i) (s : firstArc k)
    (m : x.atAC ∨ x.atDB) (n : y.atCA)
    (e : ∀ t, g t ≠ i t) (f : ∀ t, h t ≠ k t) : i 1 = D ∧ k 2 = B := by
  have j := either_tick a p q m
  obtain ⟨u,v⟩ := b.2.2.2.2.2.2.1 n.2
  obtain ⟨w,l,_⟩ := b.2.2.1 n.1
  have := e 1
  have := e 3
  have := f 1
  have := f 3
  exact ⟨(r.from_c w u (by grind only)).1,(s.from_a v l (by grind only)).2⟩

end Xinghan.Joint
