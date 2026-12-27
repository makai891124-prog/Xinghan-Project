import ThirteenPulseTicks

/-! 四个固定读数和剩余两种强制读数。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Follows)
variable {g h i k : Time → Ink}

theorem ViewPair.ac_one (a : x.readout g h) (p : firstArc g)
    (m : x.atAC ∨ x.atCC) : g 1 = A := by
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · have b := p.forced.2.2.1 (a.1 u).1 (a.2.2.2.2.1 v).1
    simp only [prefix5,List.cons.injEq] at b
    exact b.2.1
  have b := p.forced.2.2.2.2.2.2.2.2.2.1 (a.2.2.1 u).1 (a.2.2.2.2.1 v).1
  simp only [prefix5,List.cons.injEq] at b
  exact b.2.1

theorem ViewPair.db_two (a : x.readout g h) (q : firstArc h)
    (m : x.atDB ∨ x.atCB) : h 2 = A := by
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · have b := q.forced.2.2.2.2.2.2.1 (a.2.2.2.2.2.1 v).2 (a.2.1 u).2.1
    simp only [prefix5,List.cons.injEq] at b
    exact b.2.2.1
  have b := q.forced.2.2.2.2.2.2.2.2.1 (a.2.2.2.2.2.1 v).2 (a.2.2.1 u).2.1
  simp only [prefix5,List.cons.injEq] at b
  exact b.2.2.1

theorem ViewPair.dc_two (a : x.readout g h) (b : y.readout i k)
    (q : firstArc h) (s : firstArc k) (m : x.atAA) (n : y.now.ld)
    (c : k 0 = C) (f : ∀ t, h t ≠ k t) : k 2 = B := by
  have z := q.forced.2.2.2.2.2.2.2.1 (a.2.2.2.2.2.2.1 m.2).2 (a.1 m.1).2.1
  simp only [prefix5,List.cons.injEq] at z
  exact (s.from_c c (b.2.1 n).2.1 (.inl fun r => f 1 (z.2.1.trans r.symm))).2

theorem ViewPair.ab_one (a : x.readout g h) (b : y.readout i k)
    (p : firstArc g) (r : firstArc i) (m : x.atDA) (n : y.now.la)
    (d : i 4 = D) (e : ∀ t, g t ≠ i t) : i 1 = D := by
  have z := p.forced.2.2.2.2.1 (a.2.1 m.1).1 (a.2.2.2.2.2.2.1 m.2).1
  simp only [prefix5,List.cons.injEq] at z
  exact (r.from_a (b.1 n).1 d (.inr fun v => e 3 (z.2.2.2.1.trans v.symm))).1

end Xinghan.Joint
