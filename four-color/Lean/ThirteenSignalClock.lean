import ThirteenSignalBoth
import ThirteenPathResult

/-! 一段真实的五步运行只需在两个端面以外另带一次 D 读数。 -/

namespace Xinghan.Joint.Fifteen

open Xinghan.Ten (Follows)
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink

variable {s t : Strip} {w z : Nat → Ink}

def Flow (w : Nat → Ink) := ∀ n, n < 4 → Follows (w n) (w (n+1))

theorem Flow.marks (h : Flow w) (i : Nat) (l : i < 3) :
    (w (i+2) = C ↔ w i = D) ∧ (w (i+2) = B ↔ w (i+1) = D) :=
  ⟨(h (i+1) (by omega)).2.trans (h i (by omega)).1,(h (i+1) (by omega)).1⟩

theorem Flow.gap (h : Flow w) (i : Nat) (l : i < 3) (d : w i = D) :
    w (i+1) ≠ D ∧ w (i+2) ≠ D := by
  have b := (h i (by omega)).1.mpr d
  have c := (h.marks i l).1.mpr d
  grind only

structure Strip.Seen (s : Strip) (w : Nat → Ink) : Prop where
  xd : s.x.d ↔ w 0 = D
  xa : s.x.ac ↔ w 0 = A ∨ w 0 = C
  yd : s.y.d ↔ w 4 = C
  ya : s.y.ac ↔ w 4 = A ∨ w 4 = D
  signal : s.s ↔ w 1 = D

theorem Strip.Seen.legal (h : s.Seen w) (m : Flow w) : s.allowed := by
  have k : w 1 = B ↔ w 0 = D := (m 0 (by decide)).1
  have t : w 1 = C ↔ w 0 = B := (m 0 (by decide)).2
  have j : w 4 = B ↔ w 3 = D := (m 3 (by decide)).1
  have r := (m.marks 2 (by decide)).1
  unfold allowed
  rw [h.xd,h.yd,h.signal,h.xa,h.ya]
  constructor
  · exact fun ⟨a,b⟩ => (m.gap 0 (by decide) a).2 (r.mp b)
  intro p
  have g : w 2 ≠ D ∧ w 3 ≠ D := m.gap 1 (by decide) p
  constructor
  · cases a : w 0 <;> grind only
  cases b : w 4 <;> grind only

theorem Strip.Seen.frames (h : s.Seen w) (m : Flow w) :
    (s.one → w 1 = A) ∧ (s.two → w 2 = A) ∧ (s.three → w 3 = A) := by
  have b : w 1 = B ↔ w 0 = D := (m 0 (by decide)).1
  have c : w 1 = C ↔ w 0 = B := (m 0 (by decide)).2
  have r : w 2 = B ↔ w 1 = D := (m 1 (by decide)).1
  have v := (m.marks 0 (by decide)).1
  have y : w 3 = C ↔ w 1 = D := (m.marks 1 (by decide)).1
  have z : w 4 = B ↔ w 3 = D := (m 3 (by decide)).1
  have t : w 4 = C ↔ w 3 = B := (m 3 (by decide)).2
  have u := (m.marks 2 (by decide)).1
  simp only [one,two,three,h.xd,h.yd,h.signal,h.xa,h.ya]
  refine ⟨?_,?_,?_⟩
  · cases p : w 1 <;> grind only
  · cases p : w 2 <;> grind only
  cases p : w 3 <;> grind only

theorem Strip.Seen.separated (a : s.Seen w) (b : t.Seen z) (m : Flow w) (n : Flow z)
    (e : ∀ i, i < 5 → w i ≠ z i) : s.clear t := by
  have p := a.frames m
  have q := b.frames n
  exact ⟨fun ⟨x,y⟩ => e 1 (by decide) ((a.signal.mp x).trans (b.signal.mp y).symm),
    fun ⟨x,y⟩ => e 1 (by decide) ((p.1 x).trans (q.1 y).symm),
    fun ⟨x,y⟩ => e 2 (by decide) ((p.2.1 x).trans (q.2.1 y).symm),
    fun ⟨x,y⟩ => e 3 (by decide) ((p.2.2 x).trans (q.2.2 y).symm)⟩

end Xinghan.Joint.Fifteen
