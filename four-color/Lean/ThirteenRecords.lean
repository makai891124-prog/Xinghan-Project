import ThirteenReadout

/-!
# 必读三角面的十时刻记录

一个五步段给定首尾并不总是唯一。若可能有两种读法，另一端在
第 1 或第 3 时刻占用了 A，从而排除一支。
-/

namespace Xinghan.Joint

open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Follows)

variable {g h i k : Time → Ink} {m n : ViewPair}

def prefix5 (g : Time → Ink) := [g 0,g 1,g 2,g 3,g 4]

def linked5 (g h : Time → Ink) := prefix5 g ++ prefix5 h

def firstArc (g : Time → Ink) :=
  Follows (g 0) (g 1) ∧ Follows (g 1) (g 2) ∧ Follows (g 2) (g 3) ∧ Follows (g 3) (g 4)

theorem OpenTime.arc (o : OpenTime g) : firstArc g :=
  ⟨o 0 (by decide),o 1 (by decide),o 2 (by decide),o 3 (by decide)⟩

theorem Ink.options (w : Ink) : w = A ∨ w = B ∨ w = C ∨ w = D := by
  cases w <;> simp

/-- 两端相同仍不足以确定中间。这里同时留下消歧时刻。 -/
theorem firstArc.forced (h : firstArc g) :
    (g 0 = B → g 4 = C → prefix5 g = [B,C,D,B,C]) ∧
    (g 0 = D → g 4 = B → prefix5 g = [D,B,C,D,B]) ∧
    (g 0 = A → g 4 = B → prefix5 g = [A,A,A,D,B]) ∧
    (g 0 = C → g 4 = C → prefix5 g = [C,A,D,B,C]) ∧
    (g 0 = D → g 4 = A → prefix5 g = [D,B,C,A,A]) ∧
    (g 0 = D → g 4 = D → prefix5 g = [D,B,C,A,D]) ∧
    (g 0 = B → g 4 = A → prefix5 g = [B,C,A,A,A]) ∧
    (g 0 = A → g 4 = C → prefix5 g = [A,A,D,B,C]) ∧
    (g 0 = B → g 4 = D → prefix5 g = [B,C,A,A,D]) ∧
    (g 0 = C → g 4 = B → prefix5 g = [C,A,A,D,B]) ∧
    (g 0 = A → g 4 = A → g 1 ≠ A ∨ g 3 ≠ A → prefix5 g = [A,D,B,C,A]) ∧
    (g 0 = C → g 4 = D → g 1 ≠ A ∨ g 3 ≠ A → prefix5 g = [C,D,B,C,D]) := by
  have := Ink.options (g 1)
  have := Ink.options (g 2)
  have := Ink.options (g 3)
  simp only [prefix5,List.cons.injEq,firstArc,Follows] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro u w; grind only

def ViewPair.pattern (m n : ViewPair) (p q : List Ink) :=
  ((m.now.la ∧ m.mid.lc) ∧ p = [A,A,A,D,B,C,A,D,B,C] ∧
    (((n.now.ld ∧ n.mid.rootA) ∧ q = [D,B,C,A,A,A,D,B,C,A]) ∨
     ((n.now.lc ∧ n.mid.lb) ∧ q = [C,D,B,C,D,B,C,A,A,D]))) ∨
  ((n.now.ld ∧ n.mid.lb) ∧ q = [D,B,C,A,D,B,C,A,A,A] ∧
    (((m.now.la ∧ m.mid.rootA) ∧ p = [A,D,B,C,A,A,A,D,B,C]) ∨
     ((m.now.lc ∧ m.mid.lc) ∧ p = [C,A,A,D,B,C,D,B,C,D])))

theorem ViewPair.contact_word {v : ViewPair} (r : v.readout g h)
    (z : v.contact) (p : firstArc g) (q : firstArc h) :
    linked5 g h = [B,C,D,B,C,D,B,C,D,B] ∧ h 5 = C := by
  obtain ⟨_,_,_,bb,_,_,_,dd⟩ := r
  obtain ⟨a,b,c⟩ := bb z.1
  obtain ⟨e,f⟩ := dd z.2
  exact ⟨by rw [linked5,p.forced.1 a e,q.forced.2.1 f b]; rfl,c⟩

theorem ViewPair.read_pair {z : ViewPair} (t : m.endsAt n z)
    (a : m.readout g h) (b : n.readout i k)
    (pg : firstArc g) (ph : firstArc h) (pi : firstArc i) (pk : firstArc k)
    (x : ∀ w, g w ≠ i w) (y : ∀ w, h w ≠ k w) :
    m.pattern n (linked5 g h) (linked5 i k) := by
  obtain ⟨_,_,ab,_,_,_,_,_,_,cb,_,_⟩ := pg.forced
  obtain ⟨_,_,_,cc,_,_,_,ac,_,_,_,cd⟩ := ph.forced
  obtain ⟨_,_,_,_,da,dd,_,_,_,_,_,cd'⟩ := pi.forced
  obtain ⟨_,_,_,_,_,_,ba,_,bd,_,aa,_⟩ := pk.forced
  have aa' := pg.forced.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨la,_,lc,_,mc,_,ma,_⟩ := a
  obtain ⟨_,ld,lc',_,_,mb,ma',_⟩ := b
  rcases t.2.1 with ⟨u,v⟩|⟨v,u⟩
  · obtain ⟨a0,a4,_⟩ := la u.1
    obtain ⟨c4,c0⟩ := mc u.2
    have p := ab a0 c4
    have q := cc c0 a4
    refine .inl ⟨u,by rw [linked5,p,q]; rfl,?_⟩
    rcases v with w|w
    · obtain ⟨d0,d4,_⟩ := ld w.1
      obtain ⟨e4,e0⟩ := ma' w.2
      have n : k 1 ≠ A := by
        simp only [prefix5,List.cons.injEq] at q
        exact fun f => y 1 (q.2.1.trans f.symm)
      exact .inl ⟨w,by rw [linked5,da d0 e4,aa e0 d4 (.inl n)]; rfl⟩
    · obtain ⟨d0,d4,_⟩ := lc' w.1
      obtain ⟨e4,e0⟩ := mb w.2
      have n : i 1 ≠ A := by
        simp only [prefix5,List.cons.injEq] at p
        exact fun f => x 1 (p.2.1.trans f.symm)
      exact .inr ⟨w,by rw [linked5,cd' d0 e4 (.inl n),bd e0 d4]; rfl⟩
  · obtain ⟨d0,d4,_⟩ := ld u.1
    obtain ⟨e4,e0⟩ := mb u.2
    have p := dd d0 e4
    have q := ba e0 d4
    refine .inr ⟨u,by rw [linked5,p,q]; rfl,?_⟩
    rcases v with w|w
    · obtain ⟨a0,a4,_⟩ := la w.1
      obtain ⟨c4,c0⟩ := ma w.2
      have n : g 3 ≠ A := by
        simp only [prefix5,List.cons.injEq] at p
        exact fun f => x 3 (f.trans p.2.2.2.1.symm)
      exact .inl ⟨w,by rw [linked5,aa' a0 c4 (.inr n),ac c0 a4]; rfl⟩
    · obtain ⟨a0,a4,_⟩ := lc w.1
      obtain ⟨c4,c0⟩ := mc w.2
      have n : h 3 ≠ A := by
        simp only [prefix5,List.cons.injEq] at q
        exact fun f => y 3 (f.trans q.2.2.2.1.symm)
      exact .inr ⟨w,by rw [linked5,cb a0 c4,cd c0 a4 (.inr n)]; rfl⟩

end Xinghan.Joint
