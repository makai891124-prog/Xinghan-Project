import FifteenFareCenter

/-!
只须按变动的是哪一列重新排列。两个单点题相差一处时，改变的那一列一定在外侧，另一列与核心共用一个标定。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


theorem inner_roles (s : Center a b) (h : Tight a)
    (e : ∀ d,Case d g (d.read a) (d.read b)) : Paired g := by
  cases u : a.core with
  | z =>
    exact center_pair (e frame123) s (frame123.retain _ h) u
  | b =>
    have f : Center (frame213.read a) (frame213.read b) :=
      ⟨s.1,s.2.2.1,s.2.1,s.2.2.2⟩
    exact center_pair (e frame213) f (frame213.retain _ h) u
  | a =>
    have f : Center (frame312.read a) (frame312.read b) :=
      ⟨s.1,s.2.2.2,s.2.1,s.2.2.1⟩
    exact center_pair (e frame312) f (frame312.retain _ h) u

theorem one_cheap (h : Tight a) (s : Adj a b)
    (e : ∀ d,Case d g (d.read a) (d.read b)) : Paired g := by
  rcases s with v|⟨i,j,k,t⟩|⟨i,j,k,t⟩|⟨i,j,k,t⟩
  · exact inner_roles v h e
  · exact paired_outside ⟨e frame231,frame231.retain _ h,i,k,t,j⟩
  · exact paired_outside ⟨e frame132,frame132.retain _ h,i,j,t,k⟩
  exact paired_outside ⟨e frame123,frame123.retain _ h,i,j,k,t⟩

theorem stays {v w : P} (m : v≠w) (h : i=t ↔ v=t) (k : i=t ↔ w=t) : i≠t :=
  fun e => m ((h.mp e).trans (k.mp e).symm)

theorem both_cheap (h : Tight a) (l : Tight b) (s : Adj a b)
    (e : ∀ d,Case d g (d.read a) (d.read b)) : Packed g := by
  have co := adjacent_core h l s
  rcases s with ⟨w,_⟩|⟨i,j,k,t⟩|⟨i,j,k,t⟩|⟨i,j,k,t⟩
  · exact (w co).elim
  · have m := stays j h.1 (co.symm ▸ l.1)
    cases u : a.core with
    | z => exact (m u).elim
    | b => exact packet (e frame231) ⟨i,k,t,j⟩ (frame231.retain _ h) u
    | a => exact packet (e frame321) ⟨i,t,k,j⟩ (frame321.retain _ h) u
  · have m := stays k h.2.1 (co.symm ▸ l.2.1)
    cases u : a.core with
    | b => exact (m u).elim
    | z => exact packet (e frame132) ⟨i,j,t,k⟩ (frame132.retain _ h) u
    | a => exact packet (e frame312) ⟨i,t,j,k⟩ (frame312.retain _ h) u
  have m := stays t h.2.2 (co.symm ▸ l.2.2)
  cases u : a.core with
  | a => exact (m u).elim
  | z => exact packet (e frame123) ⟨i,j,k,t⟩ (frame123.retain _ h) u
  | b => exact packet (e frame213) ⟨i,k,j,t⟩ (frame213.retain _ h) u

end Xinghan.Marked.Listen.Hear.Fee
