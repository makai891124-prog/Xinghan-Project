import ThirteenStreamTraffic

/-! 沿整块连通分量取切口。一个有净量的出入口由端点对唯一确定。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

def channel (G : Graph V) (K : V → Prop) (x y a u : V) :=
  reach G (beyond G K x y a) u

theorem off_source (m : Bands G x y F L R) (h : L i a) :
    ¬channel G (F i) x y a u a := fun w => w.ends.2.2 (.start (m.inside h))

theorem same_channel (h : Walk G.edge A a b) (u : V) :
    channel G A x y a u = channel G A y x b u := by
  have r : beyond G A x y a = beyond G A y x b := by
    funext i
    apply propext
    exact ⟨fun w => ⟨w.2.1,w.1,fun p => w.2.2 (h.append p)⟩,
      fun w => ⟨w.2.1,w.1,fun p => w.2.2 ((reverse_walk h).append p)⟩⟩
  unfold channel
  rw [r]

theorem Traffic.entry (t : Traffic G x y F L R E D) (h : L i a)
    (p : channel G (F i) x y a u b) (q : ¬channel G (F i) x y a u c)
    (e : flow E b c ≠ 0) : c = a ∧ G.edge a b ∧ L (!i) b := by
  obtain ⟨bc,j,_,hc⟩ := t.left b c e
  have eq : c = a := Classical.byContradiction fun n =>
    q (p.step (.inl bc) (leave t.bands h hc n))
  subst c
  exact ⟨rfl,t.step h (reverse_flow e)⟩

theorem Traffic.exact_entry (t : Traffic G x y F L R E D) (h : L i a)
    (p : channel G (F i) x y a u b) (e : flow E b a ≠ 0) :
    out E (channel G (F i) x y a u) = flow E b a := by
  have n := off_source (u := u) t.bands h
  obtain ⟨_,ab,k⟩ := t.entry h p n e
  apply out_single p n
  intro c d y z g
  obtain ⟨m,ac,l⟩ := t.entry h y z g
  exact ⟨alone t.bands h l k ac ab ((reverse_walk y).append p),m⟩

end Xinghan.Joint.Stream
