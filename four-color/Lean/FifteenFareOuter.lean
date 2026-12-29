import FifteenFareToggle

/-!
两道全灭题只在最后一位不同，且第一题为单点题。锁住最后一位，第二个外侧位置任选两种读数，分别造出一对单点题无法区分的输入。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


def Outside (a b : State) :=
  a.core=b.core ∧ a.first=b.first ∧ a.second=b.second ∧ a.third≠b.third

def Center (a b : State) :=
  a.core≠b.core ∧ a.first=b.first ∧ a.second=b.second ∧ a.third=b.third

def InOne (d : Axes) (g : Event) (a b : State) :=
  Case d g a b ∧ Locks d.i d.j d.k a ∧ Outside a b

def InBoth (d : Axes) (g : Event) (a b : State) :=
  InOne d g a b ∧ a.core=d.i

theorem trivial_test (h : i≠j) : side i j=true := by simp [side,h.symm]

theorem dark_next (s : Outside a b) (k : Flip a.third b.third t)
    (i j u : P) (v : measure a (row i j u t)=false) : lands a b (row i j u t) := by
  refine ⟨rfl,v,?_⟩
  simp only [measure,row,trivial_test k.2.1] at v
  simp only [measure,row,trivial_test k.2.2,← s.1,← s.2.1,← s.2.2.1]
  exact v

theorem locked_next (s : Outside a b) (h : Locks d.i d.j d.k a)
    (x : State) {y : State} (hx : lands a b x) (t : x.third=y.third)
    (u : y.total=P.b) (v : Hidden d.i d.j d.k x y) : lands a b y := by
  have e := (v a h).symm.trans hx.2.1
  refine ⟨u,e,?_⟩
  have q : side a.third x.third=side b.third x.third := by
    have m := hx.2.1.trans hx.2.2.symm
    simp only [measure,← s.1,← s.2.1,← s.2.2.1,Bool.xor_right_inj] at m
    exact m
  rw [t] at q
  simp only [measure,← s.1,← s.2.1,← s.2.2.1,← q]
  exact e

theorem sides (h : r=i ↔ t=i) :
    ∃ j k u l, Flip i j k ∧ Flip i u l ∧ side r j=side t u := by
  by_cases d : r=i
  · obtain ⟨v,w,p⟩ := other_two i
    exact ⟨v,w,v,w,p,p,by rw [d,h.mp d]⟩
  have o : t≠i := fun e => d (h.mpr e)
  obtain ⟨k,p⟩ := left_over (Ne.symm d)
  obtain ⟨l,q⟩ := left_over o.symm
  exact ⟨r,k,t,l,p,q,by simp [side]⟩

theorem paired_outside (h : InOne d g a b) : Paired g := by
  obtain ⟨e,a',s⟩ := h
  obtain ⟨l,t,i,j,o,p,q⟩ := sides a'.1
  obtain ⟨u,m⟩ := left_over s.2.2.2
  obtain ⟨v,w,r⟩ := other_two a.second
  have make (o2 : P) (hz : a.second≠o2) (f : State → Prop)
      (x : f (row l i o2 u)) (y : f (row t j o2 u)) : Link g (fun x => f (d.read x)) := by
    have k : lands a b (row l i o2 u) := by
      apply dark_next s m
      simp [measure,row,q,trivial_test hz,trivial_test m.2.1]
    have twin := turn1 (d:=d) (w:=o2) (v:=u) o p
    have a2 := locked_next (d:=d) (y:=row t j o2 u) s a' _ k rfl rfl twin
    exact produce_link e k a2 (fun d => o.2.2 (congrArg State.core d)) twin x y
  exact ⟨fun x => (d.read x).second=v,make v r.1 (fun x => x.second=v) rfl rfl,
    make w r.2.1 (fun x => x.second≠v) r.2.2.symm r.2.2.symm⟩

end Xinghan.Marked.Listen.Hear.Fee
