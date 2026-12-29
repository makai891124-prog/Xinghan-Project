import FifteenFareTickets

/-!
暂时调换三列的次序。对照原图后，所有候选和题目都回到同一份边号上。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

def Locks (i j k : P) (a : State) :=
  (a.core=i ↔ a.first=i) ∧ (a.core=j ↔ a.second=j) ∧ (a.core=k ↔ a.third=k)

def Hidden (i j k : P) (x y : State) :=
  ∀ t,Locks i j k t → measure t x=measure t y

structure Axes where
  i : P
  j : P
  k : P
  ij : i≠j
  ik : i≠k
  jk : j≠k
  read : State → State
  place : State → State
  undo : ∀ x,read (place x)=x
  total : ∀ x,(place x).total=x.total
  retain : ∀ a,Tight a → Locks i j k (read a)
  pairing : ∀ a x,measure a (place x)=measure (read a) x

variable {d : Axes}

def Case (d : Axes) (g : Event) (a b : State) :=
  ∀ x,x.total=P.b → measure a x=false → measure b x=false → g (d.place x)=true

theorem on_board (d : Axes) (t : (shape p).total=.b) (u : (shape q).total=.b) :
    Case d (shard .b [p,q]) (d.read (shape p)) (d.read (shape q)) := by
  intro x h j k
  rw [close_pair t u ((d.total x).trans h),d.pairing,d.pairing]
  exact ⟨j,k⟩

theorem lift_hidden (d : Axes) (i : x.total=.b) (j : y.total=.b)
    (v : Hidden d.i d.j d.k x y) : Twins (d.place x) (d.place y) := by
  intro p c
  simp only [lamp,d.total,i,j,d.pairing]
  by_cases e : (shape p).total=.b
  · have t := (two_cost e).resolve_right (by omega)
    rw [v _ (d.retain _ (single_edge t))]
  simp [e]

theorem placed_ne (d : Axes) (z : x≠y) : d.place x≠d.place y := by
  intro h
  have t := congrArg d.read h
  rw [d.undo,d.undo] at t
  exact z t

def lands (a b x : State) := x.total=P.b ∧ measure a x=false ∧ measure b x=false

theorem produce_link (z : Case d g a b) {f : State → Prop} (hx : lands a b x)
    (hy : lands a b y) (k : x≠y) (u : Hidden d.i d.j d.k x y)
    (i : f x) (j : f y) : Link g (fun w => f (d.read w)) := by
  exact ⟨d.place x,d.place y,z _ hx.1 hx.2.1 hx.2.2,z _ hy.1 hy.2.1 hy.2.2,
    placed_ne _ k,lift_hidden _ hx.1 hy.1 u,by simp only [d.undo]; assumption,by simp only [d.undo]; assumption⟩

theorem produce_cluster (z : Case d g a b) {f : State → Prop} {w : State} (hx : lands a b x)
    (hy : lands a b y) (hw : lands a b w) (m : x≠y) (n : x≠w) (o : y≠w)
    (u : Hidden d.i d.j d.k x y) (v : Hidden d.i d.j d.k x w)
    (i : f x) (j : f y) (k : f w) : Cluster g (fun t => f (d.read t)) := by
  exact ⟨d.place x,d.place y,d.place w,z _ hx.1 hx.2.1 hx.2.2,z _ hy.1 hy.2.1 hy.2.2,
    z _ hw.1 hw.2.1 hw.2.2,placed_ne _ m,placed_ne _ n,placed_ne _ o,
    lift_hidden _ hx.1 hy.1 u,lift_hidden _ hx.1 hw.1 v,by simp only [d.undo]; assumption,by simp only [d.undo]; assumption,by simp only [d.undo]; assumption⟩

end Xinghan.Marked.Listen.Hear.Fee
