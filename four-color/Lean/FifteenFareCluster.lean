import FifteenFareOuter

/-!
两道全灭题都是单点题。把一个与核心同标的外侧位置放在第一列。将非零元的三种可能轮流摆到核心，得到两组三份不能用单点题区分的记忆。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


theorem packed_outside (h : InBoth d g a b) : Packed g := by
  obtain ⟨⟨e,t,s⟩,p⟩ := h
  have l := t.1.mp p
  have q : d.j≠a.second := fun m => d.ij (p.symm.trans (t.2.1.mpr m.symm))
  obtain ⟨v,r⟩ := left_over q
  obtain ⟨u,m⟩ := left_over s.2.2.2
  have offer (i j : P) (a1 : Flip d.i i j) (f : State → Prop)
      (x : f (row d.k i v u)) (y : f (row d.j j v u))
      (w : f (row d.i i a.second u)) :
      Cluster g (fun x => f (d.read x)) := by
    have c : lands a b (row d.k i v u) := by
      apply dark_next s m
      simp only [measure,row,p,l,trivial_test d.ik,trivial_test a1.1,trivial_test r.2.2,
        trivial_test m.2.1]
      rfl
    have d1 : Hidden d.i d.j d.k (row d.k i v u) (row d.j j v u) :=
      turn1 (d:=d) ⟨d.ik,d.ij,d.jk.symm⟩ a1
    have d2 : Hidden d.i d.j d.k (row d.k i v u) (row d.i i a.second u) :=
      turn2 (d:=d) ⟨d.jk,d.ij.symm,d.ik.symm⟩ (rotate_flip r)
    have k1 := locked_next (d:=d) (y:=row d.j j v u) s t _ c rfl rfl d1
    have k2 := locked_next (d:=d) (y:=row d.i i a.second u) s t _ c rfl rfl d2
    exact produce_cluster e c k1 k2
      (fun h => d.jk.symm (congrArg State.core h))
      (fun h => d.ik.symm (congrArg State.core h))
      (fun h => d.ij.symm (congrArg State.core h)) d1 d2 x y w
  let key := fun x : State => (x.core=d.j ↔ x.first=d.k)
  have f : Flip d.i d.j d.k := ⟨d.ij,d.ik,d.jk⟩
  refine ⟨fun x => key (d.read x),offer d.j d.k f key ?_ ?_ ?_,
    offer d.k d.j (rotate_flip f) (fun x => ¬key x) ?_ ?_ ?_⟩ <;>
    simp [key,row,d.jk,d.jk.symm,d.ij]

theorem packet (z : Case d g a b) (s : Outside a b)
    (t : Locks d.i d.j d.k a) (p : a.core=d.i) : Packed g :=
  packed_outside ⟨⟨z,t,s⟩,p⟩

end Xinghan.Marked.Listen.Hear.Fee
