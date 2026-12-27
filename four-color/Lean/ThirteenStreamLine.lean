import ThirteenStreamStrand

/-! 有净次数的一条边两侧不能重合。任意连接两侧锚点的路径都得经过原来的两个点。 -/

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

theorem wing.no_back (p : wing E b a u) :
    u = a ∨ ∃ c, active E a c ∧ c ≠ b ∧ wing E a c u := by
  unfold wing at p
  induction p with
  | start => exact .inl rfl
  | @step i j _ e n ih =>
    by_cases h : j = a
    · exact .inl h
    rcases ih with rfl|⟨c,t,m,w⟩
    · exact .inr ⟨j,active_edge e,n,.start h⟩
    exact .inr ⟨c,t,m,w.step e h⟩

theorem Traffic.disjoint (t : Traffic G x y F L R E D) (e : active E a b)
    (p : wing E b a u) (q : wing E a b u) : False := by
  rcases p.no_back with rfl|⟨c,ac,n,r⟩
  · exact q.ends rfl
  exact n (t.no_return ac (r.append (reverse_walk q)) e)

theorem Traffic.line (t : Traffic G x y F L R E D) (e : active E a b) :
    ∃ u v i j l, L i u ∧ R i u ∧ L j v ∧ R j v ∧
      Strand E u l v ∧ a ∈ u :: l ∧ b ∈ u :: l := by
  obtain ⟨u,i,lu,ru,q⟩ := t.anchor (reverse_flow e)
  obtain ⟨v,j,lv,rv,p⟩ := t.anchor e
  have o : Walk (active E) (fun _ => True) v b :=
    Fixed.stay_inside (reverse_walk p) fun _ _ => trivial
  have m : Walk (active E) (fun _ => True) a u := Fixed.stay_inside q fun _ _ => trivial
  obtain ⟨l,r⟩ := shorten ((o.step (.inr e) trivial).append m)
  refine ⟨u,v,i,j,l,lu,ru,lv,rv,r,?_,?_⟩
  · apply Classical.byContradiction
    intro n
    exact t.disjoint e q (p.append (reverse_walk
      (r.follow fun y k eq => n (eq ▸ k))))
  apply Classical.byContradiction
  intro n
  exact t.disjoint e (q.append (r.follow fun y k eq => n (eq ▸ k))) p

end Xinghan.Joint.Stream
