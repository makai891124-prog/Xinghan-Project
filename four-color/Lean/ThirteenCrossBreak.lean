import ThirteenCrossFourth

/-! 辅助边只连接两个原本分开的区域。若一对端点必须借用它，原图中两端各有一段接到不同的根。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
theorem tie_segment (path : Walk (tie G x y).edge A a b) :
    Walk G.edge A a b ∨
      (Walk G.edge A a x ∧ Walk G.edge A y b) ∨
      (Walk G.edge A a y ∧ Walk G.edge A x b) := by
  induction path with
  | start t => exact .inl (.start t)
  | @step i j u e t ih =>
    have h := undirect (G := tie G x y) e
    rcases h with g|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rcases ih with p|⟨p,q⟩|⟨p,q⟩
      · exact .inl (p.step (.inl g) t)
      · exact .inr (.inl ⟨p,q.step (.inl g) t⟩)
      exact .inr (.inr ⟨p,q.step (.inl g) t⟩)
    · rcases ih with p|⟨p,_⟩|⟨p,_⟩
      · exact .inr (.inl ⟨p,.start t⟩)
      · exact .inr (.inl ⟨p,.start t⟩)
      exact .inl p
    rcases ih with p|⟨p,_⟩|⟨p,_⟩
    · exact .inr (.inr ⟨p,.start t⟩)
    · exact .inl p
    exact .inr (.inr ⟨p,.start t⟩)

theorem tie_necessary (path : Walk (tie G x y).edge A a b) (n : ¬Walk G.edge A a b) :
    Walk (tie G x y).edge A a x ∧ Walk (tie G x y).edge A a y ∧
    (∀ U : V → Prop, Walk (tie G x y).edge (fun v => U v ∧ A v) a b → U x ∧ U y) := by
  have q : Walk (tie G x y).edge A a x ∧ Walk (tie G x y).edge A a y := by
    rcases (tie_segment path).resolve_left n with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨tie_walk _ _ p,path.append (tie_walk _ _ (reverse_walk q))⟩
    exact ⟨path.append (tie_walk _ _ (reverse_walk q)),tie_walk _ _ p⟩
  refine ⟨q.1,q.2,?_⟩
  intro U p
  have f (r : ¬(U x ∧ A x) ∨ ¬(U y ∧ A y)) : False :=
    n (Fixed.stay_inside (tie_back p r) (fun _ z => z.ends.2))
  exact ⟨Classical.byContradiction (fun t => f (.inl (fun h => t h.1))),
    Classical.byContradiction (fun t => f (.inr (fun h => t h.1)))⟩

theorem pairs.single_break {L R : V → Prop} (g : pairs (tie G x y) A L R)
    (l : L a) (r : R b) (p : Walk (tie G x y).edge A a b) (miss : ¬Walk G.edge A a b)
    (l' : L c) (r' : R d) (q : Walk (tie G x y).edge A c d) (no : ¬Walk G.edge A c d) :
    c = a ∧ d = b := by
  have h := (tie_necessary p miss).1
  have t := (tie_necessary q no).1
  have e : c = a := Classical.byContradiction fun w => g.disjoint l' l w t h
  subst c
  obtain ⟨z,_,_,u⟩ := g.toRight a l
  exact ⟨rfl,(u d r' q).trans (u b r p).symm⟩

end Xinghan.Joint.Crossing
