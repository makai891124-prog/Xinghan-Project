import FourteenOneSeatPoint

/-! 只用一次改名把中心和单席放入第一位为真的一边。反向选择此席余下的第二位就能补回中心。 -/

namespace Xinghan.Joint.OneSeat

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Shadow (atSeat)
open Xinghan.Boundary (exchange exchange_twice)

theorem exchange_inj (a b : Color) : Function.Injective (exchange a b) := by
  intro x y l
  rw [← exchange_twice a b x,l,exchange_twice]

theorem label (a b : Color) (e : a ≠ b) :
    ∃ f : Color → Color, Function.Injective f ∧ ∀ c, (f c).1 = true ↔ c = a ∨ c = b := by
  let p := exchange a (true,true)
  let q := exchange (p b) (true,false)
  have n := exchange_inj a (true,true)
  have i := exchange_inj (p b) (true,false)
  have u : p a = (true,true) := by simp [p,exchange]
  have t : p b ≠ (true,true) := fun h => e (n (u.trans h.symm))
  have h : q (p a) = (true,true) := by rw [u]; simp [q,exchange,t.symm]
  have j : q (p b) = (true,false) := by simp [q,exchange]
  have k : Function.Injective (fun x => q (p x)) := fun _ _ v => n (i v)
  refine ⟨_,k,fun c => ⟨fun w => ?_,?_⟩⟩
  · rcases Bool.eq_false_or_eq_true (q (p c)).2 with l|l
    · exact .inl (k ((show q (p c) = (true,true) from Prod.ext w l).trans h.symm))
    exact .inr (k ((show q (p c) = (true,false) from Prod.ext w l).trans j.symm))
  rintro (rfl|rfl)
  · exact congrArg Prod.fst h
  exact congrArg Prod.fst j

theorem split (w : Fixed.Wheel G v Y) (a : Colorable G.edge) :
    ∃ μ, single Y μ ∧ extendsFirst (cut G v) μ := by
  obtain ⟨g,b⟩ := a
  obtain ⟨x,e,k⟩ := unique w b
  obtain ⟨i,rfl⟩ := seat_of w e
  obtain ⟨f,n,u⟩ := label _ _ (b _ _ e)
  refine ⟨first (f ∘ g),⟨i,?_⟩,f ∘ g,fun _ _ l p => b _ _ l.1 (n p),rfl⟩
  intro j
  refine (u _).trans ⟨fun t => ?_,fun r => .inr (by rw [r])⟩
  exact CutPath.rim_inj w (k _ (w.spoke j) (t.resolve_left (b _ _ (w.spoke j)).symm))

theorem fill (w : Fixed.Wheel G v Y) (t : single Y μ)
    (b : extendsFirst (cut G v) μ) : Colorable G.edge := by
  obtain ⟨i,t⟩ := t
  obtain ⟨g,a,rfl⟩ := b
  apply Reduction.restore a (k := (true,!(g (Y i)).2))
  intro x e k
  obtain ⟨j,rfl⟩ := seat_of w e
  have l : j = i := (t _).mp (congrArg Prod.fst k)
  subst j
  have r := congrArg Prod.snd k
  simp at r

end Xinghan.Joint.OneSeat
