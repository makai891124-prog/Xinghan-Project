import ThirteenComparePick

/-! 同一隐藏路径及其所有分叉共同使用同一个附着集合，不能为每条路径单独挑选落点。 -/

namespace Xinghan.Joint.Compare

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {t t' : Face V} {π : V → V}

variable {cost : Face V → Int} {ts : List (Face V)}

variable {P : Prop} {base : V}

theorem send_lands (G : Graph V) (J : V → Prop) (m : Seen fs base) (x : V) :
    Seen fs (sendTo G fs J base x) := by
  by_cases k : Seen fs x
  · rwa [send_fixed _ _ _ k]
  rw [sendTo,ite_eq_right k]
  by_cases p : ∃ i, attached G fs x i
  · exact (select_in J base (J x) p).1
  rwa [select_void _ _ _ p]

theorem direct (e : G.edge x y) (h : ¬Seen fs x) (k : Seen fs y) :
    attached G fs x y := ⟨k,x,G.symm e,.start h⟩

theorem send_both (e : G.edge x y) (h : ¬Seen fs x)
    (n : sendTo G fs J base x ≠ sendTo G fs J base y) :
    attached G fs x (sendTo G fs J base x) ∧ attached G fs x (sendTo G fs J base y) := by
  by_cases k : Seen fs y
  · have d := direct e h k
    rw [sendTo,ite_eq_right h,send_fixed G J base k]
    exact ⟨select_in _ _ _ ⟨y,d⟩,d⟩
  have t := attached.equal e h k
  unfold sendTo at *
  rw [ite_eq_right h,ite_eq_right k,←t] at n ⊢
  by_cases p : ∃ i, attached G fs x i
  · exact ⟨select_in _ _ _ p,select_in _ _ _ p⟩
  rw [select_void _ _ _ p,select_void _ _ _ p] at n
  exact (n rfl).elim

theorem fold_real (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (J : V → Prop) (m : Seen fs base) :
    retraction (cut G v) fs (sendTo (cut G v) fs J base) := by
  refine ⟨fun _ => send_fixed _ _ _,send_lands _ _ m,?_⟩
  intro a b e n
  by_cases h : Seen fs a
  · by_cases k : Seen fs b
    · rwa [send_fixed _ _ _ h,send_fixed _ _ _ k]
    obtain ⟨p,t⟩ := send_both ((cut G v).symm e) k n.symm
    exact (reduced_edge.mp (attached.clique w q t p n)).1
  obtain ⟨p,t⟩ := send_both e h n
  exact (reduced_edge.mp (attached.clique w q p t n)).1

end Xinghan.Joint.Compare
