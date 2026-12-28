import FourteenNineSignsBound

/-! 固定乙的逐面净和，即使允许全部顶点重填、五圈也全部改色，五个正面仍使圈上出现四个不同余数。 -/

namespace Xinghan.Joint.NineSigns

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream


open Xinghan.Joint.ExchangeDisk
open Xinghan.Joint.ExchangeDisk.Point
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.CommonEdge (fromPanel)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.SquareStep (feeds narrow label small centered)
open Xinghan.Joint.FrozenRoutes (code)
variable {g : Point → Color} {F : Point → Point → Int}

theorem residues (a : five (fromPanel g)) :
    (code g T - code g P) % 4 = 1 ∧
    (code g Q - code g P) % 4 = 2 ∧ (code g S - code g P) % 4 = 3 := by
  obtain ⟨t,p,q,s⟩ := forced a
  change centered (code g) T P = 1 at t
  change 0 ≤ centered (code g) P Q at p
  change 0 ≤ centered (code g) S Q at q
  change 0 ≤ centered (code g) S T at s
  have e := a.bound S Q ⟨.inl .eSQ,by simp⟩
  change small (centered (code g) S Q) at e
  unfold small at e
  unfold centered at *
  omega

theorem diff {x y z : Int} (e : (x - z) % 4 = (y - z) % 4) : (x - y) % 4 = 0 := by
  rw [show x-y = (x-z) - (y-z) by omega,Int.sub_emod,e,Int.sub_self]
  rfl

theorem block (a : Proper graph.edge g) : ¬same (initial true) g := by
  intro r
  have e := extract (fun _ _ h => a _ _ h.1) r
  obtain ⟨t,q,s⟩ := residues e
  have l : Proper graph.edge (Prod.swap ∘ g) := fun _ _ e u => a _ _ e (congrArg Prod.swap u)
  have d (x : Point) (e : listed O x) : (code g x - code g O) % 4 ≠ 0 :=
    SquareStep.separated l (.inl e)
  have p := d _ .eOP
  have b := d _ .eOT
  have i := d _ .eOQ
  have j := d _ .eOS
  have u : (code g O - code g P) % 4 ≠ 2 := fun h => i (diff (q.trans h.symm))
  have w : (code g O - code g P) % 4 ≠ 1 := fun h => b (diff (t.trans h.symm))
  have z : (code g O - code g P) % 4 ≠ 3 := fun h => j (diff (s.trans h.symm))
  omega

theorem contrast :
    (∀ i, initial false (rim i) = initial true (rim i)) ∧
    (∃ g, Proper graph.edge g ∧ same (initial false) g ∧ feeds rim .q (fromPanel g)) ∧
    ¬∃ g, Proper graph.edge g ∧ same (initial true) g := by
  exact ⟨fun i => by cases i <;> rfl,⟨answer,finished,preserves,adjacent⟩,
    fun ⟨_,a,t⟩ => block a t⟩

end Xinghan.Joint.NineSigns
