import ThirteenSupportResult

/-! 沿接触同一层的边传递面标记。 -/

namespace Xinghan.Joint.Linkage

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support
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


variable {D₀ : Face V → Prop} {t r : Face V}

def coherent (fs : List (Face V)) (A : V → Prop) (D₀ : Face V → Prop) :=
  ∀ t ∈ fs, D₀ t → ∀ x y, A x → uses t x y → ∀ r ∈ fs, uses r x y → D₀ r

theorem coherent.complement (q : coherent fs A D₀) :
    coherent fs A (fun t => ¬D₀ t) :=
  fun _ m d _ _ a h _ n k b => d (q _ n b _ _ a k _ m h)

theorem coherent.full (q : coherent fs A D₀) (m : t ∈ fs) (d : D₀ t)
    (a : A x) (e : uses t x y) :
    flow ((Support.take fs D₀).flatMap sides) x y = flow (fs.flatMap sides) x y := by
  have zero : flow ((prune fs D₀).flatMap sides) x y = 0 :=
    vacuous fun _ v h => (in_prune.mp v).2 (q _ m d _ _ a e _ (in_prune.mp v).1 h)
  rw [combined fs D₀,zero,Int.add_zero]

theorem coherent.hit (q : coherent fs A D₀) (a : A x)
    (h : flow ((Support.take fs D₀).flatMap sides) x y ≠ 0) :
    flow (fs.flatMap sides) x y ≠ 0 := by
  obtain ⟨t,u,g⟩ := nonzero_uses h
  obtain ⟨m,d⟩ := belongs.mp u
  exact fun e => h ((q.full m d a g).trans e)

theorem coherent.empty (q : coherent fs A D₀) (m : minimalFlow fs)
    (ok : ∀ t ∈ fs, realFace G t) (f : forest G (fun i => ¬A i))
    (n : ∀ x y, A x → flow ((Support.take fs D₀).flatMap sides) x y = 0) :
    ∀ t ∈ fs, ¬D₀ t := by
  apply carry.none m ok f
  intro t b c x y u h
  exact ⟨(q.full b c u h).symm.trans (n x y u),q _ b c _ _ u h⟩

end Xinghan.Joint.Linkage
