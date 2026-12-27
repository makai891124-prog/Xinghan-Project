import ThirteenOrderStrip

/-! 以两个公共点为端点的任意两列逐位配对。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {F L R : Bool → V → Prop} {i : Bool}

def Together (G : Graph V) (F L R : Bool → V → Prop) (a b : V) :=
  ∃ i, L i a ∧ R i b ∧ Walk G.edge (F i) a b

theorem Strip.last (p : Strip G L i a l z) : ∃ k, L k z := by
  induction p with
  | stop h => exact ⟨_,h⟩
  | step _ _ _ _ ih => exact ih

theorem Bands.same (m : Bands G x y F L R) (h : L i a) (k : ∃ j, R j a) : R i a := by
  obtain ⟨j,t⟩ := k
  by_cases e : j = i
  · exact e ▸ t
  rw [Bool.eq_not_of_ne e] at t
  exact (m.split _ _ (m.inside h) (m.swap.inside t)).elim

theorem Bands.not_short (m : Bands G x y F L R) (h : L i a)
    (g : Strip G R i b (d :: s) a) (p : Walk G.edge (F i) a b) : False := by
  have eq := m.swap.unique (m.same h g.last) g.first p
  cases g with
  | step _ _ no t => exact no (eq ▸ t.last_mem)

inductive Parallel (T : V → V → Prop) : List V → List V → Prop where
  | nil : Parallel T [] []
  | cons {a b : V} {l s : List V} :
      T a b → Parallel T l s → Parallel T (a :: l) (b :: s)

theorem Bands.align (m : Bands G x y F L R) (f : Strip G L i a l z)
    (g : Strip G R i b s z) (p : Walk G.edge (F i) a b) :
    Parallel (Together G F L R) (a :: l) (b :: s) := by
  induction f generalizing b s with
  | stop h =>
    have head : Together G F L R _ _ := ⟨_,h,g.first,p⟩
    cases s with
    | nil => exact .cons head .nil
    | cons => exact (m.not_short h g p).elim
  | step h ac left f ih =>
    have head : Together G F L R _ _ := ⟨_,h,g.first,p⟩
    cases g with
    | stop k => exact (m.swap.not_short k (.step h ac left f) (reverse_walk p)).elim
    | step k bd right g => exact .cons head (ih g (m.meet h k p f g ac bd left right))

theorem Bands.align_shared (m : Bands G x y F L R) (f : Strip G L i a l z)
    (g : Strip G R i a s z) : Parallel (Together G F L R) (a :: l) (a :: s) :=
  m.align f g (.start (m.inside f.first))

end Xinghan.Joint.Ordered
