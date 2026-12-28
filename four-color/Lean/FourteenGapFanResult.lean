import FourteenGapFanOpen

/-! 从左侧最后一次报告到右侧首次报告，若两者在中间都不出现，相等恰好对应偶数步。 -/

namespace Xinghan.Joint.GapFan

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
open Xinghan.Joint.Reading (faithful)
variable {α β : L} {l' : List V}

theorem between (m : net G) (h : faithful G R p)
    (t : tri G x y a) (d : run G x a b l) (f : tri G x b z) (i : l ≠ [])
    (r : p (gap x y a) ∉ word p x a l) (s : p (gap x b z) ∉ word p x a l) :
    p (gap x y a) = p (gap x b z) ↔ l.length % 2 = 0 := by
  constructor
  · intro k
    apply (one m h t d rfl r).mp
    rw [k]
    exact (Reading.safe h _ _ _ f).2.1
  intro k
  have v := (back m h f d rfl s).mpr k
  have a₁ := (Reading.safe h _ _ _ t).1
  have b₁ := (Reading.safe h _ _ _ f).1
  cases d with
  | nil => exact False.elim (i rfl)
  | @cons a c b l n u =>
    have p₁ := on_page m h.1 n (show present G (gap x y a) from
      ⟨_,_,_,t,.inr (.inr (.inr rfl))⟩)
    have p₂ := on_page m h.1 n (show present G (gap x b z) from
      ⟨_,_,_,f,.inr (.inr (.inr rfl))⟩)
    have b₂ := (Reading.safe h _ _ _ t).2.2
    simp only [word,page,List.mem_cons,List.not_mem_nil,or_false] at r s p₁ p₂
    grind only

theorem no_skip (m : net G) (h : faithful G R p) (t : tri G x y a)
    (n : tri G x a b) (f : tri G x b z) (e : p (gap x y a) = p (gap x b z)) :
    p (gap x y a) = p (gap x a b) := by
  apply Classical.byContradiction
  intro k
  have q := (between m h t (.cons n (.nil _)) f (by simp)
    (by simp [word,k]) (by simp [word,← e,k])).mp e
  simp at q

theorem hub (m : Completion.scene G s v Y fs) :
    run G v (Y .p) (Y .p) [Y .q,Y .r,Y .s,Y .t,Y .p] := by
  have t (i) : tri G v (Y i) (Y (Xinghan.Shadow.next i)) :=
    ⟨m.wheel.spoke i,m.wheel.ring i,G.symm (m.wheel.spoke _)⟩
  exact .cons (t .p) (.cons (t .q) (.cons (t .r) (.cons (t .s) (.cons (t .t) (.nil _)))))

theorem central (m : Completion.scene G s v Y fs) : odd_at G v :=
  ⟨_,_,hub m,by simp⟩

end Xinghan.Joint.GapFan
