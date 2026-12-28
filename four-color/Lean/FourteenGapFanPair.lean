import FourteenGapFanOdd

/-! 两个相邻的奇扇心把全部四种报告都露出来，连预先选定的三个顶点名字也可撤掉。 -/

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

def odd_at (G : Graph V) (x : V) :=
  ∃ a l, run G x a a l ∧ l.length % 2 = 1

theorem appears (h : α ∈ word p x a l) (d : run G x a b l) :
    ∃ i j, tri G x i j ∧ p (gap x i j) = α := by
  induction d with
  | nil => simp [word] at h
  | cons n _ ih =>
    rw [word,List.mem_cons] at h
    rcases h with e|e
    · exact ⟨_,_,n,e.symm⟩
    exact ih e

theorem show_all (m : net G) (h : faithful G R p) (t : tri G u v w)
    (d : odd_at G x) (k : α ∈ page p u v w) (j : p (vertex x) ≠ α) :
    Reading.visible G p α := by
  obtain ⟨a,l,f,n⟩ := d
  obtain ⟨b,c,r,q⟩ := appears ((required m h t f n k).mpr j) f
  exact ⟨_,_,_,r,q⟩

theorem four (m : net G) (h : faithful G R p) (e : G.edge x y)
    (d : odd_at G x) (f : odd_at G y) : FourReports.four G (fun a b c => p (gap a b c)) := by
  obtain ⟨z,t⟩ := m.cover _ _ e
  have n := h.2 _ _ _ t
  refine ⟨page p x y z,n,rfl,fun i k => ?_⟩
  by_cases j : p (vertex x) = i
  · have u : p (vertex y) ≠ i := by
      rw [← j]
      exact fun b => (List.nodup_cons.mp n).1 (List.mem_cons.mpr (.inl b.symm))
    exact show_all m h t f k u
  exact show_all m h t d k j

def unpinned (G : Graph V) :=
  ∃ (L : Type) (F : V → V → V → L), Vacancy.plain G F ∧
    Vacancy.consistent G F ∧ FourReports.four G F

theorem no_pins (m : net G) (e : G.edge x y) (d : odd_at G x) (f : odd_at G y) :
    Colorable G.edge ↔ unpinned G := by
  constructor
  · rintro ⟨g,a⟩
    have h := Vacancy.actual (Vacancy.by_color a)
    have k := Vacancy.required m (Vacancy.readout a)
    exact ⟨_,_,k.1,k.2.1,four m h e d f⟩
  rintro ⟨_,_,r,i,k⟩
  obtain ⟨g,a⟩ := (FourReports.exact m k).mp ⟨r,i⟩
  exact ⟨g,a.1⟩

end Xinghan.Joint.GapFan
