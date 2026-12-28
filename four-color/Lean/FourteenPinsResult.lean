import FourteenPinsRoot

/-! 原图一般命题归到任取一张三角形后，有一份无冲突的无界整数名称报告。 -/

namespace Xinghan.Joint.Pins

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
open Xinghan.Joint.Reading (faithful avoids)
variable {F : V → V → V → L} {α β : L}
open Xinghan.Joint.Vacancy (strand wants tag plain consistent represents)
variable {K : V → V → V → M} {γ δ : L}
variable {J : V → L → Prop}

theorem issue (m : net G) (t : tri G x y z) (a : Proper G.edge g) :
    ∃ B, test G x y z B := by
  let f := number (g x) (g y) (g z)
  let B (i j k : V) := f (record g (gap i j k))
  have h := (emitted (Vacancy.by_color a)).map f
  obtain ⟨i,j,k,l⟩ := labels (show [g x,g y,g z,record g (gap x y z)].Nodup from fourth a t)
  have p : plain G B := fun _ _ _ r => ⟨h (.swap r),h (.roll r)⟩
  have u : fills G B (pins x y z) (f ∘ g) := by
    refine ⟨?_,fun _ _ _ _ _ _ r q => same_page m h r q⟩
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact i
    · exact j
    exact k
  exact ⟨B,p,l,unique.mp (fun _ _ _ a b => (obey u a).symm.trans (obey u b))⟩

theorem fixed (m : net G) (t : tri G x y z) :
    Colorable G.edge ↔ ∃ B, test G x y z B := by
  refine ⟨fun ⟨_,a⟩ => issue m t a,?_⟩
  rintro ⟨B,e⟩
  have h := precise m (start t e) e.1 (unique.mpr e.2.2)
  exact (Wiring.equivalence m).mpr ⟨_,splits h.1 t (h.2 _ _ _ t)⟩

def goal := ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s → net G →
  ∀ x y z, tri G x y z → ∃ B, test G x y z B

theorem four_iff_pins : FourColor ↔ goal := by
  constructor
  · exact fun h V G s a b m _ _ _ t => (fixed m t).mp (h V G s a b)
  intro h
  apply four_iff_free.mpr
  intro V G s a b m
  obtain ⟨x,y,z,t⟩ := m.start
  exact (Wiring.equivalence m).mp ((fixed m t).mpr (h V G s a b m _ _ _ t))

end Xinghan.Joint.Pins
