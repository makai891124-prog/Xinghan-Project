import FourteenVacancyResult

/-! 任取四处互异的报告，唯一性就够了。这里不再预设避让或自由簇分离。 -/

namespace Xinghan.Joint.FourReports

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

theorem fill {d e : List L} (n : d.Nodup) (h : d ⊆ e) (l : d.length = e.length) :
    e.Perm d := by
  induction d generalizing e with
  | nil => rw [List.eq_nil_of_length_eq_zero l.symm]
  | cons a d ih =>
    obtain ⟨k,u⟩ := List.nodup_cons.mp n
    have i := h (List.mem_cons_self (a:=a) (l:=d))
    apply (List.perm_cons_erase i).trans
    apply List.Perm.cons
    apply ih u
    · intro b j
      have ne : b ≠ a := by rintro rfl; exact k j
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons.mpr (.inr j)))
    rw [List.length_erase_of_mem i,← l]
    rfl

def four (G : Graph V) (F : V → V → V → L) :=
  ∃ l : List L, l.Nodup ∧ l.length = 4 ∧
    ∀ i ∈ l, ∃ a b c, tri G a b c ∧ F a b c = i

theorem full (m : net G) (p : plain G F) (h : consistent G F)
    (k : four G F) :
    faithful G (Vacancy.changed G F) (Vacancy.read G F) := by
  have u := Vacancy.compatible p h
  obtain ⟨l,n,j,a⟩ := k
  let f : L → Sum L (V → Prop) := Sum.inl
  have r : (l.map f).Nodup := List.pairwise_map.mpr (n.imp (fun u e => u (Sum.inl.inj e)))
  refine ⟨u,fun x y z t => ?_⟩
  have v : l.map f ⊆ page (Vacancy.read G F) x y z := by
    intro i e
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp e
    obtain ⟨b,c,d,o,rfl⟩ := a _ g
    exact on_page m u t (show present G (gap b c d) from ⟨_,_,_,o,.inr (.inr (.inr rfl))⟩)
  exact (fill r v (by rw [List.length_map,j]; rfl)).nodup_iff.mpr r

theorem exact (m : net G) (k : four G F) :
    (plain G F ∧ consistent G F) ↔ ∃ g, represents G F g := by
  constructor
  · exact fun ⟨p,h⟩ => Vacancy.recover m (full m p h k)
  rintro ⟨_,a⟩
  have u := Vacancy.required m a
  exact ⟨u.1,u.2.1⟩

end Xinghan.Joint.FourReports
