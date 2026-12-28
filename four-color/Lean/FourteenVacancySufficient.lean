import FourteenVacancyField

/-! 给任意字母表的面报告寻找着色，要求保留任意两面间相等与不同的全部信息。 -/

namespace Xinghan.Joint.Vacancy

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

def represents (G : Graph V) (F : V → V → V → L) (g : V → Color) :=
  Proper G.edge g ∧ ∀ x y z a b c, tri G x y z → tri G a b c →
    (F x y z = F a b c ↔ record g (gap x y z) = record g (gap a b c))

def valid (G : Graph V) (F : V → V → V → L) :=
  plain G F ∧ consistent G F ∧ avoids_own G F ∧ root G F

theorem sufficient (m : net G) (u : valid G F) :
    faithful G (changed G F) (read G F) := by
  obtain ⟨p,h,j,x,y,z,t,r,s,k⟩ := u
  have i : (page (read G F) x y z).Nodup := by
    have α := different m p h j t r
    have β := different m p h j t.roll s
    have γ := different m p h j t.roll.roll k
    have a := avoids p h j _ _ _ t
    simp only [read,vertex,gap] at a
    simp [page,vertex,gap,read,α,β,γ.symm,a.1,a.2.1,a.2.2]
  have w := compatible p h
  exact ⟨w,fun _ _ _ n => (same_page m w t n).nodup i⟩

theorem actual (k : realizes G R g) : faithful G R (record g) :=
  ⟨emitted k,fun _ _ _ t => fourth k.1 t⟩

theorem recover (m : net G) (h : faithful G (changed G F) (read G F)) :
    ∃ g, represents G F g := by
  obtain ⟨x,y,z,t⟩ := m.start
  obtain ⟨g,k⟩ := decode m (splits h.1 t (h.2 _ _ _ t))
  refine ⟨g,k.1,fun i j u a b c r l => ?_⟩
  have p : present G (gap i j u) := ⟨i,j,u,r,.inr (.inr (.inr rfl))⟩
  have q : present G (gap a b c) := ⟨a,b,c,l,.inr (.inr (.inr rfl))⟩
  rw [Reading.equality m (actual k) p q,← Reading.equality m h p q]
  exact ⟨fun u => congrArg Sum.inl u, fun u => Sum.inl.inj u⟩

theorem cap (m : net G) (p : plain G F) (h : consistent G F) {l : List L} (n : l.Nodup)
    (k : ∀ i ∈ l, ∃ a b c, tri G a b c ∧ F a b c = i) : l.length ≤ 4 := by
  let f : L → Sum L (V → Prop) := Sum.inl
  have r : (l.map f).Nodup := List.pairwise_map.mpr (n.imp (fun u e => u (Sum.inl.inj e)))
  rw [← List.length_map (f:=f)]
  apply ceiling m (compatible p h) r
  intro i e
  obtain ⟨j,l,rfl⟩ := List.mem_map.mp e
  obtain ⟨a,b,c,t,rfl⟩ := k _ l
  exact ⟨gap a b c,⟨a,b,c,t,.inr (.inr (.inr rfl))⟩,rfl⟩

end Xinghan.Joint.Vacancy
