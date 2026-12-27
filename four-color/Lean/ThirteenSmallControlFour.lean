import ThirteenSmallControlTrace

/-! 三个点上的二分图至多提供四个有向位置。 -/

namespace Xinghan.Joint.SmallControl

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split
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


variable {t r : Face V} {s₀ : List (Face V)}

def covered3 (J : V → Prop) := ∃ a b c, ∀ x, J x → x = a ∨ x = b ∨ x = c

def splitAt (G : Graph V) (J : V → Prop) (h : V → Bool) :=
  ∀ x y, G.edge x y → J x → J y → h x ≠ h y

theorem covered3.like (m : covered3 J) (h : V → Bool) :
    ∃ a b c, h a = h b ∧ ∀ x, J x → x = a ∨ x = b ∨ x = c := by
  obtain ⟨a,b,c,u⟩ := m
  by_cases e : h a = h b
  · exact ⟨a,b,c,e,u⟩
  by_cases p : h a = h c
  · exact ⟨a,c,b,p,fun x g => by have := u _ g; grind only⟩
  exact ⟨b,c,a,(Bool.eq_not_of_ne (Ne.symm e)).trans (Bool.eq_not_of_ne (Ne.symm p)).symm,
    fun x g => by have := u _ g; grind only⟩

theorem splitAt.four (q : splitAt G J h) (m : covered3 (fun i => Seen fs i ∧ J i)) (surf : Surface G.edge Y fs)
    (nd : (fs.flatMap sides).Nodup) :
    (Interface.trace fs (fun u => ¬J u)).length ≤ 4 := by
  obtain ⟨a,b,c,k,v⟩ := m.like h
  have sub : Interface.trace fs (fun u => ¬J u) ⊆ [(a,c),(c,a),(b,c),(c,b)] := by
    rintro ⟨x,y⟩ p
    obtain ⟨_,r,_,_,u,t⟩ := mem_belt.mp p
    have g := not_not.mp u
    have l := not_not.mp t
    have := q _ _ (read_cyclic surf r).2.1 g l
    have := v x ⟨⟨_,_,cyclic_next r⟩,g⟩
    have := v y ⟨⟨_,_,cyclic_next (cyclic_next r)⟩,l⟩
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
    grind only
  exact (trace_once _ nd).length_le_of_subset sub

theorem splitAt.no_triangle (q : splitAt G J h) (g : realFace G t) :
    ¬(J t.1 ∧ J t.2.1 ∧ J t.2.2) := by
  rintro ⟨a,b,c⟩
  have k := q _ _ g.1 a b
  have l := q _ _ g.2.1 b c
  exact q _ _ g.2.2 c a ((Bool.eq_not_of_ne l.symm).trans (Bool.eq_not_of_ne k).symm)

end Xinghan.Joint.SmallControl
