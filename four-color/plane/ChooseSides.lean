import FarSlots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

theorem choose_twins (z : CriticalNet R S) (w : LightAt R S x i) :
    ∃ a b c d e h l, TwinSides R x i a b c d e h l := by
  have xi := w.2.1
  have g := local_ring z w.1
  have near : i ∈ friends R S x := friend_mem.mpr ⟨(z.names _ _ xi).2,xi⟩
  obtain ⟨b,c,d,a,m,ib,bc,cd,da,ai,ic,bd,_,di,ab⟩ := rim_order g near
  have all (j : V) : R x j ↔ j = i ∨ j = b ∨ j = c ∨ j = d ∨ j = a := by
    have t : R x j ↔ j ∈ friends R S x :=
      ⟨fun u => friend_mem.mpr ⟨(z.names _ _ u).2,u⟩,fun u => (friend_mem.mp u).2⟩
    rw [t,m]
    simp only [Finset.mem_insert,Finset.mem_singleton]
  have xa := (all a).mpr (.inr (.inr (.inr (.inr rfl))))
  have xb := (all b).mpr (.inr (.inl rfl))
  have xc := (all c).mpr (.inr (.inr (.inl rfl)))
  have xd := (all d).mpr (.inr (.inr (.inr (.inl rfl))))
  have ia := z.simple.back _ _ ai
  have ne : a ≠ b := fun q => bd (q ▸ z.simple.back _ _ da)
  have u : Shared (asGraph z.simple) x i a b := ⟨xi,xa,xb,ia,ib⟩
  obtain ⟨e,h,l,k⟩ := far_slots z w u ne
  have ci : c ≠ i := fun q => di (q ▸ z.simple.back _ _ cd)
  have ni : d ≠ i := fun q => ic (q ▸ z.simple.back _ _ cd)
  refine ⟨a,b,c,d,e,h,l,⟨xi,xa,xb,ia,ib,ab,k.ie,k.ih,k.eh,k.left,k.right⟩,
    xc,xd,ci,ni,bc,cd,da,k.il,k.rest,k.el,k.hl,?_,k.east⟩
  intro j t
  have r := (all j).mp t
  tauto

theorem twelve_twins (z : CriticalNet R S) :
    12 ≤ (S.filter fun x => ∃ i a b c d e h l, LightAt R S x i ∧
      TwinSides R x i a b c d e h l ∧
      (∃ f, exteriorRow R x i a b e h f) ∧
      ∀ f, exteriorRow R x i a b e h f → sameUnordered f c d e l).card := by
  refine (light_centres z).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨m,i,t⟩ := Finset.mem_filter.mp hx
  obtain ⟨a,b,c,d,e,h,l,k⟩ := choose_twins z t
  refine Finset.mem_filter.mpr ⟨m,i,a,b,c,d,e,h,l,t,k,two_joins_colour z k.toTwoJoins,?_⟩
  exact fun _ v => forced_pair z.simple z.names k v (critical_graph z).bad

end Xinghan.Plane
