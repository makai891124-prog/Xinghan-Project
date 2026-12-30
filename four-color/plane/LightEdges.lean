import ThreeSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

def LightAt (R : V → V → Prop) (S : Finset V) (x i : V) :=
  x ∈ degreeFive R S ∧ R x i ∧
    (i ∈ degreeFive R S ∨
      (i ∈ degreeSix R S ∧ (∃ j ∈ degreeSix R S, R x j ∧ R i j) ∧
        3 ≤ (friends R (degreeSix R S) x).card))

theorem light_edge (z : CriticalNet R S) (hx : x ∈ quietFive R S) : ∃ i, LightAt R S x i := by
  have h := (Finset.mem_sdiff.mp hx).1
  rcases three_medium z hx with ⟨i,hi,e⟩|d
  · exact ⟨i,h,e,.inl hi⟩
  have t : ¬ ApartWithin R (friends R (degreeSix R S) x) := by
    intro a
    have u : degreeSix R S ⊆ S := Finset.filter_subset _ _
    have q := (local_ring z h).void _ (friends_subset R u x) a
    omega
  unfold ApartWithin at t
  push Not at t
  obtain ⟨i,mi,j,mj,e⟩ := t
  obtain ⟨ci,xi⟩ := friend_mem.mp mi
  obtain ⟨cj,xj⟩ := friend_mem.mp mj
  exact ⟨i,h,xi,.inr ⟨ci,⟨j,cj,xj,e⟩,d⟩⟩

theorem light_centres (z : CriticalNet R S) :
    12 ≤ (S.filter fun x => ∃ i, LightAt R S x i).card := by
  refine (twelve_quiet z).trans (Finset.card_le_card ?_)
  intro x hx
  exact Finset.mem_filter.mpr ⟨degree_sub R S (Finset.mem_sdiff.mp hx).1,light_edge z hx⟩

theorem light_corners (z : CriticalNet R S) (e : LightAt R S x i) :
    ∃ a b, Shared (asGraph z.simple) x i a b ∧ a ≠ b := by
  have t : i ∈ friends R S x := friend_mem.mpr ⟨(z.names _ _ e.2.1).2,e.2.1⟩
  obtain ⟨a,b,m,l⟩ := Finset.card_eq_two.mp (split_ring (local_ring z e.1) t).1
  obtain ⟨p,u⟩ := friend_mem.mp (show a ∈ friends R (friends R S x) i by rw [l];simp)
  obtain ⟨q,v⟩ := friend_mem.mp (show b ∈ friends R (friends R S x) i by rw [l];simp)
  exact ⟨a,b,⟨e.2.1,(friend_mem.mp p).2,(friend_mem.mp q).2,u,v⟩,m⟩

end Xinghan.Plane
