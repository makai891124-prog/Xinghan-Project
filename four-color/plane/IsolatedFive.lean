import CountContacts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

lemma degree_sub (R : V → V → Prop) (S : Finset V) : degreeFive R S ⊆ S :=
  Finset.filter_subset _ _

/-- Every five-neighbour requires two different positions next to it.
    If these five-neighbours are independent, each such position is
    outside their set and can be used at most twice. -/
theorem half_neighbours (z : CriticalNet R S) (sub5 : K ⊆ degreeFive R S)
    (ap : ApartWithin R K)
    (x : V) : 2 * (friends R K x).card ≤ (friends R S x).card := by
  let A := friends R K x
  let B := friends R S x \ A
  have sub : A ⊆ friends R S x := friends_subset R (sub5.trans (degree_sub R S)) _
  have bs : B ⊆ friends R S x := Finset.sdiff_subset
  have one (i : V) (hi : i ∈ A) : (friends R B i).card = 2 := by
    obtain ⟨m,e⟩ := friend_mem.mp hi
    have t : x ∈ friends R S i :=
      friend_mem.mpr ⟨(z.names _ _ e).1,z.simple.back _ _ e⟩
    have eq : friends R B i = friends R (friends R S x) i := by
      apply Finset.Subset.antisymm (friends_subset R bs i)
      intro j hj
      obtain ⟨h,w⟩ := friend_mem.mp hj
      have nj : j ∉ A := fun u => ap i m j (friend_mem.mp u).1 w
      exact friend_mem.mpr ⟨Finset.mem_sdiff.mpr ⟨h,nj⟩,w⟩
    rw [eq,swap_common R S x i]
    exact (split_ring (local_ring z (sub5 m)) t).1
  have two (j : V) (hj : j ∈ B) : (friends R A j).card ≤ 2 :=
    (Finset.card_le_card (friends_subset R sub j)).trans
      (contact_bound z (friend_mem.mp (bs hj)).2)
  have a := Finset.sum_const_nat one
  have b := Finset.sum_le_sum (g:=fun _ => 2) two
  rw [←across_count z.simple A B,a,Finset.sum_const,smul_eq_mul] at b
  have u : B.card + A.card = (friends R S x).card :=
    Finset.card_sdiff_add_card_eq_card sub
  change 2 * A.card ≤ _
  omega

def largeSites (R : V → V → Prop) (S : Finset V) :=
  S.filter fun x => 7 ≤ (friends R S x).card

lemma high_charge (z : CriticalNet R S) (sub5 : K ⊆ degreeFive R S)
    (ap : ApartWithin R K)
    (i : V) (hi : i ∈ largeSites R S) :
    (friends R K i).card ≤ 3 * ((friends R S i).card - 6) := by
  have c := half_neighbours z sub5 ap i
  have d := (Finset.mem_filter.mp hi).2
  omega

end Xinghan.Plane
