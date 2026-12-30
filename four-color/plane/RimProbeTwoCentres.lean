import RimProbeOtherSide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {Q : V → V → Prop} {r s h₀ : V}

theorem both_centres (z : CriticalNet R S) (t : exactFence R S K) (c : separatedBy R S K) :
    ∃ x ∉ K, ∃ y ∉ K, x ≠ y ∧ ∃ L, Neighbours L ∧ Drawn L ∧
      (∀ i ∈ K, L x i ∧ L y i) ∧ ∀ i ∈ K, ∀ j ∈ K, R i j → L i j := by
  obtain ⟨U,a,u,v,p⟩ := c
  let W := S \ (U ∪ K)
  obtain ⟨b,w⟩ := opposite_part a u
  obtain ⟨x,hx,Q,f,g,m,h,k⟩ := extra_gather t a u v p z.simple z.drawn z.names
    (fun _ _ _ e => e)
  have off (i) (hi : i ∈ K) : i ∉ U ∧ i ∉ W :=
    ⟨fun s => (Finset.mem_sdiff.mp (a s)).2 hi,fun s => (Finset.mem_sdiff.mp (b s)).2 hi⟩
  have dis (i) (hi : i ∈ W) (hj : i ∈ U) : False :=
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hj)
  have d := complement_fence z p
  have same (i) (hi : i ∈ W) (j) (e : R i j) : Q i j := by
    apply k
    refine ⟨e,dis _ hi,fun s => ?_⟩
    exact (off _ (d _ hi _ (fun r => dis _ r s) e)).1 s
  obtain ⟨y,hy,L,l,r,_,e,j⟩ := extra_gather t b v w d f g m same
  have x0 : x ∉ W := fun r => dis _ r hx
  exact ⟨x,(Finset.mem_sdiff.mp (a hx)).2,y,(Finset.mem_sdiff.mp (b hy)).2,
    fun q => x0 (q.symm ▸ hy),L,l,r,fun i s => ⟨j _ _ ⟨h _ s,x0,(off _ s).2⟩,e _ s⟩,
    fun i s a b q => j _ _ ⟨k _ _ ⟨q,(off _ s).1,(off _ b).1⟩,(off _ s).2,(off _ b).2⟩⟩

theorem separator_no_three (z : CriticalNet R S) (t : exactFence R S K)
    (c : separatedBy R S K) (u : x ∈ K) :
    (friends R K x).card ≤ 2 := by
  by_contra wrong
  obtain ⟨a,ha,b,hb,d,Q,f,g,p,q⟩ := both_centres z t c
  obtain ⟨v,m,w,n,y,h,vw,vy,wy⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge wrong)
  have av : a ≠ x := fun e => ha (e.symm ▸ u)
  have bv : b ≠ x := fun e => hb (e.symm ▸ u)
  apply exclude_bipartite (U:={a,b,x}) (W:={v,w,y}) f g
    (by simp [d,av,bv]) (by simp [vw,vy,wy])
  intro i r j s
  have k : j ∈ friends R K x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl|rfl <;> assumption
  obtain ⟨v,e⟩ := friend_mem.mp k
  simp only [Finset.mem_insert,Finset.mem_singleton] at r
  rcases r with rfl|rfl|rfl
  · exact (p _ v).1
  · exact (p _ v).2
  exact q _ u _ v e

end Frontier

end Xinghan.Plane
