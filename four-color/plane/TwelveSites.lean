import FiveSite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


def degreeFive (R : V → V → Prop) (S : Finset V) : Finset V :=
  S.filter (fun x => (friends R S x).card = 5)

lemma total_links [Fintype D] (h : Drawing G k R) (S : Finset V) :
    ∑ x ∈ S, (friends R S x).card ≤ Fintype.card D := by
  have each (x : V) (_hx : x ∈ S) :
      (friends R S x).card ≤ (Finset.univ.filter fun i => k i = x).card := by
    let B := Finset.univ.filter (fun i => k i = x)
    have sub : friends R S x ⊆ B.image (fun i => k (G.edge i)) := by
      intro y hy
      obtain ⟨i,hi,hj⟩ := h.edge x y (friend_mem.mp hy).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hj⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have q := Finset.sum_le_sum (s := S) (f:=fun x => (friends R S x).card)
    (g:=fun x => (Finset.univ.filter fun i => k i = x).card) each
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ S k] at q
  exact q.trans (Finset.card_filter_le _ _)

variable {S : Finset V}

theorem charge_budget (z : CriticalNet R S) :
    (∑ x ∈ S, (friends R S x).card) + 12 ≤ 6 * S.card := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  have hd := total_links h S
  have hn := node_bound z.simple h m z.names (fun a ha => by have := at_least_five z ha;omega)
  have hf := face_bound z.simple h m z.names
  have he := two_sides (simple_edge z.simple h m)
  have eu := G.evenGenus
  have q : Fintype.card (Side G) = fcard G.edge Set.univ := count_parts _
  rw [q] at he
  obtain ⟨x,hx,_⟩ := critical_five z
  obtain ⟨i,hi,j,hj,_⟩ := Finset.one_lt_card.mp (show 1 < (friends R S x).card from
    lt_of_lt_of_le (by decide : 1 < 5) (at_least_five z hx))
  obtain ⟨u,_⟩ := h.edge _ _ (friend_mem.mp hi).2
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have many : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink u⟩
  unfold EvenGenus eulerLhs eulerRhs at eu
  rw [show G.genus = 0 from h.planar] at eu
  omega

theorem twelve_sites (z : CriticalNet R S) :
    12 + (∑ x ∈ S, ((friends R S x).card - 6)) ≤ (degreeFive R S).card := by
  have e := charge_budget z
  have count (x : V) (hx : x ∈ S) :
      (friends R S x).card + (if (friends R S x).card = 5 then 1 else 0) =
        6 + ((friends R S x).card - 6) := by
    have h := at_least_five z hx
    split <;> omega
  have eq := Finset.sum_congr (s₁:=S) (s₂:=S) (f:=fun x =>
    (friends R S x).card + (if (friends R S x).card = 5 then 1 else 0))
    (g:=fun x => 6 + ((friends R S x).card - 6)) rfl count
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ←Finset.card_filter] at eq
  unfold degreeFive
  omega

end Xinghan.Plane
