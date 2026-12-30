import JoinMatchingGoal
import Mathlib.Combinatorics.SimpleGraph.Tutte

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {V : Type} {K : SimpleGraph V} {T : Set V} {i j : V}


abbrev restNet (K : SimpleGraph V) (T : Set V) := (⊤ : K.Subgraph).deleteVerts T

abbrev OddPart (K : SimpleGraph V) (T : Set V) :=
  ↥((restNet K T).coe.oddComponents)

def members (B : OddPart K T) : Set V := Subtype.val '' B.val.supp

lemma members_odd (B : OddPart K T) : Odd (members B).ncard := by
  rw [members,Set.ncard_image_of_injective _ Subtype.val_injective]
  exact B.property

lemma outside {B : OddPart K T} (h : i ∈ members B) : i ∉ T := by
  obtain ⟨x,_,rfl⟩ := h
  exact x.property.2

lemma no_share {A B : OddPart K T} (p : i ∈ members A) (q : i ∈ members B) :
    A = B := by
  obtain ⟨x,hx,rfl⟩ := p
  obtain ⟨y,hy,e⟩ := q
  obtain rfl := Subtype.val_injective e
  exact Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx hy)

lemma adjacent_mem {B : OddPart K T} (h : i ∈ members B) (e : K.Adj i j)
    (t : j ∉ T) : j ∈ members B := by
  obtain ⟨x,hx,rfl⟩ := h
  let y : (restNet K T).verts := ⟨j,Set.mem_univ _,t⟩
  have a : (restNet K T).coe.Adj x y :=
    SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨x.property.1,x.property.2,y.property.1,y.property.2,e⟩
  refine ⟨y,(B.val.mem_supp_iff y).mpr ?_,rfl⟩
  exact (SimpleGraph.ConnectedComponent.sound a.reachable).symm.trans
    ((B.val.mem_supp_iff x).mp hx)

variable [Fintype V]

lemma part_count (K : SimpleGraph V) (T : Set V) :
    Fintype.card (OddPart K T) = (restNet K T).coe.oddComponents.ncard :=
  Set.fintypeCard_eq_ncard _

lemma part_parity (K : SimpleGraph V) (T : Set V) :
    Odd (Fintype.card (OddPart K T)) ↔ Odd (Tᶜ).ncard := by
  rw [part_count,SimpleGraph.odd_ncard_oddComponents,Nat.card_coe_set_eq]
  simp [restNet,SimpleGraph.Subgraph.verts_top,Set.compl_eq_univ_sdiff]

end Pairing

end Xinghan.Plane
