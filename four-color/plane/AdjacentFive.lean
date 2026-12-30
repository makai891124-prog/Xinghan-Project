import PentWeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

variable {i a b : V}

theorem centred_wheel (z : CriticalNet R S) (hx : x ∈ degreeFive R S)
    (u : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) :
    ∃ y : Seat → V, Fixed.Wheel (asGraph z.simple) x y ∧ y q = i ∧
      (y p = a ∧ y r = b ∨ y p = b ∧ y r = a) := by
  have w := local_ring z hx
  have friend {j} (t : R x j) : j ∈ friends R S x := friend_mem.mpr ⟨(z.names _ _ t).2,t⟩
  obtain ⟨v,c,d,e,eq,iv,vc,cd,de,ei,ic,_,_,di,_⟩ := rim_order w (friend u.xi)
  have hit {j : V} (t : R x j) (r : R i j) : e = j ∨ v = j := by
    have l := friend t
    rw [eq] at l
    simp only [Finset.mem_insert,Finset.mem_singleton] at l
    rcases l with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (z.simple.diff _ _ r rfl)
    · exact .inr rfl
    · exact False.elim (ic r)
    · exact False.elim (di (z.simple.back _ _ r))
    · exact .inl rfl
  have same : [e,i,v,c,d].toFinset = friends R S x := by
    rw [eq]
    ext j
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have nd : [e,i,v,c,d].Nodup := by
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=([e,i,v,c,d] : Multiset V))).mp
      (show [e,i,v,c,d].toFinset.card = [e,i,v,c,d].length from (congrArg Finset.card same).trans w.size)
  refine ⟨seats e i v c d,⟨drawing_planar z.drawn,⟨nd,?_⟩,?_⟩,rfl,?_⟩
  · intro j
    change j ∈ [e,i,v,c,d] ↔ R x j
    rw [←List.mem_toFinset,same,friend_mem]
    exact ⟨And.right,fun t => ⟨(z.names _ _ t).2,t⟩⟩
  · intro j
    cases j
    · exact ei
    · exact iv
    · exact vc
    · exact cd
    · exact de
  · change (e = a ∧ v = b ∨ e = b ∧ v = a)
    rcases hit u.xa u.ia with g|g <;> rcases hit u.xb u.ib with t|t
    · exact False.elim (ne (g.symm.trans t))
    · exact .inl ⟨g,t⟩
    · exact .inr ⟨t,g⟩
    · exact False.elim (ne (g.symm.trans t))

variable [Fintype V]

theorem fifth_weight (z : CriticalNet R S) (hx : x ∈ degreeFive R S)
    (u : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) :
    (everyRecord (asGraph z.simple) x).card =
      5 * edgeWeight (asGraph z.simple) x i a b := by
  obtain ⟨y,k,eq,h⟩ := centred_wheel z hx u ne
  rw [uniform_edge k (fun h => z.failure (palette_iff.mpr h)),eq]
  rcases h with ⟨p,r⟩|⟨p,r⟩
  · rw [p,r]
  · rw [p,r,weight_order]

omit [Fintype V] in
lemma flip_shared (u : Shared A x i a b) : Shared A i x a b :=
  ⟨A.symm u.xi,u.ia,u.ib,u.xa,u.xb⟩

theorem adjacent_five (z : CriticalNet R S) (hx : x ∈ degreeFive R S)
    (hi : i ∈ degreeFive R S) (u : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) :
    (everyRecord (asGraph z.simple) x).card = (everyRecord (asGraph z.simple) i).card := by
  rw [fifth_weight z hx u ne,fifth_weight z hi (flip_shared u) ne,common_weight u]

end Xinghan.Plane
