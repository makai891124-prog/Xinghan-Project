import AdjacentFive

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
variable [Fintype V]

variable {a b c d e u : V}

theorem coupled_five (z : CriticalNet R S) (hx : x ∈ degreeFive R S)
    (ha : a ∈ degreeFive R S) (h : R x a) :
    (everyRecord (asGraph z.simple) x).card = (everyRecord (asGraph z.simple) a).card := by
  have w := local_ring z hx
  obtain ⟨i,j,d,eq⟩ := Finset.card_eq_two.mp
    (split_ring w (friend_mem.mpr ⟨(z.names _ _ h).2,h⟩)).1
  have v : i ∈ friends R (friends R S x) a := by rw [eq];simp
  have p : j ∈ friends R (friends R S x) a := by rw [eq];simp
  obtain ⟨v1,v2⟩ := friend_mem.mp v
  obtain ⟨p1,p2⟩ := friend_mem.mp p
  exact adjacent_five z hx ha ⟨h,(friend_mem.mp v1).2,(friend_mem.mp p1).2,v2,p2⟩ d

omit [Fintype V] in
lemma sides_apart (h : SixWheel A x a b c d e u) : u ≠ b := by
  have skip := (List.nodup_cons.mp (List.nodup_cons.mp h.rim.1).2).1
  exact fun t => skip (by rw [t];simp)

lemma six_to_five (z : CriticalNet R S) (h : SixWheel (asGraph z.simple) x a b c d e u)
    (ha : a ∈ degreeFive R S) :
    (everyRecord (asGraph z.simple) a).card =
      5 * edgeWeight (asGraph z.simple) x a u b := by
  rw [fifth_weight z ha (flip_shared (common_hex h)) (sides_apart h),common_weight (common_hex h)]

theorem four_across (z : CriticalNet R S) (h : SixWheel (asGraph z.simple) x a b c d e u)
    (ha : a ∈ degreeFive R S) (hb : b ∈ degreeFive R S)
    (hd : d ∈ degreeFive R S) (he : e ∈ degreeFive R S) :
    (everyRecord (asGraph z.simple) a).card = (everyRecord (asGraph z.simple) d).card ∧
    edgeWeight (asGraph z.simple) x c b d = edgeWeight (asGraph z.simple) x u e a := by
  have hh := turn_hex h
  have opp := turn_hex (turn_hex hh)
  have bad : ¬ Boundary.Colorable (asGraph z.simple).edge := fun t => z.failure (palette_iff.mpr t)
  have f := six_flow h bad
  have g := six_flow hh bad
  have q := coupled_five z ha hb h.ab.1
  have r := coupled_five z hd he h.de.1
  have qa := six_to_five z h ha
  have qb := six_to_five z hh hb
  have qd := six_to_five z opp hd
  have qe := six_to_five z (turn_hex opp) he
  omega

end Xinghan.Plane
