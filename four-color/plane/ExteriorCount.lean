import ExactThree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

variable [Fintype V]

def countJoins (E J : Finset (V × V)) : ℤ :=
  ∑ H ∈ E.powerset, (-1 : ℤ) ^ H.card * (4 : ℤ) ^ Nat.card (Sector (H ∪ J))

theorem count_joins (E J : Finset (V × V)) :
    countJoins E J = (withEqualities E J).card := by
  have s := weighted_inclusion E (fun f => if joined J f then (1 : ℤ) else 0)
  rw [countJoins,withEqualities,←Finset.sum_boole,s]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_boole,union_rows,sector_size,Nat.cast_pow,Nat.cast_ofNat]

def outsideCount (R : V → V → Prop) (x i a b e h : V) : ℤ :=
  countJoins (allEdges (bothAway R x i)) {(a,b),(e,h)}

theorem outside_pos :
    0 < outsideCount R x i a b e h ↔ ∃ f, exteriorRow R x i a b e h f := by
  rw [outsideCount,count_joins,Int.natCast_pos,Finset.card_pos]
  simp only [Finset.Nonempty,withEqualities,validRows,Finset.mem_filter,Finset.mem_univ,
    true_and,outer_iff]

def testingAt (R : V → V → Prop) (S : Finset V) (x : V) :=
  ∃ i a b c d e h l, LightAt R S x i ∧ TwinSides R x i a b c d e h l ∧
    0 < outsideCount R x i a b e h

theorem many_tests (z : CriticalNet R S) : 12 ≤ (S.filter (testingAt R S)).card := by
  refine (twelve_quiet z).trans (Finset.card_le_card ?_)
  intro x u
  have m := degree_sub R S (Finset.mem_sdiff.mp u).1
  obtain ⟨i,p⟩ := light_edge z u
  obtain ⟨a,b,c,d,e,h,l,q⟩ := choose_twins z p
  have t := two_joins_colour z q.toTwoJoins
  exact Finset.mem_filter.mpr ⟨m,i,a,b,c,d,e,h,l,p,q,outside_pos.mpr t⟩

end Xinghan.Plane
