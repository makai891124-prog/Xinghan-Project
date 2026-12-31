import RimProbeEvenEuler

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

omit [Fintype D] in
theorem trim_leaf_bound {R : V → V → Prop} {S : Finset V} (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (ns : 3 ≤ S.card) :
    edgeEnds R S + 12 ≤ 6 * S.card ∧
     (edgeEnds R S + 12 = 6 * S.card → ∀ a ∈ S, 1 < (friends R S a).card) := by
  by_cases deg : ∀ a ∈ S, 1 < (friends R S a).card
  · obtain ⟨D,ft,G,k,h,m⟩ := cheapest hg
    have p : FlatPrint R S G k := ⟨hr,hs,h,m⟩
    exact ⟨(p.euler (Finset.card_pos.mp (by omega)) deg).1,fun _ => deg⟩
  push Not at deg
  obtain ⟨x,e,t⟩ := deg
  have c := Finset.card_erase_add_one e
  have b := edgeEnds_insert (S:=S.erase x) hr (Finset.notMem_erase x S)
  rw [Finset.insert_erase e] at b
  have a := Finset.card_le_card (friends_subset R (Finset.erase_subset x S) x)
  by_cases d : (S.erase x).card = 2
  · have y := few_edges hr d
    omega
  have r : Neighbours (omitAt R x) :=
    ⟨fun i j p => ⟨p.2.1,p.1,hr.back _ _ p.2.2⟩,fun i j p => hr.diff _ _ p.2.2⟩
  have w : CoversNames (omitAt R x) (S.erase x) :=
    fun i j p => ⟨Finset.mem_erase.mpr ⟨p.1,(hs _ _ p.2.2).1⟩,
      Finset.mem_erase.mpr ⟨p.2.1,(hs _ _ p.2.2).2⟩⟩
  have y := (trim_leaf_bound r (fewer_edges hg fun _ _ l => l.2.2) w (by omega)).1
  have q : edgeEnds (omitAt R x) (S.erase x) = edgeEnds R (S.erase x) := by
    apply Finset.sum_congr rfl
    intro i v
    apply congrArg Finset.card
    ext j
    rw [friend_mem,friend_mem]
    exact ⟨fun p => ⟨p.1,p.2.2.2⟩,fun p =>
      ⟨p.1,(Finset.mem_erase.mp v).1,(Finset.mem_erase.mp p.1).1,p.2⟩⟩
  omega
termination_by S.card
decreasing_by omega

end Frontier

end Xinghan.Plane
