import IsolatedFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

def crowdedFive (R : V → V → Prop) (S : Finset V) :=
  (degreeFive R S).filter fun x =>
    (∀ j ∈ degreeFive R S, ¬ R x j) ∧ 3 ≤ (friends R (largeSites R S) x).card

def quietFive (R : V → V → Prop) (S : Finset V) :=
  degreeFive R S \ crowdedFive R S

def degreeSix (R : V → V → Prop) (S : Finset V) :=
  S.filter fun x => (friends R S x).card = 6

theorem high_total (z : CriticalNet R S) (sub5 : K ⊆ degreeFive R S)
    (ap : ApartWithin R K) :
    36 + (∑ x ∈ K, (friends R (largeSites R S) x).card)
      ≤ 3 * (degreeFive R S).card := by
  have h := Finset.sum_le_sum (s:=largeSites R S) (high_charge z sub5 ap)
  rw [←Finset.mul_sum] at h
  have s : (∑ i ∈ largeSites R S, ((friends R S i).card - 6)) =
      ∑ i ∈ S, ((friends R S i).card - 6) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj nj
    have t : ¬7 ≤ (friends R S j).card := fun e => nj (Finset.mem_filter.mpr ⟨hj,e⟩)
    omega
  rw [s] at h
  rw [across_count z.simple]
  have p := twelve_sites z
  omega

theorem twelve_quiet (z : CriticalNet R S) : 12 ≤ (quietFive R S).card := by
  have s : crowdedFive R S ⊆ degreeFive R S := Finset.filter_subset _ _
  have ap : ApartWithin R (crowdedFive R S) :=
    fun _ h _ q => (Finset.mem_filter.mp h).2.1 _ (s q)
  have e := high_total z s ap
  have q (x : V) (hx : x ∈ crowdedFive R S) :
      3 ≤ (friends R (largeSites R S) x).card := (Finset.mem_filter.mp hx).2.2
  have h := Finset.sum_le_sum (f:=fun _ => 3) q
  rw [Finset.sum_const,smul_eq_mul] at h
  have t := Finset.card_sdiff_add_card_eq_card s
  unfold quietFive
  omega

theorem three_medium (z : CriticalNet R S) (hx : x ∈ quietFive R S) :
    (∃ j ∈ degreeFive R S, R x j) ∨ 3 ≤ (friends R (degreeSix R S) x).card := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨m,h⟩ := Finset.mem_sdiff.mp hx
  have ap (j : V) (q : j ∈ degreeFive R S) (t : R x j) : False := no ⟨j,q,t⟩
  have d : (friends R (largeSites R S) x).card ≤ 2 :=
    Nat.le_of_not_gt fun l => h (Finset.mem_filter.mpr ⟨m,ap,l⟩)
  have s : friends R S x ⊆ friends R (degreeSix R S) x ∪ friends R (largeSites R S) x := by
    intro j hj
    obtain ⟨a,e⟩ := friend_mem.mp hj
    have l := at_least_five z a
    have n : (friends R S j).card ≠ 5 := fun v => ap _ (Finset.mem_filter.mpr ⟨a,v⟩) e
    by_cases t : (friends R S j).card = 6
    · exact Finset.mem_union_left _ (friend_mem.mpr ⟨Finset.mem_filter.mpr ⟨a,t⟩,e⟩)
    · exact Finset.mem_union_right _ (friend_mem.mpr ⟨Finset.mem_filter.mpr ⟨a,by omega⟩,e⟩)
  have h := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
  rw [(Finset.mem_filter.mp m).2] at h
  omega

end Xinghan.Plane
