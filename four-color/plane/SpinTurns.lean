import SpinBatch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

def betweenTurns (i j k : I) := ¬ (k ≤ i ↔ k < j)

lemma bridge_blocks (z : DiskOrder P) (r : Turn P i j) :
    whole P (betweenTurns i j) := by
  rcases r with e|⟨e,h,g⟩
  · have q : betweenTurns i j = fun k => k < j ∧ ¬ k ≤ i := by
      funext k
      have t : k ≤ i → k < j := fun a => lt_of_le_of_lt a e.lt
      apply propext
      unfold betweenTurns
      tauto
    rw [q]
    exact inner_whole z e
  · have q : betweenTurns i j = fun k => k ≤ i ∧ ¬ k < j := by
      funext k
      have t : k < j → k ≤ i := fun a => le_trans a.le (wrap_le z e h)
      apply propext
      unfold betweenTurns
      tauto
    rw [q]
    exact outer_whole z e h g

lemma turn_sum_eq (z : Batch b A u J T) (r : Turn (pullDisk A u) i j) :
    (∑ f ∈ T, edgeTerm J t b (f ∘ u) i (· ≤ i)) =
    ∑ f ∈ T, edgeTerm J t b (f ∘ u) j (· < j) := by
  have h := bridge_blocks z.disk r
  have e := move_stays z h
  apply Finset.sum_nbij' _ _ e e (fun f _ => inverse_until _ _ _) (fun f _ => inverse_until _ _ _)
  intro f m
  unfold edgeTerm
  have linked := turn_same r
  rw [comp_apply,comp_apply,moves_lane,z.agree _ m (show A (u i) (u j) from linked)]
  congr 1
  apply line_congr
  intro k _ p
  simp only [untilAt,comp_apply,moves_here z h f k p]
  by_cases g : k ≤ i <;> by_cases y : k < j <;> simp [betweenTurns,g,y,invert_twice]

variable [Fintype I]

def traceList (I : Type) [Fintype I] [LinearOrder I] : List I :=
  Finset.univ.sort (α:=I)

def productAt (J : I → Prop) (w : I → Hue) := line J (traceList I) w

def matrixSum (T : Tables V) (u : I → V) (J : I → Prop) : Op :=
  ∑ f ∈ T, productAt J (f ∘ u)

theorem slide_sum (z : Batch b A u J T) :
    axis b * matrixSum T u J = matrixSum T u J * axis b := by
  let L := traceList I
  have ht : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have el : L.toFinset = Finset.univ := by ext; simp [L,traceList]
  have p : (∑ f ∈ T, line J L (invert b ∘ f ∘ u)) = matrixSum T u J := flip_total z L
  apply sub_eq_zero.mp
  rw [← show (∑ f ∈ T, line J L (invert b ∘ f ∘ u)) * axis b = matrixSum T u J * axis b from congrArg (· * axis b) p]
  unfold matrixSum productAt
  change axis b * (∑ f ∈ T, line J L (f ∘ u)) -
     (∑ f ∈ T, line J L (invert b ∘ f ∘ u)) * axis b = 0
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  simp only [telescope J b _ L ht,el,change,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=T)]
  apply sub_eq_zero.mpr
  exact Finset.sum_equiv (visits z.disk) (fun _ => by simp)
    (fun i _ => turn_sum_eq z (turn_visits z.disk i))

end Spin

end Xinghan.Plane
