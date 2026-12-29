import FifteenTurnGap
import FifteenTurnLast

/-!
一个循环中每条路线在读数前选定。用整数比较它的平均开销与提前知道新人数的任意五问路线。对手在抽签前确定变化。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def span (L : Cycle) : Int := L.length
def due (L : Cycle) (i : Nat) : Int := (L.map (fun l => steps l i)).sum
def feeAt (L : Cycle) (i j : Nat) := bill L+due L j-due L i

def Valid (L : Cycle) := ∀ l∈L,Good l

def Safe (L : Cycle) :=
  ∀ i<31,∀ j<31,∀ l,Good l → 2*feeAt L i j≤span L*(2*charge l i j+9)

def Tight (L : Cycle) :=
  ∀ i<31,∀ j<31,∀ l,Good l → 2*feeAt L i j<span L*(2*charge l i j+9)

def IsGroup (i : Nat) := i∈[0,1,3,7,15,30]
def IsPath (i : Nat) := i∈[6,13,21,24,25,27]

def Band (L : Cycle) := bill L=143*span L ∧ ∀ i<31,
    8*span L≤6*due L i ∧ 6*due L i≤14*span L ∧
    (oneDiff i=1 → 11*span L≤6*due L i)

theorem band_safe (h : Band L) : Safe L := by
  intro i a j b l u
  have w := (h.2 j b).2.1
  have p := (h.2 i a).1
  have y := h.1
  have s : 0≤span L := by simp [span]
  have t := variable_floor u i j
  by_cases f : charge l i j=139
  · have v := Census.floor u.2
    have x := scope l i
    have z := scope l j
    have k := f
    unfold charge at k
    have o := (h.2 i a).2.2 (last_mask a u (by omega) (by omega))
    rw [f,feeAt]
    omega
  have r := Int.mul_le_mul_of_nonneg_left
    (show 289≤2*charge l i j+9 by omega) s
  unfold feeAt
  omega

theorem accumulated (v : Valid L) :
    861*span L≤6*bill L+singles (due L)-chains (due L) := by
  induction L with
  | nil => decide
  | cons l L ih =>
    have p := ih (fun _ i => v _ (List.mem_cons_of_mem _ i))
    have h := anchor (v l List.mem_cons_self)
    have q : span (l::L)=span L+1 := by simp [span]
    rw [q,new_bill]
    simp only [Spread,singles,chains,due,List.map_cons,List.sum_cons] at p h ⊢
    omega

theorem valid (w : Real L) : Valid L :=
  fun l u => ⟨(w l u).1,(w l u).2.1⟩

theorem fee_one (l : Path) (i j : Nat) : feeAt [l] i j=charge l i j := by
  simp [feeAt,charge,due,bill]

theorem gapCycle (v : Valid L) : 861*span L≤
    feeAt L 6 0+feeAt L 13 1+feeAt L 21 3+feeAt L 24 7+feeAt L 25 15+feeAt L 27 30 := by
  have h := accumulated v
  unfold singles chains at h
  unfold feeAt
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
