import FifteenLatitudeClock

/-!
柱面中的列号按圈长回返，记录的符号对按四回返。两项都复原所需的两个整数条件互相独立。这里比较不同纬线的同列与状态，没有把两极粘起来。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

theorem one_wrap (z : slope i j) :
    (n:Int) ∣ (j.val:Int)-i.val+(if i=j then 0 else 1) := by
  by_cases e : i=j
  · simp [e]
  have a : i=successor j := z.resolve_left e
  rw [ite_eq_right e,a]
  simp only [successor]
  split
  · exact ⟨0,by omega⟩
  exact ⟨1,by omega⟩

theorem along_ring (m : Path c k) {l : Nat} (z : l < k) :
    (n:Int) ∣ ((c l).val:Int) - (c 0).val + slants c l := by
  induction l with
  | zero => exact ⟨0,by simp [slants,Compass.plusInt]⟩
  | succ i ih =>
    obtain ⟨a,p⟩ := ih (by omega)
    obtain ⟨b,q⟩ := one_wrap (m i z)
    refine ⟨a+b,?_⟩
    rw [Int.mul_add,← p,← q]
    simp only [slants,Compass.plusInt,slideAt]
    omega

theorem small_period (h : 2≤n) {x y : Fin n} (e : (n:Int) ∣ (y.val:Int)-x.val) : x=y := by
  have z : (n:Int)>0 := by omega
  have u := Int.emod_eq_of_lt (a:=x.val) (b:=(n:Int)) (by omega) (by omega)
  have t := Int.emod_eq_of_lt (a:=y.val) (b:=(n:Int)) (by omega) (by omega)
  have k := Int.emod_eq_zero_of_dvd e
  rw [Int.sub_emod,t,u] at k
  by_cases p : y.val < x.val
  · have l : (((y.val:Int)-x.val)+(n:Int))%n=0 := by rw [Int.add_emod_right,k]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at l
    omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at k
  omega

theorem return_column (h : 2≤n) (m : Path c k) {l : Nat} (z : l < k) :
    c l=c 0 ↔ (n:Int) ∣ slants c l := by
  have q := along_ring m z
  constructor
  · intro t
    rw [t,Int.sub_self,Int.zero_add] at q
    exact q
  intro t
  have a := Int.dvd_sub q t
  rw [Int.add_sub_cancel] at a
  exact (small_period h a).symm

theorem return_both (h : 2≤n) (m : Path c k) {l : Nat} (z : l < k) (w : Color) :
    c l=c 0 ∧ spin c w l=w ↔ (n:Int) ∣ slants c l ∧ (2*slants c l-(l:Int))%4=0 := by
  rw [return_column h m z,return_pair,displacement]


def diagonal (x : Fin n) : Nat → Fin n
  | 0 => x
  | l+1 => previous (diagonal x l)

theorem diagonal_path (x : Fin n) (k : Nat) : Path (diagonal x) k :=
  fun _ _ => .inr (next_prev _).symm

theorem all_slant (h : 2≤n) (x : Fin n) (l : Nat) : slants (diagonal x) l = l := by
  unfold slants
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Compass.plusInt,ih,slideAt,diagonal.eq_2,ite_eq_right (Ne.symm (moves_back h _))]
    rfl

theorem turns (h : 2≤n) (x : Fin n) (l : Nat) :
    displacement (diagonal x) l = l := by rw [displacement,all_slant h]; omega

theorem diagonal_both (h : 2≤n) (x : Fin n) (w : Color) (l : Nat) :
    diagonal x l = x ∧ spin (diagonal x) w l=w ↔ (n:Int) ∣ (l:Int) ∧ (l:Int)%4=0 := by
  have z := return_both h (diagonal_path x (l+1)) (Nat.lt_succ_self l) w
  rw [all_slant h,show (2:Int)*l-l=l by omega] at z
  exact z

theorem fifth (x : Fin 5) (w : Color) :
    diagonal x 5=x ∧ spin (diagonal x) w 5 ≠ w ∧
    diagonal x 10=x ∧ spin (diagonal x) w 10 ≠ w ∧
    ∀ l, (diagonal x l=x ∧ spin (diagonal x) w l=w) ↔ l%20=0 := by
  have t (l : Nat) : diagonal x l=x ↔ (5:Int) ∣ (l:Int) := by
    have e := return_column (by decide) (diagonal_path x (l+1)) (Nat.lt_succ_self l)
    rw [all_slant (by decide)] at e
    exact e
  rw [t 5,t 10,ne_eq,ne_eq,return_pair,return_pair,turns (by decide),turns (by decide)]
  refine ⟨by decide,by decide,by decide,by decide,fun l => ?_⟩
  rw [diagonal_both (by decide)]
  omega

end Xinghan.Marked.Latitude
