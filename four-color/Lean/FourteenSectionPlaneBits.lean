import FourteenSectionPlanePack

/-! 同一法向量下的单坐标读法在每个启用层都适用。 -/

namespace Xinghan.Joint.SectionPlane

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}
variable {L : Type}

def bits (N : Point) : (d : List Bool) → Point → Fin (width d) → Bool
  | [],_ => Fin.elim0
  | false::d,P => bits N d (drop P)
  | true::d,P => Fin.cases (motive:=fun _ => Bool) (single N P) (bits N d (drop P))

theorem low_layer (h : admissible D (norm P Q)) (e : common N P Q)
    (m : normal N) (k : ¬all_odd N) : bits N D P ≠ bits N D Q := by
  induction D generalizing P Q with
  | nil =>
    obtain ⟨n,u,_⟩ := h
    cases n <;> contradiction
  | cons b D ih =>
    intro i
    obtain ⟨n,u,t⟩ := h
    cases n with
    | zero =>
      change b = true at u
      subst b
      exact separates m k (Lattice.base.mp t) e (congrFun i (0 : Fin (width D + 1)))
    | succ n =>
      apply ih ⟨n,u,Lattice.descend t⟩ (stay e (Lattice.below t).1)
      cases b with
      | false => exact i
      | true => exact funext fun j => congrFun i j.succ

def small (a : Bool) : Nat := if a then 1 else 0

def rank : (n : Nat) → (Fin n → Bool) → Fin (2^n)
  | 0,_ => ⟨0,by simp⟩
  | n+1,x => ⟨small (x 0) + 2*(rank n (fun i => x i.succ)).val,by
    have h := (rank n (fun i => x i.succ)).isLt
    rw [Nat.pow_succ]
    unfold small
    split <;> omega⟩

def rest (a : Fin (2^(n+1))) : Fin (2^n) :=
  ⟨a.val/2,(Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_of_lt_of_eq a.isLt (Nat.pow_succ 2 n))⟩

def unrank : (n : Nat) → Fin (2^n) → Fin n → Bool
  | 0,_ => Fin.elim0
  | n+1,a => Fin.cases (motive:=fun _ => Bool) (decide (a.val%2 = 1)) (unrank n (rest a))

theorem back (n : Nat) (x : Fin n → Bool) : unrank n (rank n x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have l : rest (rank (n+1) x) = rank n (fun i => x i.succ) := by
      apply Fin.ext
      rw [rank]
      simp only [rest,small]
      split <;> omega
    have p : decide ((rank (n+1) x).val%2 = 1) = x 0 := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,rank]
      simp only [small]
      split <;> grind only
    rw [unrank,l,p,ih]
    funext i
    cases i using Fin.cases <;> rfl

theorem number (n : Nat) (a : Fin (2^n)) : rank n (unrank n a) = a := by
  induction n with
  | zero => apply Fin.ext; simp [rank]
  | succ n ih =>
    rw [unrank,rank]
    simp only [Fin.cases_zero,Fin.cases_succ,ih]
    apply Fin.ext
    simp only [small,rest,decide_eq_true_eq]
    split <;> omega

end Xinghan.Joint.SectionPlane
