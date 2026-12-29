import FifteenLatitudeNet

/-!
对任意允许的路径给出完整第二位。每经过一层只更新一对符号，两个极点分别与相接的改动点取反。输出覆盖所有有向边的真实局部坐标架。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

def spin (c : Nat → Fin n) (w : Color) : Nat → Color
  | 0 => w
  | r+1 => advance (c r) (c (r+1)) (spin c w r)

def compiled (c : Nat → Fin n) (w : Color) : Site n k → Bool
  | .north => !w.1
  | .south => !(spin c w (k-1)).1
  | .ring r i => value (c r.val) (spin c w r.val) i

def Safe (_h : 2≤n) (p q : Site n k → Bool) :=
  ∀ a b, Border a b → p a=p b → q a≠q b

theorem safe_iff : Safe h p q ↔ Meeting.Alternates (net h k) (Meeting.sides p) q := by
  constructor
  · rintro z a b ⟨m,l⟩
    have e := (Meeting.zero _ _).mp l
    rcases m with u|u
    · exact z _ _ u e
    exact Ne.symm (z _ _ u e.symm)
  exact fun z _ _ e t => z _ _ ⟨.inl e,(Meeting.zero _ _).mpr t⟩

theorem solves (h : 2≤n) (o : n%2=1) (z : Path c k) (w : Color) :
    Safe h (k:=k) (changed c) (compiled c w) := by
  intro a b e m
  cases e with
  | @top r t i =>
    simp only [changed,base,t] at m
    have eq : i=c 0 := by
      apply Classical.byContradiction
      intro u
      simp [u,odd] at m
    simp only [compiled,t,eq,spin,at_cut]
    exact Ne.symm different_bit
  | @bottom r t i =>
    simp only [changed,base,← t,plus_one] at m
    have eq : i=c r.val := by
      apply Classical.byContradiction
      intro u
      simp [u] at m
    simp only [compiled,show k-1=r.val by omega,eq,at_cut]
    exact Ne.symm different_bit
  | rim r i => exact along h m
  | @across r t e i j u =>
    simp only [changed,← e] at m
    simp only [compiled,← e,spin]
    exact steps h o (z r.val (by omega)) u m

theorem full (h : 2≤n) (o : n%2=1) (z : Path c k) (w : Color) :
    Meeting.Fits (net h k) (Meeting.sides (changed c)) (changed c) (compiled c w) :=
  ⟨fun _ _ _ => rfl,safe_iff.mp (solves h o z w)⟩

theorem atlas (h : 2≤n) (o : n%2=1) (z : Path c k) (w : Color) :
    Meeting.Actual (net h k) (Meeting.sides (changed c))
      (Meeting.field (net h k) (changed c) (compiled c w)) :=
  Meeting.fields (full h o z w)

end Xinghan.Marked.Latitude
