import FifteenLatitudeComponents

/-!
从北极出发，沿每列纵边累加，再在一条边上接南极。其余边依靠真实三角面传递。目标是原工程所用的全部整数模数的精确性。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

open Xinghan.Marked.Latitude.Site

variable {u v a b : Site n (k+1)}

variable {W : Site n (k+1) → Site n (k+1) → Int} {d : Int}
  {f : Site n (k+1) → Int}

def Fit (d : Int) (W : Site n (k+1) → Site n (k+1) → Int)
    (f : Site n (k+1) → Int) (x y : Site n (k+1)) :=
  d ∣ W x y - (f y - f x)

theorem rev (s : Gauge.skew (net h (k+1)) d W)
    (e : (net h (k+1)).edge a b) (p : Fit d W f a b) : Fit d W f b a := by
  obtain ⟨x,t⟩ := s _ _ e
  obtain ⟨y,q⟩ := p
  refine ⟨x-y,?_⟩
  rw [Int.mul_sub,← t,← q]; omega

theorem third (m : Gauge.flat (faces n k) d W) (e : CyclicFace (faces n k) a b u)
    (p : Fit d W f a b) (q : Fit d W f b u) : Fit d W f u a := by
  obtain ⟨x,t⟩ := m _ _ _ e
  obtain ⟨y,r⟩ := p
  obtain ⟨z,s⟩ := q
  refine ⟨x-y-z,?_⟩
  rw [Int.mul_sub,Int.mul_sub,← t,← r,← s]; omega

def clamp (k l : Nat) : Fin (k+1) := ⟨min k l,Nat.lt_succ_of_le (Nat.min_le_left k l)⟩

def atRing (W : Site n (k+1) → Site n (k+1) → Int) (i : Fin n) : Nat → Int
  | 0 => W north (ring (first k) i)
  | l+1 => atRing W i l + W (ring (clamp k l) i) (ring (clamp k (l+1)) i)

def origin (h : 2≤n) : Fin n := ⟨0,Nat.lt_of_lt_of_le (by decide : 0<2) h⟩

def place (h : 2≤n) (W : Site n (k+1) → Site n (k+1) → Int) : Site n (k+1) → Int
  | .north => 0
  | .ring r i => atRing W i r.val
  | .south => atRing W (origin h) k - W south (ring (last k) (origin h))

theorem top (h : 2≤n) (W : Site n (k+1) → Site n (k+1) → Int) (i : Fin n) :
    Fit d W (place h W) north (ring (first k) i) := by
  simp [Fit,place,first,atRing]

theorem vertical (h : 2≤n) (W : Site n (k+1) → Site n (k+1) → Int) (r : Fin k) (i : Fin n) :
    Fit d W (place h W) (ring r.castSucc i) (ring r.succ i) := by
  have x : clamp k r.val = r.castSucc := by apply Fin.ext; simp [clamp]
  have y : clamp k (r.val+1) = r.succ := by apply Fin.ext; simp [clamp]; omega
  simp only [Fit,place,Fin.val_succ,Fin.val_castSucc,atRing,x,y]
  exact ⟨0,by omega⟩

end Xinghan.Marked.Latitude
