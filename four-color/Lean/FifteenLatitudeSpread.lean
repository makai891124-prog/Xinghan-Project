import FifteenLatitudePotential

/-!
上盖首先给出第一圈。再从每层已有的横边和纵边确定所有斜边，用下一组三角面确定下一圈。这一传递使用表中实际有的面。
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

theorem cap (k : Nat) (i : Fin n) :
    CyclicFace (faces n k) .north (ring (first k) i) (ring (first k) (successor i)) := by
  apply Or.inl
  rw [faces,List.mem_append,List.mem_append]
  exact .inl (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem floor (k : Nat) (i : Fin n) :
    CyclicFace (faces n k) .south (ring (last k) (successor i)) (ring (last k) i) := by
  apply Or.inl
  rw [faces,List.mem_append]
  exact .inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

theorem both (r : Fin k) (i : Fin n) :
    wedge r i ∈ faces n k ∧ hollow r i ∈ faces n k := by
  rw [faces]
  constructor <;> rw [List.mem_append,List.mem_append] <;>
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,by simp⟩⟩))

def Row (d : Int) (W : Site n (k+1) → Site n (k+1) → Int)
    (f : Site n (k+1) → Int) (t : Fin (k+1)) :=
  ∀ i, Fit d W f (ring t i) (ring t (successor i))

theorem start (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W) :
    Row d W (place h W) (first k) := by
  intro i
  exact third m (Meeting.spin (Meeting.spin (cap k i)))
    (rev s (.inl (.top rfl _)) (top h W _)) (top h W _)

theorem down_right (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W)
    (r : Fin k) (z : Row d W (place h W) r.castSucc) (i : Fin n) :
    Fit d W (place h W) (ring r.succ i) (ring r.castSucc (successor i)) :=
  third m (Or.inl (both r i).1) (rev s (.inl (.rim _ _)) (z i)) (vertical h W r i)

theorem next_row (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W)
    (r : Fin k) (z : Row d W (place h W) r.castSucc) : Row d W (place h W) r.succ := by
  intro i
  have e : CyclicFace (faces n k) (ring r.succ i)
      (ring r.succ (successor i)) (ring r.castSucc (successor i)) := Or.inl (both r i).2
  exact third m (Meeting.spin e) (rev s (.inl (.across rfl (.inl rfl))) (vertical h W r _))
    (rev s (.inr (.across rfl (.inr rfl))) (down_right s m r z i))

theorem rows (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W)
    (r : Fin (k+1)) : Row d W (place h W) r := by
  obtain ⟨l,t⟩ := r
  induction l with
  | zero => exact start s m
  | succ i ih => exact next_row s m ⟨i,by omega⟩ (ih (by omega))

end Xinghan.Marked.Latitude
