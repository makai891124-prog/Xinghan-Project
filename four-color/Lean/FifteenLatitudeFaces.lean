import FifteenLatitudeTravel

/-!
把 spheres.belts(n,k+1) 的有向三角面逐项写入 Lean，两个极点各有 n 面，层间每条带有 2n 面。按面顺序取对偶，实际边以无向端点对作名。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

open Xinghan.Marked.Latitude.Site

def first (k : Nat) : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩
def last (k : Nat) : Fin (k+1) := ⟨k,Nat.lt_succ_self _⟩

def northFace (k : Nat) (i : Fin n) : Face (Site n (k+1)) :=
  (north, ring (first k) i, ring (first k) (successor i))
def southFace (k : Nat) (i : Fin n) : Face (Site n (k+1)) :=
  (south, ring (last k) (successor i), ring (last k) i)
def wedge (r : Fin k) (i : Fin n) : Face (Site n (k+1)) :=
  (ring r.castSucc (successor i),ring r.castSucc i,ring r.succ i)
def hollow (r : Fin k) (i : Fin n) : Face (Site n (k+1)) :=
  (ring r.succ i,ring r.succ (successor i),ring r.castSucc (successor i))

def layer (n : Nat) (r : Fin k) :=
  (List.finRange n).flatMap fun i => [wedge r i,hollow r i]

def faces (n k : Nat) : List (Face (Site n (k+1))) :=
  (List.finRange n).map (northFace k) ++
  (List.finRange k).flatMap (layer n) ++
  (List.finRange n).map (southFace k)

theorem real (h : 2≤n) (k : Nat) : Eliminate.validFaces (net h (k+1)) (faces n k) := by
  intro a m
  rw [faces,List.mem_append,List.mem_append] at m
  rcases m with (z|z)|z
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
    exact ⟨.inl (.top rfl _),.inl (.rim _ _),.inr (.top rfl _)⟩
  · obtain ⟨r,_,t⟩ := List.mem_flatMap.mp z
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact ⟨.inr (.rim _ _),.inl (.across rfl (.inl rfl)),.inr (.across rfl (.inr rfl))⟩
    exact ⟨.inl (.rim _ _),.inr (.across rfl (.inl rfl)),.inl (.across rfl (.inr rfl))⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
  exact ⟨.inl (.bottom rfl _),.inr (.rim _ _),.inr (.bottom rfl _)⟩

theorem length_flat {A B : Type} (l : List A) (f : A → List B) (d : Nat)
    (h : ∀ a, (f a).length=d) : (l.flatMap f).length = l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem layer_size (n : Nat) (r : Fin k) : (layer n r).length = n*2 := by
  rw [layer,length_flat _ _ 2 (fun _ => rfl),List.length_finRange]

theorem face_count (n k : Nat) : (faces n k).length = (k+1)*(n*2) := by
  simp only [faces,List.length_append,List.length_map,List.length_finRange,
    length_flat _ _ _ (layer_size n),Nat.add_mul,Nat.one_mul]
  omega

end Xinghan.Marked.Latitude
