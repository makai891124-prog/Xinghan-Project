import FifteenLatitudeFaces

/-!
把任意奇数圈长 n≥3、任意正高度 k+1 的整族面表接回标记问题。选定一条全斜线路线就能证明环带形变求值存在非零标记。使用既有 build 的完备性，不声称其运行时间为多项式。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

noncomputable def web (n k : Nat) := dual (allSites n (k+1)) (faces n k)

theorem size (n k : Nat) : (web n k).length = (k+1)*(n*2) := by
  rw [web,dual,List.length_map,face_count]

theorem proper (h : 2≤n) (o : n%2=1) (z : Path c (k+1)) (w : Color) :
    Proper (web n k) (Marked.encode
      (fun i => Meeting.sign (changed c i) (compiled c w i))) :=
  into_dual _ (real h k) (Meeting.legal (full h o z w))

theorem colored (h : 2≤n) (o : n%2=1) (k : Nat) : Boundary.Colorable (net h (k+1)).edge :=
  ⟨_,Meeting.legal (full h o (diagonal_path ⟨0,by omega⟩ (k+1)) (false,false))⟩

theorem area (h : 2≤n) (o : n%2=1) (k : Nat) :
    ∃ x y, Moving.OddTriangles (faces n k) x y := by
  obtain ⟨x,y,m⟩ := (Moving.for_graph _).mp (colored h o k)
  exact ⟨_,_,Moving.triangles_of_area (real h k) m⟩

theorem marked (h : 3≤n) (o : n%2=1) (k : Nat) :
    ∃ d, build (web n k) = some d ∧ Z (names (web n k)) (web n k) d = 1 := by
  have u : 2≤n := by omega
  let c := diagonal (⟨0,by omega⟩ : Fin n)
  have m : Path c (k+1) := diagonal_path _ _
  obtain ⟨d,z⟩ := (build_iff _).mpr ⟨_,proper u o m (false,false)⟩
  exact ⟨d,z,build_sound _ z⟩

theorem five_each (k : Nat) :
    ∃ d, build (web 5 k) = some d ∧ Z (names (web 5 k)) (web 5 k) d = 1 :=
  marked (by decide) (by decide) k

end Xinghan.Marked.Latitude
