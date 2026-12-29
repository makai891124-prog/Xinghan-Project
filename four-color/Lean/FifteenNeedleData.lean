import FifteenNeedleApply

/-!
将原先允许任意顶点类型的数学记号换成可执行的版本。已知顶点相等性可判定，就能直接计算无向边名。
-/
namespace Xinghan.Marked.Needle

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Ten (Face Edge)
open Meeting (Centered Symmetric Link Fits spin Side)

variable {S : Type} [DecidableEq S] {G : Graph S} {s : List S} {fs : List (Face S)}
  {v : S → S → Bool} {i j k a b : S} {x y : Edge S → P}

def idEdge (s : List S) (i j : S) : Edge S := if s.idxOf i < s.idxOf j then (i,j) else (j,i)

def stars (s : List S) (fs : List (Face S)) : List (Star (Edge S)) :=
  fs.map fun t => (idEdge s t.1 t.2.1,idEdge s t.2.1 t.2.2,idEdge s t.2.2 t.1)

def table (s : List S) (fs : List (Face S)) (v : S → S → Bool) :=
  (names (stars s fs)).filter fun e => !(v e.1 e.2)

theorem idEdge_eq (s : List S) (i j : S) : idEdge s i j = key s i j := by
  have h : (fun a b : S => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq S) :=
    Subsingleton.elim _ _
  unfold idEdge key
  rw [h]

theorem stars_eq (s : List S) (fs : List (Face S)) : stars s fs = dual s fs := by
  simp only [stars,idEdge_eq,dual]
  rfl

theorem table_eq (s : List S) (fs : List (Face S)) (v : S → S → Bool) :
    table s fs v = middle s fs v := by
  rw [table,stars_eq,middle]

theorem run (p : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) (u : Symmetric G v) (m : Centered fs v)
    (z : Meeting.NoOdd G v) (t : CyclicFace fs i j k) (d : v i j=true)
    (l : ∀ a b, Side G v a b → Link fs v i j a b) :
    Signal (stars s fs) (table s fs v) (idEdge s i j) := by
  rw [stars_eq,table_eq,idEdge_eq]
  exact single p r g u m z t d l

end Xinghan.Marked.Needle
